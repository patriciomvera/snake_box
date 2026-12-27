import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s31522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85766403506204) (lf 1130537660848177232) (lf 57349)) (node (lf 8707655931444491223180) (lf 1144030862041055299) (lf 1062939679261245476) (lf 8707655931444491223180)) (node (lf 61028331806735) (lf 12885540928) (lf 61028331806735) (lf 61028331806735)) (node (lf 130857454665904) (lf 9298113881832055013440) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 13490004103) (lf 139651063988254) (lf 8560172030501967134728) (lf 13490004103)) (node (lf 103916265447589) (lf 8264925057125391384604) (lf 8781695121958818873412) (lf 103916265447589)) (node (lf 135254830145686) (lf 8264961094718503436332) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905775554745) (lf 9298122900026426048596) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 900815587818102830) (lf 882782497476739084) (lf 12013707411)) (node (lf 2056383) (lf 14362001438) (lf 2056383) (lf 2056383)) (node (lf 6510321745) (lf 1116998272381616174) (lf 6510321745) (lf 6510321745)) (node (lf 3326231) (lf 1071941932861472780) (lf 3326231) (lf 3326231))) (node (node (lf 1843357) (lf 1008911880586788928) (lf 8707601874500905631764) (lf 1843357)) (node (lf 46734412128261) (lf 16643620894) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 9298113875234985246772) (lf 16040911015) (lf 16040911015)) (node (lf 3457357) (lf 1130517866685792292) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 900827138327379996) (lf 1130538762775740532) (lf 1335435)) (node (lf 105015240155303) (lf 1144052854756982908) (lf 882796791127900198) (lf 105015240155303)) (node (lf 6510223439) (lf 14227767372) (lf 6510223439) (lf 6510223439)) (node (lf 136905641320629) (lf 1135017065582264392) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3020005387) (lf 14362001475) (lf 9076861008551869251592) (lf 3020005387)) (node (lf 30239992635415) (lf 9297978754052024352796) (lf 9076897092324469669996) (lf 30239992635415)) (node (lf 104576584825608356753915930) (lf 8265042159511796252716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 698134917183275016) (lf 2072701) (lf 2072701))) (node (node (lf 117110136348821) (lf 1144009971319988270) (lf 9076842996352382992396) (lf 117110136348821)) (node (lf 8389107757) (lf 819750793317302302) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 963865983540903982) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 1130504671069667342) (lf 3260709) (lf 3260709))) (node (node (lf 10773348927598900822020) (lf 109964249645128) (lf 7231862349700968775702) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 136354475016222) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 9371810780636921724982) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 1130538757541249062) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 107213926793246) (lf 6493893499862860808200) (lf 9463472261)) (node (lf 35737416622125) (lf 94568469331996) (lf 8560172052492199690288) (lf 35737416622125)) (node (lf 46734814781461) (lf 138552827412566) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298262528114529304756) (lf 117653516173388) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 94568470126724) (lf 810742501865848876) (lf 8559955859918876213260) (lf 94568470126724)) (node (lf 9076653869361651826838) (lf 963856087936237596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 1117009267363840044) (lf 6510321749) (lf 6510321749)) (node (lf 1148555359906676926) (lf 1062934733338279944) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416376981) (lf 1135006073083625524) (lf 8560027918612425900046) (lf 12416376981)) (node (lf 4362592287) (lf 1008905279020367902) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 9371954891426951331886) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 1130494775867523092) (lf 3178801) (lf 3178801))) (node (node (lf 1035927981061849222) (lf 116553870311491) (lf 8560172038198548529174) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 138550008840236) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676909) (lf 1117009268034928694) (lf 15906676909) (lf 15906676909)) (node (lf 3244397) (lf 1130511270958104632) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1543626759) (lf 10939383838) (lf 7231871349203642138632) (lf 1543626759)) (node (lf 16308936883) (lf 7084324429206577840156) (lf 936849882932101176) (lf 16308936883)) (node (lf 5839151175) (lf 1116988376642601004) (lf 5839151175) (lf 5839151175)) (node (lf 136905775440055) (lf 138555109113932) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3288457229) (lf 963864884029186092) (lf 6494001588452941152268) (lf 3288457229)) (node (lf 16711688377) (lf 9371909845535072895004) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 9371756733043346669614) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1130500272888872972) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 900825483422752832) (lf 1044913185855422478) (lf 1286173)) (node (lf 4362543153) (lf 963875879145439262) (lf 4362543153) (lf 4362543153)) (node (lf 15369543845) (lf 9371846808334429126708) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 1130500273559961622) (lf 3547567) (lf 3547567))) (node (node (lf 59926672416781) (lf 117653516173379) (lf 7231916400593078714404) (lf 59926672416781)) (node (lf 59928551710789) (lf 12080234548) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718383) (lf 105558351380544) (lf 17114718383) (lf 17114718383)) (node (lf 3219847) (lf 1130534361507938372) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 774708756574732316) (lf 1071984265065775208) (lf 548871)) (node (lf 1433647) (lf 1144031961552699459) (lf 8707800041680603316260) (lf 1433647)) (node (lf 52232104501263) (lf 16644571200) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395719213236274) (lf 9298122889031309770816) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1006739467) (lf 13087653934) (lf 936823494653034504) (lf 1006739467)) (node (lf 134702322458773) (lf 810733699934355484) (lf 1071971067906097222) (lf 134702322458773)) (node (lf 6510272585) (lf 864785691555921964) (lf 6510272585) (lf 6510272585)) (node (lf 136905708437688) (lf 1144050659022061652) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 46732801187861) (lf 95662746656814) (lf 8781532961585907662860) (lf 46732801187861)) (node (lf 1400987) (lf 17046683678) (lf 1400987) (lf 1400987)) (node (lf 15101305041) (lf 7822320302841473335342) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 1107970729880502284) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 136352529645632) (lf 7674674278363839266836) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 117653516173342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 197919140266084) (lf 9298167918430513791028) (lf 197919140266084) (lf 197919140266084)) (node (lf 3408207) (lf 1130500274633703462) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7158066364012550996100) (lf 89620667285532) (lf 6124949611188743929864) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 774704900767727644) (lf 1062940778772873254) (lf 131403519221903)) (node (lf 15101206729) (lf 16912449612) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028053) (lf 1135017065582280776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5167489029) (lf 15033172035) (lf 6493893502061884063756) (lf 5167489029)) (node (lf 93696104730988573316399126) (lf 864776895597117468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 963864884029259820) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703836) (lf 698140414741495816) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 47832447049751) (lf 900827139937992756) (lf 6493920524759159963662) (lf 47832447049751)) (node (lf 12953559197) (lf 95662746484766) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 1144009971320078382) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 85221681184782) (lf 3211559) (lf 3211559))) (node (node (lf 1026919682631049378) (lf 963880284506996808) (lf 8707601875600417259542) (lf 1026919682631049378)) (node (lf 5436416071) (lf 139654620758046) (lf 5436416071) (lf 5436416071)) (node (lf 16040943819) (lf 100060793241654) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 96767425691696) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 98966985670686) (lf 7674485120582419595272) (lf 10000375941)) (node (lf 1369129474381430828) (lf 105563585773596) (lf 936845484885590064) (lf 1369129474381430828)) (node (lf 64327135043605) (lf 139653010145376) (lf 64327135043605) (lf 64327135043605)) (node (lf 65428660084791) (lf 139646433083468) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3154370575) (lf 900814488306286627) (lf 6493929530858903093260) (lf 3154370575)) (node (lf 1405158271937331252) (lf 1144000075715411996) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6241820749) (lf 1117010366875484204) (lf 6241820749) (lf 6241820749)) (node (lf 8523620417) (lf 1098963530357309448) (lf 8523620417) (lf 8523620417))) (node (node (lf 1220745) (lf 100066497495094) (lf 6789194530728616263694) (lf 1220745)) (node (lf 8523341879) (lf 900819985864507422) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 7822239241346715402292) (lf 7852564549) (lf 7852564549)) (node (lf 3211577) (lf 1130511268542185492) (lf 3211577) (lf 3211577))) (node (node (lf 11745468587) (lf 123151745384515) (lf 1098960780235685910) (lf 11745468587)) (node (lf 127557309112516) (lf 105564793733166) (lf 127557309112516) (lf 127557309112516)) (node (lf 1957999) (lf 9298167919530025418806) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 1062950677531951160) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 116561319460894) (lf 7231916385199915925512) (lf 4764917767)) (node (lf 1482805) (lf 7895981168451274506268) (lf 8560226100085774745656) (lf 1482805)) (node (lf 5839052823) (lf 7379508371979579588652) (lf 5839052823) (lf 5839052823)) (node (lf 135805995245751) (lf 136353669611598) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5436219407) (lf 136352529481772) (lf 8707610877302113878028) (lf 5436219407)) (node (lf 516139) (lf 1135043456009207836) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 819750794927980590) (lf 6510338079) (lf 6510338079)) (node (lf 3260681) (lf 1130511268005314572) (lf 3260681) (lf 3260681))) (node (node (lf 10478164998020038606860) (lf 107215269232704) (lf 8560226076996030562318) (lf 10478164998020038606860)) (node (lf 12953526449) (lf 1144019866924613662) (lf 12953526449) (lf 12953526449)) (node (lf 7047274567) (lf 1008905279020564532) (lf 7047274567) (lf 7047274567)) (node (lf 3260741) (lf 1130531059885998102) (lf 3260741) (lf 3260741))) (node (node (lf 97318390292645) (lf 16644333646) (lf 8707655926492527198244) (lf 97318390292645)) (node (lf 59928820162573) (lf 138550545711156) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960177) (lf 136352327368768) (lf 16040960177) (lf 16040960177)) (node (lf 3473789) (lf 127553751547974) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 810737553593761820) (lf 1071986464089030764) (lf 1204357)) (node (lf 61026049810471) (lf 1135030259721961539) (lf 9076843009546522525732) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 13422411848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 9371954901322555981888) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 13087801408) (lf 1098953083654291464) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 9297969746852769595420) (lf 1108013059601662022) (lf 9002839869819446395028)) (node (lf 189121772027976) (lf 8265006130714777223212) (lf 189121772027976) (lf 189121772027976)) (node (lf 1024123) (lf 9371954913417183887446) (lf 1024123) (lf 1024123))) (node (node (lf 10182981059645553156100) (lf 954870335063883822) (lf 1071933684510670860) (lf 10182981059645553156100)) (node (lf 4362575925) (lf 900814488306286622) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 9371846805035894243374) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 1130485979371716622) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 1144019869408149568) (lf 936830091722801172) (lf 1368227)) (node (lf 8412670170696942895236) (lf 139646433083422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 197919140249672) (lf 7379562420672666271798) (lf 197919140249672) (lf 197919140249672)) (node (lf 3375445) (lf 137999849930790) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 1008892084880957468) (lf 630578719320277000) (lf 2483101701)) (node (lf 131404458745999) (lf 85767007485980) (lf 9076861025044543668262) (lf 131404458745999)) (node (lf 14430150867) (lf 16912449614) (lf 14430150867) (lf 14430150867)) (node (lf 136905641074869) (lf 1117009269242888264) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 42334217805837) (lf 16912769148) (lf 7674485122781442850828) (lf 42334217805837)) (node (lf 135801968418983) (lf 1116998271173656604) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 1144008871808434220) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 1130500272620437512) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10256777044239291965446) (lf 98966985883700) (lf 675618014128947214) (lf 10256777044239291965446)) (node (lf 16980091061) (lf 136351119163422) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 9298113871936450363438) (lf 1925283) (lf 1925283)) (node (lf 3375405) (lf 1044920335231418382) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 136352865214536) (lf 747680006213517334) (lf 1368103)) (node (lf 57729259986953) (lf 105564659515436) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 136351656280118) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309923) (lf 1044931880975925296) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221666949) (lf 100060054863902) (lf 7231790284410349322248) (lf 13221666949)) (node (lf 12953460909) (lf 116558702215196) (lf 1098975073886847024) (lf 12953460909)) (node (lf 134704470204565) (lf 6715398563727063498796) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 1135023662652096588) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 43433863667727) (lf 107213927055404) (lf 8559964867118130970636) (lf 43433863667727)) (node (lf 12416639157) (lf 1134992876326469660) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 9371954890327439704108) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 698139315498287116) (lf 3195139) (lf 3195139))) (node (node (lf 101165137297544) (lf 954863182198366262) (lf 8707655914397899292686) (lf 101165137297544)) (node (lf 12953575607) (lf 1008906378532012062) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 864790089602433076) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 1130531059751780372) (lf 3391803) (lf 3391803))) (node (node (lf 15772016811) (lf 16644595788) (lf 9076861016248450646038) (lf 15772016811)) (node (lf 127557309112456) (lf 117659421818926) (lf 127557309112456) (lf 127557309112456)) (node (lf 69826438094895) (lf 9372080996614564446262) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195253) (lf 138001863196740) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11208302727) (lf 123151745310750) (lf 8707655911099364409352) (lf 11208302727)) (node (lf 31339638464533) (lf 9371720694350722990108) (lf 936856480001867844) (lf 31339638464533)) (node (lf 65426780905495) (lf 7896017206044386557996) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 136353803845710) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5436219401) (lf 1144008874291871788) (lf 7674638245168773726220) (lf 5436219401)) (node (lf 1564861) (lf 11677319198) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1116992774823395374) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 1130517865075179532) (lf 3375377) (lf 3375377))) (node (node (lf 103914386137229) (lf 954868685058244672) (lf 6493929535256949604372) (lf 103914386137229)) (node (lf 614467) (lf 963880277192015902) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 954862082686828596) (lf 7449927719) (lf 7449927719)) (node (lf 3211591) (lf 1130538756467507222) (lf 3211591) (lf 3211591))) (node (node (lf 97318390243469) (lf 139648916504654) (lf 828752496087728164) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 12214435894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906709713) (lf 963875879145553984) (lf 15906709713) (lf 15906709713)) (node (lf 3383707) (lf 130852286480454) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 864776894858919964) (lf 1108015261108060268) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 138555109113923) (lf 7231916401692590342182) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 16644636744) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724904574675183108148) (lf 109956397891656) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13624270987) (lf 1597518) (lf 9002947931467330224136) (lf 13624270987)) (node (lf 31339772796967) (lf 7822239228152575868956) (lf 1108019656671526982) (lf 31339772796967)) (node (lf 1007709) (lf 900814488574951468) (lf 1007709) (lf 1007709)) (node (lf 2072827) (lf 9372081019704308629600) (lf 2072827) (lf 2072827))) (node (node (lf 12147990677) (lf 136351120121902) (lf 9076734909961325903884) (lf 12147990677)) (node (lf 4094074925) (lf 1008900880973791262) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 136351119409198) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 792711602964226062) (lf 3522847) (lf 3522847))) (node (node (lf 29140078338053) (lf 109956263641155) (lf 9076861015148939018260) (lf 29140078338053)) (node (lf 98530627489893313900199942) (lf 1144030862041055262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016101) (lf 7896071254737473241142) (lf 16712016101) (lf 16712016101)) (node (lf 3211609) (lf 1130533259983028262) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630618117) (lf 1144000075715338268) (lf 9002641686692668473352) (lf 4630618117)) (node (lf 8781505959783715651726) (lf 1008892084880654364) (lf 9002839867066505691184) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 138552693194836) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513108) (lf 9298122893429356281928) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85771370446980) (lf 17046683715) (lf 6493920523659648335884) (lf 85771370446980)) (node (lf 7010591510958326464662) (lf 9298059818845317169180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 1135001672419491884) (lf 1728667) (lf 1728667)) (node (lf 140204310388927) (lf 85221278531592) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14429905047) (lf 963869282075697204) (lf 6789140487533087719438) (lf 14429905047)) (node (lf 9298023808193998979228) (lf 900818886352863262) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 9298122879135705120814) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 1130534357884059662) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952352403462) (lf 10939383884) (lf 9076590800270807924758) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 116559775957036) (lf 4899512329) (lf 4899512329)) (node (lf 13429720636300764741676) (lf 1008906378532208694) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3309929) (lf 1071953478740197424) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1006706695) (lf 109955995164702) (lf 675614715594063880) (lf 1006706695)) (node (lf 3691405331) (lf 138548935098396) (lf 9076861030542101807152) (lf 3691405331)) (node (lf 1098995421161226388) (lf 783720898397323308) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672231) (lf 1144031961552699468) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11678113930) (lf 954857689941966892) (lf 738667309400621068) (lf 11678113930)) (node (lf 16711622839) (lf 9298113862040845713436) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 7084360467899201519662) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 747682759690207244) (lf 3293443) (lf 3293443))) (node (node (lf 221195) (lf 136351656992822) (lf 8560117990604973473806) (lf 221195)) (node (lf 17114325175) (lf 900825483422728222) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 1116998272784269364) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 1130537656821645332) (lf 3375425) (lf 3375425))) (node (node (lf 26941055131685) (lf 139646433067075) (lf 747687702794911780) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 139649654702126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718443) (lf 8265042170506912530496) (lf 17114718443) (lf 17114718443)) (node (lf 3277175) (lf 1130531062973005892) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1122313) (lf 138546787147806) (lf 7674674271766769500168) (lf 1122313)) (node (lf 64324987297813) (lf 783712102170083356) (lf 1107993268392083524) (lf 64324987297813)) (node (lf 135254830145746) (lf 9371756731943835041836) (lf 135254830145746) (lf 135254830145746)) (node (lf 9150697582724241866934) (lf 1144037459110920270) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1225023082331226120) (lf 810743594935025710) (lf 9076590794773249785868) (lf 1225023082331226120)) (node (lf 2056381) (lf 13422362654) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 864786791201767470) (lf 17114603743) (lf 17114603743)) (node (lf 3195157) (lf 1130531059214909452) (lf 3195157) (lf 3195157))) (node (node (lf 10551960982613777399830) (lf 963875884313002048) (lf 7231862348601457147924) (lf 10551960982613777399830)) (node (lf 1728707) (lf 5235114014) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1135006070466002996) (lf 16040927463) (lf 16040927463)) (node (lf 3342663) (lf 90170355925028) (lf 3342663) (lf 3342663))) (node (node (lf 130303739076749) (lf 1008922871206674499) (lf 7674728330355460833316) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 16644489270) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857723298000) (lf 1144019866924728384) (lf 130857723298000) (lf 130857723298000)) (node (lf 3178881) (lf 1130531063778312272) (lf 3178881) (lf 3178881)))))) (node (node (node (node (node (lf 155653) (lf 107212852936732) (lf 1130538760359821392) (lf 155653)) (node (lf 8707709976289488486540) (lf 1008923970718318659) (lf 1071946878650204196) (lf 8707709976289488486540)) (node (lf 61028197556295) (lf 116561118134336) (lf 61028197556295) (lf 61028197556295)) (node (lf 129757943038128) (lf 9371900858127027437632) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 13490004101) (lf 11544059948) (lf 8707745983091911983112) (lf 13490004101)) (node (lf 101716973625493) (lf 1116988375568859164) (lf 9076861041537218084932) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1116992774689177644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 1117015867118059604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 900827139535339566) (lf 7674728317161321299980) (lf 14161207443)) (node (lf 1466539) (lf 15033171998) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 9298023799943902789678) (lf 794717) (lf 794717)) (node (lf 3375389) (lf 1130534357749841932) (lf 3375389) (lf 3375389))) (node (node (lf 15101075613) (lf 1008911876090257472) (lf 747678906701889556) (lf 15101075613)) (node (lf 97926090784102505085681668) (lf 138546787221534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 9371900851529957670964) (lf 16577781927) (lf 16577781927)) (node (lf 3490125) (lf 1044925283906158628) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 89620667269148) (lf 5239505895649074839560) (lf 1597579)) (node (lf 97318524477583) (lf 1144052852273938499) (lf 8560172046994641551398) (lf 97318524477583)) (node (lf 5436448841) (lf 14362001484) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 1144024264971223112) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5167489035) (lf 14362894422) (lf 5460875833932270125068) (lf 5167489035)) (node (lf 65424633159703) (lf 9371765730346996776988) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 9371846803936382615596) (lf 1827037) (lf 1827037)) (node (lf 8389566573) (lf 1130480481410842632) (lf 8389566573) (lf 8389566573))) (node (node (lf 7822230220957683957892) (lf 864790095440904244) (lf 9076861010750892507148) (lf 7822230220957683957892)) (node (lf 8389107741) (lf 864786790262095902) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 1008901980485697582) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 882790748645785614) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499013) (lf 954873077803057219) (lf 738672806958759958) (lf 99517413499013)) (node (lf 4899528773) (lf 1135030259721961502) (lf 4899528773) (lf 4899528773)) (node (lf 7449960523) (lf 900819986133090358) (lf 7449960523) (lf 7449960523)) (node (lf 3391835) (lf 828759098861748272) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 95668450738206) (lf 6789041405042750504968) (lf 10000343173)) (node (lf 3288719405) (lf 95667980976156) (lf 8707746005082144538672) (lf 3288719405)) (node (lf 7852433477) (lf 139652339056726) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040562678857908) (lf 123151745400908) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1171471) (lf 819749701120606252) (lf 8781316788803793485836) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1008892084881031196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 9298113870836938735660) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 1130533257969762312) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1237129) (lf 1144013269854871604) (lf 8781388847497343172622) (lf 1237129)) (node (lf 8523358271) (lf 136351521865758) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 1135043457217167406) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 792718756500865044) (lf 3391797) (lf 3391797))) (node (node (lf 8486322024707295297670) (lf 116561319460940) (lf 936831191234428950) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 139649520484396) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484269) (lf 1117010367546572854) (lf 16980484269) (lf 16980484269)) (node (lf 3309933) (lf 138001057890360) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2617368583) (lf 5235040286) (lf 747672309632122888) (lf 2617368583)) (node (lf 12282388627) (lf 7379472334386467536924) (lf 1044936275599605816) (lf 12282388627)) (node (lf 5839151127) (lf 9297942734051098345516) (lf 5839151127) (lf 5839151127)) (node (lf 136905775308983) (lf 139654620758092) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5435940877) (lf 1008900880973979692) (lf 7231871351402665394188) (lf 5435940877)) (node (lf 1116998273120780468) (lf 1117015863359963164) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510338135) (lf 7084369475098456277038) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 828747552983023628) (lf 3547567) (lf 3547567))) (node (node (lf 10478020865789331144716) (lf 900827140743299136) (lf 1062927584633339918) (lf 10478020865789331144716)) (node (lf 11806208975238779568176) (lf 1008911876090232862) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 98961281613876) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 1130511268676403222) (lf 3178821) (lf 3178821))) (node (node (lf 59926403915789) (lf 117660831105102) (lf 792723699068698660) (lf 59926403915789)) (node (lf 59928820162629) (lf 116560312827956) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 954868679756578880) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3375485) (lf 1130537660042870852) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878296495806578716) (lf 1130534363923857512) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 136354475565152) (lf 8781587017975575740452) (lf 26941189316623)) (node (lf 61028197523471) (lf 138551351017536) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896691) (lf 9371909865326282195008) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885804043) (lf 12080930868) (lf 1044909887320539144) (lf 2885804043)) (node (lf 6936804533563976614036) (lf 7822230220953321111580) (lf 1107999865461932102) (lf 6936804533563976614036)) (node (lf 6510256201) (lf 864785691690139692) (lf 6510256201) (lf 6510256201)) (node (lf 1121531563521933496) (lf 9372081013107238862932) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182981046450943836164) (lf 107214061289518) (lf 936825693676290060) (lf 10182981046450943836164)) (node (lf 2056363) (lf 783720896249823262) (lf 2056363) (lf 2056363)) (node (lf 123709958095056) (lf 7896107279136445759534) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490077) (lf 1130538755796418572) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 1135012670153392192) (lf 8560117993903508357140) (lf 303139)) (node (lf 1026937276696404162) (lf 123151745400862) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1621353597059760200) (lf 9371954894725486215220) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3457359) (lf 1130504672680280102) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 85767142006812) (lf 6493884492663606050824) (lf 1089541)) (node (lf 96218744414351) (lf 783712100156686364) (lf 1071947978161831974) (lf 96218744414351)) (node (lf 15034097864) (lf 17046683724) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028021) (lf 1144024264971239496) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3020136461) (lf 15033983072) (lf 6789041407241773760524) (lf 3020136461)) (node (lf 101717107859607) (lf 7822284264148849655836) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 1008900880974053420) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703804) (lf 738675560167014408) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10256632915856606773254) (lf 98966985867316) (lf 6789068429939049660430) (lf 10256632915856606773254)) (node (lf 16980123837) (lf 954858784151683102) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 7896161322331974303790) (lf 1892515) (lf 1892515)) (node (lf 3260711) (lf 78073580535822) (lf 3260711) (lf 3260711))) (node (node (lf 1026915284114751620) (lf 1008916274136809539) (lf 8781388851895389683734) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 1144052852273938462) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 954863182198439990) (lf 16040943787) (lf 16040943787)) (node (lf 3514795) (lf 138000521019440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 98960543219742) (lf 8559928836122088685576) (lf 11074117765)) (node (lf 106114751783085) (lf 109961632350236) (lf 1044931877553094704) (lf 106114751783085)) (node (lf 102762974726246480931749908) (lf 16913465468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975162423) (lf 963886874261880908) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5301854223) (lf 900814494413422636) (lf 7231799293808627335180) (lf 5301854223)) (node (lf 171527639580724) (lf 963856087936253980) (lf 171527639580724) (lf 171527639580724)) (node (lf 8389369941) (lf 9371909854331165917228) (lf 8389369941) (lf 8389369941)) (node (lf 8389402689) (lf 1130537656016338952) (lf 8389402689) (lf 8389402689))) (node (node (lf 1515669) (lf 100066497511478) (lf 7231916388498450808846) (lf 1515669)) (node (lf 4228243487) (lf 100060793061406) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 8264961099116549947444) (lf 7852564517) (lf 7852564517)) (node (lf 3277113) (lf 85222083837972) (lf 3277113) (lf 3277113))) (node (node (lf 11611234443) (lf 123158389325900) (lf 1107967979624644630) (lf 11611234443)) (node (lf 114362699776136) (lf 109962840309806) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324303) (lf 9371954895824997842998) (lf 69826438324303) (lf 69826438324303)) (node (lf 3309935) (lf 1130534360702631992) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4765048839) (lf 117653516083230) (lf 792708305905909768) (lf 4765048839)) (node (lf 31339638579237) (lf 8264916049926136627228) (lf 9002947957855609290808) (lf 31339638579237)) (node (lf 7986667543) (lf 810742496027377708) (lf 7986667543) (lf 7986667543)) (node (lf 140204310323415) (lf 1135023662652096590) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3288440841) (lf 1135001675037114412) (lf 6789194529629104635916) (lf 3288440841)) (node (lf 1007679) (lf 1144050655263965212) (lf 1007679) (lf 1007679)) (node (lf 6376054863) (lf 7822239238048180518958) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 85221546967052) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 105564055650368) (lf 9076734911060837531662) (lf 85837127663780156267462668)) (node (lf 869299194305118384) (lf 109956263641118) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 136351522062388) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 1062934734277804054) (lf 3293509) (lf 3293509))) (node (node (lf 97318390292621) (lf 16643637315) (lf 8781442902787499622436) (lf 97318390292621)) (node (lf 59929625468997) (lf 139650057355316) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040927441) (lf 1135012667535753280) (lf 16040927441) (lf 16040927441)) (node (lf 3506557) (lf 138004279394374) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 878300893853155356) (lf 1130534364192292972) (lf 1335429)) (node (lf 61026049777679) (lf 1144037461594194016) (lf 9003074047650059616292) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 116561655005256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 1135043458425126976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 13423370312) (lf 1107960283043250184) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 9371756723147742019612) (lf 1071986461069115462) (lf 9002857884217955877012)) (node (lf 189122443133000) (lf 1116998272247398444) (lf 189122443133000) (lf 189122443133000)) (node (lf 1040507) (lf 1144050659156279382) (lf 1040507) (lf 1040507))) (node (node (lf 12147925139) (lf 963865988708352046) (lf 1098955282677547020) (lf 12147925139)) (node (lf 4362575917) (lf 94563100622878) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 954858784151928878) (lf 843843) (lf 843843)) (node (lf 3440927) (lf 738675560569667598) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 1144019866924638272) (lf 1044916484390305812) (lf 1400995)) (node (lf 1026937276495052932) (lf 1008922871206674462) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 864791189114060854) (lf 16712016103) (lf 16712016103)) (node (lf 3424597) (lf 1130517866820010022) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 1008913529384468508) (lf 7674476113383164837896) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 85767141703708) (lf 7231952435987167510576) (lf 7010555477762724118670)) (node (lf 16309199059) (lf 17046683726) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 9298113886230101524552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95118293049483) (lf 16912449603) (lf 8559928838321111941132) (lf 95118293049483)) (node (lf 105015642742935) (lf 9298023790048298139676) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 963864884029276204) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 828747552714588168) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 98961281540148) (lf 7674521152677973508110) (lf 12282159251)) (node (lf 12684992669) (lf 1135002771930857502) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 9371900848231422787630) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 1130531059349127182) (lf 3391789) (lf 3391789))) (node (node (lf 30239724199943) (lf 1135017070347386952) (lf 6789194535126662774806) (lf 30239724199943)) (node (lf 5436416069) (lf 109962706092076) (lf 5436416069) (lf 5436416069)) (node (lf 68726792429613) (lf 1135007169977614390) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178857) (lf 1130531061630828592) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221798021) (lf 105564055535646) (lf 666607516339306504) (lf 13221798021)) (node (lf 105564995961004) (lf 117658213859356) (lf 1107982273275805744) (lf 105564995961004)) (node (lf 1098999269653364932) (lf 7084333445201925619756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672243) (lf 1144030862041055308) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 95667109314694) (lf 94568939372588) (lf 8781325796003048243212) (lf 95667109314694)) (node (lf 136901614297269) (lf 1144000075715428380) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 1135043457082949676) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 1130484879725854732) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 963870381587324982) (lf 7231952417295469838350) (lf 1269787)) (node (lf 12953575599) (lf 136351656099870) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 864790089736650804) (lf 15638241477) (lf 15638241477)) (node (lf 3473723) (lf 1062934734143586324) (lf 3473723) (lf 3473723))) (node (node (lf 15771984011) (lf 138549404860492) (lf 9076897045045469675542) (lf 15771984011)) (node (lf 1044949476249731208) (lf 123156980039726) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13503584176538450182190) (lf 900825483691229248) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3277173) (lf 936856485035114564) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10134610055) (lf 16644333598) (lf 9002803816279254106120) (lf 10134610055)) (node (lf 64325255864357) (lf 6715398554930970476572) (lf 1044942872669372484) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 8264952087519248678956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372063017957968363734) (lf 1144031961552699470) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1225005487863463944) (lf 1144008871808360492) (lf 8560081960708442816524) (lf 1225005487863463944)) (node (lf 1548467) (lf 12080021534) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 9371765740242601426990) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 1044912086343442444) (lf 3408145) (lf 3408145))) (node (node (lf 8117414155484147122316) (lf 954868679756505152) (lf 7674521155976508391444) (lf 8117414155484147122316)) (node (lf 680003) (lf 1008916274136809502) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 963869282075787316) (lf 7986798663) (lf 7986798663)) (node (lf 3227975) (lf 792723704772952100) (lf 3227975) (lf 3227975))) (node (node (lf 130304007577765) (lf 139646433083459) (lf 7674674287159932289060) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 12214452278) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906709681) (lf 1008911876090347584) (lf 15906709681) (lf 15906709681)) (node (lf 3408255) (lf 138004682096710) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 878307490923020316) (lf 1130538762238869612) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 138555109695612) (lf 792724798580326438) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 138551887888456) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724936101521842143284) (lf 954873077803089992) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7453250302387237781643) (lf 14228414548) (lf 9076734907762302648328) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 7896026204447548293148) (lf 9076861048134287851600) (lf 31339772698647)) (node (lf 778315) (lf 900814488709169196) (lf 778315) (lf 778315)) (node (lf 2089211) (lf 1144052860461236348) (lf 2089211) (lf 2089211))) (node (node (lf 14295474325) (lf 1135002774548742190) (lf 8707908114877520871436) (lf 14295474325)) (node (lf 4094074909) (lf 136350984929310) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 1135002771931103278) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 792718756098211854) (lf 3178789) (lf 3178789))) (node (node (lf 10773132750418740527108) (lf 109964249628744) (lf 6125057705276382412822) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 1008923970718318622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 8265006136212335362102) (lf 15638241481) (lf 15638241481)) (node (lf 3277145) (lf 1071947981182058534) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483200005) (lf 1335326) (lf 9076428662987640897544) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 136349911072796) (lf 9076626843361478115376) (lf 8781505959783715618958)) (node (lf 8929188018558074372242) (lf 139652204838996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513076) (lf 9371909869724328706120) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 94567463469188) (lf 17047249022) (lf 7231790286609372577804) (lf 94567463469188)) (node (lf 9076653869361651925158) (lf 9371846795140289593372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 1144008871808450604) (lf 1663131) (lf 1663131)) (node (lf 1148555360443678942) (lf 137997836664840) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 963870385950048390) (lf 1008905279020490804) (lf 7231862345302922264590) (lf 963870385950048390)) (node (lf 1564735) (lf 98961147199518) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 9371909855430677545006) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1130538755930636302) (lf 3457327) (lf 3457327))) (node (node (lf 819750800901554310) (lf 5235114051) (lf 828744799506333718) (lf 819750800901554310)) (node (lf 7047094345) (lf 117659287601196) (lf 7047094345) (lf 7047094345)) (node (lf 16980484331) (lf 136351656296502) (lf 16980484331) (lf 16980484331)) (node (lf 3342697) (lf 1130534360165761072) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1543577607) (lf 109964249595934) (lf 738665110377365512) (lf 1543577607)) (node (lf 7717969971) (lf 139648446742556) (lf 882806686732550200) (lf 7717969971)) (node (lf 9003002017000365523092) (lf 7822203208151649861676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672215) (lf 136354475016268) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11678113926) (lf 954857684640227372) (lf 7674584201973245181964) (lf 11678113926)) (node (lf 12953526453) (lf 9371900838335818137628) (lf 12953526453) (lf 12953526453)) (node (lf 16980353237) (lf 7379508373079091216430) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 1130494775330652172) (lf 3350935) (lf 3350935))) (node (node (lf 1286299) (lf 1135007172595253302) (lf 882783596988366862) (lf 1286299)) (node (lf 17114325167) (lf 105558217064478) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 9298023803242437673012) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 1130538756333289492) (lf 3408193) (lf 3408193))) (node (node (lf 59926672416811) (lf 116559171977294) (lf 7674593222366639472676) (lf 59926672416811)) (node (lf 15772246155) (lf 105565196386356) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 1117002671636152384) (lf 16040943791) (lf 16040943791)) (node (lf 3309943) (lf 1062957274601717828) (lf 3309943) (lf 3309943)))) (node (node (node (lf 4899020807) (lf 138551552344094) (lf 8560117987306438590472) (lf 4899020807)) (node (lf 93091568025198314593337364) (lf 783712102304301084) (lf 8560226106682844512324) (lf 93091568025198314593337364)) (node (lf 122060220809366) (lf 7084369473998944649260) (lf 122060220809366) (lf 122060220809366)) (node (lf 9372063017957162926262) (lf 138555109113934) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1225023082331209736) (lf 819750800632234030) (lf 828739301948194828) (lf 1225023082331209736)) (node (lf 1564851) (lf 622622) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 7822284274044454305838) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 1062926485121359884) (lf 3277077) (lf 3277077))) (node (node (lf 10551960982613777399822) (lf 963875879145463872) (lf 738671707447132180) (lf 10551960982613777399822)) (node (lf 1613893) (lf 116553870311454) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1144013269854961716) (lf 16577798375) (lf 16577798375)) (node (lf 3162443) (lf 90168208441380) (lf 3162443) (lf 3162443))) (node (node (lf 130304812884109) (lf 136353670520916) (lf 8560172045895129923620) (lf 130304812884109)) (node (lf 61028331806795) (lf 138550679928886) (lf 61028331806795) (lf 61028331806795)) (node (lf 130857723297968) (lf 7896161332227578953792) (lf 130857723297968) (lf 130857723297968)) (node (lf 3342721) (lf 1062963871671484496) (lf 3342721) (lf 3342721)))))) (node (node (node (node (node (lf 155655) (lf 10940022812) (lf 1062977065811017832) (lf 155655)) (node (lf 8707709974640019669132) (lf 1135024764781297750) (lf 1107975676206039076) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 117660629778496) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 8265105220901695832128) (lf 1990771) (lf 1990771))) (node (node (lf 109960357789828) (lf 13087637548) (lf 8781532959386884407304) (lf 109960357789828)) (node (lf 134702591025317) (lf 9297942725255005323292) (lf 1044949469739221062) (lf 134702591025317)) (node (lf 6510272597) (lf 9371765739143089799212) (lf 6510272597) (lf 6510272597)) (node (lf 136905641238713) (lf 9371954912317672259668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7748434236364146507923) (lf 107214061273134) (lf 8560172032700990390284) (lf 7748434236364146507923)) (node (lf 1466523) (lf 2031646) (lf 1466523) (lf 1466523)) (node (lf 794705) (lf 9371810776238875213870) (lf 794705) (lf 794705)) (node (lf 3391773) (lf 1098963530625744908) (lf 3391773) (lf 3391773))) (node (node (lf 1843393) (lf 1008913531800387648) (lf 792714902975676436) (lf 1843393)) (node (lf 97926681079912863791333380) (lf 139646433067038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 9298122882434240004148) (lf 1908841) (lf 1908841)) (node (lf 3539277) (lf 1062939682415673380) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335443) (lf 85767007789084) (lf 5460866824533992112136) (lf 1335443)) (node (lf 131403519221927) (lf 1144052856904466556) (lf 936839987327451174) (lf 131403519221927)) (node (lf 6510223437) (lf 15033172044) (lf 6510223437) (lf 6510223437)) (node (lf 139104664576181) (lf 963880277192065096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 24740957888523) (lf 15033172003) (lf 5534662810227242549260) (lf 24740957888523)) (node (lf 93696104730989123407855654) (lf 7379562406379015110684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 94563235102764) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 698136016694919176) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237015) (lf 864790088998453300) (lf 9076897039547911536652) (lf 1237015)) (node (lf 12953559221) (lf 900815587817930782) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 136351119425582) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 1130511268139532302) (lf 3326245) (lf 3326245))) (node (node (lf 125906229502117) (lf 954873085252239432) (lf 7674584207470803320854) (lf 125906229502117)) (node (lf 57729259987013) (lf 1144037459110920222) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 900819986267308086) (lf 16040960235) (lf 16040960235)) (node (lf 3473755) (lf 882802294390292528) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074084997) (lf 95662008287262) (lf 7231763262812585050120) (lf 11074084997)) (node (lf 4362477615) (lf 98966515908636) (lf 8781532981377116962864) (lf 4362477615)) (node (lf 5704818709) (lf 16644833376) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 16643637324) (lf 2023543) (lf 2023543))) (node (node (lf 2080497675) (lf 864785697394393132) (lf 6051207673089068548108) (lf 2080497675)) (node (lf 1515577) (lf 136349911449628) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 9371900847131911159852) (lf 8389402717) (lf 8389402717)) (node (lf 8523849825) (lf 1071941932593037320) (lf 8523849825) (lf 8523849825))) (node (node (lf 1515671) (lf 864791194952532022) (lf 9076536752677232869390) (lf 1515671)) (node (lf 4228309039) (lf 1135006070465789982) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 1144050656471924782) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 1130504671472320532) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 117658683621452) (lf 1044917583901933590) (lf 1400875)) (node (lf 128106595131529) (lf 98967723868206) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 9298122883533751631926) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162479) (lf 1130517868027969592) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4764852231) (lf 13086867486) (lf 7674593206973476683784) (lf 4764852231)) (node (lf 16308953267) (lf 774704902915325980) (lf 1062950674377523256) (lf 16308953267)) (node (lf 6376054807) (lf 9371729710346070769708) (lf 6376054807) (lf 6376054807)) (node (lf 140204310421719) (lf 1144052852273938508) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3288457225) (lf 1008913530458210348) (lf 747674508655378444) (lf 3288457225)) (node (lf 516157) (lf 9298167905236374257692) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 7379517380278345973806) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 1130504670935449612) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 105564055633984) (lf 1071934784022298638) (lf 10478164980977407000588)) (node (lf 12953575601) (lf 136352327270430) (lf 12953575601) (lf 12953575601)) (node (lf 7449944167) (lf 954862082686812212) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 137998776188950) (lf 3195205) (lf 3195205))) (node (node (lf 90671650296583557193433100) (lf 123151745400899) (lf 7674638258362913259556) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 123157382692916) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960233) (lf 963875879145537600) (lf 16040960233) (lf 16040960233)) (node (lf 3391869) (lf 1130538759554515012) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 783715955829489692) (lf 1130537662458789992) (lf 1106053)) (node (lf 61026184060967) (lf 136354475016259) (lf 9002947946860493013028) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 139650862661696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662547) (lf 1117015865775882304) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033287691) (lf 12215148598) (lf 1062924286098456584) (lf 5033287691)) (node (lf 9002857885867424759972) (lf 7896017197248293535772) (lf 1062977062656868422) (lf 9002857885867424759972)) (node (lf 1549291054145634376) (lf 7822284272944942678060) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905708339384) (lf 1117015867252277334) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10182981059645553156114) (lf 954858789453594670) (lf 1044912086343794700) (lf 10182981059645553156114)) (node (lf 9224227824150015983770) (lf 810742494416699422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 8265042160611307880494) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 698139315632504846) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 1135012667535679552) (lf 882786895523250196) (lf 319523)) (node (lf 954873085387358340) (lf 16643637278) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1621353597059760200) (lf 1135043457619820596) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490127) (lf 1130511269750145062) (lf 3490127) (lf 3490127)))) (node (node (node (lf 872488965) (lf 954852741669879836) (lf 6789032397843495747592) (lf 872488965)) (node (lf 105015105872015) (lf 810733698323562524) (lf 1098969576328708134) (lf 105015105872015)) (node (lf 5839167571) (lf 15033172046) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205973) (lf 7896161336625625464904) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5167620109) (lf 2031779) (lf 7231763265011608305676) (lf 5167620109)) (node (lf 135802102669479) (lf 7896071240443822080028) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 136350985191468) (lf 1827027) (lf 1827027)) (node (lf 1139548161054572732) (lf 747682759421771784) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10256777031044682629126) (lf 98961147322420) (lf 666610814874189838) (lf 10256777031044682629126)) (node (lf 12685058221) (lf 963865983540641822) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 8265096203806836424750) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 137998239318030) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682161262724) (lf 1008916280780783688) (lf 9076536757075279380502) (lf 1026919682161262724)) (node (lf 7047028807) (lf 95669054717996) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 963870381587398710) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162467) (lf 936845489918836784) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221601413) (lf 107214463729694) (lf 8707502788712033533960) (lf 13221601413)) (node (lf 11879702701) (lf 10469605404) (lf 1062946276331012144) (lf 11879702701)) (node (lf 134704470319301) (lf 17047683198) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 1008922871206674508) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5301985295) (lf 900827139401121836) (lf 675616914617319436) (lf 5301985295)) (node (lf 171528109367350) (lf 1008892084881047580) (lf 171528109367350) (lf 171528109367350)) (node (lf 6241820701) (lf 1117015864433705004) (lf 6241820701) (lf 6241820701)) (node (lf 211114689265728) (lf 698136016963354636) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 12416360585) (lf 100060793167926) (lf 792711604440793102) (lf 12416360585)) (node (lf 8523341871) (lf 954863182198259742) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 9297978767246163886132) (lf 6778560549) (lf 6778560549)) (node (lf 3309881) (lf 137998641971220) (lf 3309881) (lf 3309881))) (node (node (lf 15772000427) (lf 16644333644) (lf 9076734915458884042774) (lf 15772000427)) (node (lf 1044949476249731208) (lf 11677564974) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076637231) (lf 1135043457754038326) (lf 61030076637231) (lf 61030076637231)) (node (lf 3482023) (lf 107762541969476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 117660831105054) (lf 7674638242969750470664) (lf 9597689991)) (node (lf 31339638579221) (lf 1116987276057215004) (lf 8781695115361749106744) (lf 31339638579221)) (node (lf 47834326425623) (lf 810742496161595436) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310323383) (lf 1144030862041055310) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5435924489) (lf 1135001672419401772) (lf 7231916387398939181068) (lf 5435924489)) (node (lf 417835) (lf 9372080982320913285148) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 7896026214343152943150) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 137998105100300) (lf 3326217) (lf 3326217))) (node (node (lf 10537312397) (lf 105558351306816) (lf 9076861011850404134926) (lf 10537312397)) (node (lf 565315) (lf 109956397858846) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 1135006070465986612) (lf 7986864231) (lf 7986864231)) (node (lf 3342661) (lf 1130534358420930582) (lf 3342661) (lf 3342661))) (node (node (lf 95119232770189) (lf 138546787237955) (lf 9076590807967389319204) (lf 95119232770189)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927409) (lf 1144019866924712000) (lf 16040927409) (lf 16040927409)) (node (lf 3539325) (lf 129752774836294) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 819744752848519196) (lf 1099008061853302892) (lf 1597573)) (node (lf 91276186993368266130636814) (lf 1144037459110920259) (lf 9076861023945032040484) (lf 91276186993368266130636814)) (node (lf 100949364644899552838074382) (lf 117661166649416) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 1144050657679884352) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 1335372) (lf 8560226073697495678984) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 7379517370382741323804) (lf 1099008059235991622) (lf 9002857885867424645268)) (node (lf 189122443116616) (lf 9298023798844391161900) (lf 189122443116616) (lf 189122443116616)) (node (lf 1007731) (lf 1135043460572610656) (lf 1007731) (lf 1007731))) (node (node (lf 14295408787) (lf 963877534318641198) (lf 8560226075896518934540) (lf 14295408787)) (node (lf 4362575901) (lf 954857684640038942) (lf 4362575901) (lf 4362575901)) (node (lf 876611) (lf 963865983540887598) (lf 876611) (lf 876611)) (node (lf 3473695) (lf 747682759824424974) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 1144021520621748288) (lf 1062930883168223252) (lf 1466531)) (node (lf 47834058006599) (lf 136353669611550) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 864791189248278582) (lf 15638257865) (lf 15638257865)) (node (lf 3424599) (lf 1130531060959739942) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 1134992876326379548) (lf 8559919828922833928200) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 954848888546902044) (lf 828759093157494832) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 9371900862525073948744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95118293049477) (lf 16913031292) (lf 8707502790911056789516) (lf 95118293049477)) (node (lf 135802505322663) (lf 9371810766343270563868) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 1008900880974069804) (lf 1728715) (lf 1728715)) (node (lf 8523800687) (lf 882790748243132424) (lf 8523800687) (lf 8523800687))) (node (node (lf 14429642899) (lf 107214463942708) (lf 6125057700878335901710) (lf 14429642899)) (node (lf 16980091053) (lf 1144009971319816222) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 8265105211006091182126) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 1062934733740933134) (lf 3457325) (lf 3457325))) (node (node (lf 10847144907794593103878) (lf 1144024264971190339) (lf 7231916392896497319958) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 11543347244) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 1144014369366573110) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211625) (lf 1062946279485440048) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7231862348606289805445) (lf 105557613084702) (lf 8559955857719852957704) (lf 7231862348606289805445)) (node (lf 1466419) (lf 123155772080156) (lf 9002947953457562779696) (lf 1466419)) (node (lf 990909030104334484) (lf 7379481350381815316524) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538391) (lf 1008923970718318668) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9597698182) (lf 94563235029036) (lf 6125057699778824273932) (lf 9597698182)) (node (lf 12953526455) (lf 8265096193911231774748) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 1144050656337707052) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 698140415009931276) (lf 3260675) (lf 3260675))) (node (node (lf 237595) (lf 963877534855512118) (lf 828740401459822606) (lf 237595)) (node (lf 17114341567) (lf 1135007169977434142) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 7822284277342989189172) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 1130533258775068692) (lf 3506491) (lf 3506491))) (node (node (lf 8633859947400709554314) (lf 138546787221571) (lf 6494001601647080685604) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 16644423726) (lf 5302231115) (lf 5302231115)) (node (lf 13503516619794991923246) (lf 900825483825446976) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3162487) (lf 1130517868833275972) (lf 3162487) (lf 3162487)))) (node (node (node (lf 11208351879) (lf 16643547166) (lf 7231952413996934955016) (lf 11208351879)) (node (lf 64325255864341) (lf 7084333436405832597532) (lf 1062957271447289924) (lf 64325255864341)) (node (lf 135804116164759) (lf 1116991675177533484) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968363702) (lf 136354475016270) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1225023080049508360) (lf 1144021519279570988) (lf 8707655913298387664908) (lf 1225023080049508360)) (node (lf 1548459) (lf 12214255646) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 7379562416274619760686) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 1044920335097200652) (lf 3457297) (lf 3457297))) (node (node (lf 10551816850382935736334) (lf 954870336271843392) (lf 6125057704176870785044) (lf 10551816850382935736334)) (node (lf 1614019) (lf 1135017065582231582) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1008905279020580916) (lf 7986798631) (lf 7986798631)) (node (lf 3260743) (lf 882795697320525860) (lf 3260743) (lf 3260743))) (node (node (lf 103915728511117) (lf 963886874261880899) (lf 8560118002699601379364) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 117659958689846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906513073) (lf 136352327385152) (lf 15906513073) (lf 15906513073)) (node (lf 3473791) (lf 138005084799046) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597575) (lf 900809546141335580) (lf 1130537662861443182) (lf 1597575)) (node (lf 97318524510375) (lf 139654621061246) (lf 9076590809066900946982) (lf 97318524510375)) (node (lf 5436465229) (lf 139651399532616) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028083) (lf 963880277192048712) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 14228676692) (lf 8707908112678497615880) (lf 1155085)) (node (lf 65424767508519) (lf 8264961085922410414108) (lf 9076861061328427384936) (lf 65424767508519)) (node (lf 1007711) (lf 7822320301741961707564) (lf 1007711) (lf 1007711)) (node (lf 2056435) (lf 85221681618958) (lf 2056435) (lf 2056435))) (node (node (lf 12147925125) (lf 1135002771931029550) (lf 8781695091172493295628) (lf 12147925125)) (node (lf 8389107765) (lf 1135001672419213342) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 1144009971320061998) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 1130500273023090702) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927599370608674) (lf 109962102161480) (lf 6493992586751244533782) (lf 10773348927599370608674)) (node (lf 98531217821732469624815622) (lf 136353803845662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016073) (lf 1116998272918487094) (lf 16712016073) (lf 16712016073)) (node (lf 3293529) (lf 1130534359494672422) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630683653) (lf 1597470) (lf 5534662808028219293704) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1134992876326076444) (lf 882802288686039088) (lf 8781505959233624260750)) (node (lf 1744981) (lf 123159664394326) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 9371954905720602493000) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 94568470126730) (lf 783720904101576748) (lf 666609715362562060) (lf 94568470126730)) (node (lf 9076653869361651925142) (lf 85767142080540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956932425629850) (lf 7896161321232462676012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555360443678910) (lf 936833943771676680) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1237141) (lf 1008913530995081268) (lf 738668408912248846) (lf 1237141)) (node (lf 4362592311) (lf 98961281417246) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1117015864567922734) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 1130485979774369812) (lf 3506479) (lf 3506479))) (node (node (lf 1035927981531652258) (lf 13086867532) (lf 9076626829067826954262) (lf 1035927981531652258)) (node (lf 5436416009) (lf 123156845821996) (lf 5436416009) (lf 5436416009)) (node (lf 15906726061) (lf 1135007169977630774) (lf 15906726061) (lf 15906726061)) (node (lf 3178861) (lf 1098975076504469552) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2617319431) (lf 10939367454) (lf 7674584199774221926408) (lf 2617319431)) (node (lf 12282405043) (lf 6420241642551826022428) (lf 7674728341350577111096) (lf 12282405043)) (node (lf 1098999269653250196) (lf 7895990184446622285868) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672183) (lf 1135030259721961548) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 95667109314694) (lf 954870334929666092) (lf 8560027917512914272268) (lf 95667109314694)) (node (lf 136902151184565) (lf 8265105201110486532124) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832803997) (lf 810743595539005486) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 792718755963994124) (lf 3449251) (lf 3449251))) (node (node (lf 1269907) (lf 1135007169977540662) (lf 8560172033800502018062) (lf 1269907)) (node (lf 1581121) (lf 105558351282206) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 900818886621462580) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 1130494776001740822) (lf 3473729) (lf 3473729))) (node (node (lf 26941055082509) (lf 116553870327875) (lf 8560036937906308562980) (lf 26941055082509)) (node (lf 128656485138570) (lf 109963242962996) (lf 128656485138570) (lf 128656485138570)) (node (lf 17114718439) (lf 9298059838636526469184) (lf 17114718439) (lf 17114718439)) (node (lf 3449251) (lf 1130533261996294212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899020805) (lf 139648916504606) (lf 882780298453483528) (lf 4899020805)) (node (lf 101716973740197) (lf 7822203199355556839452) (lf 9002947964452679057476) (lf 101716973740197)) (node (lf 1108007568553951382) (lf 819749695416352812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372058511608756486326) (lf 139654620758094) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 7674674273965792755724) (lf 1543675923)) (node (lf 1564843) (lf 639006) (lf 1564843) (lf 1564843)) (node (lf 139653010940118) (lf 7896071250339426730030) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162391) (lf 1062934733606715404) (lf 3162391) (lf 3162391))) (node (node (lf 86441664369572064459407374) (lf 963877535526600768) (lf 7674584206371291693076) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 117653516156958) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 8265096207105371308084) (lf 15638257831) (lf 15638257831)) (node (lf 3375437) (lf 137999715713060) (lf 3375437) (lf 3375437))) (node (node (lf 6936768500368374268044) (lf 1135023662652096579) (lf 936838887815823396) (lf 6936768500368374268044)) (node (lf 61028331806791) (lf 109964048269376) (lf 61028331806791) (lf 61028331806791)) (node (lf 1071986469257216176) (lf 8265096213702441074752) (lf 1071986469257216176) (lf 1071986469257216176)) (node (lf 1335363) (lf 1130533262801600592) (lf 1335363) (lf 1335363)))))) (node (node (node (node (node (lf 286727) (lf 13087506460) (lf 1130533264412213352) (lf 286727)) (node (lf 8707709976289488437388) (lf 1135024762163740739) (lf 8560226089090658467876) (lf 8707709976289488437388)) (node (lf 61029271330887) (lf 123158187999296) (lf 61029271330887) (lf 61029271330887)) (node (lf 7986913395) (lf 1117010368217661504) (lf 7986913395) (lf 7986913395))) (node (node (lf 1138699) (lf 11678277678) (lf 9002893888271801679880) (lf 1138699)) (node (lf 134702859460773) (lf 9371729701549977747484) (lf 1062963868517138502) (lf 134702859460773)) (node (lf 5839167561) (lf 7379562415175108132908) (lf 5839167561) (lf 5839167561)) (node (lf 136905708437736) (lf 1135043459767304276) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1220629) (lf 95668451000366) (lf 8707745985290935238668) (lf 1220629)) (node (lf 2056371) (lf 16912449566) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 900815588220796974) (lf 15101321425) (lf 15101321425)) (node (lf 3440925) (lf 1130537656284774412) (lf 3440925) (lf 3440925))) (node (node (lf 15033958556) (lf 136352327295040) (lf 9002803822876323872788) (lf 15033958556)) (node (lf 97926681115941660810297348) (lf 116553870327838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059760200) (lf 1117015864970575924) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359055) (lf 792724804284579878) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597587) (lf 107212853313564) (lf 5534653800828964536328) (lf 1597587)) (node (lf 105015240155279) (lf 10469228572) (lf 1044926379994955814) (lf 105015240155279)) (node (lf 6510223433) (lf 2031692) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028069) (lf 1008916274136858696) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946263557) (lf 15033720928) (lf 6051171644292049518604) (lf 1946263557)) (node (lf 93696104730989123407855638) (lf 864776895462899740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 954857684640301100) (lf 1810635) (lf 1810635)) (node (lf 139104664527037) (lf 698139315229851656) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 30238650327047) (lf 878307492533633076) (lf 6051198666989325418510) (lf 30238650327047)) (node (lf 12953559213) (lf 95662612267038) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1135002771931119662) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 78070023413774) (lf 3162407) (lf 3162407))) (node (node (lf 810742502000967812) (lf 963880277192015939) (lf 8560027923010472411158) (lf 810742502000967812)) (node (lf 40136939708425) (lf 138555109113886) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 8265042165009354391606) (lf 15906726091) (lf 15906726091)) (node (lf 3539291) (lf 1130511270421233712) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 107214061027358) (lf 639585918575034376) (lf 13221568645)) (node (lf 4362477613) (lf 100066027552796) (lf 9076680886557006659632) (lf 4362477613)) (node (lf 7852433429) (lf 138553498501216) (lf 7852433429) (lf 7852433429)) (node (lf 69826975260727) (lf 138546787237964) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3154239495) (lf 864785690951942188) (lf 6124994649384040972300) (lf 3154239495)) (node (lf 35737953558581) (lf 1134992876326453276) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 8265105209906579554348) (lf 6510321693) (lf 6510321693)) (node (lf 8523849793) (lf 1130534357481406472) (lf 8523849793) (lf 8523849793))) (node (node (lf 12416376969) (lf 864791188510081078) (lf 747675608167006222) (lf 12416376969)) (node (lf 4228309023) (lf 1144013269854748702) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 9372080992216517935150) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 882790749048438804) (lf 3424567) (lf 3424567))) (node (node (lf 3154485291) (lf 123156241842252) (lf 1071939182068809750) (lf 3154485291)) (node (lf 128107132035209) (lf 100067235512366) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598572) (lf 1117015865104793654) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3244399) (lf 1130531062167699512) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2617434119) (lf 116553870237726) (lf 6789194527430081380360) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 7822194192156302082076) (lf 1107986671322316856) (lf 8929043885775664726162)) (node (lf 7986667591) (lf 7084360466799689891884) (lf 7986667591) (lf 7986667591)) (node (lf 140204310421687) (lf 963886874261880910) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5435940873) (lf 136350985904172) (lf 8560036924712169029644) (lf 5435940873)) (node (lf 1007677) (lf 9371954881531346681884) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 819750794793762862) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 882790748511567884) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038606868) (lf 105558217089088) (lf 1107963581578133518) (lf 10478164998020038606868)) (node (lf 12953559217) (lf 1135012667535654942) (lf 12953559217) (lf 12953559217)) (node (lf 7986815079) (lf 963869282075770932) (lf 7986815079) (lf 7986815079)) (node (lf 3227973) (lf 1130517865746268182) (lf 3227973) (lf 3227973))) (node (node (lf 90673421238059478307651596) (lf 123158389325902) (lf 8560081973902582349860) (lf 90673421238059478307651596)) (node (lf 59929625501773) (lf 16644472884) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040960209) (lf 1008911876090331200) (lf 16040960209) (lf 16040960209)) (node (lf 3416479) (lf 138002668585030) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 878297595318222876) (lf 1130538761970434152) (lf 1138821)) (node (lf 61026184060943) (lf 1135030262339436640) (lf 9076734923155465437220) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 13422395464) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 9298167925027583557696) (lf 16577880243) (lf 16577880243))) (node (node (lf 80396297311661228071944203) (lf 12886237248) (lf 1071931485487415304) (lf 80396297311661228071944203)) (node (lf 9002857885867424759956) (lf 1116991674103791644) (lf 1099005860212703302) (lf 9002857885867424759956)) (node (lf 189122443133012) (lf 7896071249239915102252) (lf 189122443133012) (lf 189122443133012)) (node (lf 136905574121656) (lf 9298167937122211463254) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10182981059645083369476) (lf 954858784151855150) (lf 1062926485121712140) (lf 10182981059645083369476)) (node (lf 1548349) (lf 864785690750451742) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 9298059828740921819182) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 698140415144149006) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 1135014321366990912) (lf 8560172037099036901396) (lf 1351843)) (node (lf 1026930679425286276) (lf 138546787237918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 197919140266056) (lf 1144050656874577972) (lf 197919140266056) (lf 197919140266056)) (node (lf 3539279) (lf 91269867552806) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1409359877) (lf 963859940924637212) (lf 7231754255613330292744) (lf 1409359877)) (node (lf 131403384938639) (lf 864776894657314844) (lf 1107976775717666854) (lf 131403384938639)) (node (lf 5704933395) (lf 2031694) (lf 5704933395) (lf 5704933395)) (node (lf 136905641205941) (lf 8265096218100487585864) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5167751181) (lf 2031811) (lf 639588117598289932) (lf 5167751181)) (node (lf 100617327796375) (lf 8265006121918684200988) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1135001672419475500) (lf 1827019) (lf 1827019)) (node (lf 1139548160517701820) (lf 792718755695558664) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10256777044238822162438) (lf 107214463926324) (lf 6051207674188580175886) (lf 10256777044238822162438)) (node (lf 12685058205) (lf 1008901980485435422) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 1117009267498057774) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 936833944174329870) (lf 3326247) (lf 3326247))) (node (node (lf 8412526040113556504708) (lf 136352864206915) (lf 6494001593950499291158) (lf 8412526040113556504708)) (node (lf 4899528713) (lf 98967589650476) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1008906378532192310) (lf 1941613) (lf 1941613)) (node (lf 3195235) (lf 1130517867491098672) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074183301) (lf 100066497314846) (lf 8781289765007005958152) (lf 11074183301)) (node (lf 12953460911) (lf 10469621788) (lf 1071953475719970864) (lf 12953460911)) (node (lf 134705007206597) (lf 139654889193596) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386390102) (lf 136353669611596) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 25840603750411) (lf 94568939356204) (lf 7674521151578461880332) (lf 25840603750411)) (node (lf 171528109367348) (lf 136349911466012) (lf 171528109367348) (lf 171528109367348)) (node (lf 8389369933) (lf 9298167914032467279916) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 639588121155059724) (lf 3187075) (lf 3187075))) (node (node (lf 1515657) (lf 954863187500105782) (lf 7674638246268285353998) (lf 1515657)) (node (lf 8523341855) (lf 963870381587218462) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 7379562419573154644020) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 1130517865612050452) (lf 3359035) (lf 3359035))) (node (node (lf 11745452171) (lf 16643620931) (lf 9076843001849941131286) (lf 11745452171)) (node (lf 127556839309448) (lf 11677581358) (lf 127556839309448) (lf 127556839309448)) (node (lf 61029808201775) (lf 1144050657008795702) (lf 61029808201775) (lf 61029808201775)) (node (lf 3473779) (lf 107760394485828) (lf 3473779) (lf 3473779)))) (node (node (node (lf 10134560903) (lf 123156241842206) (lf 8560081958509419560968) (lf 10134560903)) (node (lf 29140480991253) (lf 9297933718055750565916) (lf 9076861034940148318264) (lf 29140480991253)) (node (lf 65426781003799) (lf 7822230229749414133804) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 1008923970718318670) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5436219405) (lf 1135014320024813612) (lf 792710504929165324) (lf 5436219405)) (node (lf 94905178124558540946620442) (lf 11543085086) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 8264961095818015064110) (lf 6376054815) (lf 6376054815)) (node (lf 3358987) (lf 936833944040112140) (lf 3358987) (lf 3358987))) (node (node (lf 12684861581) (lf 107215269249088) (lf 6051207677487115059220) (lf 12684861581)) (node (lf 581699) (lf 954873077803057182) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1144013269854945332) (lf 7449927751) (lf 7449927751)) (node (lf 3162439) (lf 1130537656955863062) (lf 3162439) (lf 3162439))) (node (node (lf 103915728511141) (lf 138551552344142) (lf 7231952429390097743908) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 109963377180726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040730801) (lf 954868679756595264) (lf 16040730801) (lf 16040730801)) (node (lf 3359103) (lf 138004547862598) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 864780749122306076) (lf 1130537662727225452) (lf 1138823)) (node (lf 91277957880799342247591950) (lf 138555109433468) (lf 6789194543922755797030) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 123158724870216) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 9372081002112122585152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476787339) (lf 1597516) (lf 8707800026287440527368) (lf 11476787339)) (node (lf 1499191) (lf 819740899189112860) (lf 1108015258624950342) (lf 1499191)) (node (lf 761931) (lf 9371810775139363586092) (lf 761931) (lf 761931)) (node (lf 1007723) (lf 1144050659827368032) (lf 1007723) (lf 1007723))) (node (node (lf 10537312389) (lf 1008901980485607470) (lf 9002947933666353479692) (lf 10537312389)) (node (lf 8389140541) (lf 963864884028997662) (lf 8389140541) (lf 8389140541)) (node (lf 942147) (lf 1008901980485681198) (lf 942147) (lf 942147)) (node (lf 3490079) (lf 1130494775464869902) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 109962102145096) (lf 9002947938064399990804) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 1135023662652096542) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835915977) (lf 7822284278442500816950) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178841) (lf 1062940781927301158) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 1144003926019784732) (lf 8707493781512778776584) (lf 2483134469)) (node (lf 8781442908838841073806) (lf 963856087935860764) (lf 7674674293757002055728) (lf 8781442908838841073806)) (node (lf 16309215443) (lf 16644735060) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 8265105225299742343240) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 774704907278172292) (lf 17046986878) (lf 6051198665889813790732) (lf 774704907278172292)) (node (lf 135801968320663) (lf 7822320292945868685340) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 136350985207852) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 1130511267736879112) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429642887) (lf 954862082686738484) (lf 6493992582353198022670) (lf 14429642887)) (node (lf 16980091037) (lf 864790088797028382) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 1117010367009701934) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506477) (lf 1071941932995690510) (lf 3506477) (lf 3506477))) (node (node (lf 10847144912192639614982) (lf 1144024269602144328) (lf 792716002487304214) (lf 10847144912192639614982)) (node (lf 7047028805) (lf 11543363628) (lf 7047028805) (lf 7047028805)) (node (lf 13429788191944845590604) (lf 954863182198456374) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3260777) (lf 1130533260654116912) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1105927) (lf 107215269134366) (lf 7231799291609604079624) (lf 1105927)) (node (lf 3691421747) (lf 16644276252) (lf 9003056039848619868208) (lf 3691421747)) (node (lf 1098999269653364884) (lf 783720898263105580) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 136353803845708) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95667109314694) (lf 107213927071788) (lf 6493992581253686394892) (lf 95667109314694)) (node (lf 136902151184567) (lf 1117009266290098204) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 9372080991117006307372) (lf 16980386013) (lf 16980386013)) (node (lf 3285391) (lf 738675560435449868) (lf 3285391) (lf 3285391))) (node (node (lf 253979) (lf 1008906378532118582) (lf 7674674275065304383502) (lf 253979)) (node (lf 12819292335) (lf 1144014369366392862) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 8265006135112823734324) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1130534358286712852) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 138551552344140) (lf 7231871364596804927524) (lf 1417261)) (node (lf 7181295691) (lf 138550143057966) (lf 7181295691) (lf 7181295691)) (node (lf 110621361574202983892762670) (lf 7822320312737077985344) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3252619) (lf 1044942876092203076) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 138549404860446) (lf 828737102924939272) (lf 11208417415)) (node (lf 33538661720085) (lf 7379481341585722294300) (lf 1098986069003124804) (lf 33538661720085)) (node (lf 135804653068439) (lf 9297969755648862617644) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957968232630) (lf 1135030259721961550) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1225023082331226124) (lf 810743601377476654) (lf 9002803818478277361676) (lf 1225023082331226124)) (node (lf 1548443) (lf 12885426206) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 864786791067549742) (lf 15101321431) (lf 15101321431)) (node (lf 3490065) (lf 1044912087619141644) (lf 3490065) (lf 3490065))) (node (node (lf 10551960965571011592206) (lf 963875879145439267) (lf 6493992585651732906004) (lf 10551960965571011592206)) (node (lf 1663171) (lf 1144024264971190302) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 136351522078772) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 90164651393051) (lf 3293511) (lf 3293511))) (node (node (lf 130304007577741) (lf 963886881576763476) (lf 882795691616272420) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 123157516910646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638077617) (lf 1135012667535769664) (lf 15638077617) (lf 15638077617)) (node (lf 3506559) (lf 138005219033158) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204363) (lf 900805692213452828) (lf 1130538762373087342) (lf 1204363)) (node (lf 97318524510351) (lf 139654621323390) (lf 828753595599355942) (lf 97318524510351)) (node (lf 5436465225) (lf 639052) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320661) (lf 1008916274136842312) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946263563) (lf 14362001443) (lf 9076842994153359736840) (lf 1946263563)) (node (lf 65424767508503) (lf 1116992773615435804) (lf 9076870070726705397868) (lf 65424767508503)) (node (lf 680011) (lf 7896107278036934131756) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 96767426125872) (lf 2056427) (lf 2056427))) (node (node (lf 14295670933) (lf 1135014320159031342) (lf 9003056020057410568204) (lf 14295670933)) (node (lf 4094009373) (lf 1144008871808172062) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 954858784151945262) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 828747553117241358) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 109956397858883) (lf 6789140491931134230550) (lf 10773348923200854310916)) (node (lf 1646665) (lf 1144031961552699422) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 9298023804341949300790) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342681) (lf 1130537658029604902) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630814725) (lf 94568939094046) (lf 6124958618387998687240) (lf 4630814725)) (node (lf 1450033) (lf 1144000075715035164) (lf 7674728336952530599984) (lf 1450033)) (node (lf 5704933445) (lf 16644751446) (lf 5704933445) (lf 5704933445)) (node (lf 9150688575524852891828) (lf 9372081006510169096264) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 774704907278172292) (lf 878297596391964716) (lf 7674512144379207122956) (lf 774704907278172292)) (node (lf 9076626847213796245654) (lf 954848888547278876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 8265096202707324796972) (lf 1810525) (lf 1810525)) (node (lf 1148555360443547838) (lf 1044920334828765192) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10134659209) (lf 136351522775092) (lf 7674584203072756809742) (lf 10134659209)) (node (lf 4362592303) (lf 954862082686615582) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 9298167915131978907694) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 738675560972320788) (lf 3522863) (lf 3522863))) (node (node (lf 1035923583015338118) (lf 116559171977292) (lf 882787995034877974) (lf 1035923583015338118)) (node (lf 7047028745) (lf 16644407340) (lf 7047028745) (lf 7047028745)) (node (lf 16980484325) (lf 8265096208204882935862) (lf 16980484325) (lf 16980484325)) (node (lf 3195245) (lf 1107982275759226928) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764803079) (lf 5100822558) (lf 8560027915313891016712) (lf 4764803079)) (node (lf 12148170899) (lf 6641602571436743295004) (lf 8560172056890246201400) (lf 12148170899)) (node (lf 1761367) (lf 8264925065921484406828) (lf 1761367) (lf 1761367)) (node (lf 136905775440087) (lf 1144037459110920268) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1006739465) (lf 963864889196724268) (lf 8707601870102859120652) (lf 1006739465)) (node (lf 16711622837) (lf 1117010365801742364) (lf 16711622837) (lf 16711622837)) (node (lf 16980353181) (lf 8264952088618760306734) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 792710508485935116) (lf 3482023) (lf 3482023))) (node (node (lf 1269899) (lf 1144014371850010678) (lf 936826793187917838) (lf 1269899)) (node (lf 4362575921) (lf 954868679756480542) (lf 4362575921) (lf 4362575921)) (node (lf 16443547813) (lf 900818886755680308) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 792718756635082774) (lf 3506497) (lf 3506497))) (node (node (lf 59926672416805) (lf 117658683621454) (lf 8707610890496253411364) (lf 59926672416805)) (node (lf 44535388921925) (lf 12080218164) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 9371846814931498893376) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 1071964473856475204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989884648439812) (lf 139646432993310) (lf 7674728314962298044424) (lf 1188989884648439812)) (node (lf 134702322573477) (lf 7895990175650529263644) (lf 8707908145663846449220) (lf 134702322573477)) (node (lf 135254360342678) (lf 7896026213243641315372) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775554793) (lf 1144052852273938510) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 864786790463569966) (lf 8560117989505461846028) (lf 10134659219)) (node (lf 1564827) (lf 14227767326) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 8265006131814288850990) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 1130533258238197772) (lf 3277079) (lf 3277079))) (node (node (lf 1581213) (lf 1008911876090232867) (lf 8560027921910960783380) (lf 1581213)) (node (lf 55531042086981) (lf 123151745384478) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 1117009267900710964) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 936838892849070116) (lf 3391821) (lf 3391821))) (node (node (lf 8707709976289488486564) (lf 1135023667417153620) (lf 1044925280483328036) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 12885524544) (lf 44535523106831) (lf 44535523106831)) (node (lf 130857723101360) (lf 1117009268706017344) (lf 130857723101360) (lf 130857723101360)) (node (lf 89620666892316) (lf 1130534362313244752) (lf 89620666892316) (lf 89620666892316)))))))
set_option maxRecDepth 524288 in
private def p31522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45840df81bb0a360aac15982af22aa017c02c8f2d1e5201ec09e912d260a1e6c003915b061a44f498d81e90355088602f8059045a3cb479480eb229a064495782ab055e4554110805f00b204f4896879b0bee45823cdc07b00be0164982800722b644f498d85610f354abe075805f00b208b48a68099032201ec02f805900ae04f40a2930922b62fbc5fc81c10782160c346422d80ae458c116468b832215f40df422d80be03ac345809900f608b2927c0010782154c21e8390a45f15942c7422d828a48d409e91851f563ea402b80970322036406a822f045a003c00f924f02760adc1579253061a48bc92592af0d7a1ad452d80ad18554abe1978333034e478c0048271247a0f045ee522f9f563ea49828007247a478c2b0922983564afc0d6468b80ae1a2c8b1c22301b5025e04b822b01a51a2e22f809901d601ec02f813d028a04e48c292e1247a0364116822f0322015c06a800f25ea017c9279235230a3eac7d4819100ae492c00391e30ac22fe40e081ab035a160c95d827f0d150a1e00f80d483df18c434541af8aba014c0f78287035d1e6e0f781aa8f2b1c743a446d78a324abc2c740058dae1e6c2484001800a000498782ca801315340048001088a09c41c392eb05951d2e9518ac5015e29b2361c69b0d851b3e3e4874a81330a5c075805b00ba017c02c8057013244c48db86cf2361026614b80eb01da017402f805900ae02648af9249244a1b3e111930c8133017402f805922c6451c06c80eb00ba017c8b1921b0f2a0264910447786ea063c02980288133017402f8059228e08a49158209052e01ec02b80d5003e04ec04c8477245e17d491486cf0bee489a04cc29700ae017402f8059228e035400f813b028a003c04c82292456089c10483751f223e3c03d9313244e4c5c23a8431245e1b3c98a9228a62f4c4c1ba8479097a142412781870d8213741c9851b0a3e15743478674a6270dd41e08553262e0e4421884bca2c70a5c02b8191037603ac02f805926264534104805900be08948b19164a63701ec02f805900a6014489e80072259458e0c8829700f6017c02c80570382160c2be916722c21b3c2fa9162800f09c40035313844608bc1049312a61f043c37c8748800f001c00085650a824c3a989c05f01d61e5491e924f03220a5c03d805701aa0264007801f02764bd422f805f06ea3eac7d4829700ae492c2b2931d263611dc92986cf249a15641c9843d0b1e4c4c248531ba63612f298ec37508ea10c492986cf262a493298dc191094a4bbc23c5319887a124298bc50908554c562ac8392a5b7001400092da8df31f8437c47c58fbe1f1279ccf391e6e12f2987c58d03422b6e38e87b48f5b1584029838e8d9f15b400480070a7616842c687b30d9e1eb43e285190c8e174a3b5c7a90ed51e563ca829700b6017402f805715b646c4986c19103752b6e09e80d915b54b86222800500024b8296dc10f25b6124238ec7e10e392b6e03d805d00be016402b9147225a06440e184450b0215f48b28adb22c11c9627f84928db71b6c392530980f6017c02c8057032208941119165225a111456d92f522c1026e0af809aa60b111456d4221844208741864adb8012000429f856526091e563ca80eb01da017402f805915b6457c1119224a60b163496b8386a6070dec03c83caa5c3124497087990fc202b437c810a95b7017c924479580b6017402f8059260a1e54898822323611e56982807b027a4c2427f81810a12141c986837b052e017402f805900f2015c3ca9303228d1e5603d805d00be015c11392d50452088c06a80992456460c7c8801f088a12f4360813b0f2a11d421880ad245e1ad456d530986f601e421585f7079d4c1614b80eb00f6016c02f805900ae4c14987842b236e13fc0c085090a0e04f48a68fab230a4c2406a8099097a1114056801f156e10c409d53138f6e4c463e4879a8133026406a530f81d6017402f921b06f60a5c03c805726054c36126930b976602ac5255309a30a11143ca530383224c0a983c24f25f54c1696a8f1aa60707042be83cea60306440e052ff89a6131c66752fd89d213cc65a52fb86a60daa97cc40f25ef1b7c38a52f58afa0702979c4fb25e31a6c36052ef8b060702976c1c904714bae3b287e10e911e1e3f887868df71f2437d47c18fae1f02974c60b0c714b6e96d86f8a5cf1a6435747958012000424a92dd07051e2e3f087648dbf1b7c3c547338fce1cca36ec6dd0f294b965b4817f147d4b8e19392caa5c30024000838325bf124496ec76525b71f843cc47458e8a1f7438346bd8d361af296cc58d25af1d943f087b4a5ab057c06a52d3839208d2968c51b0ce94aae95587eaa59f0c0c11e52cd8326065418652cb8392080a964c2f504694b1e0368085001e0352962c6df0dea03da382c75b0def1f9c38246e18dc21bda3a1c7e70e854b0e1bb837909794b0619084d325514afe12e92baa57b0c5c18a8ab8a5770724196830ca5730554269816699cb0cfc19e8ce4a56f15741c8473f8fbe1c9a06cc0d9002e036a371c6e30e7d4ad636787ad0a311cee3e6873a8e731fc439c52b38862115a3f2c7e70fc94ac63ac870f8fe21c3a38bc7ab0e2d1fbe3f887eea55f1ecc3ef87aca55b13942748b8ca5571b8438552a982aa02ac0b492a781ee4a9638287e70de54a8e05580ad1959) (ReplayFast.packedGroup 6 0xbc8be53b980ba4ef2984c0e501d644fc86d9309277247ca984c0eb21b6039489f93bb26114efe1049350a77b01fc9ddc00309021ba48d244818aee017414d8469025e4d7c37f87c909014ee698493a1805e4e82984c57700ba0634995820926114ede9c881b4a76b4ed48fe5363a6c645f29dac1910af60dbc02f81bf03820a5c15b91a5276a01fc0018469025e1bfc3e4877527620e748f2856f01ca482c117913ea76b017c37687570ef24ec49d9d1e501ca03ac89f931f21b54ec69c4939b241615bc1cd5363809203949b1913ea75f0dd4026838ea75b194c29b53ab80be4e2a15ac2b1056a0c323d7c7e10f5e14623eac7df0fa94ea62a9859e828305048be53a78f96175298dc18d00ba15d62ba931a855b0ab40e042cf86c20b3a9d2c6b518994e8e9c5920f06de0adc8d28469073a15bc2f2920aa743052c8be539f8dee1c42982d3050ec94e760199372a7374e24111920b081644fa9ccc18d0aee06da9cbc57b0aee06341b786e70dda1bac3f087570f5217b43d787790e5a482c9c985a10c0a14629cac20b03694e4e1b7818d0aee06dc1ce829708be19e29c8c20901b94e3e3bb938103694e362f6920aa7170dbc2b9846707394e26112868aa70b01440a8522580ae4e1482e806f00e247f48d29225075a4e2299cc18d26714e261b7846926f20e729c2c3bf270916262c4872ea6a715ac14d935325c24df29c2c05723fa4e1403f856903e94e1e372807ea70b47f4017917d0ad20dbc02b933b0f661f7c3b7839d08d204f48d241f58dda1d5c3dd858a83d707d40f5830ca7071e2c3b853818f521cb29bcc77726f2161a9bfc00d002e14ec90481f701754df629d858ca6f715fc33e852d0bc54de63d487b8a66b16341cd924f0f651ba601786e882e307d40b89334a6ef08340da53758a5a18e29b9c36d0a92110c1c346e9827a45f2240c36f0eea1ba41cc807f01964d8498f913e88ff11fc2568480a6e310c423e536f8c16157429b536d829245f29b5c445070d4da69ad935d025d4ade1ba92b6a6cf016c097800300fd4d96024936382da4c922c4c7570f7616229b0c031005a436a9afc36f073a04b49aec2950ee94d6e2b9847107394d6699d805f26af1ee403f82c18f521baa15fc2bf05f60b029aac5510d0a167a90fc18b243d4d4e0c6934ea6a30634984c1b5261201fa9a7c56b00ce06da9a6c60b0d0219e29a5c18d01fa0a6c0db812f26931cac14ac7c90dfd0a4614a82f305214d1e08d84dd08ad4d0e9a193458d961b246275343988e1b1c62453418952128c1ac86bea67f197410f41a7831e012c0d3464381960334578463d8c86147c31e46c185f20bc4360533d8fd21cd63e68734a67715a42c653398e4e1dbc0da80cd26294cde0e38218a66b024405b53338c1618ea998c60b0aba18ea997d2cd00514cb63ab87baa44b15a42b59224833f062c01b81e3033d4cae04880d28cf7024405d46778cee149c33d41c38b06070a1fcc35307f11f761ba84d507251d1e3ee8746a65307fc10381cb01714c9e33a8673056e11ea992c09101714c8e0af815b01714c8621986128fa31f843e8531f8122035298ec193039600a298dc29d036d4c5e00d8536a62b15dc1cdc36f07354c4e1b7806b07391f4e39087c90fa54c3e0c885810a6d4c2639f86e4a60b1f8437352eb8b1606d4970c73f0f651d063ef8740a5771dbc3ef86e4850f006414352af839208ca3c9c7dd0f250e161b68384872f0dbc1cb524f8fbe1dba916c18b033d48a634e9228a4570db429f83b5070948a630684bca43f09c42a0803b0341486e29f83b70b19472e31b86aca38f0f5426183f0817b02f400780c0a363109407b51838d3613ec33786bea2c71af4156823aa25b055c1a580d102f52fbe31986230a6d1abe34d835509f21afc2bf832b09ae1abc2d286d0892f13e43cd43f98392092c11c43f387e6125c1fc479b8d360d5436046d38dba1c4a368c6990d5a1abc30585570a6d174e12785fa889f063c022855f050a06b2226c05107190ace00586d30da10abe34d86530d7e12b430942ab86b61b0a116c553071508a62a0819e8377064415581c08003000402d805f01d646dc0dd91c701da17bc8e141bb8002016c02f805700ba46c407591b700b244c4111868b0b9206440df81bb0b06472c35a821f189a088616c868c843f0d6435e41e98d6a174a0d7c191037d000607580ed00ba017c02c80570002457c924916324490006075805d00be01640f4921b228e000491580998452036203dc337030d000602e805f00b207a48a380570002036a004c44d089e12f2000c05d00be07a40008145243d0006075805d00be07a490d8221013201ec000400789fe061a000c05d00be01648a3805701aa0084007835700be01747c88f8f027a460c0009227000e47642aa9228800f008c007805d00be0024138924f24410006010800f00ba017c9828007244247642b081ad00ba017c02c9147043e0d5c7c88f8f04d20974000830d088e06bc916422180ba017c0f48145243e088402b805900be01740f480db228d088602e805f00b207a48a380eb2436026403d805701aa003c00f8021027a04ec8c1845f25c248845f783c1244e001c8ec8561049a06aa0f4c0eb00be016402b8191045a45340f49165044a16040df41e981d6017c02c822d229a064402b82210d16)) (q (ReplayFast.packedGroup 6 0x1940359134a3fb0c0c17e82ba828310c423c40c18282050c06051a5876e47e2103c60b0cf906de2b5818d20ba06da060d1a5018201a48fe41bf80e2064411181be8403080417a8206a41b019c0c6939b26924d3a3b7c3b70edd47ce01e876ea3b715649d7517d86ae4afa385c70b05de1eac3aa47bb80e20ab2397c7570e5d03060a081490182053c0a040d7801e035a37fc18d041a4baa0e0c4fb055503068be80c123fa15a48f981c123b64b8490641c1a3fa03048f983ad22fa15a41b78141032201c497091a501fa11a43dd839d241e1dd42c187c90dfe4e6c14b81c0a5c3050c0a0520da34a11a49a5520b8b4a14da8fcc03d24364b5c3b751e589024176970858c8fc3064415b92ee8f770dbc90642ad83220ab20a0d05d01820efc0a0476f86da14fc9b546e9806601fa0a0d05d0182050422f858523fa0f441b7856900be0e743f087770ede47e43d487df0f721b942c6807f0a724ebc9b04141a3ca1ba40a0905d23fa017c3dd9208a3cb47948d247058e0a0d8a8f2c0c10b0a47f41e88469182944fe1b793768fc300cc393d35724351ba682e91f323fa017c39391a50dd21eee06085690f751c9e82e91fd00be03042c283d10fc247943a6846923b61c9c6858223044a44fc905840b1c494dfe224838786da0e1a912c18d036d05c60c6856b02e11c9e10480c10ad20dbc82e805f073a1dbc3ef86e500fe000c9b0935f244a03243935363831a4bd4109938e838701dc0c882b7038548963f091e501824dfc91247e1a0ba4d8c22f91fd01820efc1b7856900be1f841ce46e98dd201fa9bbc46907394d8e82e91fd00be03042b4858507a20efc60a8469234a04f49b1917ca6db06349bb53698ad64ce29b3c53f0aca162a9b1c02f00fe1eee37687570f76163a9adc53d26750ab62c182aca65b4b5c99d5207a65a1bb23f0c0c107621dbc3ef86e526c601fa3b2c06726950306060905d029e030482e91f3240e01c48ed806f234a1d948fe40c1a3fa0ebc06047bf8fc21efa903d1fd01820e8c8fc839f075e41743ebc04701091f1e3eb87c69eff07842a283ed0b711d962bb806b08d24d2c9b6474f8fe21d3c17740c18182481c3b2814f1efd043e07e8445007a043a7bfd2071efe030299cc18d27294cbe30586729eff1d940a28f7f23b61d9402b91a520ba47f42bb836f08d20e743b787df0dca4eea904c02f00fd3dfe3b2805700ee01d489f91a520ba47f423480e523ca17b42f9814b241648248be856f08164bd42d080fd0eee4d7c3d480c9274d1d968fe876500e2476c2bb91f300de469414d836f00ae3dfa3a6c4690e994bd62b7840b07351d9682e91fd00ae1d9403b807323b644fc09e857722fa00bc9a8820b04264e348f2474d86de1d32906c471053e4da286dc33105151d968d2905d23e647f41b7805702a211a43b2800d002e01d489f80df277a436a7c0c6a318351d968ed874d8aee1d3437ec29b273111761b687648183030482e9207029e050c8f991fd0dfa469422e846900d20f148fc870126d9117614b829b08b91bf637e8069010a004c023804323f245f47c091db08d215f40e082970e011f6e33182be88bb476c0c892f488b31164252845c8ecb111401e84910f321e743f087a90eca1f6c1c385110ca10b3603582cc8e0303f4222812f09221c043ab879e9f0347cc14d857700d20dbc7bfc469073a1dd43e486ff025e03f49b647cb8cc611fa1c8c37507211d369c0839c8e8312d425784788e4f4cac89f47258082021237ec14323491bae3a087268baf00f422280fd070e04bc3b185758fbe1bf2060c0c1240d05c614d81b681b7102c2ea40c1a3fa4ecc0b891f32742017c060850d00fe036c37691db0eae1a2c3bc93b0859b4e2c9c0848081b7017c03f93510dca08243ef933901b644fa060c0c1276615d416691f30d061a14907920d0c0e47f49c584670ae61ddc3d487db0c9e1ad49c6457580ba01642eb91da859b0b348fe4481831a15d2166d3b302e3017c0b8920f059a1f2c8ed42cda76605c4907805f032215f49ad81c10d16436c14b93b10eee1dbc3d487df0e9a1b943cb805f059a01fc1ae802f22fa05b42338725030d05c602f936723b615dc0b890db26c2037c9a8913f044f082406c41718aee017c9dc857700be3e047bf809126561bac113807f0056000c019802f090247e48be91a506ea03fc0b8932ea6cf15ec02f819103821a2c14b82b7276246943b7877508d21f7c3e486e50dfe4d9a9dcd13f26721f7c37293b88f970a743e59398a7831d9422287e10f3212522dcc5a10b711f2e3e5872ea77b05b405c53b78c1e0c329cdc0fd025d030606091fca6b703ac06f91e50baf44fc0fbc2230d1503062eb939b005600bc9b0936322fa47940b681f701814c26294852b0051175e02f9309241e48242eb91db26b64694374939a8dd7063437587a90e5a4eda9cdd30900be4e6c03f535b86de0a8c9ad939927034e043bb539ba41e1bb43e5c7570ef24eaa2ebd309241e15cc02f93b30d164e24104939b2762482c3bb85a10f521f2c35a85d6a72f017c03f5309a72e17cc98491e4a76b1d943f093a38dce01fa984d1fd26c64e8c984536381d6436c0179362a6134c248ed53a38322017c9cb857b00fe1bb43ab8779274607029cbd1fd276a476c02e9209261247949cb805d277247cc9ddc14b00fe) (ReplayFast.packedGroup 6 0x7ac8f180e9018147c60e8853683d7033c03880c1044a4e3c0a780c101c6033c03881431ef23df48d190d923e248142c181af26020d5c10e82b1056a07ac0b780bca3e31914235868d1ce147be3da8586a3b318c43178392a3af019497a839908d246aa8cdc451072546068c08490812716ac04981d4a26b4e4c8d147d98c62114a062c57706de018c0c680fd007a0acc06287d882e30f8c91540cf8b220e7c0b883c5019e44d489e913b241e15dc0a1912f08d20e743ba93112335467e2228490a33705242488445224d45d624a92dd0705033e2c88171078a0e7c06080cf23b2475c1ff80650286466c23483990eea4c440a48491088a45d2067c59102e20e7c06080cf233e050c0a493210eea4c448f78469278d47be8b784452719467e2c8839f01824c843ba829500c60f140a78143029247bc8d091790fe311a49cd40cf8b2205c41e291f7073e03040a191a3029e05248f8917b0536033a0b8c591073e467c89a9141227a1fc49078143225e11a41ce87790e5e05c49e151dfa6221dd28eed38b08ce4f128cfc5910792011c1cf80c1233e47748ec83ff00ca15a41cd8775249e4c443d9937d23be15640a1919b08d24c641c9519f829e467a8d4c4d70d51460621e83930ab215748c084472425467e2c8839f0182467c8fa91ff26421dd414a8063028605248d3917f08d246a28cfc59102860e7c060939523e2467c99084690eea4c449e3c50509254e561cf93c70f664e529e3c0630e7e493c0b8932123454f163ba931109254f0e0a791388257019c0b840cf81fa00f4222938d06da018c0c687990f2e1e2c15985750e7e0e1c095850d019e06e29e0c7530e054eee9e08760a7731d8c1c151efa3420a6c8f753b389aa11529cac39f0b1d4d3e01c934ea6bb0dac17982b8a6a715241c3461b808e4ec22a1c5430d46186a3f8c56b0aee47fa3ebc57b0d06167a2c8c7f10b2201040a187d7225e44f423480690292053c89393a7227244d414d857727364d741ce51a985364e6a3ebd1a90182050c3f88591029e01049d387d707fe30423ebc0c1234647c48ec829b26a617b49018213271e369468383570fad4d4e07491e2a35346a403887250b21483623391aca353053c3f88591028605248d4912f224e44e48a09135241a44f295fc4690ec946a606091a9233e4e548f851a9a3524d4c1ff91ff22f64afc8ec53539c4a4d4c23491d8a6c31dd414a939aa6a70a6c9ab91ff22f64afe9a99361257d46a68d1916f234e466c2b59321234a493c8d087b323b64df48d4516385364d5a3f8c0c122c6164402080c10fe24ec62a9838ea75734840948ce88faf1f5c11e53a780e202129d0c4ad0a154cbe2bd867f265d1f5e18182b88b231f5c0a180c122c61644853913b225e0f9489e84691c394e0e9c1839ca73301c4112539587fe11a4712539388d211ac90247d782861644897913d08d205240a7912722721f5c89a93778aee1d929b7c71909411f5e03887d68b234ddc0a180c127260ffc9b7458f8b2214342c753939c4a4dbc07184692189483614d846924194e3e20083ff24054ade22892b6a71b141424a537781824ddc1d4913ca70313e4285537781820ea49b7c0e321b1002e14a800aa6d71fc40605369a5ae4d629b1d3590a7e00f43da878b070d4d868ed9200a6bf15a41cd535b80c64da29acc53f0b154d5e9709351a7024c529a7c3e524554d2e347860b0d194d268f292e0a64f15641c752a9852e19f28f9c4ad08ad47963bc91cb8e5e06d2112c225238f16040d7516387660ea48fb47f187760ea48ff47e780d64e4a3efc583264d1f66034935e8f9f01749a847cd87624d623e4c35922c51ec618f92a88dff15ac37f47ab8ad6163a3d4c56b23c91e9e2b7936281b715bc06d474d80d61d323d2c3ad26b51e8e1ba936e8dfb01ac37e4229831608a23d0c69923951abe35784968f1b106c8e3416782aa059a0bac15702e905ee0ab817a8d4b1a44352419d831606720cdc18b033506860c581a082d305540b4416b82aa05aa0b1c15502c505960aa816487070db41c1438986da0e220bec15702f905e60ab817882ef055c0bb41b9831a06e21cec36f073906d60c681b48d6f1a4c35b439986de0e623b0c3b723e51c663b087188e1b1d8438647838f561e323abc7ab0f051bb63ab86ec8db31ea436c479d8f521e723bbc7a90eed1e063e687808deb1f3437a47518fce1d4236ac7e70da91dfe3f3877e8ea71fc43a9408f8fe2023a3bdc7c90fb10f663ef83d88c131f3c30445198f621462250c7a709411d563d284a08ea71e8425047518f4612821ecc77b07b10bbe3aa82ee8ddf1d4c17746d58ea20bba047c6ef011d002e36a800a8db31b6400553218aee01ac1ff839aa5eb019497a531580d64e62977c3af27554bae34e9320833f151c0cf52e180d64c52360c4f90d8144b6279912c889b0dd4226422d86ea08b204bc075012d04160ae81048c271a7430941d58326075235dc69b0d751afe34d86be837b06440de43dd86ee0f720b9c15b02e506b60c781ac8353063c0d441ab831e06aa1c6c37507190e4e1ba83928b5b1a7c2d646ad8d321ab2355c6990d551aa634c86a884cf0654133443b86f210ea358c6990d610e3e1ba838e87170dd41c547e180ee1f820fbc07503ed460e1ac91828f5b0dd43d652bfa3b247dc2b591a4a41f))) (q (q (ReplayFast.packedGroup 6 0x66e0cd9123010e42842fb872e8f2b047c147472f81da4a6a0cdc5f70335175e3ca82ca844b021c8508f77074e0134941419ba536066c112913b2461168e8b6808701ce4282112c087214244e493780910b464a5c94f8571010e428402e83fd0736458c3bc91d10e5e01cc112436980e64c7a0fbc2092691066e1b4929b010e42840cd81f72461066e04390a10bae449c0f892150062075c94f805d0ae201fc04390a100ba00c437386e50e3a1cfc916819b244a152c134829725421a141715127a27a449c04390a1005600c40d59214a27b175c2cd85991831449e89e9127246144f694f8087214201742b893bf04a544ee04390a103ef07dc89cc0e722d944be9bf92a09eef021c850839f074e3dda893c1f722da021c85085f701ce4a6a7bec03703ba48b27bdc55f03592fd601f83a503422b6c99d46fd894611f236dc32d2595143e09a810488cb15540d5422b807e153409782710eda1b6c0d0412f888a0e1a043c143252e4744115916d025e448c020850f010e4e9c918408788d20184020808724b2082c2bb8bf5253a3dec3bc872f0dfa11927bdc469073a0e8c7bbd3b125052fd62bb83ad23ca0e72287c39f23a211a48b6806117ea4a742b4839d0ee21e2c7bb929b07864a0c3b0850e9eef45b404380e924b12fd68b6808724b20f1c074929a845704bc891804123a201b4042839f045648c4033929708d215dc1ce87790e5e4cac10481b484574a5c03681fb253e04bc8918041010a0e7c04891d1010e406c80c806908d215bc1ce87770f722fd494e87730afa06bc11580bb264a0ccc0ff4bf580da021c2c293590bfa164494147c788d20ea41ce412f825e45b43e3806d013a021c92c8085008e01149419215040207745d983a3252d1f1e097916d00da47441cf808724b203bc94d8591078e052494b9283253a46640348469007215a49c1876e8ee715f42aa9301035e06b48be81aa8df715840d641bf85fa080a097c08701c24962043c6fb246201c4043812f0b224a0c1db87c6825f4a6c04386fb246201c41dd83b3253a06fc9414087810e45b409791230ee61bec91880710b224a0c0a49199025e448c01a808722da4e6494f929725ea1dc43c5876f0f8f17dc94e4591808e0f0c042412f810e45b437d923127324a7c94b92f50ee21e2c038814923320104042812f078e0f0c94e8761250504be37d923100e20104043916d27324a7c94b92f50ee21c740a491990b2206fc94e8143029e4744937812f243e0a5c90a930d049a1dee2b081aa8b231dec2c8812f810e45b437d923127324a7c94b92f50eea0a540a4919901fa04ba3bdc6fb246201c40208085052e4c042be83c8825f0194234812e801703f4005812e8ee7038c94d472183e206aa37dc14323a24a5c0a491990df6021c8b680630aee036c2348775052a4e6c14d84648e03036c2348005800a1dd237dc5d70ddf4a741d692968baf168c2fb929a8b470ea494b450f82924662043c06d02924664043929d037e4a0c01e850f008a48542a6814f24de09c40d087210df6043c2c8450f80da02141cf850e837f011c1e28084810f050c0df814923324694941806d008e021494b836f073e168c891803523a211fc07e80db00d211a42eb8771113e48c41598223010e034a287c50f253a07dc91885d7252d194616282bf05362fd22ebc577029e050c0a4926f23a24afc8cc41bf8ac615ac0df92308a1f4a5c2b4850e87330e643b145d58e3a47ba2d1c091008201b4042839f0b4648542a092970ad2162c3d983992462088c06945a3808202440f880ba8a1f143c92780db0b23050c8e8450f8a7e1ecc99d4501a45a075c05d4465829e49ba22ec05d24110f7e2348573053e11721ecc57700d608341fe9348873315dc035873f044b4e440da41fb845e471a0b7c469241904c69b4934e819f15a43da87b30f16493c915841d07350236046913d011a033c2c8839f0262450c2b78143225e01a423480db0eea0a540388149029e449c89c939b052e0a7c9808583228904c61b78071073e160498082970292050c893912f00d211a49cd82950eea036c28685690bae45041e2913a81b701a489f408d819e04c4038857d26020a5c0d782090b220f141cf80c10292050c07180e9011a0ffc03280db271246742ea917681b70e7c06083ff00ca07ec1cf91d70ee21dcc3c587c701b611a42ce8e7081b746ac8b780db007a11142878386811b01c42be9301052e06bc1e2839f23ee45ec8d191e306da00f42228061044a0874380938f240611940b785a3011a0f7c1ec93b883f746848bc839908d246820b7d0d901fa3df47bd8f771ef20a5c380939308c60ad4187816f0a020f8c05e81fb2401140601e8445070645d43b485010df61284085870d02d104c60a7813083d71cd43774131826207ac03280c107fe16441cf83c9008e03a48f3856907361dd492793110f664df48f48559072610f40a1849108d246722eac46907334d841cc4131819e01c40a481eb044a03042c8839f0792011c0a181308a23160c0d7413180ca0ffc8eb8775052a04c48fa91a722fe11a49cd8297053e4c042c1921082630ffc2b491d7249e1ecc3ba877b26220a543b987c726fa161c2878511026208242ea91ab08d24602098c065035e4c342c182970ca211a409880c91a4119468d6920d0ca1481613292ea83d7) (ReplayFast.packedGroup 6 0x35476652f59dd60e9497a92d51d991e8626d83310f410016233800527154f460588168a79f0de423d513d8836130c0588169227a4f0a9e6c5590aae114a9e5c33709be4e34973861d277d4f2634f85a98b5212f29e3c193032208ca9e2c4e70d2605542638750a787130c1fa53bf8b7e16ec29b53bd8c4a18d429b53b98a4e146c31f53b5898e4e4a9cac4b5095e11f29c9c31f015605a29c7c4dd0c524e3619b86aca247133c89192b6a543137c9505383862609049c153898a5a19029c3c35b0477196c27d86be846f08ec17e8236a707071c0f3537f885a1d4a9b6c5e126d14cd63379334a3fb47f411a536986b64bc29b0c5d104314d4e3c08714a693135c973533b86564b9a99ac13905794cae27d879aa64302740f253198ab606aa371c2190dc61042982d2bb04314afe32e86bea5771c5c39e52aba56e4aac0b552b78b6a133c35252a1866e4b9a94fc5e1267d0fd61ea83f48db318ac35645198db2146294ec5c10b7a14da918c33524614a6e3149282a52f15641c85283866a135c356526f823e115a92cc7470e2548c626b9202a45f15741c7522b8b0206f290ac4350209484e0fe92118ab606b2907c119051d4836218847aa407170c97351f7a5ee1042237c0d109e61a4c2e884110f121e3c36f87510e321fd40be846f0d6d47d62798129072a4be40be51ef860607fa8f4c43108a5475e17e81fea33302c48cc51d186a608e28d8c2570e9d46661be9199227a0fca8d0d13d07e1466618c84c9016204240b5517da27a05aa371c6e30f1d44f63c087088fd71d5c3f5512787ba12f2891c7e90f020fd2850c45708a6406e02893269efb1b7c20747cf8aaa06a2397c0af0192090c0bd91b10b471bd438a439980ba0ebc2bb807f25760e72140c54d1ef908c62228495262200f43b4812e8337111401e92df070d040e2aa8045035504062bb81b481ff040413340d78e460b04043c00100fd009e94b819b0b46035c04390a1004e485401881fb246201749c3819b0b4607ec9188577010e428402e912681af021c85083af252d009e0cd80872142009c94b83b10756475c94e4027804e4a5a048c02f24124c143b74027a2fa066c2d181fb2462021c85080d7253a155407f9199005e1f3c0138103050a0a04950823103560e64897928306ea11dc98e80910bda080a1ccc087214200bc02e93b48463021c850802f0b46003c02982312505040e06b929d0aaa06b4025810284630e648974103a246066c04390a10bd61cba013c7cf010e428407f9199005e035c94e8555033615e42d181fb246215dc8be818f00ba406c80c8011035a09f41428281004e46848e84027804e007c08186130a6e16ac186823101b91f3e04390a101fe4664017819b0b4607ec918857722fa1f3c104913d003e034a89ec19b0b4607ec9188577010e428402e80ff233200bc03f86e5249e0e7422f873f262a0a5c8f4917d027544be224935281ff035c94e819b22fa021c85085a303f648c402e804f227a47a407f912f0dca47bc03f512f81fe066c2d181fb246215dc04390a100ba1cfc9279315073a0a5c22f813a81af021c85091f501ae466402791ad05064a840d6853d0ac24a0c01987cc81af47d40cd85a303f648c42bb808721420174017807f0dce1b9439f81b50412035c14292a10a7a1f3206bc087214200bc3c5912f22fa168c06b81aca3eb066c2d181fb246215dc8be8087214201748f491f5233200bc03f87cf0dca082439f924f262a0e7414b845f23ee007c09d51f781a6168a8fad17d0b46021c85091ad01fe4a8429e87cd23df00cc01692832246024423b517d8336168c0fd9231252e15dc04390a100ba01cc8e8917d253a0ec48f7872d1eed46868d0807ea3df1ddc06d51e98336168c0fd923123a21d34937517d8336021c85085eb0bda45f20fdc07503f547962b5921aa27f00bc1dc812e8b47168c94d819b0bde44fa393c5610e4d475e2f5929aa38f013c89e512f8a7215842af912f250506ee03b81baa35b013c2af8289035946ae026838ca34f15047be51a38ac2014c1c951a18dca460692780daa2ff00c403f516d85821bbe3dc858e88a314b428e863e8337066c2289123010e428400086ef010e42842289123005a01fa0cdc2c10f721bbc94f819b245e4a728a0c28503591c9e02983908ddf066c377445183364a7404390a1077e4a5c04390a100be4a7c0cd929d0aca1144015804d0e4e4a0a228c0872142017c94f914122da4bd43bc87770dda1ee4228807ea2eb14fc8ba445183364a7404390a1006200cc0179215250646642b0839308a21e94950517da53603c492c51418122021c850805f253e066c94e8565277a466490486e5224e48c403a80d48a0315941fe9334844b01cc06a419b810e42840cd925901e24a6c075912322f64a0c0199297044a14040258049242a46642a6812f010e4284019822500be4ed2280c0872142066c92c80f1253603ac891917b250600cc94b822500be01fc04390a103364964078929b01d6448c8bd92830066450494b805f01224a7c80d90190dce1b9438e873f228648c403a8773242a1534280517b8aa60f049d7517980a24ada8bac387070a45be264842d22c70fd48a2c7810ea9450e2b8936ca283066c89fd259010e4284072916ca27b155489dc283035944e62a68384a24f1cfc7bbc2270369)) (q (ReplayFast.packedGroup 6 0x3ee2052c15d02be11dc45f8f73005215040c8858d0ad63e1a033c19f1f62035c03380a5031e06447b98f870a8215ac2c687b3119e3ea2052c19f1f6200dc7d180d700ce02940ae815f00520dd47d28fa90a7e05240a18f431ebe11a40cd40a5808e01140218fa51ee608ac7a14067876e3c247a5405b86ea0f3a01bc037033e3ec406b88f51e9605147af815d02be053c0a58eaf1e86016c07e806700520dd47d483cf08d226a2033cedd1d5e00b418482f702b6063c0c4819103fa3e1c22e880511061ff405240379dba067c7d880d711ea3d2c0a28f5f0612057417b815b0966057c9e78029031e06240c881fd1ee63e1c01b8067029e052c7578f43010e201444187fd01fa029637380a5056523d60cf8fb11dba3c147c382ad1f7e23d41d68fa891eb23a447a89049e970e7c1db93271f493c1678283bf076e3abc784c0471f493c162b588e91dba161c47ac02b0f6a1ee43c582c111ea021c75749058ace163247ac04700863e943b08f4291d314fc2a08fa500a63dca45fc05300a23dcc90f8f42833f3b740ae815f033e22fc01483751f4a1c7c7d683e51f5a12cc255850b0a0a272a468c6290d59233e0c88f8700d615dc0ae873f249e036c1ce8f5f08be04ec14b9314917f3b740c782f7061207f40ad8841910602ac40246ff82ba057c984419f81ae17c40cf86fe8edb1ad4711419f81ae067c3b6476f8a4a171a3b6cfa5008a010c7a182f7061207f476e815b095612e422284550be23eb41f2876f01562afa38fc5f101ad067e06b819f1db91bfe7d68eaf01da3b720cfc0471d5e17c40768fac81af1bfc38f8fb51dba1db47d280471d5e035c1d78fa881af011c75780531ee600ac06b819e8edb1c7c76e8fb50dfe00ac2a2884103c63dcc022804f1d5e3d0c1dc913f0eda1bb404348418e3e3b747da82f70612080c420476f9ee6010c7a1876f04e2053c7d1476f85ee0c14782471f8e3e3bf407092d51e691c7e37f82f70612080c25584b90e3e22fc3b788d1008e0114021845511ea241441388cf078e3f5c4748fcc920b07841f68ca71e12038496a8f0c91eb12e4255804700861154022876f03c224141f68ca71e1223d47a54f0982b6299417b830502123c166358f01829e0a2a482c047104e233c7e688e90bd63f5a474c5470ad20eb447448f587463262474c5d5033d234637f871f117e0bdc18482030ede4b540708ea4919f03bc7e9476f80563a84023804500863b9c97a8ed71da21dbc77a85eb27c63b4477384ab097211542228ca68edf08a4391876b0edd22fe07593d281bb3ca47c7822f01b9209e4138053008e3aaa413ceb5008a3dd238fc30905fe1c7c96a82388e3f209c38f815f01c222fc0698ea4917f03ac413c2f70612080c37f8827117e4bd417b83090406233a38fc2f70612080c37f8827117e4bd438f88cf91ae3b341078bac8e3f1bfc02382f70612080c41388bf25ea057c467819f0e3e1f047bf80e101a63c8a467c04702be3dd41f68c57041e034c78948bfa5ea3c0445f8ec5008e21047ef48bf81d63c02420c3ed1769209e37f8045104e3c040758ec4904f057c0ae84770dfe011417b830904064f540af81e1104e0fb462b884101ba3e6a420cc5709660bfc0d785830d8632c42e88ca4904f03ac75a480ba40e021a37fc2f70612080c482882705ee0c24101815d09660bfc255815f11a24bd44678841046a0644014880b117e3c0437f8ef525e24b9c47a88ef0d6a1a8c78488e90cfe3c1245fc15b27b1202e97a815b101602b477e4841a5ea057c45f88412022083c0698f34908322fc0af80dd02ba057c7cd819100520dd442052f5a5ea4f5c77e52f583ba07847c24f9ba5ea083c1058f9aa5eb12ec25984ab09723c541068f3891af057c06e48d185ee0c241018fb511a23b72413c2f70612080c46b8fb51dba209c468cf7303c605740af88cf07da4f747d248279dba3ed417b8309040605740ad815f031e11dc0148fa507da23440558826920b05740af93de91af4e4417b830904064bd40ae815f11ae077c0f08ed7031e00a40f08ed906120bfc96a82331d9a4f9410585b512094f9676c830905ee0bfc25582331d9a082c973891ea7bf06ac0c785210051235e17b830904064bd49c893df25aa235a467c15d02be233c4688028a7c74f8c1f483e31dcd4f8e77783ed1fa5235e184815d05fe057c11988bf108200a4469883f27c6233a420c8d711a221049f1c0d11e460fb476653df85ee0c24101815d02be4f761ba888300514e4617b8309040605740af8efd272200a40c78f8503ba220a9edc0ad119d4e4617b830904064bd47cb8efd02be0dd47ed8fed007215dc03593db1f0a07742a6922d27221c6a9edc52103554e4639f9339036a4e4479a52f582ba057c0c880290a424bd477e93db03563e129edc15b03ba4f6a97ac37525ea077c2a388d127ba3b9c775803f27be3bd42b483a527c3175411453df86ea077c46893dd1dce0f8c2f58eeea7bb056c0ef93d8a5eb14840ad92f503c24f6e46893d9815a202a97ac1ab1dad1bfe77e8f0125ea3c0477e853b05ee0c241018edd02ba0bfc0af8ed9046a083445f81df1dae11dc7738eeb00d60e9437f48bf82ba057c45f88bd00514bd62b2853b02ba057c0c8802906ea3b9c77583a50b161ecc92792f4a7af077c76b53d5808a3a849e9c15f01ca) (ReplayFast.packedGroup 6 0x340258ea880fb4b9c31c403581323fec01a900502b6057c2fb80b9005d00d60c7802d1fb6002c0ae84b3095612e40af80351d823fb4043901508a6110c03e8081027e00a47b593cf0e3d01f60168fdb1fda15a403e40879fda15a40168fdb235a01f68d28f52806b00b403c8585079e002a016c7e701323fec00583c31d8200d47c2815f02ba11dc0168fed00be0f048028569073e01fc372924f01b63dac03983aa806b02647fd800b07863b0401683c1200a15043e68fec80170244043800b1e6a01b406b400b810e02440058f6b00de035a005c00b010e03147ed807d104e3b0477e80351195002e04884811d823fb41b787791f2e06340628fdb00ae209c77e8089029e05247e48f5308d20a6c00547e7904e3bf23bcc087012201c406bcfed075e3b02043c0910fce035c76080c51fb602447cb87791e6a01cc4138fed1ed6021c77e477981ae3b04240c0c51fb6209c06f8efc81af024402b84b3097201b4038806f1e6a3e5c7f68f6b08f615dc23480db16e21de406491ca818b035c04884811d8201b4038806f1e6a3e5c7f68f6b0aee11a406d8771018a232e0a48f52890312047cb80d701221f9e03b8f6b1fda12cc25c846908f63052240c03301ae024402b88cb1f9201fc37386e505821e2c39f924f0f723fb49ce848123ca405480c90050af6182c33f87e69197035c1bd84ab0972052c7a98455103b111460940d787463fb2048c0d7200a20747ed83b701223bf496a8f351196037c76048cb919620747ed84ab01223bf418482f702b612e4021804508aa3d4c1028445156e386c0588c9c91974b5479a80911dfa037c0428ec0903b024477e80d7200a0c240ae82f702b6057c1ba8477040a3aac0148fed075a207405588ca9d93203405588bc9d57011c76080911d533bf496a83ab81be3cd2048cfed01ae40141d588271fb6056c0af80b9008201247608f5300be0242413c04d26450eae1d88ec100824c8a0fbc30905ee056c0af80b9017a012c0ff40d783ee02647fd80d71d823ed496a80e51e6907de04c85f71ff5035e39285f701ad026604c8f35104e3bf499180411d51026696a80751f2e3aac7da80991fda15dc03592d500da3b041d5901107fa07dc06c4eab9d56209c77e830905ee08fc0ff8eb382b602f2755c8271dfa012c9914ea981ce3b02753c3611801209e41380ed1d81209e07188271e693a868a081ad15370a0c22b4a5189ea05ea413c06d25a9202e25982ff25e11bfe37f880b01be038c75e480b9d42039c77746ff9d4a3b340768f2e860b0b6c1b540a185720a6c5e3409f8bce08e2033c65b08f100be40586ff005e03840728ea0805f1bfc01b809f1d423b3403a80731dd63b6476a802f1dc60ebc3a6402f80ce00bc0a58ed0813f1bfc40580eb1d4a202c07586ff006e3ae403a8ead0aee06341b780731d52015c006830905ee056c25984b908d211ec182814b1d4e03f401a8f770e521cb437c82b30eee027c050839d021629a41cf83a3087a080c94b8eb4860b202c07586ff1d5211a4756815b05fe0c1475982b905362a6c0568dac8dff202c01b806f00e201b441386ff08d2053c0a48a5101c23c7c78a93771e1929467718ed926ee3b4237fc6ff1dd5209e76a80e11e1d202e01b830909660bfc25c8edd10163c6c06f8eaf00de01c47af82331f5211ec234814f104d241659680cd1711209e7c38f5f05fe0c147d182b905362d3c0648cec901701b403a80731d5e3ea47c38f5f010f00b4033c469073100de06b8067010e117401b46ff81c23ca222ec559008e0f0c1c74037806e0c2417b845d031e07f444186ff03ba4b540c88ed905fe4f1c766820b110d1bfe0ad8805031e02ac76b445d85ee0c2403386ff008a07f422e8037104e010c015815b10163b447a381dd234e0edc5208723015a1dac89c480b897212ac0218455008a241440583b7088a020c609490585ee056c1828bb9148204247808bae904f010c022807902b612ac25c88271dae3cfc22a844511af2ee40558a508dff05740af86ff00511c7e23489f68dff20f40ad8807112e4b5444c80ad01963b3222ec6ff08ba021a37fc71f1dea00dc48292d50e3e402401b830905fe08e4798820f0e3e402477a8067006e0c2417b88d7035e3cc47f486ff081601140fe8f8303ba3162482c30905fe08d446b80e11e611c7e38f808691eb15a49ac480b90163b9a467c2d90272198c15e4087810e00dc96a88cf01d23b32467c8cf010d1ff618482ff0ff9202e0ee8f74810f3bbc01b80e125aa3cba033c03700ce202c0438ebc9017202c75088cf81de00da45fc61d0c25202e01b808700cf019c01b871f1dea03ac75f47fd846a235a22ec5e701ad0a061dc83af1f99019e03383bf00ce0eb475c419fa5aa3c4a043c0f101d63bba033c03702ba057c03380871d423ad423b8eab234e1c740cf422b805a202a043c03727a645b4016808680cf019c01b40a580be0e72033c53f02ba056c052858d234a1ed43dc878b0e3a0b040338ea11d4e00e4140838726e63aac21e8ec9009e0a24091419f8f6a163a052c5690b1e1ee41608eb900cf00cc04393d2806f035c76e819f1f6200dc7d180671d5e00b41df80870dce0b043c5871d0f7202941ba8fa51f5206262b4921a814b02947d2853f26e6479490d89051f7a3e1c2b185651f7e155c30581912416)))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c3f4870f0f023e3c6168f010dce1a3c3178ff1138e3fb2780c4cf0b6a3c027dec24d047e100c32c85e126d2138425984af267e3de40e0835b1f7e167434d86e70d1e18543178fdf19563ef419792cd1fda3fc62fa8fe89fdb272c7c285ad0a6d3ef67de8fe99f4a0e4c1e44fbd882e2dfc7218fbd1586032c3d84fdf8d222b6c6638b19196a3e3c65f81570e3210b438d41d1880619642f0933f0b3a0d6c2fd8fdb0d1e18bc2e381d11f2d3f6e20186590bc24cfc1ad8fd783923e5a7e9c33f06822cba7c7cc81198e3e3c58c4f8586060bd41848f849f9b09843094fc9851a0a3c02781aa9f7f098431082ae9f7b133c2698ac28383196c0e04fb9a25a0d2c9824fb58486071c19084cf0b6a02bc77e87370eae3ed2150c215054205d27dac3f51be53ec6387817a9f5b3e6c5f24fa98dee3b42784c66d1e113e961e4804707a13e8e1238bbc9f370b7c6224f97846a01d411c4f8f825205e27c3c35b0d3619b43338f85a59a47c41864f839b72032c5a84f7986820cf45a84f779a7a333472d81c71df93dd6122824718bd3dae19f8f6a9dc70d04771407580ea4c027b9c59d0c013dae19e8cee9ebf0d6c9764f5386ea0f227a5c0c902f53936094817495ab2b542038e4c9e8f147c28d86789e872f4c616912d16053cfe3ac870f1e6d3ce618692cd039a14da13ec32d04f93cde69e8e75225a2e8279acc25080e2952321c64318593cbe95883629e3f01341c94f1b848a2f4a78ac07126193c4e06584f302f509f60ff827d0619048609081729e13199c29b4f05819a107407c4f01815e0fd620e83f49dfb16d47604eef89de05ea773c34102f53b8e065817a9dbb178412685fa9db307342d6472180961c8276bc12909de05e276ac11f08b13b4626993929d8b195c33085369d8302bc0f34ebf8eae1cda75ec59d0d193ace2ed85df0a6d1cbe1a391f487430d2c39740cf8742033a38fc3530e3d3abe2b5937c9d5b0c7c89e43df875e4e5a1dac3a307bd04c61da81309d570edc9dd4ea98aba0e2a752c56526f93a7e1ac93349d3b106c9e147c7865e483a34ac0690f8d04be01e812e8c13018c99c41598d2a1822047c159011d23a618f88e88d2f0cc434b454d8646153264ec03f22710406035810097eb0ee49ce4b71807a44ba56dc321256d035e2ae80d68ef7014c3bd4ab786564d22485c4df2719186e1e2861a91d313449e848cb89a21c149e848278f5a476c0fe47fd89f20d6435f47e78626091c1b147a7899a4e4a203c4d1080d1de631884568e4705ec2d180f88e3f093c964836a8e370f5426484a08dcf128c256863124dd1a5e31586aa8a9b134c0b44501954a02b46e944bb8cb61a22240c35517f911de08d8172880f02b40b4440386b6178435e43c189e61afc35d833b0b9247dc0bd43ab8cb24eb214cc2ed067a0a641b14241867a09040e3836305de0a6614c8214845300cc29f87cc83eb0d6c06c41b189e64be40bb419f8d2a1a5c95a40d780a2466a04fc583260102662a081f522fd02465ea82451811016682e81b48083216c06589a0805700ac02080591d7a3abc06b80e91d49016600580d706120bfc04f800b0be201640c880990056010406b8ea51d5e00bc75f80911d8a083c75c815d02be0eb4205890b1a0e00a402683ce80b300ac02080d71d4a002c75680631d72016475f83ad0f4e179c7624099813200ba06bc02f0132035a020c02f26460034020803682a700fc2a6922c80b317c4005402b8056016206ec075263d031600e9316817f0f04993402b817e003401b802b001617c47d680e7263e3c6a05fc00d00560c2417f80bf0afa031406e8239035d037600680d7a63e00da062c02b0bca002a05fc0bf001600ac2f2800d0ffa039478a40bf8056002c2f8800d006e0134140800b005617940d8800d0ffa03947948f2f07b23cda015c02b077e02fa015c02b017f00bc7d89323001a039498f8f30813300349914059a64600ba015c02f013202fc02c802b264501660ad815f01723acc025800d03ae016438e822901ca067a02cd3a302be017c02e805901b902fe7d4805f0016056c0af80bf02b6057c05c85691d3e02740a9815b009a012c4748fa51ee602f40eb82290e361c8c927876b07360e741c283d509d610748ba4099805e02647d48fb900be4c8c01585691d3e02740a9815b009a012c4748fa51ee6140405e81d704521c6c391924f0ed60e6c1ce8407080645d204cc4bb096612ac25c80e501e2031406b8f3901324c8a06bc56902b6035c99180bd0056013402581d71eea15049f040d78ad2017c04e815300664d9c3da87b30f16493c1cd839d080e100c9919175001a4c7c74e40c582b63fc49918827017a00ac0258fcd03ae3de49b38adb045102fe01580311ee607e405f4099801a4b52048c5e7001501f6025807c810f014c016407d8ab607e40d540438792021201ac21308164eac594402d83e64c62005c00b01323fec03e8ec11fda0f1c802802d1fb600d47c2854d073e4cb400580991ff601f47608fed078e40140168fdb006a3e142a6803f073e05740ad8387025e10f47a98043024609a45fa407d9fda017c0168fdb006a3e1401f800b073e01fc0058079005a0f3c7f68fdb006a3e142a6803f073e0bdc25586e70dca1e2c927939d070e4bbc80a843d20321544305867f00f900d601a80451d82) (ReplayFast.packedGroup 6 0x459612e82b8a27b192c60382db227945463f686a4a28302e40fe513d8c96301c89e832d06d5410682090a901da453a071d0412056038c836513f8c720a3289ec25120b944e621d84bca25f153495280f2a253050c15e505d8c96301a80cc25d0cba0aea80ac5c925e14046128836a8a2301c428847d3847208cc2c086d780e24c02325c35d0125048626e81208c8f191c32586d68c331f4c30c500986c61d643878f131ce9401658c81f918bd3fee203939319553b060e38ec09fe34e7c0fc4fed8c62047c1484fdf8c8a172435b4fdb8b3a0f42049cc45030e024c7dfc62b12153eb66228f878b861a5a049c093188d3d2e78985191a453cfe7898f3781960902793c5c32541127638780c9054212740bd4e85a73e101a726d2c30da132869cf8f1295c7041c08f816702c613340558cbe8e0b0cf43828406953b02b495347c785fa081239ec315080d024e7cd809283831c3c0d9c3411e25024e3638092821b04dc23f4093830e1cf404986a104d207040868119065e06cc71e8cd1174a39e420f834101963c4c38887150efe1bd454e8173013a091c07b41b38bc209743e3832f02320a2c2af81b3002a06aa086c0930e7a061c3508269038204640864a9d89ba397c74285b5015e0446211837d07e504361978c491f4617849b484a302e602745818c2d1ef2032c78987150dea03dc20f8c1680070444001810c8fc707940cb829084232ef452a8c17042230b239ec0930d8e1cf2373c24d03921b9a39ec24d18923f6c62246e786b6178437384028b9b0cb40d2862f05190a860ab870f0e720a843a742998c8629420fcc4f51e9507566688ed115cd024e04986a1268507460368084838b28e40648a80812707140e881f904ba0d642ec869b030e056c19781190f8e0c34966828b012607542af817300463c249a041f983a23dac32181f918be2cbc69184f302f61c443bf8f011a2d07e60e281d11fda03643218f6b1eea172435082690d6607040c381190b9a2b8c0fc845f0d1a1a242f285ed0bd618c47549129229645448a785450766066a0fcc0d90c863dd418b81f906c62a7414c829d0efa086c3f1873d0e2e1462571c6430c8a196c0fc8a9c8b9b36e45a88c81038e3ee2108c41f258107460e2818702b604640e841ed8c420a3a0e8c32d0bba176462281d104220bec145828f031e18840f64211865a1a6c9668fbf03db22ac29b41d1834a18bc14841c583a24cfc0f6835904ba2b8c08c832f0516065c0ad869b061a07145718f75062e4bc46668f3709461c440b98733264107e63ac875b0e1e1dfc28c87e283db074499f86a103d9074632186a104d21acc0e081f91eea3dac18b818703a233bc64081c704221c444e342118e663bf46d741d182320cbc7ba8f6b0422173435e86bb05f6128c270828b02e6065c04e81d11a1a2cbc691817b083e0906962871483a30c5c34881d10e221c5438b877f0dea1cec3f180f702ae0904650841f196907460bd81d116e62e2c0e3841f03ca03dc370c6e10e6d17361088f6b0eb21c3c2e68b2f02f6138435d45cd8eb61dfc3ac870f0d761f8c27d851884233dac32285cd1fda196c7268d0d165e34d409484ef02ea1c5438986df0dba08446914e4d8cb6191454ecf75062e1a4406c82990efa1f8c0ab85190e2a1c4c38b873b0dbe1b741208ca1198e4bf465a8129042308441ca849f08e51f8e58c8b8b1e022dfa14cc3170d221c3c39c851905322c643f181c71e4e1d3a2e6cf6b0eb21c3c79f865b0b9a2cbc7268d348b9b3cfc32d85cd0eb11f8e5b98b8b072a2e6a2d9cb191da228e2177cc5f1da22a0212cca9d1901084620f8395081d07e610886a104d21acc0e086bd0d760bec2518187065a04640b9828b03f207c421585fe84233c6c3218c450cb6191435082690d6607045e98f6b0b9a1d645fb83170d2216cc5818c3d0e2a1c4c38b815702521cec3a3825905320bbc1088c3d182e0364616839522c9173638785b3960614667718c3c87f710c49a342a585da084415242ab869605ea154c0cd1be5096610a82ed055106ce12e815b065e04643e3828b0abe3e1c0d582ab00961f8a047c0cd068a071c12183210d22055426980ab0f623b4438187090e721d3c37a8735042a086412c825b01e6079c0f28571036617341fd85b30062023c28c4ee381920d2c77746b9980e07067d68be51892070477186b89e874e0c78cc7350e111ae618b86910c861ae47ba80d904a62f4c78c8f43177a3f7c5fb4fed8c860c5c3488ccd1a7a371c5d08f3702ae3f7e38a870f0e2e1cec3ac82408d731a6c1968c450b3a1a3434786590ca618bc0c3815b023222ac7ef85d90d724b3429b4fdf82b60cb434d8fdf259a4bc494e8537095e3b627efc32d05f60bf4145818f253a14dc2fd85ad03e2129c0b94fbd8e1e3d0a54eced115391e0e0d193248ebf1e0c3af4f77883a03da771cfbd1dc63dd418b8f370e221ccc7bb4fbd9dc607b60c3832d06b2097434d815b02321f1c186828b034a07b40b984dd0c72149c33382bb057a3ea603b81ae95c73cdc6668ae31f521c427c7c639051d3e0e39c87029dc7167432e868c938f2d446dc84f316a23e0c0bd47e3894605ca373d2d30b063e5a0e0c1c11889074658c8ee3196907066248fad17ca07447de824d080619642f0936909c212bc99f8f7903820d6c7df859d0d36)) (q (ReplayFast.packedGroup 6 0x35060e492cb1a5b07fc68bc04b19df15540d642e98e1e229210dd39f1149085e10d82e9042d1f2e09c87ca996b17cc3464c5f8afa01d25a8c62d0d1d2cbe18d84cd0212059a573c3471dad1bee02986fa854f04a427782a724b205e2572cd8b0d8e355a3a2c74504f52b8e316853684b3134c19182590a992b5610181ff00963dea566c021002602e2024c04b00920a2a557d39f11d12a0687e907901be455a535c62b03a92946870829b219128e600b800d0175284e0118015016d271e27a834f02f125fe9cf87a6914b0d3c52847e3867a0d8a047c08f20b9192e2aa85510521023e325824f011d192e82e82db0c951cc62c18678846b26043638a1281bb08e406e82348d7303549e346678c9a1ada03bc2a900ee08ca325d05d011e190e19292fa8b670d1c78942a9847208cc14cc5812601065e19886d88127024c74a40e381c6410406f80e721e1024e14c8e96811f3e6c0cb80930552023c95085af0f42065c79a8cff192237f46f384c9015e2d8c6f9912d26a60fd2154c19701260aa228cc359257d1276145855f051d0bbe20e84231c4d0aa60cb8e0f1e6a324467f8fb51bcd0a861a680cd0ba213c420e83d50dc50a663638e0c823b3dd408e8cfe8513333c3638cd083cf0a342ad8fc8838b1fdc35b41ab838e0a62079c5a301e5065e0bf808f811e295208ec24504863242047c11d032e023c19881ab0f421aac2d781c51149065e047833103561e8435586ad0b5e128c08e81c5032e08442f4879a838b0c7c0558243038e2b540d7cf1903cd065e08e81ab011e0cc435684bf0d5616bc79a8cd1069a065c3889004832f3cd465580ad0efe0fd465a411d8356023c19886ad097e1aac2d787a11e6a317c68b80ab15aa1c243c083f51a45023e0478643011e2b9479a8a6b06422a040e38243023a2b9c1aa8a39038a14643988efd158504760478a81069a3cd453581c7048628e40fc87150e760a84566408f8c9605540d58f35023a383c67f8c910d220c8476880ab0486071c38187090e6a07940cb8291035e0a341788e0d1da21c0c39c81c70486260c4bf813d1be6023c1508d9b1c22095632e82bc835f095412e874f068a366a08ec32503560474108823f035e199c0e38fbd055106be0d58f351a7e317c17781af165e1c0c12e8e9f0e1e12741748f4a83ab1674347411d864a0a2408e81d4855302ac18f8f350e061cc457187e283ab06ac79a82c905520c7c12181c7093a095412e81d4893b02ac18f8f35051a0a3c0cb85b315c50aa679a8ccc823b0a2419281ab1e6a482c08e82c904aa0974154831f038e075635c8e9903aa2e9424e87028d730c7c0aa86930e9e1c0c7688c4685530b2466792ff19a2401419187110dee3fea08ec28d051e0474232868e835706ac154864381262aba154c6430c6e06ac35c88a5063e02ac12181c715aa1c2439a81e70b5e024c19892e7097e090c6f382a90f6210746f948a59e6a024c64846b9812633fa321c1ab1e6a09a40498e0f19fe32442698ed104861c0c39c86430d72376415487b1083e37ca321cc9119fe090c0e38df305430d34066936085330c8456d933d1df906ae0d586371e6a229414c82a116a114661a5870f0e7205ec10c84e120290a86121864301b202f41508a3917262e2c5bf84cd083a1ec2150c24305422b34561912d083a02bc12042a18696055c0e38243063e02ac56a8ecf0e060a843a7870f138e095474f851896a3229414c863714aa0b2456a87030e1e2c0c0fc8c48893b1c3c24e81f91b952b5618f87a715a90a664528637064a2a0469680ab0f4e1c2437a829906aa0dac11f86431a463ddc68b429995021e9c381870f165e35041a78298914b3cd43158ccc8cdb160c33a46679e6a2ef22d9cf1903c90966386915084230d541b541ab8b6606ac192825904ba0a2c08f83511e6a482c0a4813d0c860af4333865d0c7215742a883cf042116ce79a82890592311c5de8a5518922c0c7f88ed085930d2c1a68ba485133cd4452427f8aae15442fc41af9a7e33bc59782ef1a460d1c65041ab9e6a157c14481ab001e0034025926f002a09fc3bd818f01a609642d9864305922d440d785810cda1af25a8c2bb0cce3c2431c85d90f3612b4454c4a308a916ce12c855f1e6a06ac007800d01a60a24025926f04fe1dec0cb920b114a16cc1648c448e9312dc254845485930d7416481af0d16198434642c9852e09a415d867f059245648958eab22a50b2616487490f1622a45de80ab14a922a685190b30ec242b2452cd41165e0d3c8b642599e6a190c5e988a51b9209645a88db90e060d2c2798fb0914b311c45288a9177a29540478c2ca52f1c0c1a6870f03f116ce0e280c9174616cc58c83230e1202ac0e3873503c908461088c46a4df034c1b2920b177a2954321920f815642a28b6cd3f1a822cbc8b682eea4172f4c1218bbca40f10748fac0cd01ed47c695280faa3af0d1c39151cb860609fc0ff4f1b9e36301a8d3d1d706d540461a9824b06d53eb61aa90108c6b0cb431a85c50d553cd67d68f34a337170c2fd4165815a059204fc47f00e2027a89ec323080d3cd679a864b227a0d4c6034f358c9644f479a8355180d3cd679a905ca2ff0c8c95c51758b261a328b6c7030e1e0a62310c4370caa18847e64f35a27a0cec6238bd3160631240fc87110dee05fc52a83231e69) (ReplayFast.packedGroup 6 0x179c2f7842900620b0487990e121ea0efc2e490ef0ad6017475787b30e7e489492787b50a7601640c6841706de4b8498984eb068a1efc29d80cd1192071c10c86e30e76127c1ea83d70b6e1ebc351825b0c920562160c0310bce10a41d883af058202f41148bb304861ba487490e303be1eb486a46e982021cfc3d987aa858310a42f385eb017a0ec41d7805f0062446c8738bb30486077c08090dd0e5a1eb416086e922090ec605e85eb26660ec29b1c55d28654cce1df910c876300c405e85eb0bce443c07290e5221a42bc02e853b044e0162018c0bd0bde00c487780e503f642ba018c4290bde179c2f580bd266615a41d8936321ea14ec2c587b9058208a401890ed0f5a435a9b1c4290bde179c2f580bd26660ec42b4805f06de105c2e480e526c614ec2c587b3249e4d7c05288c903be07ec85382290f5a42b29b1c1fb21692326275858b0f66232464c8a63033e0f54268901502aa1e2437b877f0ea205941f8842d26c54cce87980e503f642ca8a1c2dd260d1bae33f933280b315ac02c41c589ea0d3489685d10e2e071236cc33109ae1b62124c06b041a450c3758248a87b07c43bd53138aee4c4a935c0c124d6462613c9188a87741a41d1906aa87313dc906543789aa4e842295417a82e1c92a1ac32528160daa8d3c327234d15b619586aa83d315b40f4543389aa4acaa18c2e103a950be8bf942da73e05e2a15c25d05a21e52a14c35b0d79509e2cb83c8a84b03448fb519b8636059a80cc2d320310bbe21282ee87bf09448cd416589a20592018c03107bd3a0618a8e808b8b0cd42e2515389ce454aa11c309005616bc17b820288df0d3c2374651824a1942465c31f11952afe5608485157d50861a1833f067a33caa03c31f02d13fb617882bc9d030c7ca034e399d0238e42428e329d0312242458e8084bf097c4d48485134927de16f8fec84bf122424589f68227044c12f541f89ce13a42718b9ea83b15741c942ab81920aaaa0dc0e301ca03840749032a83303c40779022a82f005c00680b69c1334c42428d389c0338042428e08a82b12145af41d383a616b2a09c4b5094e115aa08c243192d503e122824718c950366ef848b1c05502e17d82f10519007e00f801101751e0e19681ff0f06080aa04c4df0d61501e1918c9482430cbc09051ef8172068c8f78048886b10d409d5405898e1ec2a01c31502d14f769ee8af684bf10e412f4c57848a315aa00c13922c94ffe3d6838b089a157414853758aae4dd42e353fd8aa2155414643918aa60e429fdc64d1c0d4fe626384c309822afa9fbcb95090a2e72816d02d20ce03bc83c51cb865a472a9fac883048e223a744ce93090a3a22514c0ad14514fce1238245117925e657389788a1f148c29885c684bf097c287476f8a361dba9f8c4c5098e130c56353ef85f64baa9f6c4251ba53ce61968f3895b3131426384c115b14fae6cf8ae71c114fa62ac838a9e3f156478f429385f60bc414953e7806e12f29f2c31506260c5c53753e3808a02129f0c0af015628c20e8c04503a14f3e2ae8638961f4f3c58753df86060bd414953c3a786381a528ca5121d54f761238aeea7b302b453053d5848633f29ddd3bb27a94f5e26284c31bd52c3e587824316454f565e4824317614f4e293851b0c7144fe0c78195227d01ce039806d02a14f4657b824515e144fe29a8523227d4f3e123824516154f1e26284c3098239429e1c4851bfd3e3e24e8f8ea777091c1228baca24716d419091228cf314cc2948678a75b2cbc9cf8ae6a7570064006812295c7187c57153a38a66148431f426d89b609b29cec34306822e929cbc4db17de1ab29c8c257257d4e361638ed70b6539360ad8e4c84cf0a1c1334e4d89be393204bc0970569031693780c50a6d4df65fb8be5058e301a895d12b1b114dce26e8454a6d3003c00680d4818b031401180d28b8b17149b0c6270d554d661398271230d4d2616a836a84cf183c133533d8c8a4ce612b82a7868e0a9a95cc4f1019a4ae299ac4db25cd4cb626d845284d7155c32041eb8c621e520b5c15504d607ac0b5532586a6092c8025321829e0f3a98cc14f0d19199e1a48666a62f032439141f9869a07e2986d2f720294c26195904186a241023a2c2570e894c1619588d084f70c4413d52ff8c8a1a1a97ec65525f710dc23c52f5a0de0eb483552d58c2a1a1a964c6550cbe4a72962cb7f1632071c12182a117154afe0e383190da94ae62e89014a56f05240b944fd89fa12f2742ce851e254ac61638f2e8d73008400d86b88e8b0c6c3a28b2ea4df008400d80d2a3630d148d846118c2210e4133500585c20daa706c5c315aa1aaa6e3ce0d200a371a92cc2650575482e3638ba2a2db1a34103c2070d1d454e27684f11cdd199e2768666a2a316bc30a86a4a2570b1c6e4505d8cc61a3211ac235141d2b965728d88a0830b5c1b548d189b6234280ac3d5083a10423a2c1090e8940161638d869daf1c3c76b4ff19fe21ada7fdc2f501b93fc62e4823c9f93182c33a4fbd89a20fd27dac5af26753ec619586ac9f37189c3544f778c521a3a136c6290d5107ae138826d03d60792135c31904d53dd630593b90ce93d2e13781e49e6b4ac45734ed78eb21f9a767c5c90bf53a7e1638dca8e9f0cfc3f342ed867a1f9a0ecc1d90e9d09ae38187090e9e1cd4176826b03c9))) (q (q (ReplayFast.packedGroup 6 0x3f8c2c687b30f6e493c36780db1ec608a42238f49027e0f3c75b82c325de029413482831fca117c7e081010596146c95442299fc612dc2548453006a0be41838c13079e04fc7a48147080a3f020cdc4b70952114c097856900de00d4114819b08e2304c1e7814d08121e943d991a5249e036c0a38f3c881315a4204447188861114765814d1eb1066e09782290ad200d40cd8443088a3b2c7ac813f24363dbc8c087b2833712dc254845300de066a204d1a51eb1066e3478c36825f01bc01a84b1095212dc7ec819b08a640342218c13079e04bc204813f08f63da42348c3488133f1c80682f9060e3d44202c28f04ea2f8a0cdc06f1fb200d48d687491ea21114609819b079d02862af80a087af157c8d682850e9219021d8c4430d4638ca0cdcfd91ea211140a18f6908d21c04286819a870f119c96d8004825f152401a814d1ea204bc3b49311028e3da4234919e84174d0c1054101a49e1cfc34f869d0d36224c60e85370b0615fc7c68fe125c2174408042c39836304c30b8bdc858314fc96c8b708417082c60642b786d60d845fe420f983a10a4624420b980e1b1460541b980d61ea20cec04f227501be0ce84b100de12dc32284790b3a119c61f419d80de167401a819d0d3a12c434d84b71fca15ec3ef82271f19067625b84a90aaa028422980350d3e1a74258869b031e06742bd87df0a6e067c1138f9e833f110c44e419d80de12dc25485550142114c0c790210886165434f869d13f614da050c69d0d3246b43a4863880df155401a869f0d3a063c02bc8930a6e164c60c4035873e00d43d681c2806b011401a8cef0df6015c0ce8fea80af00d437d804519de0e8c0ce8fd8806b0e7c01a87ad058100d6180838700da01bc038801d0d3e0c2c34e8307031e00d47968f911eca015c7f585550bee14dc1198fab0af6082c1618ff7054633a40658b2080af0e1c0378f6500e23e440368f2d06020c1c02b82c505360ae457a80cb17e500d61d6803480af0e7c25484b7033a067c393844f153500d61c3806d00de01c402b80a10bee3e547b4803504120adc2bb829b03721cac14a81490fe23d4201ac5ef1ed23e54799830109620c1c25b900b029e0ae423d803481430e1c180806d096201bc038830b060e12dc11983b1014215ec2bc82c30906053c1078fbb1e3a3e2401a8f60841f0c0418382c3041e3d747b68f110416102c5e7420f841e3c5c79083d71e75083e2028f8b1f423e74238829f041e33b2202c0351f96407c1ebc4710ca10286180830b04663ccc7d98f950416053c7b48f9506020c1c0508fc687630e1c00e869f0d3a063c03185370aaa0e8c7ec4387873e4f8a160c2c107660e8c7f342c19fa20ea47ea42b7829e3f1a12dc69d0d36160c33942278d3a1a6c339867508be0a5c10cd3512625081e1f683848387070c75b83af1fa1070e1d183b91d75067e1d68fc2833b0eb41db8fd082a73e4c0358fe680c71a7c34e818f06ea158429b405d8ad215ac7c840598a7e14f47f14031885217bc2f385eb017a00c402c911b21e640d488680632166054c86e81df00ba326c0658b1080bb02f488d90f321ba077c2a3805d21fe0d840ce83a3220a0e3c1c6855d09aa447c35486a304e63254a1a8c7680bb01740cec0470746441202ec05d274e439a02ed0f30aee1824394871d245a00ec02e4153a1e610a43d691050746056487390b30aee1824396877702864c4c23490d080c717ac02c80bd085200c481a910d0bde43cc2f3911b00da1644882806303be074486e406387462eca02ec14d2181016601880bd02a601641d6903080b300c405e8153206200c405e85e702a640dc29d805d0bd615a402c902300c6019481485810b0e1ecc927839d01b64e2c22f90272076070c15b85e10cee19f40a2934a80b300c405e85e702a640dc29d822700b207ec814405980d601620a9c0bd0bce06740a9806d0b22067c103910f21d2441c2b4853f0b1608643d942078a7602f40cf806d0b22081c2b5858b0f6a1ecc3c58219220204bc0a490bc84331cfc1138100840f43942b48218833f01b41034153833a10a405e803100ba179c0a9819f070e011c1c782c10a72443c874856904b50e1e1d683b722010b0629d83ad21ca15ac12dc58926b5067e1d690ae82a702f42148417033e150412d856b00c6162c85a87b503be1c740a9425b8a8243a487281df0ad217540a9419f8852067c87490b521be018c3d6853f220d067e29d825b21ca42bc031c063033d096e29d856904b6162c3d9924f0286036c852425b8ad214ec032819f04334de40a180db218d067e1058058833b10a405e803100ba179c0fd81590432096c2b4819d21be14ec2c387b3249e036c0a190c4833b15a41b780bd082e062c2a0858b0f6a1ecc3db878b0e3a493c0cf931102a6077c77d90b500ca4d7c1ce84050812067401f838722de32720cec4ff220e011c1c6843d0929054e64c8a6319360674916815307aa134418d803b22fa0fc212dc159221e43640ef8bb2843301c4103c3ad076e1644880415980e24f8a02ec5ef205643bc1d685ef21de17ac2f390f50a76017487081fb215201940ac85810ad2161c3d9924f073a4e2c22f90f903861eec15b85e1040e19da0acc56902b1017602e90ef0ad6161c3d9924f01b6050c8644159a1924de406d405d875a43ba018c0bd0bd6) (ReplayFast.packedGroup 6 0x1747f783e3007a00cc01a8545070a1d8c39f855506da1a7c34e818f0f9e119400a85370af615f40508ff71f223fd498d82851f8500f602b802d006a1a7c185869d05f2063c02185551fa23aec081803d00ba3fbc10183e300ca3fcc02780590201019634f869d0af2019429b405d805a3f442aa8057006a1a7c34e869b031e01f42f28eed1fe60f9403285370af616543b68ff6807b010c0168ebb0206075c7e8855500ae00d401e87211fde3bb42a283e3033e1d9c3e085b90bda3fca021c057082e00b475d8feb008a01bc776804300e20174097406f80de011402b841703e228e4021412f80ae00b40988fd082031004796406f805a015c7f5806f01b7105c301406f805a3f4402b803500fa00f47768fab269e1e2c3da80e11e5a01bc0fd93671fe501be02e813080af01bc01680571fd502862b185790af615f47f98ff71f221684303818d256901be0168fd101b601bc097802d006a12a425b80a11fe6163c3da878b0ec23d348d68ff508a6110c60982f906021a6434d85ef0201033e61c86c518750286050853b005a00d475d80cf0f161ed42c3856700ba1eec7fb412f81b6161403780a1005a00d403c812f029a3fd42548699096e0f3c22983b0825f00b47f980790b0a00d417c83011f860f3c2f782b71f550406214812e81b701bc06d8100829b1a7434c83d68203028429d802d006a3f447d58ea50f6a1e2c3e8819f0ec23bb47a681f1235a069c7fa82690886150a06dc06f014216142d7823f1d9d033e0168fd1006a113c7fa8b71029a3d32050c02d1fa23fbc03e8eed0bea3eac0508ebb0ab601140d682f906021a6434d80e11e5a07442148305041502862f88feb006a02849b385e71fe5028603e8eed006a08aa037c02d1fcd01964cd859d13a10166036931e809f38644de8282807b1a7c34c855b03e6171a016c06f006a00f47ea80a11e9246b402b8fd90ad201640168ee90b161ecc927804f26ca3c92027c06507fe4d7a016c03d01423d248d68fe3009e01bc7ea8699019e3e9c0168fdd07d2089a067c03d00de03bc7ea40a180de00f47ea869f0d3202847ee807d0ab6171c77481f301de3e9a050c10700de00f47ea80350d3e1a7434c869b031e16bc02b8fd90ad214ec2c587b3019e224c60d8c0f0b6a0fa45d98ee903e217f406d8101261e3f940508f8c81b700d42548699096e157c0d2845b05863f8a067c05703710286927873f06de063498a93130c92193495a8c4f0b6230aa02bc035031e155402b403d806a1a7c34e818f014200f42aa80cf07c6066c60740cf807a155405080cf020e01bc01a818f01b61d2434e86990c72190433f8269200611141c340db820e1a7c34e84a9096e116c800820708922274141403d8142033c01e810700de00d425484b701b6157c22d81890ad205c4160900082e305c496b88f483133fe480683e308923082097c36b0415036e05085af019e00f403780350c061c8406d8ff907c60f2460740db8a8a15a42c587b50f1605c40cf8ef08143033c0378035031e02847fe855b00ae3fe42b491f880af1a7c34e80570b3a165445785368143033c083806f006a1a7c34e818f0e92036c2af80a1088a304c44e812e81b7033c083874900de00d406d85850792207206dc0cf020e1d24037803501b608a42248c13113a0f240c4869f0d3a063c03e855b05063be206dc3e51842112480b81b70bca4032067c4a9096e036c8d68453019d0a0e2ca85368453405c03e8f06844f1a8c614419b912e066a103c6991f01033e06780db00de46b480080350886304c61b81b58b3a0f220cfc039040d033e06d91ad009e0be418081b507c60f9406791c7031201f40168ee51dc21794781836b07fa3a9a0c4c555006a1a7c34e818f202e3bfc3908fb7033e14dc2be85791f320f6480940cf87ca0f8c01a81b918260dfc1c08149044e3be4751805f019e0622113c07d200e1f3476141b980de0f220dbd01d07fa307a0dac06f112e00d4607869f0d3a063c1e48555033714dc2cb8c2681b701bc01a8f4f0336303c3a480db18420f2c221844f1eb1066e1f183e51eaa01f476940db80de00d417c8699060e063c3a480db0abe155424e8f5907920b0a06dc69f0d3a12c425b80db08f23d6c23388a3182a30fc097d4270a6d036e097846901b63cf42bb87e11e8104be3a4869f0d3a12c425b812f08f61f847a0819b26263d443bb87b923c9066e34f869d0af614dc113889d0cfe110c7ac412f9146305429b857b0791036e34e869b08be11a479e87e11e8201ac06d839b26ae1ddc14b87b90cfa47942bd8f5081b73d3c34f869d0d360ff47ab857f0a6e19cc449859d1ea501be01a869d0d321a6c09785690336157c8d687490c8209a4142806f0a7e486c8d287b30f6e3d1439f924f0d9e036c79e81b91eb61f847a0806b036e06d498992e1052e082422f937b1eae17441078485187506e62b4836f0d3e1a74258869b096e191423381b908f2228c621889f072e3d049878f570b96191c165406f8336157c34e8699235a1d243208285025e15a401a869f096212dc0c78f491f8201bc23d8f6300d211a406d874d11461dd47c68537052a160c9cd829f1fc901be0cd855f235a063c01a806f1e92050c1e78eb700be4824372924f02024bbc7f2419b825e15a403780350d3a12a434c869b096e063c22980590336)) (q (ReplayFast.packedGroup 6 0x128c97885c9112e44f4113d0150f0e1c0a06dc17f0082010c4d684c505c2007401188210d8a26dc03289a91342138c06d8327119a0354509885b01964ed405590af0e0611a4387817681b72684108930710b608fc128890301a2089c466405983a201040218059135a258c49484c505c20c9406d88210d8a26dc1089143047e094448189a1119a0334113c4210f61036e02181d100b205fc4b1405983a201041ba837900b21b1406d8053124e26543ec806512ea12144be40db8082016436283750b3a0f2420b83cf00f20b84a18868d01b608c4983822900c6089c115423186520c94409422b82fe200a113c0c9044d08a60bf880e844f0b841a58723047e05fc1088a5a81b70b8411380db125e24d44268709015a032c37a80f4844f0c948a186311176018c10880650cba08fc1288227090a21b44aa891513c603348eb422790d2270c48883a111b9081e3188ed483a3010436588aa80c7138427384e909c6018a0dcc3592031054e3658a1a80a701044c280531036137c4c784dd12ea2624242897d00ca1b144ca40538086258c1ba89890b3a0f3c1e48079082e25a44b780ad00a6136c4c7913d0e121bd407a80cb10ad014e2518041130a0de44ba84850371010602980410b3a22ba029c1530082010c00a837706f2008c02985f70a0e17c40e8899b097a1a6417c830b000626cc0ff88cd017616d40578efe80a7010c02989a082a7010c4d080430a12014e0a9805283a3007400a9323006d059e1ea841d08dd04be12592e280830744021804100a706144b14041808601040218207044e0dd40298f231e523cc42b4853f02b6014c42d8341044e13fc41083151342208442d8f2906ea3c8c78982310e223c3437b813d02ce3c3c266870080a71424029812e844f007401180d480a7014c34c89b70d8e26ca103c04302a626820f8c4f708f1054e02181f1136e0d0c36389b313621b640a98929134a216c0f98181104107ce6508b2e83e3010c27c850b133612fc26b84d909aa0f544d992bd104226943488155136201944d484eb085a1d4c381840683df135c9c041d186ea10a41e441c389ee11ea0dcc97d028611ea0dbd24d23c6078c87741a78d8a263a0d2c353255d067e92583b72479067626b813189ee142a095c5890255010e021839f003a00540424043808604c41cf842a83370ebc1df83b924e506261d183ad2101054e314815282e31b1445d415386ea0de4996406589f60192098c3750386010c09883a3075e3ad4097414d876e422a098c04306ea070c0988eb9025d04c6021837503860a04097c37706f2142428384bc8087010c1ba812f20fa0ea483f412f87660e8c84440438772010a080c2d12801036e89e892e8143093436d4087864a450a03ec4410ea501be06588a480cb0de4033406386f221b4033888080bb02b48d04059811e24f2029c69b09f24b0a021c375077a0ebc938403d886222a490640359e3e035c0b940338c6e50aa016c455245e115a002c4d71f61000e0168003087a468a001c03d006600b4031803500063fe42bd857d0009000e01e8033005a018c01a80031ffe16042bf80059fce054c0029002800700cc01e80431f8a00b437d8269006a000c7d7858f0f6e1b3c1674003806600f402991ad1e9e00b437d82690ef6075c01a943d010e3bc47fe853b1d4a1ed43df86f90b7202b40014053806600f401a802d00c61bec17c8043060e0a3c2c285631fce1c047b3813f07a21eb2021c02d0df6158425484b7050a016201ec043005a1bec01e91a30d321a6c3188c45009f31343628c4a808700b421487ac807b00b42b084a9096e016401691a3005a1bec17c83070f2900ce01680650066017402785850df61a6c021803d00a619da01ec065007a00b40318661185d00f6016806300ca15fc0278585007a105c03780870c0101be7f783fd2025010e016806300ca197c20b804280cb00cc02e804f0b0a00b437d84b1096e07bc0328479187d010e25884a9184e142c617841b188900ce02e8043005a158425484b7089e00ca032c04300ca11a423381431ee101967fb846b02863d9202ed1a30059013e021802d0ac212a425b804f089e01660ce84572345013e021802d00b20f1401e9007010e3ecc7f580630df615841ba80350d3e1a7425884b71f8e013c7ca930f0b06402c807847907fa119c73881ef234501663d6802c809f0b341ec900f0afe402a021c03d005a010ca1e80871d8603b477f4043808600f40788fb700fa03b47704043807a3b0c758807d01de3a8a01ec5af007a036c01685af007a105c03185790bfd00f6021802d00c6158401a869f0d3a063c3d6943d007a0f142bc8ebb1d463b1c1f483fd009d014e318868e807b00b43bd824d082e468c3d6806306020c1c01e83d100a6160c8948f1480a7105c01685af00c6014c2bf85f880af11ec33b4053805a105c8d1803d287a1bec01a84b1095207bc285805307d23bb476d8f0b059a3b92029ce5b08423912021c417005a018c03c87ad0b2a0f4201ec02d0ac2014c25484b71d4100ce0ce8456805b00f403c8057082e00b401a8fd100660f340218fef00fa3bb41f28c0e808700b47e8803300ae105c01e8079079a00d41f18c0e806700f40168fd10066015c01a818f0aaa01747f7854507c60e143b387c10086075c2dc80651fe5010e0168fd100ae) (q (ReplayFast.packedGroup 6 0x13240b341f39d0a07cc4df45378a6e205474289488e5714ac0c88535047e4fcc1ab82370cfa179434647299e2627c2390c2f111a214d401286e50876135c17f86990a62008428391268e3b25e44a246e585e223441628191030a1b4438087030e1e1b92380c6e9058e2054597894e8dd3205c59789708dcb064416286d1030a0cec37182c71e2625aa371cf1312951b4609c87da8d9f06044088185124621241a086cf0d5f1abc38146cf8e7a24aa35ec3d522c51ac631492b2817f135c136862908b21a3c22b80bf27411abe3878f13126119e60ad8699066e4b322ebc2710bae487a339c4f926d9198636388b68ca313a427a84f31cf1192632c8653080a09b2323c2c7267119062dd864125e2128c25792e705ea16b2320c2f105fa4b9c25385ac8c77113c10f46378cd6150a304c2c70e8917f62f086c281c7038ca0d9419209203ac85845d5815e02b453845cb802e0aa22dcc18920f916de1c285790791005e00b800d017116c610387ad13ed163e34884cb0ea1089e11384068b1b13ac20f8395082515062a087028b1745c423491848b133c4c2108f368b0f09148fa458587aa107437a878101ea0fc403c837b079d159e09281748ac7154497445618a521afa0b3c15702cd156e33586650709152627482aa835f02ac0d793b48a8713ec35d45418e1e44b229fc4f909ae1afc29492f08a7b50948964539853e0a6c90e429da3720a748d745379296276c4ef886110524eb4498453381060204014452f8d5a128c25586bf259a0eaa294c57f25ce16941c345218cba1ff2286d22900121902254c59d0d0d0abe468826d05e60bc415786bd0bba1012110c65d044106c606583d5083a06c224ec4f70281120e0268f1f0726157435840958b4e02541ee4015802a3ce2238c015272d11be00a8ae288cb0054964445b802a3e12227c0151e110eae00a83aa8893005494e4447802a3aca220c0151d89102600a93ca880b00549df4401802a4ef21f4c01526390f6600a8bee873700543574387802a1b421c2c0150a6d00a600a802886ff13ec32d86ba86ef01140d6437588163042161c04707190b062b5876480af12c434d84b700ad0ab634e84a90d3212dc31d863d0aba115212fc57d0dad017e02f83af23b9071662c80cb1615069e001830b05f207f48ed81d080c715ec339405b8a3619ca021c32301624aaa020c30305ea0a2a00ece630d9237a200ac0411156007402088ab0736005402d837f06ee005400e8043034e0b0c160405b802a01040c3405389f21aea021c01d0709008e1ac92f0802b010c12883270046014c0bf85c3002a0dd416d91ef00c5005602980430b8605fc12883270a4200547c381ad2651014e0218251030a22ac12f805b05c2007402982ad144a1914362891f10f607144f74063837e0daa02dc043064e410402d852906a63f5a021c8af030a22ac021832b05c24c1c0318885107a225c1d08888808706144558043049e018c1c3404380b614bc29085c70bf6010c029859d13650ab60218ebd0559097e00e825e87af0d5435e4147828e11fa1d8caaf11490e1e02983d683a30c2c0e8405b80b60dde02088aa80b70e1c1d88377003a1b2402d8384870f0f641c3832b260e0b8445743d98762172436284e713ae27bc43d834f01964c3478943d7923e275c47783a110f50f361ea91f68763007445d4377803a0ddc448839b8d9222ea1c3c01d0a5e14a42f1438593121b2450f4377803a14bc29485e306ee179c99d84db065615b498382e105b64e8a1bbc01d06ed0de6170930686ef22ec36288b4855b26cc36289b6834f069c51286cb1329069e36481a684bf287c3628a1a84634d3435f41d1800607fa0d2c24102f5054e12581a481b70c941bb406585b2074200ec0db00ca228c00e80db00ca0d7427f81870462014c0a982c3090a27fa0a9c2c104bd036e15681532542170c19b84df002a008c05d81730232036a0a9c15300390a061ad828086eb0cd416685c3266a4e8a156c01d06ba001a0dac70f15cd016e1ba8043036a258a00ec891107a0074128824f11322224442912d0e221bdc9da817f100d007644c801d0046035400e82ad06ea05fc02188071112224c89687110dee4ed4442832704220b840a782d500b60f2c2f58378855b0d542f08403050208dc156838185ea08421bfc04312c50de61aa879b0d7a13ec33c437785ba0daa183d12d07aa034420d91f686030d2c98b42cf8e1e0aaa118c11b04610b3619a85c30d550b2e19a920281b7242c9d1811b01b50b0e00a802309be0cdc95085c301764ada160c59d00b50ade0e3829581a23ee2142c4db0507170c99d42818bc208e212ac355047508c61ba837926e508a619b817283a309741ac825481b70dd41bc84db08a901662ce860280a7010c0e880db12c6014c1ba83790b3a0f3c02c814908a9016602181d101b6258c1ba859d079e016413486a10a4214cc3208171829e075206dc1710a42005402c826901b606b4170804106ea1674a1883c90c2a105c4e5817f13ce0f5441980ad04b2448c2d788e504a2469a0b8c17f100e018c0b880db00b209a435085210a660dd41bc82310b3a50c41e7864110ca05241148455019a128c9b68846846322640318171019608a2115c0ad216108a61aa852100b209a406d86a10a660dd41bc859d28620f3c320814908aa) (ReplayFast.packedGroup 6 0x1aba1d0c4e90741143e18d8406808708a40a78079047e02e40a4850f0246201445388951116131c18d8425008508a61148149029e143c01b93f5031e220c44a888b015e435c85c827121d5143e0ca818f21b508a601b80b90452137c0c34229806e02e42878229030d143e28785388d5f229c330c88f0d9222da29cc03727ea06440a5813d111a220c44a80af14a1143e01b80b9030e02e433c835724de038c20b80372776220c453883b110e2254057829c860b02bc9c140b9817222b2167ca9d0e790a7e2f385f5046d02e636c80b8853b152406482408517283c012c8ad004a02e416f818f032a1b3c32d823b05e20a2c09e847e835708142fa81fc8087010c8f88168808702ac9ed4025804a1b3c40283150ce6010c43989e91d0a2732021c341067e210a012c6cf159a201418282ff05e219cc27c8519053a02e414f84d30d360c5429885230026064c0ca818f00420f7401282df13ee502c14583930c2a041c0a4917f07961c343f686a50b5e08149f981ab059e2174021883e804b02e40128535031e14244fb9138860b1b3c3398025003613e41ae80b90d3614c429a818f00424bc456683dd13ee10ec18285090bde4f9a182c5230026006c01080d3017214ac29a81950a1612ac00a850f04a6180c2ce808501c50b3e16783048357237c48981ab13890c1637189be859f0b3c2438996859f121c742899c853f0a7c05c8a16853f28143678805032221dc1a084ef059e1c0c3878ae702f2256c09281b9053d0b3e39e89d285470b3c381429f832206540c782d122ca0bc4145811f227d0a761a0833d109d0a36362898a83f31b2c3648a208247137c1144037806e048c45682f1032a063c16e828d0c560d5445b88b1030a0c120ecc1d903f20a748d941f9854614e490b41d9a47614e48dc41238cc200dc1aa88b701720c1401b812306a6210c41f8849038e0c641a8884f0676095c1aa887d0d2606140bf886f0ffe055438593b4824700dc1aa88b7006e0d4c00d802101a6055c1a8833b024607640bf86af12b207e412b86930e224afc47341d982ae048c01b8353003600840698351002605fc05b86af03b2230c14f88148d5f004c01080b71182204414fc2430192483a0ecc69302ae095c14f803706a20cec35c92bf260a1aba091c03706a6008434983510676004c012818f117a246c47b88fb0632095c374930502fe2434091880d016e1e9c055810903b11ba61a989188d73256c47593911281076638190b703b242e2357c03706a60d5447888c1107e22f446c8809252e2cba330c8e7006e0d541a88353067624fc50e887312b22464349815704ae4afc14fc71103f100de0c2829f006e1a6c357866114151abe01b829f0d32285a330c6c514390a7e01b829f01721a6434d88b10a6f22dc182c6c5114d0a7e01b82f9060900de009819300360654010829f065619e401b830c853f0a7c44181850652201445888a709a64e4c381870f107613a415586b9110d0a7e0c98195061a004c00d802102b600de05b8036817f0c9c0098193031e0084128914081730a7c05f80b905b214dc12382451106221c37386608a6f0a7c37480bf817e22c214fc0bf053e06144c5429f830a02e4491831d03020b6440b853710a502e60c2888f017202fc14f88b0817302fc45880bf0172041c0c28181027a1ba40c881951316205c429917f0e061c3c4b58f130b660cec15c89448173061405f88b10172223c14fc245110e19cc33040b98d5e0c743748181102e214c05c8991069e0a7a153c64d054d02e642988170026063c01084f926da23f493780b912ca032405690a7214609c485546e98d5e1ba438081810ffd1c0618e87010d8e1c760c088368e030d042908701058e0d8c3ac870f1e260604414470183022052374c6af0d8e1c041a086e88e0321f427c852126da1c0419e833f11f51c0618e85210e021bdc3ad8363058e213a380d13d10b91ba6374913d11291ba6357831d0e061bdc387875b1e261b1c1b182c70e5214844a546af817e25040c081851022248c357913d12551abe42483410d5d084e2148f72838b084c0e246cf8cc222c205fc181017d1af60ab84f30d7905be214850a817f20ec36780bf02dd1b9676b8f128dc720b474289da82df05bc0098021017220141a086e30dca1f9c44146e586821d643ad870f0dee3c4c39e89b88dc70d041888193031e4a0c19a81fd0c5208fc1b187590eb61c3c37b8f13165e276a0b7c185102e0c6c0b782d90a6f25141a3829f92d63a144b2416f902e004c00d802101aa25ac06580b912ca02b4855416782de44d205fc83b0d9e059c0c280bf0a4208ec14f871d058e0d04371429f83de14840c282c50e221bdc38081f384da17c47bb40bf82ce1b3c91881850322064c0f9853709ea0d3c3728817118a251418d80ab017e1c0c38787ef138e22940fc829f01863fc447e46e58a6e0c4416388c3102a02ac05f87030e1e01bc4a540bf858a004c3808163020e02fa29bc991058e257a0f9c013030a0b140c881950572049409e80bf100a223c45b888311360d0427a942d0f4d059e36782f111a21b9419d81850e4207bc0b386e9194225aa0b3c01b0042035426b82f125ce234419d82c50d9e0c4416392310e5614dc1ab81671052276c4f888d3120e133434980ab038e05aa0b3c1f3106e20b44068823105e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2154380896c8ab70db41b9837102aa02b42ad4701869e1d9a327c61d0519017628b805d133226ec42f841f0ec5186643a876313d501760c0805c88330e3c390405d883213e49b685170dc6186402e842310021d9c4154619933e186440f46498c92216220cc5170e021d543ca871d0a2e1e8c4d7887513d6106432747a389aa142c256862904da50dc80d84568eab105c3ca871d0a2e1d54327c3430c9e01743b3882b06861d9c9c789ea8eab1d54400938f10e91e5628b87950c9f26d442c899f0686032c20e864e8f2b108c3bb83430d8e1dee43c876713d91dde43f89f30ec70d043b3471d8e3a0d0c3b188670a2e268c21189dd0ecf032c32747638e3a060426483730d260dc43b1815709ea1d4c3a887110e061cf4037882a8ec7145c400875580ba216238ec5170e0326d40c0805d10711b8e19f834110890176211805c8cf313d43a9466187164fa42ae86a88c9324044cf85b781a2193a1ecc2ff05ee0f6228bc5170b6e192230cc41d00b916de2db851710be186402e46498302200231dc78107ed186620e88628b6f061442a85178852145c2db863b03de186231dc5170c9207bc20b863b019603244dd890900ba0d6c415833707b118ee1a0864f137618ec02ec36d06e21cf4268805c8c9f0dbc1b884f30c9d19262db89f3068213cc2db80cb1e261c5436f864913b1193e97c8f128b6f193c27a836f06e2198420b89bb019616da330c64f09ea0d3c34981570cc226ec78987110a6a060426688248cc3145c32784d71382273c314876703a9193e27a86930a2e055c1b983712462193c06588d50c7613449e093928c9f13d43498157114a1c4438a85350dbe134431d864986de0dc420e840e8c77060441545b7881e1e3c38c88a48ab745141f8453982ae0dcc1b884a10e3205e228bc5b70a72060428b83410d22055c1b983710ab61d4c3a887030e2218ec1a0913d1e2626ea31dcf131055156e26984cf1049145e27984f513e613bc27a84f3073e13fc28b851306de27ac24987970faa193c4f0823b0cb60d6c0fa89090192459a29cc55b09961a440ab837306e2061429c863b0ea61c0c89e89668c7713cc4b6455b8ab606144b9455b89aa156c214850b09f218660c289928ab70d3c27a869102ae0dcc1b8818512da14e4269855a8b6f27b40c08185106a26341a083151d0a27522b0c3151d09156e25087191e2514fe7be87548a7306040c288188127024c29c86cb0d923a6a29cc0931c261b1470a45378392093456a453586e20dcc3a8453387aa05ec38887150efe1bd436f83f101ea0e9c207453198ca1b24629452b9b0e3a0c30b8e948543071c12182a08a5313443d845238486071c7808ebf0dfd12ce2358467237511c617d92ce88df46ec23391bc834309e430c81a08027004c3b142af80260aba232c0130ac1113e00986e28893004c3244447802618ea220c0130a651026009855a880b004c2db4401802614a21ecc0130a7d0eae00984708737004c3804387802611ba1c2c01308c90d9e009844e8653004c1d5429580261122146c013088d0a2e0098440846b004c20441f9802610120cac0130801064e00987a28323004c1ec418380260e6a062c013070d02fe00983848053004c014404385e61a9c30940378ba20ada009c043002608d444740139162004c01b8183017d0096198863e80430c4433c401b81623d0c47440138322006c0108013049e010c06286c7004a058438e419180360084009824d049e23144b58991032226041948ed10e061c3c03788528323004c12786610037006c00940218026065400dc193032217841ad823d0036008406a41958026010c127898b03f2065406240138086004c11ac8b10d961ddc453401380260944447419583020a2a062c1f90469004e0098043116214dc0c282528027094c1b385310a56148c009853500420a340ca80b7018a0a547648538852b094c1b3819509661e6c29a85230a6214ac062801300420a3405b823f052a20fc06488411d990a562e481c70ef61ffc14a88288ef702ac29cc5391d9905be26a816e8eef060401243298302205a0c1c1830a6e0a360ad8329032907e60fc828d13211dce20393b5195d1db630085a50c051da632b826505791d9e285814b23e51d8e26d862904da16fc2dd86ad0d0e0bcc2c992eb07091d362cc8b508e93133c1ea84a08e8b0934965473f866e5022396c5510a9e1aa2395c63103aa16c2324d33f05b219742ec85dd08de1a22157c6490c520aba05cc421017106261d781888007000c3b9413189aa04c2368c2d90da11ac626d86b08e530c9c80845fd86b617f2390c4d523d100ce19880328dd71544375445b85fa116a1bbc55506ed074617c81d082d70c7c0b547018d32393237fc3211df90a961a282a483d70b7c0f546e985b2417222dc30b08b51b8e27d855b0d7d158627d832b06aa1582367c2650c2515862b0879a8d73090c14e420793ee1dec10341958326065434d835506191abe1ad830c8cf30d049588ae684f70b1c12b827a8a7314e406680cb108514e648380c910c10816056829c831f10848fa404380860cd40c9818f0b8608149508acc88ab091414e40438026008405d80428453052c22a40b984860334a0240438d3208a402180b906560d9496684ab267617d4127926f0dfd02e605c81870452094c05c867906b6) (ReplayFast.packedGroup 6 0x4c14202453587de006c263815506e60dc425087190a6a095411d885512da0d6c3ff453587de055400d84c706e20dcc250871908ca2b9c43184210ab6217a232c86b0b6627821b7c01b09c60dcc1b7846486db0db4289c2d90cba4cfc1ac84030bba176429a8513017d14e64fa8b2f127114d62cc868c8a271da47d4925886db0fbc110836d0d22006c2638155128e09544a9894d09c614d43c485050f5e032c428436d80360db44a3895d04aa4c144a9848512a10db61b783710cba146499f934109c217241b6852f13da100c48e912d01a2144a297c65d0a3212b41329341267e17742ec81f91f3602fa132c265117d0db642a8879267617a4984422180361b24110834110fe0cf41a088510cba100c371422180361b2411088b885ff188434b862b05be07e432f8688844308841b6801b0d961b2417f851784760d6c32d83ef0036131c0cb8517165e141424587070c921e4c2ce92d507ed145e00d8933109623e4496841b0b6d0db600d86cb0f7e1c02110c01b0d960db411089fd090a281a110c36d00361b241f784c70756088428285030a2e27d44708b2f059a1c1c30a879307ed145e00d8489090a268c46d859d0b863b7448787f10b6e10120cbc699032e1a5c198862b094a128c2df85bb0a5e0ca417d86130d7617740fc45038036140c4fa893709120b7c31581d51345140e00d8485091624e44d382df14d50886450801b091212144d1859d0442254428187030e1e2b9c3f8450380364ed41f743ab803628042428a0886db006c36486cb07de131c1b683710a06288c26d826d059616bc4ec88f301620eac4744503855e006c36588b288970b7c39543ab8c761c2217fc01b05fe08ec178835b0f7e2344433890f13ba1ecc4e042ff9402288c13680130b7e16ec02ec65f0caa02fa00dc05d07de006c26889c8803701741b883730036285434983ef02aa0bfc25087190fa221c217fc05d00361f3450a401b80ba0bfc4fc801b14060fbc2438a0d135621c4047893b0b3a4eb4110895685ff01742258a11055e283200dc50309f6017435f854305e20d541ad8983122e006c2ec82fe803701742258a1113921aac1f7805d089628442d7801b059a238a17fc05d05fe27e41f7850309f61afc1aa89832306255c2a1844b14221854304893b0bba065217fc05d0a0613ec35f82ff05e2150c2258a110862136c9e485dd0755140e02e865b1419132e2ec86408897017443889e500ba112c4c1834107de134c348815506e60dc427987510a721c448968917141a0d6c02e823b140604a494f895688970fbc269869102aa01741b98371141a0954501887109de1d4438889e515ce44b44ab929f122d0fde1f7836d06e6042422543ef87de0174506805d07de0fdc28b8a1487ef0dc41b9805d07de21c40ab850313f20fdc50884cb140613bc2c78711090e26ac2ce82210c31132e02e83ef0a0627e41fb8a1109961a4443885170f76285228bc05d07de0fdc508851700ba0fbc0bf883087ef01741f7887102ae140c4fc883106da0dcc1b7837113921e9424185a5140613bc1fb8fcf0ea5186657389568b4b140c3d283ef00ba272443889f910620fdc2d28a150f6a08d22d2c15706e60dc4349867887ef4a842d7890b0c2a0db41b983710efa1e441fb844b013a041c091450380ba0fbc43883ef00ba27941f7805d0a0628440ab805d13921ea420e853e8a274bdc20a41cb839a072c893450380ba0fbc9c7883087df140c1f7882b0a0a20040ab853e88cb04a457386d308e50fbe30c83ef08ca1b243fe44658c320fbc232817f0d9225cc245896088cb0fbc3b3861907de1c74232859d0faa120c990446593fa13044f684e70d26108423285350f121ebc065887888cb055c43c43ef87de05fc4c989f308421dda1f7c71d0c320fbc3bd440593c212144ee43ef880a1fc424184e902ae4a842d7836d06e60dbc1b88fcf0a0614143a9877d07de055c29f89ba880b1014241805d06da0dbc215850524e1101627d848308ca4bf448592a106fe189c2d285e7080911961b7836d09063f3c3ca84df08ca117c289898710ea13a41a08539024a11fc337866b0e7e1b5c0a781492442496c3b2918c8e7f137c19b8401079e1cfc32084088e7f15442a7873e8ef7288c4fe84850fb2286230cc71d0c324e3c0bf898d0ef621e23ecca070f7e1f023b3c17f0d92261a30cc17f130e273c21286188e3b13140bf876702ae1b2c3ec871c8fff44b447f47fd82fe1f6a3f8c86b090a219a3edc97b090a25ca3ecc42512cd1f5611a865f22e91f4603789e48f9b13c44f246378bba18da3e0ca0704aa26323dfc4fb00ba28441b7837126da0dfc4f6891d0dc6172443c84e501a2105497b817a8f77055c27d805d06de0dc49b6837f13ca245c2e484f301a214d43c48414881b0dbc1b884e508191ede274936f0a911ed62ee837e8f67106c3aa47af86de0dc4272840e8f570b8475e47a980ba131426789c88f4b01743ca89f9099227223cac4c1098627023bdc34113da10843bd476782fe1b2c42a4763848e0082380c6cb0d92288a28bc6c71305120e19b84df0906048c02880d70726156439f405d80ba061442a805d030a1c044c9851712c225b420f87550ce623fa3aac34b0b6d1c764b6853f86e60dbc1b88767019613cc175853e8e03017428b818512c2259c211818500ba)) (q (ReplayFast.packedGroup 6 0x13a40d280af1cb105ee7df82351216185495085bb0b7e0ca429785dd0d7613840bd81a50e22027405787430246359c6d6810704f519be5be8b2d015e19bc37093828cbb1acc6658c5d19662c5c638852f225a0c449588c7e8c8701d495085bb0b7e16bc26f82cb1bca323c0578b6109d237c474e80cb0efa1c3c3c3806f0b6640547058d990b92111a31dc3292851173e3998311067e071c7a592be8b1f02d4014453f8dea481a29cc31b044d01d603a8c408a2b160c33e40d78a7e190a03ac075030a035c03a85150ce61b1c621451580ea035c6f886731c162d841a78181155a0c8c7428de481af035c602824517a101d62e78e8d0b9e035c11f85390b1e1454663817f15ba01d47488ed1173618ec10d45cf987e035c29c858f0a2a08fc3628c4300eb0de417a82e10bc2100c03a82808b1f30f43628539064e035c11f8c3f05c208446214539830e035c29c8c05048e1b2c66345398b9e056c0e483330b1e19743638e910d360d6c29c465d8d96163a307c2b50c1e1cc22c7c58f0b9f173c06b464398ba091464745cf980a09143658d348b530c6c0b44205884a081229cc0dd0619035e62080018002061406b4175802e4c7a06bc00101ae19cc0ba86c71cb20604570873d0e061c3c37f870082eb382c5b0834f1bca060455683231d0a37c206bc5390b520c5c35980d702ea1b4c72b41758dc6345206bc4910d66173c6118317015a1cf4319912f0e061bdc20e842300f21c3c3ad8b891c4a0d8c0ba859d058a04941e981d501ae05422e7c491082e18cc0568c228b5300040c08a528a7314e45568cfd1bca44f405687090dea481c6f845398302000661e86cb000214e42d485cf198e05fc56e8ed10e061c3c7468b9b0c7622942028e908c77032c73745cf8b520c9c1bc8e8c8b5316a40bf85cf084239c42e784210d8a101473945cf8b9e2b7c6649405173a032c73845cf8d8a10145708b9f199602ac31980cb1ce501d699f871f0cb201d22d4c32706f2025c2d4453589d214d22dbc24b05b6190a29cce071c0a00046f28b610b1e323c0578539080637c432e8589068e36622c7c58f1c0914d62728b8889231864482442f855602969cf93b480030004052817f085e34d472a8add17360d2c1918e851cdd10be72b84251a6e2b7c1028b9c815334dc6648b9d0742395a052c2e102fe02940548d351caa2b7466385b71e3218ea054c0a30a6a18642e8829d0c6629fa052c32704a208440528d351caa2b745cd8e91252e44f2052c0a50d8a3962052c4250d8a2e7c5708d3b015a032431940a3814602bc0568a68814732a40558ac080031a44702897719fa37942128b6102ae13a42a4834b01920a7438a87190e46000405480a30dbe37c41ea90150e92103c2e783af014a1dc43ba82b3262210bc248473f858a1a32120c41d01960902395c0cd083a091438ec0ad0c651c1e5ce8341173a3c4c7384701973e3c4c73945338196107429946ff86860d045cf455b8682156a00dc01b25690ace00d82b28dc72cb47428d208da71cf438486f5015a09149038e708d670d0419f8b2c8cf316bc1fa43ef864e0fba337cb2d240e2e22324c4f30196089a02cc42900b118ee12181c70dfd18ce953854c8c3303240658d208c27168c07a4241848222922c7c58f0a71174621084251c8116de768913d195116a63628e928b4b094406d458f86b6178412692d30392100c70385830cba3e5a2adc33d169d14fe12393d48a731b143658e0a8a6b28dc5968b1701722e2228bc4f31cdd14565e882431775140e58b82431659128626f828288cb0944802440d89ce106c1ea912d01a217448fb440586aa17841278403267e401432c83f785ea3e5a06ec1c906b61784126840325a603743078583052a1d1204bc5e110160d6c12692d31ebe100c34d8327012e1b9a1f7c25120810eae170821086e710dc05f437189f60bc417b92f12792113a1b7c4fb0862136c34c86a925ce18cc17882f7089e16a497842218d121a342ff861d0b2607e200dc01b06de0fbc26381550442141429f4221844221d21b7c22113d50db626d81910d5108861b6822106de0fdc511869107de006c263815506e60dc4170840511e63b441d58702880b0fbc00d84c702aa0dcc1b8872910fe1edc49043f786de006c11083ef06e60dc436293c5081a1c4438682e1276a23b439488790a9224721d5c4050ea50dbe110930506da0dbc386840d0e0e1e4c1d583f705fe250a1fbca0107de006c26383f709161854a1889b4881b0fbc00d84c702aa0dcc1b8869309ce12821b7c221260a0fbc1b789c111d2236c7c3850f126d0dbe1b683ef165e0dbc4a1869713b223a42e188f2880b13a443f436f87de006c26384e70d262cbc11093050a0a140c2ad82ff125908861b6822107de006c263815506e60dc44c9869309ce1b143a9898d0e060dbc3ed83ef09b60b2c4b388e9118d0dbe1f7801b098e0dc41b981550ea61c0c1b783ef0036131c3d086b1124a041c8cd436f92e62cbc17f892486db088400d836d09c613a442a825510d50db61b682210a6a0dbc17586910442117c12a87c1055e145c4b9436f84421acc1b685350d221b343fc87c500361014206836f10aa21e498287f0881b0fbc4bd8465140e1c4498281970dee14e21b7c01b0a2a2b9c1b785050e2a1d5436f81e90819101600d896d13da) (ReplayFast.packedGroup 6 0x7460e8832704fa0daa401ce7d0d8a39ea369d06b01be43ba02ac13d0286015436947ffa5ce1aac26d93b88ff309cc8c447f5805600bc3edc5af03ed1f460668afc820b0c0c08283e88eef147c968475fa2ae48dc07290788d9f10dc33a41ad886e06b231ac421084a358a0d6c6690d9d01f607f8327264a03fc19387f100fa1fe41b582fd1f0e383203ec7f101fe0c9c3fc836b05f60bf403e85990b2606b40f587db0b7a469c68b8202835b03fc03e859d04aa1d7a03ec0ff064e1fc43fc836b06760bf417d863504aa1a341c2865f234e080c04e87ff00fa07ac0d6407d8d1a0e142fd85c90c06105c32291a3079e01e403e84e70d8a1adc3fa86f501ea1f3406487d080fb14fc07a86f10de61c3c37b877f0eee15347458e6500fa39fa3ffc4ff0fe21fe434683850856180a29fc7ff019214fa3ffcb91019a2cd23afc0cf09161d7a0d6c7ff0bf6080c0ff85e3009614740d648019a5a080a3ffc5bd070a0e1c34347fd8fb21a3a3fcc2e101fd1fc612880fe8fb30f243ec83d08fb701741c386888fb3011ca0e412f849607241939213025d1f460658d26828f1a340a383ce8f9b2c243628b068f832f643628bd68f7f1a0c30147bb9a221b1468747b39a621b14699475f983a1b1460d463582fe03fa312c0290166026a29fc0cb1a5103fe07f8c090ebe03fc36487b30a7e0b3431a86250f6e00745758e7d0e7a1c0c38781b317511ede2658409017e17742a1453f8f661b2c27f80931cc22ba427d936d0e7a02b46a18709048a14fc73d47b39e4e1ebe3658c4a8ebf1d7c2e192a1000d1e9606680c917191e5618e831b15651d7e27f80ff0126460c27d936d18121b2c6e68d8d1a860b1c1888411174d03fe27f875f01fe1e0e27f820a844f37ac3628dec81ff089c27f86ff030e1ed41bf80ff0bb2196c27d92fb017d03fe11d84fb26da03640d1865b0b3203fc240842b0d0e1a348b4855d029e1d961df83b720fd089e27f82270ebf3c9c0c346e39ade2d1c67087a5152510461a086e2844f4d14365837f0bb2172411d833b0cb61ed48c184fb26da089c31080bf0b3218bc34342278eca1d7c5a28b8f1666104418884e5019a089c51e475f884a1d7c1ea80cb07811d7e6bc8dbd0f06349a371c2450f2910462128b45171e2d543718311058e13941ea80cd048a0d8c3af84108ecb391c6d98d1b170635b40d982450ec91ea61ea80d107811e9612282048f2b3cbc2a44783848a15243b2c3112561068e0d1876516b9068e06580cd1645028627d936c800709340e4832d014207fc3c185fb002e068c00147938c0217fc2c982948f2310242a1477b86860cf45ab4777947e152454342e7884a2af20b2c4e507aa106c207407d898e05542728407015a0f540b282e700fa1e3228cc4fb0a311dc65af8b37165e28ba262c4c5098e2aca3b3c43109f6019a3b2c0c919f11c9e39382008eab4eac0a846d19bae2a945978d4e8d8737a40568ab08d5f183423c422f9ac22aec0848e3483eb073410141178d3607243574113866600a4059811702e503fe32d810d0b3a03fc0a2868c81ff196c27d869b0666056c37e847d272a044c21b8439016605cc08b802907d2026c0fa80d90d860c3411786d101fd1d0e69380cb1665163e2ec85ac82270ccc08c81130b1d1bf625286fc8e6316b405f46fb99de1bec1e74427884e1094711471f886e11f2383c42727d91b4e09b86d28b1f05cc059c0b30b1d1c061ee852d0a4a19d20fec1c9049a07f237fc421084a3782371cf2716651b865b486c516cd1b4e09a80288d832ea43628ba68d670944337c3512691197661f8075059a02a412885c306563e1c80282fd15a9190e1a3856186363a1227ec17f0151025604a84fc87e7191420143e186ce100a1ebc5e7229d0ec619485dd07ad035e4bf806e815301d405492310c86035c1f083b1048e1bfc6548a69162e158465943b196c237c406583b087c3035c03a80a92462190c05180bd0da61bfc32e866f06260f845be8e41158213d478980cb0e221c3c0d286f70eb2107c3d383631c3a392c1628e570c5207521f0c6932462028c33786e10e7a232c381870f0e0e1cf438487810dea0b14381923101460fcc1f0859d0a5307547bb86271fd10f8626b850b09c21b6426881550f4614a42d786a90c4e0e2c1f084230d810f8607d910307c20ee43a9843f1c5914a626883f51c4a35cc3598e6687e71cf438487810dea134491880a309ae105c21480310a5203ec061849107e61aa4973826d0c4e0bc417a838b047217dc0cd8c148dc328dc1208aca8da737945b08df10482382a1f9c4170b5e0fd41f983b91c490ec66f28c8f155a2d841d88e0a8d67108c8cc40d780ea02a49188643014602f433980d70922036485486b303dd1b0620e8e248d6748c426b80310bea1b04973466f99522c5c1208cb28cbb39647398b9f199602bc20e8f3e8ca702bc1204643830202a2320c33511a102a60548c3c8a6f0cd42e18537059918ee1238588815302a40c3455b8bc219049b684a308061964329863b03f23e6a001c003046d05ee2e28328815301d426f92a1059616fc2dd86430d9202a40bd82470ab6396437f8b9f04f639ca2adc24708060d9c194855b1cae39c45ce827b815e16220bdcccb19920ca420140a98ba24a842d784df0596035c24886b301523efc32e866f02f6))) (q (q (ReplayFast.packedGroup 6 0x12ec17f822681b7000406d8207020e1b2c32b81eb0742334a0f5c62f03d5081e06d8001020e015c1d08c9283d70e8440e41078a9618bc00e40db96ca1b24032862f175101965b286cb174d00065e2863305be2124192800100ca3e1c1f782510b4a015c32b817f05f60bf419d941f0276130470486c5166a33cc5438ae70252041a032c0650d42036c10387b281b7019406d86c518c9036e03286c500ca036c3508ed10e1a1fb424587bb2862185456d8d1c81b705fc3628a8680cb019406d84c703d6318c6a393930e061c3c0378d2683d718ac98282ff286207ac41884891a1107ae242848b1a15036e0bf8a851f7e18ac17f884d286229fc2438a7680cb2ccc31593051656122ca188b248003212431983550b4a2124319835501b608fc0bf825503d6000442e844b00ca217c4308c5b1a3e33ac05583470b112186242800090bf121453e485d8896216e2428b2a83d7212431981eb032e2cca426ca85260a29f20f5c32505be065c0f548498c66212436586c51a0a112c25d8cfb090a33f225dc2df0f6a12ec1bf85d9025d2126319844b09fe061c31982df1f7e340c4268d310916382468788078cb63af2319c84910b62cc416d86a10c660e04403463385b60c943508c6102fe2a0c05588070422349411f80cb084218ca42dc8491662216c16d8325100e07ae10883811a4e05fc11f8c63019610840f5485b82fe1e845418d2f1a32121469b86570c5e31846a2831f069e3a14692461998ba174430c94049093212442d87a1107234da42dc62f1097212c68044c1898e130453e41d3909a074a424c8491a01216605680ab18d5215e5f586c517d121562428ad690a716d40d74851848606ba427c4851afd18c63188a8c909b1b243658d4690971b246a248498d96350a41cc4851a5d1fce3658d8c85cf108417346898d962ba2318c485151506be0e381ae83d75014542413b85be18c40f5942b0d121a3c13085930cf90046008800d02751d963f9876510711fce1d983bb077a420235bd095075a422231bc051071d171e2ab93890b8d188e2bf80be84c7100c2f084150b0608da08ac263022a485213fc27f088d173e2dd85bf03f20174410419189961f240c844998dee501c0b184990b9d145e95d9336889f13bc28b44158996100c9b684a301890db61ea869309a2055421687510fe61e2435b846708290d9e265882b0f6e113c204862327dd0646265836d032216fc1b381f88c5f18dc317482b886220aa423ce9f1b150d9e1b39204908b13ac9bf48438bc2100c32c8f969083135422b46678cce2b9a2e0c5990b82180a153c257054d20fe0fc92e68957193432341d183920d4c12883270506170c16684ab03a22b52083c1070e2115062a088e8907b1344a01483ba3962b5241cd27b0772425241bc58b088a46d423592468b73066c2dc47f782b60ccc08b46218cb6014a2a5c6211bd106862a581a08f93146c2ee84468503093c2f082808f4f393c65687a71589079e7c381e68b034e4c657417b89960b2c16685c502f6128c41b41b98b920c1a032d33f0372160403243f987f22aa21c0c3271f590b4e195936d09460f82140c2810f920e020f3c3310c561a5c169825d03cd1c5e57486c515d5199e38b87f70ccd041e37b87e5020d0f8626583e10b7e4b9a41bc61d0d76177405f46e78bc24cfc37340dd81ba045a172c2e5080d20d695084df1f62155c1d8823490670b3414184cb032a128c2ee879a851f0c0c17a828e906334e469593051a6d20be9fd8d9c905b33bc100401384da004c2df85bb05150aee34682bd0576164c7d4482b89b64f341b7482989b63ed475648238b92176c4114827904e325c3658cd6904f1b243628c94904b3c0474d48238d6e0e1c97f4821886e22fa40fc8190d962bb240eccd50d92324a40dccd50d8a334a3bdc5df0ef51b8637086c90d962eaa40ccab30d8a2ad240bc3a114e120562a688e919ad204e04e8811a6a63a72083c323285e1534083809d051e4544101430789d20c1a407c1550e164e4a406ca3d171e02e458e47f1869a1a4c9c847dba7e24c149fc4795815e28a2272c4e509ce2e422c0c5811f510b76195862b0d2e3e1c06d82dd05f6079a3bdc5950c01189605680af14b90fa61f486248b6f16dc6fa47498d221d221d8c52507611aae18887948cbb0d043bd45379f0e14da32bc0570cb9099632b82648ac719fc2b1450d8aba14320d7c31f035d0e6e19b839a8cdb0cfc1a08b308c5f132c19883df032a129435585bf03f210247e646218d9639822dbc6cb1cf50fe64748c8a87bf0cc40ca86ac87b7377c3628ddc84fb37e43628df683a7074c681424b815e090c90341d38d8a34120ddc331032a1aaa0a9d4111a0904be310862f017d03fe1ed81d2805700ac3ed942280fb1eb441381fe80af03fc13e824b00fa1fd409780a10e520d4c12581c9064e0fe40a985df037619bc23f8057276e19b2097c17f26d205d42db812e837b06f4915857d0bf509f63f880ff04fa4cac03e83270cde203c0278283059a0f7c25284a30b2a2032407c4ff085617fc2e1804e901b3f2423c4809815a16a2403cd450d8a350a402c5850e111b3e367847e8a731e9469280cb166109f607f83270fe201f413e8211189a30bc5828bd5081a309a13ec0ff05b603fc0bf807d0b924ab46178b0514ae309c5f380cb0a71) (ReplayFast.packedGroup 6 0x1ee03d80f918110ade5ae8c8b0742378207cc07b056e08ec2ad817b055e02a407c821f890a33ea07cc0a9282a1e6c1d086ce80f703e403d80a90cae02848c1866d043e33c46308b31271a349210fc07b0152028406c918301f20adc13482450f4a087c21084ff06ce061c27d84cb12164a849dc839b07ae150a10fc311171a36ec163841080f703e415b84ff066a1f240c8821f107201ec20a44c38682162219ec1910679087e15b8335032203e427f8209048a1e9406c833d0842061c3e484cb09be0cdc95080c5043e0f5e2f483d6867b1214734433581f20adc13485870bb2108419e8b5319e20d0478980cb066a1c5464186f5048e03dc0578db0867b0b1c19e80f906220adc13486590e7e100c322864717022c6c2618247015e232c1768a3b0eb64a843bf86788e7f2cc43b18c608cb30cd47938b3115063a1468c45d9971a36ec69283f387e6191a2c3c0f9048a161c15b85d916a636c43c683a109b60b2c64145d9848a03e415b82c70fc600843ad875d17021bdc37a873d049628ec7938b1a8b0f2e340108dba84f7121467540f9856e08ec054852f055e05ec2ad80f90b0e17645908c5119ce0d04123827a8bb3216c0108247090a316a2c3cb2919d21d8c62c40f9856e156c06c823b015214bc157817b062213fc2ec842101f2061c11a86590b26161c39f84108b0f12145a640f9819a091416380210fc61d7437a858701f2027429a8079109a4a8454085f52291176612285d9169631f41d08da88bb3008433d42b7856e1ebc60445058cb61a3215bc50500ae4e1c1bf865b0b920dcc34682c5277620842ec8bc918020adc5d845d98d960c442088bd686e70dfc2ec87b509f616641b980668a0b144c0038075090a141443886e708064db432284ad10e621d46cf8d931b2e31ec6ca9347015e0f5430a912290e7208457386470e221dfc5d88c0117fe3c04605487190e621c2068c157225a1c5438c86df01a121d63658bfa90e720840ab8ae70e2a1c6436f8873179230045ff80d1181521ce3658021048a2f5a438cbfb0d962fb23f1c3110fc51bfe37f86cb0835208657b87ff8d962c1a21fc5af0ffd02c618f84c3016205a438487810e1a055421f47b78cb611fa21fc43f0e35173e01b818885f72cbc2d48cbd0162392a11dc7b504760bec17888210b9e4d843db4043895a010a230c2f31fd9034627180d108c121be51f86c514791fce55186c5154114f652d86c514b1111e29e8e1486b31fcc6ac427f86b2132c978827f088e128c2df86a890db121461c44618e9211840b2486b8d9231323c6c4851b810a0e162933c84630d5419582830b860b3425187ff0461106e614841b186110fe21f878c90d337c42428dee90cf0d1c1a08d9c866b0cd42e187ff08291cbe6f78de31b2e37ec1ea872e8b2f212472b41478b2e051a432c35723f920ee181883a8d131a24558453d88be20ba12dc4f30a79054ea0781528343096c0d04133868204ca431c32b260d029e22f80a6889f13a422747c98a4a1f22410c65510410ec628d83b090c3000466f40db84d2036a307c3351c190686181860e807700ec0d0485f996e01bc66a485d963a32e40378cd690a728dc2428a34906320c46c2437d9bfe0df46ed41478cbe051a426c14b0245046e08d86b0909312147274831890a360240fc2f11ff504ce1a7834b1a090456099811490331b2472944138dee104a1fcc3f91bc1205e2128cb0902b1094564480da39a11a494547ed909a29d23ddc45b0b591a5e7df818685bb1a5c315868f0be60b723d9ccd30d96324a052c0a51dc50f6e19e8b5484c7048c1ed82628f4f33142428cca8f3732342428c8e8da70cc43694795864a1b4e16d93068d9f37942428de28cf712145c34633999216e62428cc08b4b091c5db4581848e290229ac79527c22c4a291c485186d104e2098bbe89cb13a42724503a7fa167a217c489090a38c2209d3b514ad0f6e9b4867a873337449c38dc4860f4ed456742a389c614d213ec3db0d961b2471f419b903e1b2440c418984fa1b2c3648e7e829b16e40cd8189029907ae36980e101ca40c20d7c6cf08f5041e28f851b0cf9036e32b80a701b6000403a817f0f42028c083941f035e0aac38886f703d64ed465e848b193e3324315943083d729a41d08ac0835f2c5c51b8503035e16bc34b8b9c820f0b6c19282110ba208fc14e8b00814f036c0538001020e07ac151817f060e015c27482ab0e221bdc1cc840d0d8a32e21ccc5d5102a205a183c3a1020d0a8e02b825509f61e6c2e48307054507ae02b810705fe18bc0f5840d05470e8465b41eb80ae0e8466a410780ae041c0f5817f05461b1440642a3947e2eac58f824310a507ae02b817f05fe07aa083c05704aa18bc0bf880d1636148c5c640a7820e13a406d800100ae029c151817f27e2085c3628ac705564e7c2c04217842e2b22151c05709d205fc3d082ff05461e9a10bc4e9085e32c2053c05705b60c9412a84fb0f3608440bf85c9047e16941a584e90556032438887150dee1cec36f93b5042e32dc21085890602104c05383988b4b2b3c15b8a408983090c3d843ef9b9e1b146e6420784864cda083c0db0002015c08341eb963628ec05c8b8c820f2c4c0bf8a3101722de206dc0a90002036c08384bb05fe1b8402b83a1104d041e25d82ff020e1b2c3648e64820f)) (q (ReplayFast.packedGroup 6 0x44f406580ad0b3a20120b5c2e1276a02ac384878102d61674a18874d2696185414685d30b5e0964627416b9c4638ac7808e3e82a701ec40d93b50e121e0440188251cc5028e03d804e80ff01ec10b807f0cae028c42581d30c82087c36484851a65028e03f865700f6054c364816b0b860b2c95084bf09b6296c12284851ca6109405680a3019a39b20a9c07f0cae085c03d816b0b860b2c95084db02a612145558de30a1e1c0c3c392b91bdd054e2428e0280ff01ec03f81530d922f620e3c2c70fc5054e03d821700fe074c1d58153271e08d42418cfb091633d40ccc147018d054e03d821700fe14c453a8d0509ce1a4c0e983ab19ee054c67d80b119f1054e13685af1d5a33e203fc3ab00fe01ec10b8153104e4e3c0cc86c906222c7c20882c50faa1e9a0ccc07b042e054c413807f075605969c78483046a32343cd848b028e321a0a9c07f075601ec0a986c902d64e3c48592a1046a189c2dd859303322e445c281651731066618c83a108220b1c1518db482cb0cfc0e38243019a092c37886f5090a122c39c87870eba08540b2874f058e08620b5c21702c301ec3c1415380fe0eac10b807b02a64a8411a85bb0b2605ac0b08b5b05420ada0b0c16125c905ae485862702ae15241d087111bda1fc41518d9282a7085c03d86e102a6090c10b807b0b9d054e03f8161042e01ec6f683a125c9031e24280a880ff01fc3648217018e298464493bb098e109405680a3019a322a063c07f0d92085c0638aa705422aa2063c1c7063201fc1a686c90d26131c05c8851101e16bc12b83ab042e054c1368def1b2a12140634153842e01ec0c4407f80f6085c0a9807f14e2131c6588817015a028c0668cba818f1f2c054407f80f6296c05e83d70d4201ec10b81530756131c9c988510dee16bc3ad826d00fe0cfc3a782c504a605aa03fc0ab038e0c6426393930e121cd40f281990dea01ec6f686cd1c0610943fd80a301f61bb4063848b00fd0f5e03d8217104e066c05c81888757085c03d884b00f6085c40e801d07420eac3648b64875701ec5d443359cfa1b246fa42fb90d63022175c25101f20bf4307421782fe085c03d8bcd1486143c381870f17b22bc40378bce82d7090c0e380ab21d63b7c0b5421787560cac134821704a20a14250860f05fa0dac32b805705c22124175850f14ad0bae381870f0a924fda10bc17f08261f6c03d82fb042e14d451385a90e062bbc18d8155038e2c2457a86932361085e17d841307564c1403d85490e221bdc10b850f05d5085e10b83a11481085e0ab821714ca1fc454b42eba76a0baa17dc41307564c143e582fb15fe121458042fb8fb60bec55f842505ce0f5a17dc5490e221bdc19a82fa882705fc5828a570a921c4437b84c70e9616a21e6c5d9014a0ec61028cac875701ec3e0807b02fe1f342a487110dee0eac3628a590a1e30a21d5c5490e221bdc9f8807b0a7a2024615433da7262cbc66142d3a7262cbc66242a385b20a76145868c8507137423b427b8a9203241a58516831f032c07b85a302ed028e95385a8812f45ac233915e80f701ec04b86a106560b4c1418255260a156c0bd883527f20eac11f80a30a6a214c2d48709031e1bd42e8849101ed063e38486f510b614d40c7867a81470a8c1ae827b01461744248829d034a0d1c676427b84f60b9c24287ec85cf121455f83a114cd09ee173833d276a1c0c3878ae704f50cf662d93ad18a10b9e155939f06690a0e03d817f050628ec14182e7067a2cc40508b9c867b0a0c134807b012e0b4c118841317190b9e141826900f6025c169823102fe289c5c6845f27ee2c6c4148b80850701ec0bf809705a60a0c19e84e900f60ec41738a5301424cac5398a7b14f2172406583cd0b650ec6141833d04d201ec118831b07621c0c387841501424cac68c8d250b92192220acdc30b6639c2141c33d00f610545418a9f08060a0c4314415867a09a403d82310656131c95185a90e061c3c5738cf1190636ec6d88415087e3ab219ec07b02fe09a403d833d0463015c118433d89d20aac38a873b0e221bdc1a580c900f60cf41d882e707ae4cac2e4820714d90f5e05186b914d10ec626385a90a1e4ed459780a306ce329a19ec3d70bb108c6118838085a7025c8c182a3032214bc9fb807b065619bc11f819105aa05fc1c082d3230614bc1d88a430c3214bc68c842518c214bca0280cb06790ec61d880a30ba20a721d8c2ab0e221bdc42a83358636101c05282eb965e329a140c24f07560bd442140f9864e119204bc07b01f20cd404b918300ea0a8c1cd83b1049e0a04061866f061e2c140ab8a5705d64ed4381870d0e1e05dc617846318961d2461342eb898e055c65b8cad1d0a0f5428782eb0e061c3c3c3875302ee11b40b245d994da0e845624587971a28ec598841381722c6a1cdc3270d65025e1cd833501f201ec1d880a1012e01d45fc8ae708261c42183c307196d0f5e18d834b014a32dc7428cac87630e6c19a80f914ae2f5418d84e905561c4437b8407184d0e6e58283358a2601ec1d88355066a178412783f707550cd603d82e1066a01ec1c0825500ea03e41cd8bad178e2b9c38886f7276a290a1cdc25505460aac388834b02ae0e041cd80a514b21a4495f8257148d0e6e5db8bc101a22ed219ac0f900f60e045788afd15de02e451340f982fe) (q (ReplayFast.packedGroup 6 0x1fc000929f0dce021c3658c771ada35346bc8247015e04a40c74087809e01dc6a88c671ab64f5c0b58d5280ff117c03b807f010e1b2c12284551ada081404e8a9106660a0c4184087809e01dc6a88d5b01a2354a03fc07700f61b2c22a8c77015e35b203dc04f00ee35441d08c668093013c03b8049099601fc02b8f2705960b342e180a90946136c9b68001010e06542ee86bb0af617ec11f807a810f01dc427407f810e4db4251804900fe0cc497385af0806132c1ef857b01421e8402780a9014a120c08c82630bea0f2421740a5809e02a42dc804f0152215424285971d5a39a203fc04f010e4db4251804900ee02c403f80af000e0cdc1f08d5910ce18ec6bb40878092013c03b80010a921c4439980a70f4218bc06d808702324a8409185af013a02942128de9270632b2053c077000202c41d0807f80ee35aa025c24304f50126027807706b20124196804b0bc2202c06e404b8092013c03b8001014e013c2a4865700ae01dc1ac804b0d12121403f809d02424f0c3658e8680ff013c22a8c0880971c4437b804f0a9644f439e8e12809301dc02783590d3601fc20185e126da02841ad880b095a128c0038119065e05cc51c931f01720c340e780bb0092013402582d104524f7c9e9934c817306842384007809e001a03fc04f00fe029e21085b680ff013c03b800106b2029c03f868901720274090854b074218ca05cc04f014b1ae422a8c9280ff013c03b800106b2036c05287b280f721541028596809f013c03d82db05ba01fc582407b8172013c175807f00ee2c3405c804f00fe01dc59d807b168e0cac1bc800105422cf205cc07f00ee2d0a03fc04f00fe0b6c16e804f00fe1e843ca852301b5021e1e682430c6501fe027807f05d605fc03b804f065601fc1bc800100f6021c6358c79081a31b2043c5490e221bdc1d093b51511013e043832500ee0b6c98380a700f6013c09d80cf01b5013e03d804e810f01ec03b885680f705fc043807700f618bc3d0819710661b4c06d80010c6606649fb407b810e01dc05c80f9161a05ec03d40f98172021c03b80f902f6095415781e518e103e605c808700ee03e400081d1175d03e6043807701f2195c6388c6d18d606e499540f9909e0a1463a40b9810e01dc31a807f0ab600040c4824301920e84a028a88810f0d540b0825501f201d40b28087089602e40f2c485177102e603b800100ea066442980b915f9066605282e682cb05841aa80f900ee1014000816518ee31b452f8b0d06460d2c7428c6a82cb01dc0b08405000205940c4ca2d01722cf20b2c07702c21014000825500ea0594052863082cb058412a807506aa01dc2248165050200020b2c0a507422a220b0c07700fe0c9416d879504220e040008587047e15241a587110dee0c1c2c48161076229b20b0c0ab14ad02c603b8c7480ff01dc5f3407b873608c203bc0b100ee01fc03d81610a6e06640c492a10b5e4e3c0b286c9197632c46628b1f0336204c0d941dba7b232220ccc07b00fe01dc0588161031214dc950890b0c3a4e3c241823509be056c34c84ff03a60664364824703b6066c245801f012a38ac2618b7683b72e642618e6c833301ec03b80b102c2062403f853703a64a842d7890b0c3a4e3c241823509be056c34c84ff03322ffc0ed819b0916007c04a8bfc83b737bc5af881100dd066670181992819074e9c7809d015e066c40c8de2812b051c04a419b909a1f5406341898162001a0bbd3c30d923a220b0c0b100f60bea0a9c5b30366368204ac43b012902c603f807703a205fc195837900f613940a9816114ae31346178c270d2602c20a9c07f00ee07440bf832b04d2218c0a282d506f201ec0b081770b5e054a0bbd33b0ada129425184db1eea11f42918c3482c329b403d8cad0a1e1c0c58d870f10bd054e52b8c2f1d5a309a03bc07702c1028e06586130b6501de051807f049e0d4c0a9807b04d205fc1bc82e115b2074c17982f5031201d44678077018614f43e6819b043605da0cdc07b067a1b14169407785521f4c03b87548313054c03d80cf890a033a0a9c07b0f0605fc0a9807b2689054e03d815303a6066c26284ff00f6024c32b82270a1e02b4384848904fa16740c4858501961b820e9c07f0e520b14193824d0cae01ec1bc866f0d821c5c1f782a715ce3a6c38886f7227a398a0a9c07b0f06054c03a807f00f64fc40e9871710de076c27487cb0fe60d1c10a86c5158e29bc56881e5157108565388ac915a62aec0f2c0af0a65074e03d807f00ea4fc405e835309fe0c6c051837905e6233c0bb86c508361dcc381870f03b610ac0e9885c83b70d4c1bc82f3119e0bd4170824f0f561d3432a865f051a3e5a0e9c0ab049e43c46188693063601bc5aa8b8304ae0d2475681db101d05de03a807f06a60de417988cf00f605dc58f8cbb1962190c6424177a76a1c0c384870f0f0205dc6198f011b6a16cc5c24177975639fc2d9839882a7054c3628a5900fe093c18d86c50ee6074c1bc82f505c21c0c387807b02ee16743a6934b051a474406188a50f99074e18d86c50ee61c0c387807b100601ec03786c082ef1c0c387848916ea01bc714415380f64fc40a98a7115da205456492e515a605ae05785b50d22138c78086bd01961df4387846302ed054e9f8807f00f6054c244816b19ae2c7c65d8cb11946) (ReplayFast.packedGroup 6 0x1d9460b410d80ae13f405081470469039e0008fa28167000405940d1a0ce48dc07690ea818f039c8a440b580020472059cba502a639e2047c001189101ce0008c1680db1d7c07480f12085012e88183b7222901260bf805709fa023c19981810096031c0e48049070a09343a281ff016a05b498f806d00e61bec0594049818e012c126805709fa04341999369050e4c7c024921103f9031e06c804a816710ac3df404b80963c9c068404b80ae13f4047833309f6196c063804b027a04d4059817301bb129423c40c78002015c27e808f0f96196c27d80c71e4e060409b847d0c221fdc1b986bf0a0a0cec1628f1b01ba03e658180958002025418b83630eb21c3c0d98c2c81bb000467f8de716c637cc17787a881b7000489540c79e4e031c068c1810415033e9058ba4818f015c27e808f09f6196c086804b028a201a025c47d272a1bf421c804a81273b6405f408f83023c9c049808f0666015c27e815b022e13ec8c1824d0bc217f41338f5e811f0004793805709fa024c8c18dc7018e3f4c04780cf048a025418b9008812b00046c48dc91cee02543f140cf800234f2063c0012306371c27d8cff1aae383c6f38b631b360324348831d02ae0d2c12b8df307aa107478983c104b61c4438986450daa1d1c152408f80022e8202bc00100ae060404740bb9bae37bc065872e8163365c2438d9080af0604000801f00ae02ec0588d4b02fe355c0678d8b0d8e362479380c6819f00046ab8d4b0dce031e6398b4126fa3cd417640b1800202c494f817f15c902ee0008d8700af05fc00f805700ee02ec36380c700f600041a080cf08064df4322933919021b946dc40cf8002372c3b18cd0818f015c04386a1003e1b9c10540bb803e021c02b929f0d42082a05ccadb0fd21e047808df280af015c053c001188d015e00080a700ae2c0c0008bf700024df4153405780ae02c648592a1046a189c2dd85930545029e0008057003e029c0588e991746000494f83f31b9102c600f80010ab63122053c0011c1e156c708405780ae01940008f27066e13b434980771742333412380a70506027473a82411cb5029e00081571d0610b473a81b30e321c6c72d406580023a5202bc0011d2e015c0008dc7003e2c0c00084030c8a4ce45fb405780023a5419b84df07c2007e0c0800100ae02e40bf800100ae007c04780011a962d046ab8345025213bc064817d0e2a1bd4053831726fa0192053c001014e35d4639824b1ad1007e0bf80b100ae02940008d57003e1b1c2898d8a803f00045a08d571dc61c4439982451b123c9c9508d69003e31ca05cc08f10c102c602b80a50002361a053c0011e4e3622052c001011d015e0c0805700f700045814057830200045e9807b00ae1a849a1826900ae01ec1ae80a1063a0194000851326f902860c08086812b07043ac40878002311203dc18100f501fe1218c8880f705fc03bc001180d015e0c0800117a6060402b4065848a0cfc7978ee280af0004623800100ae019403b8f27258901de26f8ee30e224a8416587330b5e000461283051779019600080651e4e2c645bf92a1015e16bc9c187370eae2e849c78b93171613241fa40658002091426f8ee300421c4438a92a105961ccc37a85af00ca3124000852f1b7236bc1258c8080cb000472d83051999015e02b817f000201940c08e0e80cb00040c08b631bce33fc89687151e4e1bd41258c9080af00040c0817f1be5013e0658db68097044c00783e880930ccc05992ca803b0074515403586820f6a00ec0cd1465001e3a180cd01922e3a000c007003a00d43d08001009e012c3648ba900922e62025c001009e007401a87a116ca2d7c024c2ff018d00d60038001009e01dc5a386c9166d007602580078002001c00e81970c5e1e849fb401f8b5e0c4c760401d80ee0004003804f16860abc11d80c7167d001e00380010ffd001e03b804f00022cdc003819716c9001e000804f00ca007405080a900ee001c59b401d8002013c03b8b3701b60194003c44b28290006027804900021084212800700f60b7c03f862b03aa1c1c3648426800f013c00e4001809e13fc03f80010d2e01fc00087a10092013c003881d00ae05da003c049009e007405780070682091c2c48334800f01fc00392a10b5e0124027801d015e0cd40658e9d0efa0ba470a400180fe01240278077014a000429b8087003e1b241a082471ade02bc2c48d7a803f01fc00392a100ee012402780a51216187419b938f09be00d411a815b000214dc34c84ff1aaa122c0cd8d4f003e0252043c04f00ee021a03dc04f00ee35ec3648d52800301dc024804f014a01fc00086410cae12146c186c91aa9000602480770002013c052807f00f61b2422a86e303a631e2052cd590d92363a043cc790d92319a03fc0490097013c3c14049809e012402581970dfe01fc02486e7009e012c25d80a90896065c9e38485010e1b2c1a08e391ca2330c7358f130b3a02bc06585850e29021e9e38e010f361b3c0b5886880ff0124025844b032e01dc000804f097602a403f86cb10d901fe2428de31c020344434404b8092013c03b804b02f6156c157823b000202a42a487150dea12146b88d65049631ba025c049009e01dc03f80750cae4e1c1bf80010b92012c63b86cb18cd01fe03f8421009e01dc6bc86cb1aa501fe02484e900ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2410b80130bf6164c2cc84d723524b9c30e86850cfe0bcc17882f5017e0af415d823901fe0892009c2c701b6054c29781e7002616742c985e50bda08d41369309022614dc30785ab0bc5044e03b822d017a02bc87690f121ea0f8c09b401381b6054c00985bf0b760a8a009c0db2542004c0bc818680270b1c06d8153002605c430192a105b21a3c37485c90a5e08fc157811304f601e412994170436012c03d812102da00dc0e941138236066c5258189022604648a9834d019a0db408b417181b6054c00982c705b21ff206dc2e90bd216ec2df81d9058e48c42e480db0f4605c411782af01b20604169422f84f607bc0ce86d912160014343868f017a4c2c054828b028a052c0d082ed045e199c57c42ed8b16409407890be82e30ba40ec81710d4e019a0b8c1d909ae100498c40db85d20bb40b886290c3a036c0fc42ed83b20b1c1e842e9a3520abc55b81d9058e180c918825285432db45928b6b16ee0a8458841d9858e135c0f7819d246216742c985e50bda1e8c11a91a9156e4b9c34282af0cfe0bcc178830f045a0aec91580a901b20b4c0a4814303b10b4e05e80e283b34eec0ec883717da36ac6db8a99169a508474242c78bce4a841698153246210a4018930b04da0b1c313838b156e0abc2f585ef033d0b4e1638627055e179c950826d0bd617bc98482d3246210a4018838b2616067e9dd82e9033d0b4e2f785e725424c240c342c78bce46a40a9823b85b2075411d42af8c4e193a11dd1a9085508460c08a4a8307292c18a8521017633940c1821116d62c943958b6c8423303c2908ce503420c5489e8e850e061bdc683870f0eb6091477181c700ea12ec6af41839c422dd47428e288177292c36c81830a42068405d867319ea336c5928211048e48c462a4211830633d40e380210eb602a437b8211165e342205dc1ef082e1b640c18521034208ec15780a9058e353c5ac93ad01750b1e91886d905a6091416342d3967231a46af85411ab90b1e29081a1058e1f8c3ad86f7165e1d64387834503060b4c17d802101920bb405442fb96de4a6c58842ed8ace1eda12dc3d504b506861768d91030a0682176cda305da2d22177c62723510bb60d08181152a0c541a08e851b490bae1c7936307190ba61d183ad24810b9e195866e82f30c9c128866f02a5049617a82f306a613d41a7870f0fde05e4452812501860af47ef91d082cb04ec0b281350ac204da16ec07b019604d20a9c0a5026e085c0bf813b02a6059403d83470ac204d216dc17f009108ce04a823281cf1704146879280ef039c03b40af854a02bc0b641238192032c09142d382aa0c440558498859b0934976421987aa10741f84147828e312a02dc51f00b5051e61b861717cd02be05780ab028d075e0eb821881b71674214857f0fb212a2025c423054a036c02542b7856e1062164c6251a25076e15281db01562a9a15bc72100a250ca153c2a7231a0edc8c942a7875a0e8c8c742a5815a02bc52042898486056a143c4cd1c3508562228214850b011c9c24283889a0e34023815085030a0492e83bb24bd0a061db83b324d1098619f826084fb12bc285427b84f60ef41dd83a9211509ee35b83bf075e4a12134c4b324cd099e2338469239d098e17887c684c30d0457841cb8612072a12bd439027a1ac2125c04d27610906a1d83b9075e48f2118d2f5075e0efc9254229905e111c705422788ea1c0425e421fa7d21c9a10dc24f02c1058e07d92a502c508662ea80ab1591085e0c380a5009107b613082df03d908561db92df0ec1084621884d70d3213dc1ec836f105612f42d384090281081e064834b27263e0c1034001800214aa02fc00100bd083e000820e840b000416441ff80023aaa0f2c0011a7d074e0008e4283a3000424741c18002124a0dfc001091906e60008494834300046d3419b800238ba0ccc0011725065e0008dbe832b00046fe418f80023a0a0c4c0011c6d05f60008e8e82f700046ec4177800235f20b9c001199d05b60008caa82d7000465f416580022f920b0c00117a5056e0008bbc82a700045fb414780022b0a09dc00114a904de0008c24826b000461641238002348a090c0011cbd04760008cd08237000471e41198002389a08bc0011c3d044e0008d0c82232acc0568dea821b005c39240f9851a116c11c40db871a46ac0239032819f1a7434f80be816b02d405cca41015e293205ac0ab015a2ed2059c4690151025617881be80cf053c347404983020284024805709fa019c1fd811b0002185404a8c911c1e02e46f3409580021d9c9ce80950ca202cc08b86c701b6397c73c859d015e133c2998e3c816700046678e991cba39dc123865280cf000407c810d030201240338c911aae37f46ec8e0f1bce185c05785b515b61fac08840958002033a033c00100ae13f402480a10302043407c815b0f9610ac7bc80b30d3613ec32d938706e6019c343868d016a129425a82c5029e0254286876516e502ce0008f79016503e608681810142012402b84fd000203e46488d571bfa383c6f38617017103e6000859d01b6196c9c385190d1a02d47b582c501f1036e000939d0dd202ce06d81170fce1d6438780b30226482a08bc0010511036e00080db0d8e211a089c001016606cc3638e76821b0004241810d0302015c27e80a112161f54342814f0856) (ReplayFast.packedGroup 6 0x72a0ebd1ab043d074e179883a803f082400f40cf8bbe208a00ac0cf0029071e73186c71cc1071673e86c71cf506f62a9863681bb010c120822d04610126024862109f6037428585eb0cb61a340a287b681bb13ec32d80dc836f0ecc021404984aa061c25d82550091009697380250d5106d6054933b00e906a632a871e834311a423391b8833f455406f90fa800b4a648e4847f08d602a40028074833746dc235925283134714235929081f303e43e88af081f303240658bce818f1634021406d80da1d7c063906681a3034407c902c830732b41238de882f7075c65841719c921b1c72380131c8903fe42c80fe82d3091c62b414d976a091c5ff412788621d0425e4121a4c6462c92f915924da102c2228e6882371d941e98042822f0e54021411399aa19346414109836e042486c81df221d04260ee81e1240103e607880eb21f9036e6268c0901331b1c625407387a209ec02140558ed203e201dc6070075012e0a68043808601cc6e98073008602646ef848102f613e49788dd50b920154525804b1bba0c8c3248b588133010c03980990096377204cc073008601542808a4b1baa1534381870f013102e60568fbc80e7061403940b1868e3a1204cc04300de2d62021cc190086015403980b10305010e058809900e6344412280131c7e388c02184171c56033438e821080870264039804309ee388c0588d11048a142c26c8a4b0e7a02b438486f5240e38aa058c0b101323072058c67300e5026602586c7183501560c080728097004c60c40438086377c71d805714962ddc18a83411c463a147154043830a046a01bc4a52741004e04c815309ae05a401b80130b261a0c9aa91a90d5a17c40fc80430a15004e01b81690132054c91886d90302053c0a580bd00aa117c12b804b0026045c05888d701b602e207fc2a51511036e0848858816302c488283b9206902c610a83bf205d004e04c815302d2015412b804b0026117c9188181017a00dc0a2814b029e068498580b115f102ee0fc91a8816307043ce87b9016242ec8619367218102c60e0879f0dda02c409380bb241240d205dc1c10f3a1bba058d0d1042a432a02ac09902a61b6401b82e1015205a40c080550176036a02ac09902a600dc17092310296053c0b480550f4618a4468826d08b20bc417a85f5264e08c4006936905524eea02ac14d00970e2c9f482ee806f05a404c815324621b6400981850302012c2cc85930f9e02f401b8171082e07cc2f885f702260e2c8d481bd0242185430e867f017e03fc0c480b100aa4e520c4d3bb01b214d40c49243248a48648f0914b03c607120c4c3b9054a4eec60f84f306020b246738cf719ba182453c4171806e02640a98181246202f402585930b3206140b484d70026067428587a3015212bc1c5812103f217cc30e86ad05e20bd47cb93bb02e2121c46b4171a1e20ecc876412189ae05c201bc0370096164c2cc809902a606040c281692462135c00980bd261602c428584af024217cc0b8d1a925ce187417a8730824302640a98169030a012c01b8181246202f498580b10f4602a405d81a10b26135c36c801304424cbc35682f1061e0bd40908f970e0606d415040b18132054c05492310be217dc08991a9277619fc877846721f100de04c815302d2060405d804b246206140ce8113277600da025c09902a606040c2816924621b640098f770d1e1a3431380bd071606240258143029a036c054805d0b7603fc0d48054809702640a9868d0d1e189c0c481691eee012c1c58507030248c420b934b030a1b64009819b015214540e9815100f202c42fa80db033e4b1c11b40b182a6135c91892e70bf60c3c11f81d9054e071c2438171025202c46a48dab1b6e2a6432e8560838f14d407d86f30dea1bdc3ae8771090e2d340e38b3e83b34c2c8f8812083a705240a680da833702640a984d7002601742dd92e705ea16b425a847a8313132c194417182e247041d191c482e307fc1d691be809702640a9868f0c4e48c436c81a902d202640a9868f0c4e3ddc1c5819d03de0614054818124621b640b8814902e201e405e80db054e0a049b5827100962f7a0b8c27b01b505a604c815308521674294814f07a1045e08b83bf0772463a08bd055076e4142089c09902a6135c00985f10b2617dc97382f107ed036e0d08bfd183a2f742558af8806f083c1508c11176600dc5e54099813216ec2df82a301b6135c04c85f10b2607e49d0826481b7036c16b80990b7e16ec1458cb52611036e0c381e70091026616c80130132171408982cb094e3b6405f85930539026604c80db0c4e045c15140db8026045c11d85f88133026495084d701b6079c29781870436058e102816500f50266950933b030e004c973933b022e17e406d92a104da079c21480988243292c3688169107a0a1a04cc51d071603fc0d482d904a60bd418782f105e6105c11f868d0cc602a404c8223044a0ae204cc23d0fc202f404c930b054a14d460f83950196456c1db916081330464090911121b2443486691010aca07fc03083b70132058c525412188d2432c86890d3076e0dd208cd0af08d2429208bc11301b64a8400985990bee164c05f811704a6061c22d84d704fa16b208bc5990b26044c05f80db00264cec2b6824f06ca0b5c253867f05760c0c2d641138c3a099425286a881b7)) (q (ReplayFast.packedGroup 6 0x4402038d08101d6441200cd2c7029e023c092818100fa042c08c8019016e0b2c36b825f00e2160c14c8277016a05240a18013025a43448608121221a44141da91208033023c9638125030201f40858119246200642f385f1010a07f407c82ed02d902162f892c702b20a7c07c818a8033023c91892c7029e08fc100804502b20214119801901f2141c2848149031608041bb832d04060c0c0e6828f039608ec306843b0b2604ba085c10b258e0b5a085c11d016e09dc26b810b0cc104763d6823f005e069c10081d70ab2406c2f385f1264e16f4007800d26d20f742838009056e047405481fd01f2074481e8469208d07f60fe82f105990b5e11f845d0b2201c416587ad04010b2e11f93bb046e02d4018411985ae01f408c828985ca0394174411982320b5c03e8125011e1b5c12f8583093a050c0548189025a03840c5411985ae023c26a807d024a060414480b70ce60b2c07c82eb276610c405482e902860464176c0b1048a2f340568a4285d70524174c1ff05c90a2616b841700fa023c0928181047e042c14480e101f208dc11980308513023c0928181051108ce14f81c904650b9616480e103810b5e0618417011e04940c080d90ce6042c14442c9a05e077c818428981620a2452d82b38d8e2962144c65d051230ac158c6c718510a2618a873d015a134438187090e1e1e1c37a878101ea0a2457e8b0907aa086427881e7081d0a2674288a5186502c66008a4915ee302c5f68bff064602c213bd3dd04ee30045248bed17fe3a040584277848e19742d2858127ca3a145da410b8f4248c49ee810b04de091c32e85a50b0215845da426f980229245f6864317fd01f6047818102ea01f2134c68105c501f60478181021a01f2128cdf501962d92127c6c7186108c6584822f8d8e2c1a114c1f3043e44c48a3915505362fca112c22522d207cc8b0422583b208148af418b8316456c11191608317077c102915c80fb062c0478181002e08fc07c80e901ca01f4039908903be092c83f407d8fea02f40e4807d05520bc411481df040a08948404229a0fa088c84582258bd617c40018d408317062c07881cf03f707ec0ffc043041e456a0fdd17b03a3083c0ee9160839f083c8af407d839201f400b82f10551062e0c5904903e6411a0c5c18b038341140ef9046831745ec8258205208d05b6856822321650586096910d03be4412096c20504464402092c185011d0476a1984351081023e043818b00f6085c0bc823f05c2004c0bf81530a264104096830f02c204ec047811d024a1c0c203816c811f08fc768808f024a1c0a0c5c21702f20a22096c1730486079443180a680af015c27e4113a6d2038a030c0610151043e0a38c092462091c5df410b97b6091c9188bae81fb48c464940b78ce64eea045c1cf039202da044cbf90c9a3132030c229048e044a01fc445007e151c0c5806101fa07443cc87970f161be415985750712043c085808901164e6c09683eb04de09dc2d483470e1506fe0df8215036e41a20dfd06d008648fa035c06b20da083c924406b83e60854835403d85a600f48f183c523ce15a40ff81c10f2e493c0ff806901820b4c112822f07fe0ff403581fb226d00f60ff82d3037e435c8f1803d04620b943ba423183fe01a406082d30d2a08948ce83ff06d244da01ec2d300d247841e491e3018215cc2bb91ed23aa01c412f868b0292050c1278357056245dc89b808d119e11141ff803d1cd106fe8f082d303fe00e403480c107ca06fc22282c8837f06fc96e823083ff09448f1406985a60f1c1e191e723c647840ff917705ae0b4c1e391e7078647848f1856903fe45dc09f919d038201a413442e5a622070216bc469027e4672169d1e3040a479c0ef861b23c10b260a4917684a311a412842c7806e070a134d1df045d06e62218bf525ba06e2128c1432339093e2b7857703f747ac0fd91d484773e3c2938502843711bc2348268800b08ec0024207885206720b2c21f0f61058e128817f017a0b1c127816301b2081c24b821b014a01ec1a58164840f03e415285c90bd217bc85a90b107ce0af420e8a4f15fa081c5db416382fe061410d80a502c50b1e0c28136857b2f3420e8bce85771a3c34682a10c0106660cc82c716bd06660cc8b9700262e520ccc199030228d45bd81990576091c1228b1516560af43398b9885771cf438486f5015a1a840cc82bb173219cc5959207170d0b1e0c28198857b066491882bb8d8e2e5a15cc32306422902157c7dd27010a9e126809505990a8e2de82a28543182c31140998132313214ec079185e09ec613428b95e62f7c522827b17c1057e51780ad16b505760af815d08810a1e02382ea8503008c7a3427d894a070a13dc0ad0196107407a86f10de61c3c37b826d85ca3c4a133d17308d24642132d10b08d2433a12bc047071a00b626a802c84ab47fc0ef91fa8483432423490ee847711a423391d2847349040ef924a846b081491e41c1873e0702118c39f070506fe1cf81be83730e7c0dc422f873e0e72112c39f072d010e1dc804284470edc02142218846010a10fc41f008508561de80428423121c021420f875e010a102c3ad008507ce1d4804283cf0e9c02141e3874a010a0efc3a3008507761df804283b30eec021418984ce06220bdc5d502f504ae2b5812a81cf093407341cb8616) (ReplayFast.packedGroup 6 0x8446f48de30892112c1378d508047008403f80a900e2031408b80cb09de007c27c841703661c5438986df0dba031c20785c9093e0f5435d80230c8a11cc0948bf0818b307c20b801f004201fc05480c5019229ec39e87030e1e2b9c67485211a49032620b80c9048a0b3c52740c599f2068c6f08aa91dc6134438884c10dee322c89e92311bed01fe010801f00e2105c024807f018a33e40d18de1155202b426884c1191648c46fb913d0e061c2438786f50f020aac07a849b00860fc2062ce451a4a032412282cf159d01fe0248c27003e01fc0d987150dbe1c443bf86f7019613cc02480d909f21cf480a85c925e20bc417e80c51e02290454181b30e2a1bd41a080cb09e601c420b8245034a3c1404e81ff0f5a06aa062c01f09f2032c20b83d5078219ac33281b30e2a1b7c27990150b924bc417880a30e221bdc39e8a588147135c41f407fa3060084062807f19ee29d46718d03068e18bc2b08cd880ff032c2798021003e105c1a580a31bd648c403f81db0349028e89687150dbe1c443bf80cb09e6008400f84f900e2105c1ea825b0f52103c2e4866b25e20bc408884d7014504461ea8ab30222134413d81e707e103168c180210d4202c2051c4cb018900860c2801f811e029416d84170276061c0bc8123003e4b040ad401f824601c4010841702a606448c1817303ca05f422782430696007c051813a826f17c41514065865a508c10185fb0606164c00ac5cd0029008603286a1026e01d41088199031e015c04785130276065c0528ae702ee1c4401086f7032a3b440bc816a80cb054c289808b02a6019413f814d02b217a4173821682b3180c9508163030d05362f685e525420b9c0c34137a306054a09ac1a1033501fe0b4807e81af060405282da814f029c06b820524e901a69ac80688217042c93e412f825e421c0ef9090825f083c0219276824348cc0ef9234823b452c0ef914c8233046483f820f24e1046602181df2111042e0219098821305c46f040f781ee08140ee908c81ef4274107928c81d303a484681df210503a6021820f24e9035e053927e8113022461f40b7862a0c4c52040a18142198c09c86fc8143460c050818709ae036a057c16305cd01de0b18076814f088c0ef928c814702ac0d24093841e0422048c20f03be41a203dc239044608d203bc179014a01dc0bf8013026a029c03d815b0276032c269816480ef004c03b408b80e210aa041c0870026144c105407780e2167417094310c061db415d874d0b8d01c6041842902c601c4173815280e3020c214817900e205fc057841705ba03dc379877f00ed020e214821680fb0a54049407782b604dc09a8f01014d01c6214808e80db00249e7406180c200cc9ee8077016e01c4606834f03022924768806d0e0501c69ee807700c206045208033057202dc64b834f029a3a14645406d8e1e3c4c60040618066091c03b80b700e100ce019824700c100ce03693dd00ee02dc00c8c03181a302c0c0834f006629245ed8c010ac20532036d3dd00ee02dc5d88c0d0302292406b8c0080c32f040098bbe80b320342358467238500660748018803709c48cb4019811e0064214808f003208fc036814f00364eec0518090803708fc03e801900da02040478673029e016433b82070106006c0c0808b00c20aa203ec08f003210a408580e900fa01b2085c08f003210a42ce80e90d1a053c03640e9811e06040ba801a8147167410981d50d1a17043b682a080e31b1c5e14059802619cc109859d03aa1dec02c85db22da4d2c097838704d501b6051823f01c6027403680e900323f6c038406d80e608fc085806d003216741b08c08821701cc11f80a301c6023c00c81810b3a165417181190216179404886730bb606ec06d410b8216412411f904f046e083415e4119802e4c02085d03f01d24192051c08f047e01e40718125021619cc0c080bd014648c4030c33b01620184118410b80f2049407280f1039e3f6c04840a3817a07242e5407d960a023c0c0829d14ad01c65fc8c2f01462c1200dc08f024a060400c842900364eec91880f901b202c412282bd179a08ac521401b811e04940c086730036197403093dd161248c41174061848e018452d8a4124620aca030c061029a30ac91882b080c30c547428c330b4a48c4127401b811e04940c080190ce610a40588c0117fe292400982072462107405680610cee446200cc01901d2006c038825f029e4b1c0a18228803301c400c807d011e049401b8143038602a413280e1258e02ce8af8469226501c600d801900fa0494047823f01c601c4059810b2112077c83f85530b3e15ec84d8467015213dc0a09369072102ce03e801900e202cc085c0eb041e442a059c01b0b3201f400c823f00e2038c84481df20fe4da41c7407181e203bc01cc1f32061006e00c8073003201f400d92c70449006e07480e12216081488a40198032023c092818100fa042c03885eb0be2021408c828901b20824339807d0512317c092801b210a41f484181e1023a051401c905708fe02ca08ed06120ea0d8412440398fae1a0c3bb401b83be00e4846908f20c60fb47bf85450b4206342b887bd0f861f1400d876b03d218141c49093088615ec848867f0ce9046604282c880e3042c0388085023101c610281df00e1046683e8223211502160758043041e))) (q (q (ReplayFast.packedGroup 6 0x9a005d17b013e002c013c20f221d002e00581bd013e19fc341820f232a499494a827501ae45ec2fb87ad045a0804070400b8f5a027c1078027045a03d490085eb2526014c0de9195001612d4a0987790d0a499413886b517d5002e21e9195001600ec94a400b9fde002c057800881c31d2c2d880fe813f03dc074917b206e4ec42fb936920e20384826407d8bda027c03e8252825701d405581b4824304848498205213d048610781dd252103ae88581df2205020e075820f010503ae835820520dd0286194805280d303ac034404381424904021906e8233035c1524113845a0b0c03940a381460462047c0c9015102262bd81630bee00dc04780a90112044c02c928b041e050c84d4113811215ec0db81f3042a49e430d9092821f093429c40898af617dc01b808f0af2014c2c9857d021e053c0a182bf0111043e0b1857b0bee00dc04780a90af2014c2c98467021e422484786b5043e39f2087c215274a4a22081c21f185d03ae07581df24bd03ae0f1813880d301a4931409f817e0a343dd401b8ff2006a034c22324b50106020814902da050c02083c302d5017629f86c70345013e25380c68083010402780710791013e0a1804102ca129407d83c7018d01060a18165086e12d4252847f0292053c06480fb0002027c027857b018e17c42fb85eb258e08dc08780490026166433f805d00fa16b408193bb0082048403480ea821f059425280fb08fe031c2bd81af003e2c12053c0a703b2043a053c0a703e606dc93940a7822649ea027c14902de050c000809f01a2053c06b845f009e04340538171040a488c92f93772381029e0ef844504464714931910d244e0a6c0568a98809f050c0b284a501f6031c0a4816f0002027c23f80d1029e032422f92c70032062c03d81730bea17bc053845f0cbe1b5c027817102564a04911925f2382102c14d8da882e7013c0b882052446497c8e0829b160a032c6dd4171a4e6496c8df82c12441013e0ef8445044647149318aff009e0a6c913416f82de077c111919282df463c102918c82b303ec0634139840a496a095c2050a76496c8df812b244103be0778b648227077c942410f840a088c93840e38226043c071864a821f044c048806b01f604ec08780c7006e05ac2538479028a158c204828f0b1d043e089810f012204e40ac857b0b3d056607d8158827304ec07d8595035e05140a183cb0272056601b84788273158c8d18290822704f40b5410f827205aa078c0b90efa1e14387870d04d903be6f48ab104f637d2076c25902f61b1c0ed406b80d6050c0b540eb97d22fac3638bda81a310c40ac406b80d6156403985f3012203b2035c0c9023617cc03587cb0b3a00640df406b8276032408d85e50a9e035c071806b0b7a1e4406d406b823602442f9813b017a4dd4068874b00d606fc0c1836104420df488140e3828a05aa035c0bd01d6038c03080d901de048c152806a81df43b40dc902a81db3c7c0898392807f051c01f40eb81da03bc88b80eb213103be07880ef207103b687b925501da41ca052c10f03e60292087d25d03be498203bc10f00ed05b6143807682d70b1c03b40fd81fa01da0b4c2af00ed0016002807682cb070c03b402d805a01da0adc25700ed05669d9807682a750e403b4151908201da01bc03700ed053615b80768277067403b405380a601da098d38100ed04b68d48076825305bc03b41238ce601da088c49d00ed042e0f78076806300c403b4109a46201da080c7dd00ed03ee27b807681eb135403b40f389f201da064c18500ed031e28580768177142403b40af8a0e01da055c4d700ed02960db925a814307741119068812304c403b408f83e201da045d07b040a41da025c3cf0095021e04380912479021e048804320d501de0438217011e01da041c1dd249501b607988a4807b00f492b91870bae48e2035c1c71bd100fe036810a800304e401f8001011611fc3388185230606b405d87cb01b50006000806b09ee0284285406b810600068c1803f035a1f2c09c835105aa0614000843102c6023c1b5935d08c21f7c2518457029201aa000c0a5015e058c047800124a207cc92a40a3842a07cc0db907c80db08540db9086807f00fc3e58086807f04e427b920d007e1f2c09c806d05a211449dc935508fe064c025406d807e1f2c09c815122f2012c03685f1058d01b627b855108fe11ec3348563094a009201fc4f70f9604e413e850b08fe50e4334806d007e1cb42f88024807f01b409c814f08fe19c43349439030205243e5845f0506028c0fc92310c7e029c05e855f258e1d2c0b6812d04aa3bdc86091051de600fc868406d827213dc0a7847b097212dc25a847f0cd250e40c2818104fa142c0a491830f96158c036863d04ba3e3c178832d020202f4963806100f64e643a5816d00fe02ac0e28b5c81470cc405140c58eda0aea055d3a7008e02ac096910c8157102c88481e3223901fe010801f0196008c03f8aa915a61b1c5688013159d01fe00f802100fe322c65d86c7196e004c65c407f882e007c010807902121344a0387090dea018407d4023854a32940558abc80430614045401f803e19cc045401f803e060401080d902ae01c420b807f015213bc06280cb022e3cac01180c707aa06c420784630f121e3c3a8871909a244b453a40c7804601c4010807f0152) (ReplayFast.packedGroup 6 0x1d2c2cf82c90aaa154402d81430292053c0028459052201dc09a401781b214e400b82450239005e5418b311a3209ec692400b8002002400385f700ae01e4043800b002e4c7c07281fa802b07dc05e81c90006207c400400b80f2002400385f7010a021a003c001011e002c03c80070002015c00a80c9029e01a4077836100f6043496381610316043c3a54015802a002c003800100ae011c3d6838f0aba016c03c81430292053c0b380050522086c1398d7716862a3c13d8d6a802b001c0048123003e00540648b65048a2cc200ac015000e048c06c853903150056004801f01e6002c0038001008e1eb41c7855d028605240a780150bde0a040294015852204d42c582d31e8e0a5c01e82791685002e000800b0152058c09280828017001c61784eb00960dec00380010012015c6138a57160a02b426880210196086460493531dcd001e0008057000e002c347804b22f2157475493af071e16c49b480150036083c0ee81d101be443200dc04b0f5a00ec145827120be081482d40158116083c0cf400b800e012c16c82df05c2001c0008009002601d402b841700161a1c00a838f020e048c00f93d115ee289c57d80f9059d00563d682df009a014400a801d03ba416c01d90310036424200ed19323fe4434947801b84f22f7c0568a44802b0b6416f82e1058a045c008cc0117c2307c5f98a4f0d560064382400b84d215741c78011031208140c4812103ba11ac82c4007829e1a3c0038047245d001e004800101924d2c3468057021a4b1c0c5800b002a17d40b0801b054e1444003801d015a2de40668b26800f004c003801f0a7e1b1c073401b80fe14d200ac0090002015c064800b0d1e01ec2fd855700c204dc00c400b821a4d2c347868d0bce17bc2bf807b00c2074c10080950056011400a8f7a8013002c00d8067014e002c00d806700120004012814f014a16642c98149028603240548057016a00b401392c70b3201e41bb828b011a080413885e50b7a099c0508092805b4b1c2cc85ed005a093429680a1012603e4059402d8be616642c9807d095e013a013c32d03da02fc14a81f480370024005807300020324051802d0b2600dc054805702264ec40de87ad01ea05449b481310c3e19fc0498097016a03e414a80268017006c0a780a300e6002c07980c701ea08b2005c01b029e01cc0518001019202a411680930015006e064801a805b00b4885820f206500b610a8038804b03ac0f981b72201006e08180010152006c016807302920092016c00127624ea4007800d050a15ec2be85790112004443280d30a72025a00dc0010152015c05380a300f2050c0a480590af6167c2aa85510c96030400d828a804b00dc0ad400b8296051402c80af00c500260008057002e1c94051824b00e5000606b8043004a00043a58008800310c400580e10086000407d802d02a204f423d402d81f610c407a81cb01221eb48bc855d005a4ebc00781ab05ee0be41b88127044e054a004c0250192024420b8043017a00c401a80090f4200fc091801f0a722e9c5878a3b0e3a2e0201fc7a10192010c06d4009801603848bc84310086000407d82ad007e05048bc802d001e3f24292857b07ba002477582051de900fe005804306ce4cc42a14035819210c407a800b01c2010c00080fb02a2053485081bd027a147c28d85fb26e219d40918252804b002c07087ad00860b0c1168ea9089a46ac9f4812d004a00d43a5803f00820a4c0a34041806a4bcc0188112807f40e40ee911e806b4fa48d587ad03ae098c97985ef0225009600580e11d524fa40968043004a1d2c0eb816301b50096070800100160e2c02187771d524fa4096851b23560b0c07d81af028a4ffc0a391252072017c889400b8082012c020803f0be2012402180fb0176002c39686a9004a183430584788017012402180fb001615442b186af0c71002e01f80c901c217c40058043025e1a8c70980e10086012401f85f10bee002c09786a301ba035c000803506be2e9c5748e7b1d0a398201fc0490086038409d806b0082038c31e803e80d7010408d404981a2047c07a843108a6010c070800101f601240a086eb0c1615ec1b38674809303440a9813f0095010e06b80130092038400080ff0082032409e80190232010c07a85b1086204443758456808703ec97e859901c2010c0354119828a0324347804b02323aa207fc04101c2000406480190272010c07f41398192035c009804901c2000408cc5b101d103fe07f80c901f606a4070828300961664035c0dd009f164c2fb804f00f9010e070806b27d217c42fa804281ff038400082e105be012406b801301d103de6fb8ab316ce09ec6f540e78186068c073824d046503a6058865d01d21b1c5f58b0914b630cc2b08c2a81d330a452c8c31160e15845f440e180e20324074859d027601ac06b80db0b3616740388159094e03dc07085fe81ef048c2f682531db21e42074c04100e201ca070c5c918122c146178a57184e0c5432440938126087c0708013185d03860648c310d8e3002057c4330c160542033c04705864ec41c7862d00cd027e3638b848127087c1108e488037006c935403ba0aa08148294027849a0802005c027041e009c0058215250d009e005908d03e6425a005c0f701d2027c005802722f61eb42fb8093040204646564027a2f6)) (q (ReplayFast.packedGroup 5 0x44bc777809d0e22026c3f280290d4a04542d7937b0bf1003611f80090006001c2ce80130192035c0388001049a0a342fc85af0ede19f422d8357047a030c076800d147e1b1c517400d801a0d04363872315a61074564400d956a076c036400b94b61b1c52440098006001c2ce801300e20324005800f1bd6002438886f70a1e356c22582df0ff9002606480070026002400093eb0a2600340378df6801f002c004800700260d0418a8c291d0a30c2005c0070026035c52c40098006032400280d7000e004c51e815516ce16740388b83015a20f426887030e121fbc3c0800917561a4c276834300162ccc5c783d5017221142d78199019e17e2005c007002603245b380091756035c51e8b83015a20f4381878725722e3a004c0c901ae001c0098a3d16ce2e0c056883d0e121bd40918b33048a003a003c0030192035c038800b0246042c0048007147a2ccc5c18b67048a02b441e87090dea003e9038b8e800f002400180710016042c06b800f15d23984003801a801f001427780090006002c038810b0246032406b8d03156637ac00a82aa8013002c09180c901ae005c0048ab10d8634042a6834b001d0026002801709de055c3488003001603cc094812301ae00245628a8315ae0aac21687190e362b3a004c3170012005a00dc3410016048c00280ad107a3a14381870f1dc6349200bc00b0246035c00b8a3b17022cc4056883d048a1c2437a92071719005e0648b64802b1c4437b877f09a202b400180c901ae01c400a8df701ee4c0c10c4015880e0c3c06480d70156042497383f90b5e03c2006c0c91bda385c26881091bf2325c065841d00661ec2005c00b0192035c5b28e1515620d3c0068e13001e44f46f4400f81922d9400287030e1e0944777400d8192035c5588b6501fa37d418f8e851bd1002e04c80d7021202dc5828a57001330bc1a08e85184d001e18a831715d10016000808e8007002400080070be204ac004800700064ec4007800d01aa17dc3d685f122f6080430d800100ae00140928060800b00140f5914c800b045c10780232055000e005800100ae000c00280d9002a043407c81c0802b0024001800501b2001c00085f70bd617c402b8015002e02541008149029e0ddc032832d03d9005606493bb010e050c05a8240800b001c2cc85930192002400085f70bd617c402b8015000a08dc00b8143029e1b5c1ab8054802f0a240434005a58e4da4043806104021b6c67740038192002c0008009000e17dc2f585f100ae03bc00b8015000a4b1c9b48087005e0184001882c800b00240008057000e17c42f585f7001603240778017002a048c11b82a70afa) (q (ReplayFast.packedGroup 3 0x147c28d855d0ab212a42fc867d0b92048c00c80b101f2004418b826106c613ac3ac870f0f0e3bbc80a8afa801b003400380030b3a01c47d2400d800e002c16f800300e20b6400980c901ae05a4074400b8006001c2ce80130192035c038800103aa1a349a5855d018a3f6c7d2815d02d2040406384b10016144410e8515056a09348ec83388017001c001807103aa15742ce8fa50202031c27084af02d23f6c0a18149010201e4062823f0d1a18549a58009006e032406b8393001a094c082800b0192002402e80d7001e44bc0af80ad013d003e00480c900ba000c06481330012134c191800501b2001c2ce80710002) (ReplayFast.packedGroup 1 0xc003859d00e20f240048003000e167400980c9000a035c038800100160b1416c82df001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31522 : (runProg 6 (evenMask 217) (s31522,get4 s31522 0) p31522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h64 h72 h76 h79 h80 h84 h99 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4123 u79 79),Z6620,(R u1 Z3 1)⟩,⟨Z1144,Z4671,(R Z7534 u99 99),Z1144⟩,⟨Z1987,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1987,Z1987⟩,⟨(R (R u120 Z2891 120) u128 128),Z5736,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4252 u79 79),Z6842,(R u76 Z176 76)⟩,⟨Z1344,Z5110,Z7755,Z1344⟩,⟨(R (R Z2240 u99 99) u108 108),Z5449,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3082,Z5841,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),Z4383,(R Z6992 u99 99),(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),(R (R (R Z5202 u20 20) u79 79) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2446 44),(R Z5539 u60 60),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3430,Z6086,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4534,Z7210,(R u80 (R u76 Z816 76) 80)⟩,⟨Z1730,(R (R (R Z5282 u60 60) u79 79) u102 102),Z1730,Z1730⟩,⟨(R u113 Z2614 113),Z5636,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3675,Z6372,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4152,Z6704,(R u65 Z29 65)⟩,⟨Z1179,Z4730,(R Z7588 u99 99),Z1179⟩,⟨(R u8 Z2039 8),(R (R (R Z5383 u20 20) u84 84) u102 102),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2976,(R Z5759 u102 102),Z2976,Z2976⟩⟩,⟨⟨(R u8 Z250 8),(R (R Z4291 u20 20) u84 84),Z6876,(R u8 Z250 8)⟩,⟨Z1374,Z5136,Z7846,Z1374⟩,⟨(R u45 Z2312 45),Z5468,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,Z5954,Z3158,Z3158⟩⟩,⟨⟨Z504,Z4419,Z7025,Z504⟩,⟨(R u29 Z1509 29),(R Z5223 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),(R Z5560 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,Z6128,Z3493,Z3493⟩⟩,⟨⟨(R Z907 u20 20),(R Z4560 u103 103),Z7310,(R Z907 u20 20)⟩,⟨Z1819,(R (R Z5304 u60 60) u79 79),Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z5662,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,Z6444,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4196 u79 79),Z6736,(R u65 Z62 65)⟩,⟨Z1203,(R (R Z5073 u20 20) u84 84),Z7646,Z1203⟩,⟨Z2145,(R (R Z5406 u20 20) u84 84),Z2145,Z2145⟩,⟨Z2997,(R (R Z5790 u102 102) u103 103),Z2997,Z2997⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4318,Z6911,(R (R Z299 u72 72) u102 102)⟩,⟨Z1411,(R Z5159 u102 102),Z1411,Z1411⟩,⟨(R u45 Z2330 45),(R Z5491 u60 60),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3261 u128 128),Z6010,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u76 Z594 76),Z4462,Z7089,(R u76 Z594 76)⟩,⟨(R u29 Z1556 29),(R Z5242 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z5580,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3545,Z6184,Z3545,Z3545⟩⟩,⟨⟨(R Z986 u84 84),(R Z4595 u102 102),Z7356,(R Z986 u84 84)⟩,⟨Z1856,(R (R Z5325 u20 20) u84 84),Z1856,Z1856⟩,⟨(R u120 Z2773 120),(R Z5690 u60 60),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3813,Z6496,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4222 u79 79) u103 103),Z6808,(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),Z5091,(R Z7697 u99 99),(R u93 Z1287 93)⟩,⟨(R u44 Z2191 44),(R Z5428 u60 60),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3034,(R (R Z5814 u60 60) u102 102),Z3034,Z3034⟩⟩,⟨⟨(R u8 Z356 8),Z4347,Z6959,(R u8 Z356 8)⟩,⟨(R u76 Z1458 76),Z5182,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨Z2382,Z5520,Z2382,Z2382⟩,⟨Z3337,Z6056,Z3337,Z3337⟩⟩,⟨⟨Z671,Z4515,(R Z7139 u99 99),Z671⟩,⟨(R u64 Z1624 64),(R Z5262 u79 79),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2558 113),Z5616,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,Z6248,Z3620,Z3620⟩⟩,⟨⟨Z1111,(R Z4627 u103 103),Z7502,Z1111⟩,⟨Z1930,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1930,Z1930⟩,⟨(R u120 Z2822 120),(R (R Z5717 u102 102) u103 103),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3868,Z6556,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4130,Z6658,(R u1 Z11 1)⟩,⟨Z1148,Z4691,Z7541,Z1148⟩,⟨Z1995,(R (R (R Z5370 u20 20) u60 60) u84 84),Z1995,Z1995⟩,⟨Z2916,Z5741,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4260 u20 20) u84 84),(R Z6848 u99 99),(R u1 Z195 1)⟩,⟨Z1353,(R Z5118 u102 102),(R Z7772 u99 99),Z1353⟩,⟨(R u44 Z2247 44),(R Z5455 u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z5851 u60 60),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z478,(R Z4391 u103 103),Z6997,Z478⟩,⟨(R u93 Z1496 93),(R (R (R Z5207 u20 20) u79 79) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2476 80),Z5544,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3455,Z6094,Z3455,Z3455⟩⟩,⟨⟨Z830,(R Z4544 u60 60),Z7240,Z830⟩,⟨Z1737,(R (R Z5286 u79 79) u103 103),Z1737,Z1737⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5645,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3682,Z6404,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4158 u103 103),Z6718,(R u65 Z34 65)⟩,⟨Z1184,(R Z5058 u79 79),(R Z7600 u99 99),Z1184⟩,⟨(R u120 Z2073 120),(R (R (R Z5388 u20 20) u84 84) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2984,(R Z5766 u103 103),Z2984,Z2984⟩⟩,⟨⟨(R u8 Z260 8),(R (R Z4295 u20 20) u84 84),Z6889,(R u8 Z260 8)⟩,⟨Z1386,(R Z5140 u103 103),Z1386,Z1386⟩,⟨(R u109 Z2316 109),(R Z5475 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3205 u128 128),Z5966,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z531,Z4432,Z7041,Z531⟩,⟨(R u93 Z1529 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),(R Z5565 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R Z6134 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R Z931 u84 84),Z4568,Z7315,(R Z931 u84 84)⟩,⟨(R u44 Z1823 44),(R (R Z5311 u60 60) u79 79),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2719 113),(R (R Z5672 u102 102) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3756,(R Z6458 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4202 u79 79),Z6740,(R u65 Z66 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5077 u20 20) u84 84),(R Z7652 u99 99),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2156,(R (R Z5411 u20 20) u84 84),Z2156,Z2156⟩,⟨Z3015,(R (R Z5795 u102 102) u103 103),Z3015,Z3015⟩⟩,⟨⟨(R u8 Z308 8),Z4329,Z6920,(R u8 Z308 8)⟩,⟨(R (R Z1436 u12 12) u60 60),(R Z5164 u102 102),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u45 Z2334 45),(R Z5496 u60 60),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3274 64),Z6018,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4478 u102 102),Z7107,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5248 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z5591,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3582,Z6196,Z3582,Z3582⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4603 u102 102),(R Z7367 u99 99),(R u93 Z1070 93)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5329 u20 20) u84 84),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2787,Z5700,Z2787,Z2787⟩,⟨Z3823,Z6514,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4228 u79 79),Z6819,(R u1 Z103 1)⟩,⟨Z1307,Z5096,Z7706,Z1307⟩,⟨(R u44 Z2198 44),Z5433,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3041,(R (R Z5820 u60 60) u103 103),Z3041,Z3041⟩⟩,⟨⟨(R u8 Z363 8),(R Z4360 u60 60),Z6966,(R u8 Z363 8)⟩,⟨(R u29 Z1474 29),(R Z5190 u60 60),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),(R Z5524 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3355,Z6064,Z3355,Z3355⟩⟩,⟨⟨(R Z695 u16 16),(R Z4520 u102 102),Z7146,(R Z695 u16 16)⟩,⟨(R u80 Z1649 80),(R Z5267 u79 79),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2578 49),(R Z5620 u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3637,Z6272,Z3637,Z3637⟩⟩,⟨⟨Z1122,(R (R Z4638 u60 60) u103 103),Z7507,Z1122⟩,⟨Z1940,(R (R Z5350 u20 20) u84 84),Z1940,Z1940⟩,⟨(R u120 Z2870 120),(R (R Z5722 u60 60) u102 102),(R u120 Z2870 120),(R u120 Z2870 120)⟩,⟨Z3877,(R Z6578 u99 99),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4138,Z6674,(R u65 Z21 65)⟩,⟨Z1161,Z4703,Z7555,Z1161⟩,⟨Z2001,(R (R (R Z5374 u20 20) u84 84) u103 103),Z2001,Z2001⟩,⟨(R u113 Z2939 113),Z5746,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4272 u20 20) u84 84),(R Z6853 u99 99),(R u65 Z221 65)⟩,⟨Z1357,Z5125,(R Z7785 u99 99),Z1357⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z5459,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5856,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z485 u12 12),Z4396,(R Z7005 u99 99),(R Z485 u12 12)⟩,⟨(R u29 Z1501 29),(R Z5212 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z5550,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,Z6108,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4550,(R Z7257 u99 99),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,(R (R Z5291 u79 79) u103 103),Z1762,Z1762⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z5653,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3707,(R Z6416 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4171,(R Z6722 u99 99),(R u1 Z38 1)⟩,⟨Z1194,(R (R Z5064 u79 79) u102 102),Z7625,Z1194⟩,⟨(R u109 Z2110 109),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2988,(R Z5771 u60 60),Z2988,Z2988⟩⟩,⟨⟨Z267,(R (R Z4306 u20 20) u84 84),Z6893,Z267⟩,⟨Z1401,(R Z5145 u60 60),Z1401,Z1401⟩,⟨(R u109 Z2320 109),(R Z5480 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,Z5984,Z3209,Z3209⟩⟩,⟨⟨(R Z537 u12 12),(R Z4438 u103 103),(R Z7059 u99 99),(R Z537 u12 12)⟩,⟨(R u93 Z1533 93),(R (R Z5232 u60 60) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),Z5570,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3527,Z6146,Z3527,Z3527⟩⟩,⟨⟨Z936,(R Z4580 u60 60),(R Z7323 u99 99),Z936⟩,⟨Z1828,(R (R Z5316 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2742,(R (R Z5677 u60 60) u102 102),Z2742,Z2742⟩,⟨Z3773,Z6470,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4207 u79 79),Z6754,(R u65 Z70 65)⟩,⟨(R u120 Z1242 120),(R (R Z5081 u20 20) u84 84),(R Z7657 u99 99),(R u120 Z1242 120)⟩,⟨Z2182,Z5419,Z2182,Z2182⟩,⟨(R Z3023 u60 60),(R Z5800 u102 102),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z320,(R Z4336 u102 102),Z6926,Z320⟩,⟨(R u76 Z1442 76),(R Z5170 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2338 45),Z5502,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,Z6034,Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4487,Z7113,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1580 93),(R Z5253 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R Z5599 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,Z6212,Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4612 u60 60) u102 102),Z7390,(R u93 Z1083 93)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5334 u20 20) u84 84),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2807,Z5707,Z2807,Z2807⟩,⟨Z3843,(R Z6536 u99 99),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4235 u79 79),Z6824,(R u65 Z117 65)⟩,⟨Z1321,Z5101,(R Z7733 u99 99),Z1321⟩,⟨Z2209,Z5437,Z2209,Z2209⟩,⟨Z3045,(R (R Z5825 u60 60) u103 103),Z3045,Z3045⟩⟩,⟨⟨(R u8 Z372 8),Z4366,Z6974,(R u8 Z372 8)⟩,⟨(R u93 Z1484 93),(R (R (R Z5194 u20 20) u79 79) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),(R Z5529 u60 60),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3392,Z6072,Z3392,Z3392⟩⟩,⟨⟨Z714,Z4526,Z7176,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5271 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R Z5625 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3644,Z6288,Z3644,Z3644⟩⟩,⟨⟨Z1133,(R Z4646 u103 103),(R Z7513 u99 99),Z1133⟩,⟨Z1946,(R (R (R Z5354 u20 20) u84 84) u102 102),Z1946,Z1946⟩,⟨(R u120 Z2878 120),(R Z5726 u103 103),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3881,(R Z6586 u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,Z6682,(R u65 Z25 65)⟩,⟨Z1172,(R Z4723 u60 60),Z7568,Z1172⟩,⟨Z2031,(R (R (R Z5379 u20 20) u60 60) u84 84),Z2031,Z2031⟩,⟨(R Z2970 u60 60),(R (R Z5753 u102 102) u103 103),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4284 u20 20) u84 84) u103 103),Z6860,(R u65 Z233 65)⟩,⟨Z1362,Z5131,(R Z7794 u99 99),Z1362⟩,⟨(R u45 Z2300 45),(R Z5464 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z5868,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4410 u60 60),Z7014,(R u76 Z497 76)⟩,⟨(R u29 Z1505 29),(R Z5217 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z5556 u60 60) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,Z6121,Z3467,Z3467⟩⟩,⟨⟨Z900,(R Z4555 u102 102),Z7285,Z900⟩,⟨Z1787,(R Z5297 u79 79),Z1787,Z1787⟩,⟨(R u120 Z2665 120),Z5657,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3726,Z6432,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4187,Z6728,(R u1 Z42 1)⟩,⟨Z1198,(R Z5068 u79 79),Z7640,Z1198⟩,⟨(R u109 Z2122 109),(R (R Z5401 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2993,Z5777,Z2993,Z2993⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4311 u20 20) u84 84),Z6905,(R (R Z295 u72 72) u102 102)⟩,⟨Z1407,Z5155,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R Z5486 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3255,(R Z5994 u99 99),Z3255,Z3255⟩⟩,⟨⟨(R u76 Z548 76),Z4447,Z7084,(R u76 Z548 76)⟩,⟨Z1552,(R Z5237 u79 79),Z1552,Z1552⟩,⟨Z2522,Z5575,Z2522,Z2522⟩,⟨Z3536,Z6156,Z3536,Z3536⟩⟩,⟨⟨Z962,(R (R Z4590 u102 102) u103 103),Z7341,Z962⟩,⟨(R u44 Z1833 44),(R (R Z5320 u20 20) u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2757 u56 56),(R Z5682 u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3799,Z6478,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4215 u79 79),(R Z6770 u99 99),(R u1 Z89 1)⟩,⟨(R u29 Z1266 29),(R (R Z5086 u20 20) u84 84),Z7680,(R u29 Z1266 29)⟩,⟨(R Z2186 u108 108),(R Z5423 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3030,(R Z5806 u102 102),Z3030,Z3030⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4342,(R Z6950 u99 99),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u76 Z1449 76),Z5176,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2359 109),Z5510,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,Z6050,Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4502 u60 60),Z7122,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1592 93),(R Z5258 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2554 113),(R Z5605 u60 60),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,Z6224,Z3614,Z3614⟩⟩,⟨⟨Z1096,(R Z4619 u102 102),(R Z7492 u99 99),Z1096⟩,⟨Z1894,(R (R Z5339 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u120 Z2815 120),Z5712,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3855,Z6548,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z141,(R Z4247 u79 79),Z6831,Z141⟩,⟨Z1327,(R Z5106 u102 102),(R Z7739 u99 99),Z1327⟩,⟨(R (R Z2236 u99 99) u108 108),Z5442,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3049,(R Z5831 u103 103),Z3049,Z3049⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4371,Z6980,(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5198 u20 20) u79 79) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z5534 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3413,Z6080,Z3413,Z3413⟩⟩,⟨⟨(R Z747 u16 16),Z4530,Z7205,(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5277 u79 79) u102 102) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z5630 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3651,(R Z6366 u99 99),Z3651,Z3651⟩⟩,⟨⟨Z1140,Z4655,Z7523,Z1140⟩,⟨Z1950,(R (R (R Z5360 u20 20) u60 60) u84 84),Z1950,Z1950⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z5731 u103 103),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,⟨Z3887,Z6608,Z3887,Z3887⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4124 u79 79),Z6624,(R u1 Z5 1)⟩,⟨Z1145,Z4675,(R Z7535 u99 99),Z1145⟩,⟨Z1989,(R (R Z5366 u20 20) u84 84),Z1989,Z1989⟩,⟨(R (R u120 Z2892 120) u128 128),Z5737,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4254 u20 20) u84 84),Z6843,(R u76 Z182 76)⟩,⟨Z1347,(R Z5112 u60 60),Z7761,Z1347⟩,⟨(R Z2241 u99 99),(R Z5451 u60 60),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3087,(R Z5844 u60 60),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),Z4384,Z6993,(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),(R (R (R Z5203 u20 20) u79 79) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5540,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3451,Z6088,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z819 80),Z4535,(R Z7218 u99 99),(R u80 Z819 80)⟩,⟨Z1734,(R (R Z5283 u79 79) u102 102),Z1734,Z1734⟩,⟨(R u113 Z2616 113),Z5637,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3677,Z6378,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4154 u102 102),Z6713,(R u65 Z30 65)⟩,⟨Z1180,Z4731,Z7591,Z1180⟩,⟨(R u8 Z2043 8),(R (R (R Z5384 u20 20) u84 84) u102 102),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2978,(R Z5760 u102 102),Z2978,Z2978⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4292 u20 20) u84 84),Z6884,(R u8 Z251 8)⟩,⟨Z1380,Z5137,Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z5472,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3169 64),Z5956,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z510,Z4426,Z7029,Z510⟩,⟨(R u29 Z1510 29),(R Z5224 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),(R Z5561 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z6130,Z3495,Z3495⟩⟩,⟨⟨Z926,Z4563,(R Z7311 u99 99),Z926⟩,⟨(R u44 Z1820 44),(R Z5305 u79 79),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2693 49),(R Z5663 u102 102),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3735,Z6450,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4198 u79 79),Z6737,(R u65 Z63 65)⟩,⟨(R u8 Z1204 8),(R (R Z5074 u20 20) u84 84),Z7647,(R u8 Z1204 8)⟩,⟨(R u44 Z2150 44),(R (R Z5407 u20 20) u84 84),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2998,(R (R Z5791 u102 102) u103 103),Z2998,Z2998⟩⟩,⟨⟨Z300,Z4322,Z6913,Z300⟩,⟨Z1412,(R Z5160 u102 102),Z1412,Z1412⟩,⟨(R u45 Z2331 45),Z5492,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z6012,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4467,Z7091,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z5244 u60 60) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),(R Z5584 u60 60),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3564,Z6186,Z3564,Z3564⟩⟩,⟨⟨Z988,(R Z4596 u102 102),(R Z7362 u99 99),Z988⟩,⟨Z1857,(R (R Z5326 u20 20) u84 84),Z1857,Z1857⟩,⟨(R u120 Z2775 120),(R Z5695 u60 60),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3816,(R Z6500 u99 99),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4223 u79 79) u103 103),(R Z6809 u99 99),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z5092,(R Z7699 u99 99),(R u93 Z1292 93)⟩,⟨(R u44 Z2193 44),Z5429,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3035,(R (R Z5815 u60 60) u102 102),Z3035,Z3035⟩⟩,⟨⟨(R u8 Z357 8),Z4351,Z6961,(R u8 Z357 8)⟩,⟨(R Z1461 u84 84),(R Z5184 u60 60),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2383 45),Z5521,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z6058,Z3339,Z3339⟩⟩,⟨⟨(R Z692 u16 16),Z4516,(R Z7140 u99 99),(R Z692 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5263 u79 79),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2575,(R (R Z5617 u102 102) u103 103),Z2575,Z2575⟩,⟨Z3632,Z6256,Z3632,Z3632⟩⟩,⟨⟨Z1114,(R Z4628 u103 103),(R Z7503 u99 99),Z1114⟩,⟨Z1936,(R (R Z5345 u20 20) u84 84),Z1936,Z1936⟩,⟨(R Z2839 u103 103),(R Z5718 u102 102),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3873,Z6560,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4132,Z6660,(R u1 Z18 1)⟩,⟨Z1154,(R Z4698 u60 60),Z7542,Z1154⟩,⟨Z1996,(R (R Z5371 u20 20) u84 84),Z1996,Z1996⟩,⟨(R u113 Z2921 113),Z5742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4262 u20 20) u84 84),(R Z6850 u99 99),(R u1 Z206 1)⟩,⟨Z1354,Z5120,(R Z7774 u99 99),Z1354⟩,⟨(R u44 Z2253 44),(R Z5456 u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3102 u108 108),Z5852,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4392 u103 103),(R Z7001 u99 99),(R Z481 u12 12)⟩,⟨(R u93 Z1497 93),(R Z5208 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5545,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3456,Z6096,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4546,Z7242,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1759 u102 102),(R (R Z5287 u79 79) u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5646,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3684,Z6408,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,(R Z4159 u103 103),Z6719,Z35⟩,⟨Z1186,(R Z5059 u79 79),(R Z7601 u99 99),Z1186⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z5389 u20 20) u84 84) u102 102),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2985,(R Z5767 u103 103),Z2985,Z2985⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4296 u20 20) u84 84),Z6890,(R u8 Z261 8)⟩,⟨Z1394,Z5141,Z1394,Z1394⟩,⟨(R u109 Z2317 109),(R Z5476 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3206 u128 128),Z5974,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4434 u102 102),Z7042,(R Z533 u12 12)⟩,⟨(R u93 Z1530 93),(R Z5228 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),Z5566,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3503,(R Z6135 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R Z932 u84 84),Z4571,Z7316,(R Z932 u84 84)⟩,⟨Z1825,(R Z5312 u79 79),Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R Z5673 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3763,(R Z6460 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4203 u79 79),Z6742,(R u65 Z67 65)⟩,⟨Z1229,(R (R Z5078 u20 20) u84 84),(R Z7654 u99 99),Z1229⟩,⟨Z2161,(R (R (R Z5415 u20 20) u60 60) u84 84),Z2161,Z2161⟩,⟨Z3017,(R Z5796 u102 102),Z3017,Z3017⟩⟩,⟨⟨(R u8 Z309 8),Z4330,Z6922,(R u8 Z309 8)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5166 u103 103),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2335 45),Z5498,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3280 64),Z6020,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4482 u103 103),Z7108,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5250 u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z5593,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3585,(R Z6198 u99 99),Z3585,Z3585⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4604 u102 102),(R Z7368 u99 99),(R u93 Z1076 93)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5330 u20 20) u84 84),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2801,Z5701,Z2801,Z2801⟩,⟨Z3824,Z6520,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4231 u79 79),(R Z6820 u99 99),(R u1 Z104 1)⟩,⟨Z1309,Z5097,Z7709,Z1309⟩,⟨(R u44 Z2199 44),(R Z5434 u102 102),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3042,(R Z5821 u103 103),Z3042,Z3042⟩⟩,⟨⟨(R u8 Z365 8),Z4362,Z6971,(R u8 Z365 8)⟩,⟨(R u29 Z1476 29),(R Z5191 u60 60),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2393 45),Z5525,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3357,(R Z6066 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z696,(R Z4522 u103 103),Z7150,Z696⟩,⟨(R Z1654 u128 128),(R (R Z5268 u79 79) u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2579 49),(R (R Z5622 u60 60) u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3639,Z6274,Z3639,Z3639⟩⟩,⟨⟨Z1124,(R (R Z4639 u60 60) u103 103),Z7508,Z1124⟩,⟨Z1941,(R (R Z5351 u20 20) u84 84),Z1941,Z1941⟩,⟨(R u120 Z2872 120),(R Z5723 u102 102),(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3878,(R Z6580 u99 99),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,Z6676,(R u65 Z22 65)⟩,⟨Z1167,Z4706,Z7558,Z1167⟩,⟨Z2002,(R (R Z5375 u20 20) u84 84),Z2002,Z2002⟩,⟨Z2942,(R Z5750 u60 60),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4276 u20 20) u84 84),(R Z6854 u99 99),(R u65 Z226 65)⟩,⟨Z1358,Z5126,(R Z7787 u99 99),Z1358⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R Z5461 u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5861 u60 60),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z488 76),Z4398,(R Z7006 u99 99),(R u76 Z488 76)⟩,⟨(R u29 Z1502 29),(R (R Z5213 u79 79) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R Z5552 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3463,Z6114,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4551,(R Z7259 u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1763 u102 102),(R Z5293 u79 79),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2659 120),(R Z5654 u102 102),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3710,Z6420,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4172,Z6723,(R u1 Z39 1)⟩,⟨Z1195,(R (R Z5065 u79 79) u103 103),Z7633,Z1195⟩,⟨(R u109 Z2115 109),(R (R (R Z5396 u20 20) u84 84) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,Z5772,Z2989,Z2989⟩⟩,⟨⟨Z281,(R (R Z4307 u20 20) u84 84),Z6895,Z281⟩,⟨Z1403,Z5146,Z1403,Z1403⟩,⟨(R u109 Z2321 109),(R Z5482 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,Z5986,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z541 76),(R Z4439 u103 103),Z7060,(R u76 Z541 76)⟩,⟨(R u93 Z1534 93),(R Z5233 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),Z5571,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,Z6148,Z3528,Z3528⟩⟩,⟨⟨Z953,Z4584,Z7332,Z953⟩,⟨(R u44 Z1829 44),(R (R Z5317 u20 20) u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2752,(R Z5678 u102 102),Z2752,Z2752⟩,⟨Z3793,Z6472,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4210 u79 79),(R Z6755 u99 99),(R u65 Z71 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5082 u20 20) u84 84),(R Z7658 u99 99),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2183 u108 108),Z5420,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3026,(R Z5801 u102 102),Z3026,Z3026⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4338 u103 103),Z6928,(R (R Z347 u72 72) u79 79)⟩,⟨Z1443,(R Z5171 u103 103),Z1443,Z1443⟩,⟨(R u45 Z2339 45),(R Z5506 u60 60),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,Z6036,Z3320,Z3320⟩⟩,⟨⟨Z618,Z4491,Z7118,Z618⟩,⟨(R u93 Z1581 93),(R (R Z5255 u60 60) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R Z5600 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3594,Z6214,Z3594,Z3594⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4614 u102 102),Z7395,(R u93 Z1088 93)⟩,⟨(R Z1870 u108 108),(R (R Z5335 u20 20) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2809 u56 56),(R Z5708 u102 102),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3847,Z6538,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4242 u60 60) u79 79),Z6826,(R u65 Z125 65)⟩,⟨Z1322,Z5103,(R Z7735 u99 99),Z1322⟩,⟨Z2215,Z5438,Z2215,Z2215⟩,⟨Z3046,(R Z5827 u103 103),Z3046,Z3046⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4367,Z6976,(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5195 u20 20) u79 79) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z5531,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3393,Z6077,Z3393,Z3393⟩⟩,⟨⟨Z722,Z4527,Z7180,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5272 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R Z5626 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3645,Z6354,Z3645,Z3645⟩⟩,⟨⟨Z1134,(R Z4647 u103 103),Z7514,Z1134⟩,⟨Z1947,(R (R (R Z5355 u20 20) u84 84) u103 103),Z1947,Z1947⟩,⟨(R u120 Z2879 120),(R Z5727 u103 103),(R u120 Z2879 120),(R u120 Z2879 120)⟩,⟨Z3882,(R Z6588 u99 99),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,Z6684,(R u65 Z26 65)⟩,⟨Z1173,(R Z4724 u60 60),(R Z7569 u99 99),Z1173⟩,⟨Z2032,(R (R Z5380 u20 20) u84 84),Z2032,Z2032⟩,⟨(R Z2972 u60 60),(R Z5754 u102 102),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z244,(R (R Z4286 u20 20) u84 84),Z6861,Z244⟩,⟨Z1368,Z5132,Z7810,Z1368⟩,⟨(R u45 Z2303 45),(R Z5465 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5872 u60 60),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z498 76),Z4414,Z7022,(R u76 Z498 76)⟩,⟨(R u29 Z1506 29),(R (R Z5219 u60 60) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z5557 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z6122,Z3488,Z3488⟩⟩,⟨⟨(R Z904 u20 20),(R Z4556 u102 102),Z7307,(R Z904 u20 20)⟩,⟨Z1788,(R Z5298 u79 79),Z1788,Z1788⟩,⟨(R u120 Z2666 120),Z5658,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3729,Z6434,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4190 u20 20) u79 79) u84 84),Z6729,(R u1 Z43 1)⟩,⟨Z1199,(R (R Z5070 u60 60) u79 79),Z7641,Z1199⟩,⟨Z2133,(R (R Z5402 u20 20) u84 84),Z2133,Z2133⟩,⟨Z2994,Z5778,Z2994,Z2994⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4312 u20 20) u84 84),Z6907,(R (R Z296 u72 72) u102 102)⟩,⟨Z1408,Z5156,Z1408,Z1408⟩,⟨(R u109 Z2326 109),(R Z5487 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3258 u128 128),(R Z5996 u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z564 u79 79),Z4451,Z7085,(R Z564 u79 79)⟩,⟨Z1553,(R (R Z5238 u79 79) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z5576,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,Z6164,Z3540,Z3540⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4591 u102 102) u103 103),(R Z7344 u99 99),(R Z983 u84 84)⟩,⟨(R u44 Z1835 44),(R (R Z5321 u20 20) u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2762 120),(R (R Z5684 u60 60) u103 103),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3800,Z6480,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4216 u79 79),(R Z6797 u99 99),(R u1 Z90 1)⟩,⟨(R u29 Z1267 29),(R (R Z5087 u20 20) u84 84),(R Z7688 u99 99),(R u29 Z1267 29)⟩,⟨Z2187,Z5424,Z2187,Z2187⟩,⟨Z3031,(R (R Z5808 u60 60) u102 102),Z3031,Z3031⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4343,Z6951,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u76 Z1451 76),Z5177,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2361 109),Z5511,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,Z6052,Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4506,(R Z7128 u99 99),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),(R (R Z5259 u79 79) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),Z5606,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,Z6228,Z3615,Z3615⟩⟩,⟨⟨Z1099,(R Z4622 u103 103),Z7493,Z1099⟩,⟨(R u109 Z1917 109),(R (R Z5341 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2817 120),(R Z5714 u60 60),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3856,Z6550,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4248 u79 79),Z6833,(R u8 Z148 8)⟩,⟨Z1330,(R Z5107 u103 103),Z7742,Z1330⟩,⟨(R (R Z2237 u99 99) u108 108),Z5443,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3050,(R (R Z5835 u60 60) u103 103),Z3050,Z3050⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4374,(R Z6983 u99 99),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z5199 u20 20) u79 79) u84 84) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z5535,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3417,Z6081,Z3417,Z3417⟩⟩,⟨⟨(R Z748 u16 16),Z4531,(R Z7206 u99 99),(R Z748 u16 16)⟩,⟨Z1712,(R (R Z5278 u79 79) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R Z5631 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3661,(R Z6367 u99 99),Z3661,Z3661⟩⟩,⟨⟨Z1141,(R Z4664 u60 60),Z7525,Z1141⟩,⟨Z1980,(R (R Z5361 u20 20) u84 84),Z1980,Z1980⟩,⟨(R (R u120 Z2888 120) u128 128),Z5732,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,⟨Z3892,Z6610,Z3892,Z3892⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4126 u20 20) u84 84),Z6654,(R u1 Z9 1)⟩,⟨Z1146,Z4686,(R Z7537 u99 99),Z1146⟩,⟨Z1990,(R (R Z5367 u20 20) u84 84),Z1990,Z1990⟩,⟨Z2893,Z5738,Z2893,Z2893⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4256 u20 20) u84 84),Z6844,(R (R Z190 u72 72) u84 84)⟩,⟨Z1348,Z5113,(R Z7770 u99 99),Z1348⟩,⟨(R u44 Z2243 44),Z5453,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3093,Z5846,Z3093,Z3093⟩⟩,⟨⟨Z455,(R Z4388 u102 102),Z6995,Z455⟩,⟨(R u93 Z1494 93),(R (R (R (R Z5205 u20 20) u60 60) u79 79) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5541,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3452,Z6090,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4536,(R Z7229 u99 99),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1735,(R (R Z5284 u79 79) u102 102),Z1735,Z1735⟩,⟨Z2628,Z5641,Z2628,Z2628⟩,⟨Z3679,Z6382,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4155 u102 102),Z6714,(R u65 Z31 65)⟩,⟨Z1181,Z4732,(R Z7597 u99 99),Z1181⟩,⟨(R u8 Z2045 8),(R (R (R Z5385 u20 20) u84 84) u102 102),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2979,(R Z5762 u103 103),Z2979,Z2979⟩⟩,⟨⟨Z255,(R (R Z4293 u20 20) u84 84),Z6885,Z255⟩,⟨Z1382,Z5138,Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R (R Z5473 u102 102) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z5958,Z3183,Z3183⟩⟩,⟨⟨Z512,Z4427,Z7034,Z512⟩,⟨(R u93 Z1527 93),(R Z5225 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),(R (R Z5563 u60 60) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z6132,Z3496,Z3496⟩⟩,⟨⟨Z927,Z4564,Z7312,Z927⟩,⟨Z1821,(R Z5306 u79 79),Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z5664 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3738,Z6454,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4199 u79 79),Z6738,(R u65 Z64 65)⟩,⟨(R u8 Z1209 8),(R (R Z5075 u20 20) u84 84),Z7648,(R u8 Z1209 8)⟩,⟨(R u44 Z2151 44),(R (R (R Z5409 u20 20) u60 60) u84 84),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2999,(R (R (R Z5793 u60 60) u102 102) u103 103),Z2999,Z2999⟩⟩,⟨⟨(R u8 Z302 8),Z4326,Z6918,(R u8 Z302 8)⟩,⟨Z1413,(R (R Z5162 u60 60) u102 102),Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z5493,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3267 64),Z6014,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4470,Z7093,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1564 29),(R Z5245 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R Z5585 u60 60),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,Z6192,Z3566,Z3566⟩⟩,⟨⟨Z1042,(R Z4598 u102 102),(R Z7364 u99 99),Z1042⟩,⟨Z1860,(R (R Z5327 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2778,Z5696,Z2778,Z2778⟩,⟨Z3818,Z6504,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4224 u79 79) u103 103),Z6810,(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R Z5093 u102 102),(R Z7700 u99 99),(R u93 Z1293 93)⟩,⟨(R u44 Z2196 44),Z5430,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3037,(R Z5816 u102 102),Z3037,Z3037⟩⟩,⟨⟨(R u8 Z359 8),Z4352,(R Z6962 u99 99),(R u8 Z359 8)⟩,⟨(R u29 Z1468 29),Z5185,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),Z5522,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,Z6060,Z3351,Z3351⟩⟩,⟨⟨(R Z693 u16 16),(R Z4518 u102 102),(R Z7141 u99 99),(R Z693 u16 16)⟩,⟨(R u80 Z1640 80),(R (R Z5265 u60 60) u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2576 49),(R Z5618 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,(R Z6260 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z1116,(R Z4631 u103 103),Z7504,Z1116⟩,⟨Z1937,(R (R Z5347 u20 20) u84 84),Z1937,Z1937⟩,⟨(R u120 Z2867 120),(R Z5719 u102 102),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3874,Z6564,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4134,Z6664,(R u65 Z19 65)⟩,⟨Z1155,(R Z4699 u60 60),Z7543,Z1155⟩,⟨Z1998,(R (R Z5372 u20 20) u84 84),Z1998,Z1998⟩,⟨(R u113 Z2927 113),(R Z5744 u60 60),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4266 u20 20) u84 84),(R Z6851 u99 99),(R u1 Z207 1)⟩,⟨Z1355,Z5121,(R Z7782 u99 99),Z1355⟩,⟨(R (R u44 Z2263 44) u60 60),Z5457,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z5854 u60 60),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z482 u12 12),Z4394,(R Z7003 u99 99),(R Z482 u12 12)⟩,⟨(R u93 Z1499 93),(R Z5209 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z5546,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,Z6102,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4547,(R Z7248 u99 99),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1760 u102 102),(R (R (R Z5289 u60 60) u79 79) u103 103),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5650 u60 60),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3686,Z6412,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4162,Z6720,(R u1 Z36 1)⟩,⟨Z1191,(R Z5060 u79 79),(R Z7602 u99 99),Z1191⟩,⟨(R u45 Z2084 45),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2986,Z5768,Z2986,Z2986⟩⟩,⟨⟨(R u8 Z262 8),(R (R (R Z4302 u20 20) u60 60) u84 84),Z6891,(R u8 Z262 8)⟩,⟨Z1395,Z5142,Z1395,Z1395⟩,⟨(R u109 Z2318 109),(R (R Z5478 u60 60) u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3207 u128 128),Z5978,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4435 u102 102),(R Z7044 u99 99),(R Z534 u12 12)⟩,⟨(R u93 Z1531 93),(R Z5229 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z5567,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R Z6136 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R Z933 u84 84),Z4572,Z7318,(R Z933 u84 84)⟩,⟨(R u44 Z1826 44),(R (R Z5313 u20 20) u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2731,(R Z5674 u102 102),Z2731,Z2731⟩,⟨Z3765,Z6462,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4204 u79 79),Z6743,(R u65 Z68 65)⟩,⟨(R u120 Z1231 120),(R (R (R Z5079 u20 20) u84 84) u102 102),(R Z7655 u99 99),(R u120 Z1231 120)⟩,⟨Z2170,(R (R (R Z5416 u20 20) u60 60) u84 84),Z2170,Z2170⟩,⟨Z3018,(R Z5797 u102 102),Z3018,Z3018⟩⟩,⟨⟨(R u8 Z310 8),Z4332,(R Z6923 u99 99),(R u8 Z310 8)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5167 u103 103),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2336 45),(R Z5500 u60 60),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6030,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4483 u103 103),(R Z7109 u99 99),(R u76 Z605 76)⟩,⟨(R u29 Z1568 29),(R Z5251 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z5596,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3586,(R Z6200 u99 99),Z3586,Z3586⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4610 u60 60) u102 102),Z7375,(R u93 Z1077 93)⟩,⟨(R Z1867 u99 99),(R (R (R Z5331 u20 20) u84 84) u102 102),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2803,(R Z5705 u60 60),Z2803,Z2803⟩,⟨Z3830,(R Z6534 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4232 u79 79),Z6821,(R u65 Z115 65)⟩,⟨Z1310,(R Z5099 u60 60),Z7719,Z1310⟩,⟨Z2204,(R Z5435 u103 103),Z2204,Z2204⟩,⟨Z3043,(R Z5822 u103 103),Z3043,Z3043⟩⟩,⟨⟨(R u8 Z366 8),Z4363,Z6972,(R u8 Z366 8)⟩,⟨(R u29 Z1477 29),Z5192,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z5526,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3359,(R Z6068 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z708 80),(R Z4523 u103 103),Z7165,(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5269 u79 79) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R Z5623 u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3641,Z6280,Z3641,Z3641⟩⟩,⟨⟨Z1127,(R Z4643 u103 103),Z7510,Z1127⟩,⟨Z1943,(R (R Z5352 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u120 Z2873 120),(R Z5724 u102 102),(R u120 Z2873 120),(R u120 Z2873 120)⟩,⟨Z3879,(R Z6582 u99 99),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,Z6678,(R u65 Z23 65)⟩,⟨Z1169,Z4707,Z7559,Z1169⟩,⟨Z2003,(R (R Z5376 u20 20) u84 84),Z2003,Z2003⟩,⟨Z2946,(R Z5751 u60 60),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4278 u20 20) u84 84) u102 102),Z6857,(R u65 Z227 65)⟩,⟨Z1359,Z5128,(R Z7788 u99 99),Z1359⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z5462,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z5866 u60 60),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z489 76),Z4400,Z7010,(R u76 Z489 76)⟩,⟨(R u29 Z1503 29),(R Z5215 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2500 49),(R Z5553 u102 102),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3464,Z6118,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4552,(R Z7260 u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R (R Z5295 u60 60) u79 79),Z1770,Z1770⟩,⟨(R u120 Z2660 120),(R Z5655 u103 103),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3719,Z6428,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4183,Z6725,(R u1 Z40 1)⟩,⟨Z1196,(R Z5066 u79 79),(R Z7634 u99 99),Z1196⟩,⟨(R u109 Z2116 109),(R (R Z5397 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,Z5773,Z2990,Z2990⟩⟩,⟨⟨Z290,(R (R Z4308 u20 20) u84 84),Z6896,Z290⟩,⟨Z1404,Z5147,Z1404,Z1404⟩,⟨(R u109 Z2322 109),(R Z5483 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3216 64),Z5990,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4440 u103 103),Z7082,(R u76 Z542 76)⟩,⟨(R u93 Z1535 93),(R Z5234 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),Z5572,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,Z6150,Z3531,Z3531⟩⟩,⟨⟨(R Z959 u20 20),Z4587,Z7333,(R Z959 u20 20)⟩,⟨Z1830,(R (R (R Z5318 u20 20) u84 84) u102 102),Z1830,Z1830⟩,⟨Z2754,(R Z5679 u102 102),Z2754,Z2754⟩,⟨Z3794,Z6474,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z87,(R Z4211 u79 79),Z6758,Z87⟩,⟨Z1254,(R (R Z5083 u20 20) u84 84),Z7664,Z1254⟩,⟨(R Z2184 u108 108),Z5421,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3028,(R Z5802 u102 102),Z3028,Z3028⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4339 u103 103),Z6946,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u76 Z1445 76),Z5173,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2356 109),(R Z5507 u60 60),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,Z6038,Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4492,(R Z7119 u99 99),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1583 93),(R Z5256 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),Z5601,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,Z6216,Z3595,Z3595⟩⟩,⟨⟨Z1091,(R Z4615 u102 102),Z7489,Z1091⟩,⟨(R u45 Z1873 45),(R (R (R Z5337 u20 20) u60 60) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2810 u56 56),(R Z5709 u103 103),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3850,Z6540,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4243 u60 60) u79 79),Z6829,(R u65 Z126 65)⟩,⟨Z1323,Z5104,(R Z7736 u99 99),Z1323⟩,⟨Z2231,(R Z5440 u60 60),Z2231,Z2231⟩,⟨Z3047,(R (R Z5829 u60 60) u103 103),Z3047,Z3047⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4368,Z6977,(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5196 u20 20) u79 79) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z5532,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3395,Z6078,Z3395,Z3395⟩⟩,⟨⟨(R Z745 u16 16),Z4528,Z7202,(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5275 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z5627 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3647,Z6362,Z3647,Z3647⟩⟩,⟨⟨Z1135,Z4651,Z7516,Z1135⟩,⟨Z1948,(R (R Z5357 u20 20) u84 84),Z1948,Z1948⟩,⟨(R u120 Z2882 120),(R (R Z5729 u60 60) u103 103),(R u120 Z2882 120),(R u120 Z2882 120)⟩,⟨Z3884,(R Z6592 u99 99),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4150,Z6692,(R u65 Z27 65)⟩,⟨Z1175,(R Z4726 u60 60),Z7576,Z1175⟩,⟨(R u8 Z2034 8),(R (R Z5381 u20 20) u84 84),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2973,(R Z5755 u102 102),Z2973,Z2973⟩⟩,⟨⟨Z247,(R (R Z4288 u20 20) u84 84),Z6869,Z247⟩,⟨Z1369,Z5133,Z7835,Z1369⟩,⟨(R u45 Z2304 45),Z5466,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z5883,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z499 76),Z4415,Z7023,(R u76 Z499 76)⟩,⟨(R u29 Z1507 29),(R Z5220 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z5558 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,Z6124,Z3489,Z3489⟩⟩,⟨⟨(R Z905 u20 20),(R Z4558 u103 103),Z7308,(R Z905 u20 20)⟩,⟨Z1789,(R (R Z5300 u60 60) u79 79),Z1789,Z1789⟩,⟨(R u120 Z2671 120),(R Z5660 u60 60),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3730,Z6436,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4192 u20 20) u79 79) u84 84),Z6732,(R u1 Z44 1)⟩,⟨Z1200,(R Z5071 u79 79),(R Z7643 u99 99),Z1200⟩,⟨Z2136,(R (R Z5403 u20 20) u84 84),Z2136,Z2136⟩,⟨Z2995,Z5782,Z2995,Z2995⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4314,(R Z6908 u99 99),(R (R Z297 u72 72) u102 102)⟩,⟨Z1409,(R (R Z5157 u102 102) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2328 109),Z5488,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3259 u128 128),Z5998,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4452,(R Z7086 u99 99),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R Z5578 u60 60),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,Z6172,Z3542,Z3542⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4592 u102 102) u103 103),Z7351,(R Z984 u84 84)⟩,⟨(R u44 Z1836 44),(R (R Z5322 u20 20) u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2764 120),(R Z5685 u103 103),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3810,Z6482,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4218 u79 79) u102 102),Z6798,(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z5088,Z7689,(R u93 Z1281 93)⟩,⟨(R Z2188 u108 108),Z5425,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3032,(R Z5809 u102 102),Z3032,Z3032⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4344,Z6953,(R (R Z352 u79 79) u103 103)⟩,⟨Z1452,Z5178,Z1452,Z1452⟩,⟨(R u109 Z2362 109),(R Z5512 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,Z6054,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4507,Z7131,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z5260 u79 79) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R Z5608 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,Z6244,Z3617,Z3617⟩⟩,⟨⟨Z1107,(R Z4623 u103 103),Z7495,Z1107⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5342 u20 20) u84 84),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 Z2818 120),Z5715,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3861,Z6552,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4250 u79 79),(R Z6839 u99 99),(R u8 Z154 8)⟩,⟨Z1335,Z5108,Z7745,Z1335⟩,⟨(R Z2238 u108 108),(R Z5446 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3051,(R (R Z5836 u60 60) u103 103),Z3051,Z3051⟩⟩,⟨⟨(R u1 Z408 1),Z4378,Z6984,(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5536,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3422,Z6082,Z3422,Z3422⟩⟩,⟨⟨Z750,Z4532,Z7207,Z750⟩,⟨Z1723,(R (R Z5279 u79 79) u102 102),Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z5633,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3671,(R Z6368 u99 99),Z3671,Z3671⟩⟩,⟨⟨Z1142,Z4667,(R Z7531 u99 99),Z1142⟩,⟨Z1983,(R (R Z5363 u20 20) u84 84),Z1983,Z1983⟩,⟨(R u120 Z2889 120),Z5733,(R u120 Z2889 120),(R u120 Z2889 120)⟩,⟨(R (R Z3911 u20 20) u84 84),Z6612,(R (R Z3911 u20 20) u84 84),(R (R Z3911 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4128 u20 20) u84 84),Z6656,(R u1 Z10 1)⟩,⟨Z1147,Z4687,Z7540,Z1147⟩,⟨Z1994,(R (R Z5368 u20 20) u84 84),Z1994,Z1994⟩,⟨(R u49 Z2895 49),(R Z5740 u60 60),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z194,(R (R Z4258 u20 20) u84 84),Z6845,Z194⟩,⟨Z1351,Z5114,(R Z7771 u99 99),Z1351⟩,⟨(R u44 Z2244 44),Z5454,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z5850 u60 60),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z459,(R Z4390 u103 103),Z6996,Z459⟩,⟨(R u93 Z1495 93),(R (R (R Z5206 u20 20) u79 79) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2470 80),(R Z5543 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3454,Z6092,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4543 u60 60),Z7235,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨Z1736,(R (R Z5285 u79 79) u103 103),Z1736,Z1736⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5644 u60 60),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3680,Z6402,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4156 u102 102),Z6715,(R u65 Z32 65)⟩,⟨Z1182,(R (R (R Z5057 u20 20) u79 79) u84 84),(R Z7599 u99 99),Z1182⟩,⟨(R u8 Z2048 8),(R (R (R (R Z5387 u20 20) u60 60) u84 84) u102 102),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2983,(R Z5763 u103 103),Z2983,Z2983⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z4294 u20 20) u84 84),Z6887,(R u8 Z258 8)⟩,⟨Z1383,(R Z5139 u102 102),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R Z5474 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3202,Z5962,Z3202,Z3202⟩⟩,⟨⟨Z529,Z4428,Z7039,Z529⟩,⟨(R u93 Z1528 93),(R (R Z5226 u79 79) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),(R Z5564 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R Z6133 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z930 u84 84),Z4567,Z7314,(R Z930 u84 84)⟩,⟨Z1822,(R (R Z5310 u60 60) u79 79),Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z5667,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3741,Z6456,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4200 u79 79),(R Z6739 u99 99),(R u65 Z65 65)⟩,⟨(R u8 Z1215 8),(R (R Z5076 u20 20) u84 84),Z7650,(R u8 Z1215 8)⟩,⟨(R u44 Z2152 44),(R (R Z5410 u20 20) u84 84),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3012,(R (R Z5794 u102 102) u103 103),Z3012,Z3012⟩⟩,⟨⟨(R u8 Z306 8),Z4327,Z6919,(R u8 Z306 8)⟩,⟨Z1414,(R Z5163 u102 102),Z1414,Z1414⟩,⟨(R u45 Z2333 45),Z5494,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3268 64),Z6016,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4471,(R Z7098 u99 99),(R u76 Z599 76)⟩,⟨(R u29 Z1565 29),(R Z5246 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z5586,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,Z6194,Z3575,Z3575⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4602 u102 102),(R Z7366 u99 99),(R u29 Z1044 29)⟩,⟨Z1863,(R (R Z5328 u20 20) u84 84),Z1863,Z1863⟩,⟨(R Z2785 u102 102),(R Z5699 u60 60),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3821,Z6512,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4227 u79 79),Z6818,(R u1 Z102 1)⟩,⟨Z1304,Z5095,(R Z7703 u99 99),Z1304⟩,⟨(R u44 Z2197 44),Z5432,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3038,(R Z5817 u103 103),Z3038,Z3038⟩⟩,⟨⟨(R u8 Z360 8),(R Z4358 u60 60),Z6965,(R u8 Z360 8)⟩,⟨(R u29 Z1472 29),Z5186,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),(R Z5523 u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z6062,Z3352,Z3352⟩⟩,⟨⟨(R Z694 u16 16),(R Z4519 u102 102),(R Z7143 u99 99),(R Z694 u16 16)⟩,⟨(R u80 Z1646 80),(R Z5266 u79 79),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2577 49),(R Z5619 u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3635,Z6264,Z3635,Z3635⟩⟩,⟨⟨Z1119,(R Z4632 u103 103),Z7506,Z1119⟩,⟨Z1938,(R (R (R Z5349 u20 20) u60 60) u84 84),Z1938,Z1938⟩,⟨(R u120 Z2869 120),(R Z5720 u102 102),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3875,(R Z6572 u99 99),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4136,Z6668,(R u65 Z20 65)⟩,⟨Z1158,Z4702,Z7544,Z1158⟩,⟨Z1999,(R (R (R Z5373 u20 20) u84 84) u102 102),Z1999,Z1999⟩,⟨(R u113 Z2934 113),Z5745,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z218,(R (R Z4270 u20 20) u84 84),(R Z6852 u99 99),Z218⟩,⟨Z1356,(R Z5124 u60 60),(R Z7784 u99 99),Z1356⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z5458,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨(R (R Z3104 u108 108) u128 128),Z5855,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z483 u12 12),Z4395,(R Z7004 u99 99),(R Z483 u12 12)⟩,⟨Z1500,(R Z5211 u79 79),Z1500,Z1500⟩,⟨(R u49 Z2491 49),Z5549,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3460,Z6106,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4548,Z7251,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1761 u102 102),(R (R Z5290 u79 79) u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z5651 u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3688,(R Z6414 u99 99),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4166,Z6721,(R u1 Z37 1)⟩,⟨Z1193,(R Z5062 u79 79),(R Z7603 u99 99),Z1193⟩,⟨(R u45 Z2090 45),(R (R (R (R Z5394 u20 20) u60 60) u84 84) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2987,Z5769,Z2987,Z2987⟩⟩,⟨⟨(R u8 Z263 8),(R (R (R Z4304 u20 20) u60 60) u84 84),(R Z6892 u99 99),(R u8 Z263 8)⟩,⟨Z1400,Z5143,Z1400,Z1400⟩,⟨(R u109 Z2319 109),(R Z5479 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3208 u128 128),Z5982,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4436 u102 102),Z7054,(R Z536 u12 12)⟩,⟨(R u93 Z1532 93),(R Z5230 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),(R Z5569 u60 60),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z6138,Z3506,Z3506⟩⟩,⟨⟨Z934,(R Z4579 u60 60),Z7320,Z934⟩,⟨(R u44 Z1827 44),(R (R Z5314 u20 20) u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2734,(R Z5675 u102 102),Z2734,Z2734⟩,⟨Z3767,Z6464,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4206 u79 79),Z6744,(R u65 Z69 65)⟩,⟨(R u120 Z1236 120),(R (R (R Z5080 u20 20) u84 84) u103 103),(R Z7656 u99 99),(R u120 Z1236 120)⟩,⟨Z2179,(R (R Z5417 u20 20) u84 84),Z2179,Z2179⟩,⟨(R Z3020 u60 60),(R (R Z5799 u60 60) u102 102),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z314,(R Z4334 u102 102),Z6924,Z314⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5169 u60 60) u103 103),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2337 45),Z5501,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z6031,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4486,Z7110,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1569 29),(R Z5252 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),Z5598,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z6204,Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4611 u60 60) u102 102),Z7386,(R u93 Z1082 93)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R (R Z5332 u20 20) u84 84) u103 103),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2806,(R Z5706 u60 60),Z2806,Z2806⟩,⟨Z3839,(R Z6535 u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4234 u79 79),Z6823,(R u65 Z116 65)⟩,⟨Z1315,Z5100,Z7725,Z1315⟩,⟨Z2205,Z5436,Z2205,Z2205⟩,⟨Z3044,(R Z5823 u103 103),Z3044,Z3044⟩⟩,⟨⟨(R u8 Z369 8),Z4364,(R Z6973 u99 99),(R u8 Z369 8)⟩,⟨(R u29 Z1483 29),(R (R (R Z5193 u20 20) u79 79) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z5527,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3361,Z6070,Z3361,Z3361⟩⟩,⟨⟨(R u80 Z711 80),(R Z4524 u103 103),Z7174,(R u80 Z711 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5270 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R Z5624 u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3642,Z6284,Z3642,Z3642⟩⟩,⟨⟨Z1132,(R Z4644 u103 103),Z7512,Z1132⟩,⟨Z1945,(R (R Z5353 u20 20) u84 84),Z1945,Z1945⟩,⟨(R u120 Z2876 120),(R Z5725 u103 103),(R u120 Z2876 120),(R u120 Z2876 120)⟩,⟨Z3880,(R Z6584 u99 99),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4146,Z6680,(R u65 Z24 65)⟩,⟨Z1171,(R Z4722 u60 60),Z7567,Z1171⟩,⟨Z2030,(R (R Z5377 u20 20) u84 84),Z2030,Z2030⟩,⟨Z2965,Z5752,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4280 u20 20) u84 84) u102 102),Z6858,(R u65 Z232 65)⟩,⟨Z1360,(R Z5129 u102 102),(R Z7789 u99 99),Z1360⟩,⟨(R u45 Z2299 45),Z5463,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z5867 u60 60),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u76 Z496 76),Z4403,Z7013,(R u76 Z496 76)⟩,⟨(R u29 Z1504 29),(R Z5216 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2502 49),(R Z5554 u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3465,Z6120,Z3465,Z3465⟩⟩,⟨⟨Z883,(R Z4554 u102 102),Z7269,Z883⟩,⟨Z1786,(R Z5296 u79 79),Z1786,Z1786⟩,⟨Z2662,Z5656,Z2662,Z2662⟩,⟨Z3725,Z6430,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4186,Z6726,(R u1 Z41 1)⟩,⟨Z1197,(R Z5067 u79 79),Z7635,Z1197⟩,⟨(R u109 Z2121 109),(R (R (R Z5400 u20 20) u60 60) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,Z5774,Z2991,Z2991⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4310 u20 20) u84 84),Z6903,(R Z294 u72 72)⟩,⟨Z1406,Z5150,Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R (R Z5485 u60 60) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,Z5992,Z3237,Z3237⟩⟩,⟨⟨(R u76 Z547 76),Z4443,Z7083,(R u76 Z547 76)⟩,⟨(R u93 Z1536 93),(R Z5236 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2521 113),(R Z5574 u60 60),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3533,Z6154,Z3533,Z3533⟩⟩,⟨⟨(R Z960 u20 20),Z4588,(R Z7334 u99 99),(R Z960 u20 20)⟩,⟨(R u44 Z1832 44),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2755 u56 56),(R Z5680 u103 103),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3797,Z6476,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z88,(R Z4212 u79 79),Z6769,Z88⟩,⟨(R u29 Z1255 29),(R (R (R Z5085 u20 20) u60 60) u84 84),Z7675,(R u29 Z1255 29)⟩,⟨(R Z2185 u108 108),(R Z5422 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3029,(R (R Z5804 u60 60) u102 102),Z3029,Z3029⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4340 u103 103),Z6947,(R (R Z349 u72 72) u103 103)⟩,⟨Z1446,(R Z5175 u60 60),Z1446,Z1446⟩,⟨(R u109 Z2358 109),Z5508,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3324,Z6046,Z3324,Z3324⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4495,Z7120,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),(R Z5257 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z5603,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,Z6220,Z3613,Z3613⟩⟩,⟨⟨Z1095,(R Z4616 u102 102),Z7491,Z1095⟩,⟨(R u45 Z1885 45),(R (R Z5338 u20 20) u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2813,Z5710,Z2813,Z2813⟩,⟨Z3854,Z6546,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4246 u79 79),(R Z6830 u99 99),(R u65 Z128 65)⟩,⟨Z1324,Z5105,(R Z7738 u99 99),Z1324⟩,⟨Z2234,Z5441,Z2234,Z2234⟩,⟨Z3048,(R Z5830 u103 103),Z3048,Z3048⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4370,Z6979,(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5197 u20 20) u79 79) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z5533 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3397,Z6079,Z3397,Z3397⟩⟩,⟨⟨(R Z746 u16 16),Z4529,Z7203,(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5276 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z5629 u60 60) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3649,(R Z6365 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z1137,Z4652,(R Z7522 u99 99),Z1137⟩,⟨Z1949,(R (R Z5358 u20 20) u84 84),Z1949,Z1949⟩,⟨(R u120 Z2885 120),(R Z5730 u103 103),(R u120 Z2885 120),(R u120 Z2885 120)⟩,⟨Z3885,(R Z6596 u99 99),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4151,Z6696,(R u65 Z28 65)⟩,⟨Z1177,(R Z4728 u60 60),(R Z7579 u99 99),Z1177⟩,⟨(R u8 Z2037 8),(R (R (R (R Z5382 u20 20) u84 84) u102 102) u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2975,(R Z5756 u102 102),Z2975,Z2975⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4289 u20 20) u84 84),Z6872,(R u8 Z249 8)⟩,⟨Z1370,(R Z5135 u60 60),Z7844,Z1370⟩,⟨(R u45 Z2306 45),Z5467,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5907,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z501 76),Z4416,Z7024,(R u76 Z501 76)⟩,⟨(R u29 Z1508 29),(R Z5221 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),(R Z5559 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,Z6126,Z3491,Z3491⟩⟩,⟨⟨(R Z906 u20 20),(R Z4559 u103 103),Z7309,(R Z906 u20 20)⟩,⟨Z1818,(R Z5302 u79 79),Z1818,Z1818⟩,⟨(R Z2678 u84 84),Z5661,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3732,Z6440,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4194 u79 79),Z6735,(R u1 Z45 1)⟩,⟨Z1201,(R Z5072 u79 79),Z7644,Z1201⟩,⟨(R u44 Z2138 44),(R (R (R Z5405 u20 20) u60 60) u84 84),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2996,Z5788,Z2996,Z2996⟩⟩,⟨⟨(R Z298 u102 102),Z4316,Z6909,(R Z298 u102 102)⟩,⟨Z1410,(R Z5158 u102 102),Z1410,Z1410⟩,⟨Z2329,Z5489,Z2329,Z2329⟩,⟨(R Z3260 u128 128),Z6006,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4458 u60 60),Z7087,(R u76 Z593 76)⟩,⟨(R u29 Z1555 29),(R Z5240 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z5579,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3543,Z6178,Z3543,Z3543⟩⟩,⟨⟨(R Z985 u84 84),(R Z4594 u102 102),(R Z7353 u99 99),(R Z985 u84 84)⟩,⟨(R u44 Z1838 44),(R (R (R Z5324 u20 20) u60 60) u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2771 120),Z5688,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3811,Z6486,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4219 u79 79) u102 102),Z6800,(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z5089,Z7691,(R u93 Z1286 93)⟩,⟨Z2189,Z5426,Z2189,Z2189⟩,⟨Z3033,(R Z5810 u102 102),Z3033,Z3033⟩⟩,⟨⟨(R u8 Z354 8),Z4346,Z6954,(R u8 Z354 8)⟩,⟨(R u76 Z1455 76),(R Z5180 u60 60),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2365 109),Z5516,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,Z6055,Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4510,(R Z7137 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u64 Z1621 64),(R Z5261 u79 79),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2557 113),(R Z5609 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,Z6246,Z3618,Z3618⟩⟩,⟨⟨Z1108,(R Z4626 u103 103),Z7496,Z1108⟩,⟨Z1925,(R (R (R Z5343 u20 20) u84 84) u102 102),Z1925,Z1925⟩,⟨(R u120 Z2820 120),Z5716,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3866,Z6554,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4251 u79 79),Z6840,(R (R Z165 u12 12) u20 20)⟩,⟨Z1342,Z5109,Z7754,Z1342⟩,⟨(R (R Z2239 u99 99) u108 108),Z5448,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3080,(R Z5837 u103 103),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),Z4379,Z6986,(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),(R (R (R Z5201 u20 20) u79 79) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z5537,Z2435,Z2435⟩,⟨Z3427,Z6084,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4533,Z7209,(R u80 (R u76 Z815 76) 80)⟩,⟨Z1729,(R (R Z5280 u79 79) u102 102),Z1729,Z1729⟩,⟨(R u113 Z2612 113),(R Z5635 u60 60),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3672,Z6370,Z3672,Z3672⟩⟩,⟨⟨Z1143,Z4668,(R Z7533 u99 99),Z1143⟩,⟨Z1984,(R (R (R Z5364 u20 20) u84 84) u102 102),Z1984,Z1984⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z5735 u60 60),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,⟨(R Z4122 u79 79),Z6616,(R Z4122 u79 79),(R Z4122 u79 79)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31522 ok31522)
