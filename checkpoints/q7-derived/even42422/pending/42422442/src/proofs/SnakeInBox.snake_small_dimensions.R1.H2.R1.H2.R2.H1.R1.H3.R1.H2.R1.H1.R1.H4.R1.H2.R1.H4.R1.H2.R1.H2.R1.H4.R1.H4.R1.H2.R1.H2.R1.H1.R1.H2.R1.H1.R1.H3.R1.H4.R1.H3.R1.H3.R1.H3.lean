import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s38538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 9076897039547911536652) (lf 57349)) (node (lf 1035927981061849222) (lf 900827140072210486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 1135023662652096552) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 9298122895628379537484) (lf 15906709733) (lf 15906709733))) (node (node (lf 4899151881) (lf 3490133) (lf 9076545764274534137878) (lf 4899151881)) (node (lf 1071961176664260774) (lf 116553870327875) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871693) (lf 8265096202707324796972) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630956) (lf 1130538755930636302) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161191059) (lf 116561319460899) (lf 9002758795676143108132) (lf 14161191059)) (node (lf 11437512781245968695318) (lf 7822203197156533583896) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 46734814781461) (lf 819754093462863924) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 1130534360702631992) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101715094462601) (lf 900814488306475052) (lf 9076897076931306881104) (lf 101715094462601)) (node (lf 4362575917) (lf 94563234840616) (lf 4362575917) (lf 4362575917)) (node (lf 1126021967398977738) (lf 8855392018564662329398) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1711436585126035516) (lf 891787497707929608) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1335435) (lf 3506487) (lf 1107963581577822222) (lf 1335435)) (node (lf 57728185999397) (lf 105558351306816) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 8855220876281263800364) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 9298239993616737894484) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3440993) (lf 1044925280483049504) (lf 11476787339)) (node (lf 532521) (lf 1080980471888609364) (lf 532521) (lf 532521)) (node (lf 61028197556239) (lf 8264952088618760306734) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127393965) (lf 1130494776001740822) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295441557) (lf 918841536568459288) (lf 1153055656166457382) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 7527091320773662916632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 8265042163909842763828) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 1130537660177088582) (lf 8389566549) (lf 8389566549))) (node (node (lf 157232310435854) (lf 1135001675037114412) (lf 157232310435854) (lf 157232310435854)) (node (lf 12953575599) (lf 819754091852234792) (lf 12953575599) (lf 12953575599)) (node (lf 1810637) (lf 7822338327135587500096) (lf 1810637) (lf 1810637)) (node (lf 141304224555201) (lf 8560036922513145774088) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 1153029266276384782) (lf 10000343173)) (node (lf 4094009381) (lf 1135012667535679552) (lf 4094009381) (lf 4094009381)) (node (lf 15638012101) (lf 7822239236948668891180) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 1130531058946473992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 122887) (lf 3244397) (lf 1107986671322202144) (lf 122887)) (node (lf 31339638464533) (lf 1135039060579942512) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965263) (lf 8855301942174068244526) (lf 7583965263) (lf 7583965263)) (node (lf 110620845065368920025317422) (lf 138002668584992) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838921751) (lf 107214061027368) (lf 9076734934150581715000) (lf 5838921751)) (node (lf 3825639465) (lf 900803493592891416) (lf 3825639465) (lf 3825639465)) (node (lf 16577650887) (lf 8265105214304626065460) (lf 16577650887) (lf 16577650887)) (node (lf 974963) (lf 1130538762238869612) (lf 974963) (lf 974963))) (node (node (lf 352291) (lf 954858789453594670) (lf 352291) (lf 352291)) (node (lf 614467) (lf 1008906378532012072) (lf 614467) (lf 614467)) (node (lf 17248821457) (lf 9298122889031309770816) (lf 17248821457) (lf 17248821457)) (node (lf 3416479) (lf 8560226073697495678984) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 1107966880112705556) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 1135017070347386952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 7896107278036934131756) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 1130533258238197772) (lf 15906726091) (lf 15906726091))) (node (node (lf 5436088335) (lf 3187075) (lf 1107999865461932064) (lf 5436088335)) (node (lf 103915996881045) (lf 6715389545532692463640) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898653896) (lf 1008901980485697582) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 140754334023716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13745439023113) (lf 117653516083240) (lf 8560226107782356140102) (lf 13745439023113)) (node (lf 499763) (lf 7896161310237346398232) (lf 499763) (lf 499763)) (node (lf 123159665344664) (lf 7896107283534492270646) (lf 123159665344664) (lf 123159665344664)) (node (lf 7986913385) (lf 8559928836122088685576) (lf 7986913385) (lf 7986913385))) (node (node (lf 1026919682161262724) (lf 918833285130903604) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 1080973869248479272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 9298113886230101524552) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 9076473701182937939980) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 9076473702282449567758) (lf 548883)) (node (lf 22542605918217) (lf 963870381587324982) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 1080987063388209192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 1080980466318344270) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 3424599) (lf 1153030366324899862) (lf 110511187370119)) (node (lf 8781505959233624260750) (lf 123151745400899) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 8855401020266358947884) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 1130494775867523092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801122323) (lf 878296495538143256) (lf 8707691955289546227748) (lf 46732801122323)) (node (lf 105015777091751) (lf 9297942723055982067736) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544200348022960848916) (lf 8855256909476329340980) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913395) (lf 1130512371275055172) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268876937) (lf 94563234840611) (lf 9076870070726705397868) (lf 10268876937)) (node (lf 8389107757) (lf 1080958476085461032) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 9298122883533751631926) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 1071931485487104008) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7674584203072756809742) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 954870336271843392) (lf 7046766601) (lf 7046766601)) (node (lf 13490512069) (lf 7379508371979579588652) (lf 13490512069) (lf 13490512069)) (node (lf 7986798631) (lf 9298240000213807661152) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3539297) (lf 828753594659684384) (lf 1155085)) (node (lf 11216124835161132335144) (lf 1008923970718318659) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12322920481182758551566) (lf 819750794927980590) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9298240007368015970476) (lf 1130517865746268182) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670933) (lf 963853888912908312) (lf 8560172056890246201400) (lf 14295670933)) (node (lf 35737953558581) (lf 8264961083723387158552) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 7822338320538517733428) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576213) (lf 1130533262801600592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 270361) (lf 878300895061114926) (lf 270361) (lf 270361)) (node (lf 4362543137) (lf 98961281417256) (lf 4362543137) (lf 4362543137)) (node (lf 1843297) (lf 9298077853035035983936) (lf 1843297) (lf 1843297)) (node (lf 141304157438144) (lf 7231952413996934955016) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 8781587005880947834894) (lf 11074117765)) (node (lf 59926403915789) (lf 918844288233209928) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399305) (lf 9297978762848117375020) (lf 14027399305) (lf 14027399305)) (node (lf 7047028777) (lf 1130538755527983112) (lf 7047028777) (lf 7047028777))) (node (node (lf 5301723147) (lf 3244399) (lf 1044942872669356064) (lf 5301723147)) (node (lf 93091568025198314593337380) (lf 819738698689347608) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 7822320302841473335342) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 138005084799008) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879239) (lf 107214597963816) (lf 9003083065844430651448) (lf 118207768879239)) (node (lf 3825541145) (lf 9298059816646293913624) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 9298239976024551850036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 140754334629998) (lf 7986667575) (lf 7986667575))) (node (node (lf 1400995) (lf 1008913530592428078) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 918839882200645672) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 918844280381472840) (lf 876611) (lf 876611)) (node (lf 3383707) (lf 1153035862943596552) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 9076897043945958047764) (lf 10134560903)) (node (lf 3154468879) (lf 954875276826345539) (lf 3154468879) (lf 3154468879)) (node (lf 59929625468997) (lf 918828887218683948) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 140754333827084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435924489) (lf 3416479) (lf 1108013059601661984) (lf 5435924489)) (node (lf 9002857885867424759956) (lf 774702704026288152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430984) (lf 8265096203806836424750) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107241) (lf 1130517866820010022) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 123158389325864) (lf 9076861042636729712710) (lf 31337759301641)) (node (lf 1548467) (lf 8265105198911463276568) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 918834384776822838) (lf 761939) (lf 761939)) (node (lf 206716105818216) (lf 5534689829625983565832) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 88858040197222780681601030) (lf 954862082686738484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 963882476215304232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 9298167929425630068808) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 828739301008474124) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 828740400520101902) (lf 1204357)) (node (lf 7046766631) (lf 1135007172595253302) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 6715398563727063498796) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1135024762163740750) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803497552822404) (lf 3391835) (lf 9076861016248450646038) (lf 900803497552822404)) (node (lf 532527) (lf 138546787237955) (lf 532527) (lf 532527)) (node (lf 8707854109071898132676) (lf 9298239971626505338924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 1130531059751780372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840614172431630340) (lf 878300893584719896) (lf 9076897052742051069988) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 7527082313574408159256) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 864790089736650804) (lf 14295916741) (lf 14295916741)) (node (lf 16577880275) (lf 1130534361507938372) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684796045) (lf 954870334929666092) (lf 9076897093423981297774) (lf 12684796045)) (node (lf 16980123837) (lf 900815587817930792) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 7527172407557188288576) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 6125057697579801018376) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 1153011674090078222) (lf 2483101701)) (node (lf 11745468587) (lf 963877535526600768) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 7896017206044386557996) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1130485978969063432) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 3260771) (lf 1071947978161569824) (lf 112711552835723)) (node (lf 12282405043) (lf 1135024766928781398) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 8855256906177794457646) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211051) (lf 1130537656955863062) (lf 7584211051) (lf 7584211051))) (node (node (lf 1677910035) (lf 1080953530968047640) (lf 8560181064089500958776) (lf 1677910035)) (node (lf 4362543159) (lf 7527136356769936703512) (lf 4362543159) (lf 4362543159)) (node (lf 1540278906820018198) (lf 954862082686828596) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 139104664330421) (lf 140754334384208) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 794657) (lf 864786796906020910) (lf 794657) (lf 794657)) (node (lf 1153027620231151800) (lf 1080962874132037672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401323032608) (lf 1080969471202017344) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3187075) (lf 9002839845076273135624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 9003083042754686468110) (lf 13221798021)) (node (lf 130303739125901) (lf 954873085252239432) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 7822284272944942678060) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 137998104789004) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95667109314694) (lf 3482023) (lf 1044943972181000224) (lf 95667109314694)) (node (lf 101716973740181) (lf 83568118530072) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 9298059828740921819182) (lf 6510223433) (lf 6510223433)) (node (lf 131407344877742) (lf 1130504672546062372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 819738705199775878) (lf 109964249595944) (lf 8560181070686570725444) (lf 819738705199775878)) (node (lf 106115288719513) (lf 8265060162915189489688) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101255881) (lf 7822284278442500816950) (lf 15101255881) (lf 15101255881)) (node (lf 135805995245751) (lf 5239505895649074839560) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274414894044227608610) (lf 1135002771931029550) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734143692805) (lf 1008911876090232872) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990885) (lf 9298077857433082495048) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 9003074032256896827400) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 936831191234117654) (lf 11208351879)) (node (lf 61026049777679) (lf 1008918473160097859) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 8855355984270085161004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 1130504671069667342) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5436088329) (lf 3539325) (lf 140753326932000) (lf 5436088329)) (node (lf 1499191) (lf 8855211858086892765208) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 8855401021365870575662) (lf 5704933395) (lf 5704933395)) (node (lf 132507192074449) (lf 1130537658029604902) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31338296188937) (lf 783720904101576748) (lf 8707908152260916215888) (lf 31338296188937)) (node (lf 1564843) (lf 9298167903037351002136) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 8855355989767643299894) (lf 1827037) (lf 1827037)) (node (lf 206715971502136) (lf 675614713043927048) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 88859811120685952352403462) (lf 1008905279020490804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 116553870327848) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1008918473160114252) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 7674584201973245181964) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1044913185855111182) (lf 1204359)) (node (lf 3825541157) (lf 918839888039215168) (lf 3825541157) (lf 3825541157)) (node (lf 57729259986953) (lf 783720898397323308) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 8265105231896812109908) (lf 7449944167) (lf 7449944167))) (node (node (lf 9814001136676590682123) (lf 3539291) (lf 1153056754604359702) (lf 9814001136676590682123)) (node (lf 7583670313) (lf 1008922871206674499) (lf 7583670313) (lf 7583670313)) (node (lf 44535523139655) (lf 7527082325669036064814) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091565) (lf 1130538756333289492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295408787) (lf 878307490654584856) (lf 1153049059096592422) (lf 14295408787)) (node (lf 135801968320663) (lf 8855247886883911794712) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416773) (lf 8855301945472603127860) (lf 16443416773) (lf 16443416773)) (node (lf 8389566579) (lf 1130517868967493702) (lf 8389566579) (lf 8389566579))) (node (node (lf 14765490324) (lf 1008913530458210348) (lf 14765490324) (lf 14765490324)) (node (lf 1548461) (lf 963865983540641832) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 8265042170506912530496) (lf 14832804045) (lf 14832804045)) (node (lf 3129454) (lf 9002749773083725561864) (lf 3129454) (lf 3129454)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 8560117990604973473806) (lf 2483200005)) (node (lf 15772016811) (lf 1080969474624847936) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 7084369473998944649260) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1130504670667014152) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758734477) (lf 3211625) (lf 891813885987192864) (lf 13758734477)) (node (lf 16308953267) (lf 1135030259721961539) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 864786791201767470) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 137999849668640) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447000599) (lf 1135014318682636312) (lf 8560226100085774745656) (lf 47832447000599)) (node (lf 35737953542185) (lf 8265006119719660945432) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430134423) (lf 7896161325630509187124) (lf 14430134423) (lf 14430134423)) (node (lf 1103514964915290292) (lf 1130538761970434152) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 53330676293657) (lf 95662746484771) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441906360) (lf 918834384642424872) (lf 140750441906360) (lf 140750441906360)) (node (lf 141302345490641) (lf 8855392024062220468288) (lf 141302345490641) (lf 141302345490641)) (node (lf 3285391) (lf 7674728314962298044424) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3490121) (lf 675621310113693716) (lf 4764803079)) (node (lf 846771849111306380) (lf 1080973872671359048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 9298023798844391161900) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582792) (lf 1130511268005314572) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 122893) (lf 3424633) (lf 1044949469739221024) (lf 122893)) (node (lf 103916265447573) (lf 1080947480969150488) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 8855355985369596788782) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211053) (lf 1130533259848810532) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870386017198214) (lf 13086867496) (lf 1153035866970128452) (lf 963870386017198214)) (node (lf 864792845495992472) (lf 963853888912998424) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101239449) (lf 9298023804341949300790) (lf 15101239449) (lf 15101239449)) (node (lf 135805928128694) (lf 639585916024897544) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 125906229502117) (lf 878307492533633076) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 109956397858856) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 1080973869248528456) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 1153055654153191432) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 140747554947094) (lf 13356032135)) (node (lf 105015105872015) (lf 1080976073842098252) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 1008900880974069804) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429645) (lf 1130531059349127182) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1543675923) (lf 3441023) (lf 140753863868448) (lf 1543675923)) (node (lf 30239992635415) (lf 7084333434206809341976) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 9298239972726016966702) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 1130512370469748792) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330428900450345582600) (lf 819749701120606252) (lf 8781713142954398154832) (lf 10330428900450345582600)) (node (lf 2056363) (lf 819749693805658152) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1008906378532208694) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 738665108095631368) (lf 2072701) (lf 2072701))) (node (node (lf 127005875298439) (lf 1135006070465912884) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 138546787237928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 8855392030659290234956) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 9076626823570268815372) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 675618011578810382) (lf 286725)) (node (lf 8486322024707295297670) (lf 107214598160438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 1008923970718318632) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 8855446073854818779212) (lf 16443580645) (lf 16443580645))) (node (node (lf 4899282953) (lf 3539285) (lf 1153012774138593302) (lf 4899282953)) (node (lf 1071952929991475342) (lf 116561319460942) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510062301381) (lf 8855392013067104190508) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 140754333843470) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 89620398538776) (lf 9076545771971115532324) (lf 12013723795)) (node (lf 101717107957927) (lf 7895990173451506008088) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045637) (lf 7822239241346715402292) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837136) (lf 1130537659237564472) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10268893321) (lf 900827139401121836) (lf 1153055658985029712) (lf 10268893321)) (node (lf 8389140541) (lf 954857684640038952) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 9298113876334496874550) (lf 1810525) (lf 1810525)) (node (lf 14020088509751603462204) (lf 936823494652723208) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1597579) (lf 3522871) (lf 140747018076174) (lf 1597579)) (node (lf 57727112224777) (lf 107215269249088) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101424440460528091144) (lf 9297942734051098345516) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927751) (lf 8855446079352376918102) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3473761) (lf 1098968476816801824) (lf 13624270987)) (node (lf 7583834153) (lf 1135023665269669972) (lf 7583834153) (lf 7583834153)) (node (lf 61028197523471) (lf 9297969756748374245422) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167116) (lf 1130504671606538262) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136316053) (lf 83568118751256) (lf 1153056755678101542) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 819738700300075032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 8855337974269622157364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 1130538759688732742) (lf 8389566517) (lf 8389566517))) (node (node (lf 19193397270) (lf 1135001672419401772) (lf 19193397270) (lf 19193397270)) (node (lf 12819292335) (lf 864790088797028392) (lf 12819292335) (lf 12819292335)) (node (lf 2072797) (lf 7896125303430559924288) (lf 2072797) (lf 2072797)) (node (lf 141303419248833) (lf 9002758780282980319240) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 7674737325460087685134) (lf 11074084997)) (node (lf 3020201997) (lf 1135014321366990912) (lf 3020201997) (lf 3020201997)) (node (lf 13490495625) (lf 7896026213243641315372) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 1130533257969762312) (lf 1908841) (lf 1908841))) (node (node (lf 385039) (lf 3309933) (lf 140749836845088) (lf 385039)) (node (lf 64325255864357) (lf 774702701744554008) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 9298023799943902789678) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 138004279394336) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546404981246148614) (lf 98966985670696) (lf 1153035866164822072) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 7822320290746845429784) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 8855401024664405458996) (lf 14430036119) (lf 14430036119)) (node (lf 7986896983) (lf 140754334613612) (lf 7986896983) (lf 7986896983))) (node (node (lf 417827) (lf 954858784151855150) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1080963973643681832) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 8855446067257749012544) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3449251) (lf 8707800026287440527368) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 140747420729364) (lf 4764917767)) (node (lf 1062952877763625100) (lf 112155421147171) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 8265042159511796252716) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1130534357749841932) (lf 16040943819) (lf 16040943819))) (node (node (lf 663567) (lf 3219847) (lf 140751447654432) (lf 663567)) (node (lf 134702322458773) (lf 7084324427007554584600) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 1080959575597367342) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584194665) (lf 1130504672680280102) (lf 7584194665) (lf 7584194665))) (node (node (lf 31337759301653) (lf 123151745089571) (lf 8707800060372300988486) (lf 31337759301653)) (node (lf 417835) (lf 8265096191712208519192) (lf 417835) (lf 417835)) (node (lf 117661972889752) (lf 8265042165009354391606) (lf 117661972889752) (lf 117661972889752)) (node (lf 7986913337) (lf 9002650693891923230728) (lf 7986913337) (lf 7986913337))) (node (node (lf 8412526040113556504708) (lf 98961281417251) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1135017065582231592) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 8855401035659521736776) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 1153003977374351372) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 1153003977508569102) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 963877534855512118) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 1135030259721961512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 1135023662652096590) (lf 15906676933) (lf 15906676933))) (node (node (lf 83572078723204) (lf 3473751) (lf 9076734915458884042774) (lf 83572078723204)) (node (lf 3154485289) (lf 123158389325902) (lf 3154485289) (lf 3154485289)) (node (lf 121509793800333) (lf 9298122878036193493036) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1130504671472320532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29138736029701) (lf 783709901133471768) (lf 8781541981979301953572) (lf 29138736029701)) (node (lf 105015777091735) (lf 6715425574329711493144) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262509879316) (lf 9297978767246163886132) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986896979) (lf 1130517868833275972) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416393365) (lf 94563235029036) (lf 9076897092324469669996) (lf 12416393365)) (node (lf 12953559221) (lf 1135001672419213352) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 8855446061760190873654) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131228) (lf 1098953083653980168) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3473723) (lf 8560027918612425900046) (lf 1089541)) (node (lf 57728185999369) (lf 963875879145439267) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 7527082324569524437036) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1130480481410842632) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167751181) (lf 3162467) (lf 882796790993436704) (lf 5167751181)) (node (lf 1466419) (lf 1080981565829988419) (lf 1466419) (lf 1466419)) (node (lf 12322920480632667160590) (lf 7822239238048180518958) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9298226494919463764140) (lf 1130531059885998102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283269) (lf 1008889885857701912) (lf 8707746009480191049784) (lf 117110136283269)) (node (lf 31339772813337) (lf 8855256894083166552088) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426781003799) (lf 8265060178308352278580) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 1130534362313244752) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 4362346521) (lf 819750800632234030) (lf 4362346521) (lf 4362346521)) (node (lf 1441187618913452064) (lf 954862082686615592) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 193520556802128) (lf 954868679756595264) (lf 193520556802128) (lf 193520556802128)) (node (lf 1157563658807279808) (lf 7305739390291907379208) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 9002947934765865107470) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 109956397858883) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035209) (lf 7379562415175108132908) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 140754333794312) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5301985295) (lf 3285391) (lf 1107993268392067104) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 864774695634141208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 7896107279136445759534) (lf 6510223437) (lf 6510223437)) (node (lf 1080995317913796782) (lf 138005219033120) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782161559) (lf 105564055535656) (lf 9076897063737167347768) (lf 118209782161559)) (node (lf 94298575369917379513745432) (lf 918817892102406168) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101255893) (lf 7379562420672666271798) (lf 15101255893) (lf 15101255893)) (node (lf 7986896983) (lf 1130538762775740532) (lf 7986896983) (lf 7986896983))) (node (node (lf 1466531) (lf 1080959579020197934) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 105558351282216) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 7822338331533634011208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 8781695088973470040072) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 738672804677025814) (lf 11208302727)) (node (lf 3154436111) (lf 954875284275494988) (lf 3154436111) (lf 3154436111)) (node (lf 51132458639373) (lf 7822338316140471222316) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1130485979371716622) (lf 1941613) (lf 1941613))) (node (node (lf 270349) (lf 3441021) (lf 140753058463776) (lf 270349)) (node (lf 9002839869819446395028) (lf 7822194189957278826520) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 8855392014166615818286) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363565) (lf 1130531060959739942) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 18143619751945) (lf 138549404860456) (lf 9076870049835984470086) (lf 18143619751945)) (node (lf 1548459) (lf 8855401009271242670104) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 7822338321638029361206) (lf 761931) (lf 761931)) (node (lf 1693418338862825528) (lf 666607513789169672) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 88859811120685952419553314) (lf 954870335466537012) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 1008918473160097832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 9298239987019668127816) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 936825693675978764) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 882783596853854222) (lf 1335429)) (node (lf 31338833174537) (lf 1135007169977540662) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 7084333445201925619756) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1080987063388209230) (lf 15369543845) (lf 15369543845))) (node (node (lf 109961364447366) (lf 3440987) (lf 1153051257046138902) (lf 109961364447366)) (node (lf 925743) (lf 138551552344142) (lf 925743) (lf 925743)) (node (lf 8117504253868195217548) (lf 6715425586424339398702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 1130533258775068692) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268876947) (lf 878301993096364056) (lf 1153055656032239652) (lf 10268876947)) (node (lf 135802102669463) (lf 810731501045317656) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916693) (lf 7822284277342989189172) (lf 14295916693) (lf 14295916693)) (node (lf 16577880243) (lf 1130537660042870852) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832279693) (lf 963864884029186092) (lf 1153056760509939822) (lf 14832279693)) (node (lf 12685058221) (lf 918829986595848232) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 900825483825446976) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 6789140484234552836104) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 1153012773601722382) (lf 4630585349)) (node (lf 11611234443) (lf 1008911880586788928) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 8264952087519248678956) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 137997836353544) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 3309923) (lf 1107976775717404704) (lf 11610988677)) (node (lf 12148170899) (lf 1080987066810892384) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 9297978763947629002798) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 1130538756467507222) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910023) (lf 1080947480969371672) (lf 8781541992974418231352) (lf 1677910023)) (node (lf 31339772715033) (lf 864774696573861912) (lf 31339772715033) (lf 31339772715033)) (node (lf 1540295949585891350) (lf 1008905279020580916) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1135041812513980628) (lf 1130533264412213352) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6510092321) (lf 900827139535339566) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151800) (lf 1135006070465789992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 193520556703776) (lf 1135012667535769664) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195139) (lf 9076626821371245559816) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3375433) (lf 1153052356020912142) (lf 1105927)) (node (lf 103915460010125) (lf 963880277192015939) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 7896071249239915102252) (lf 5302231115) (lf 5302231115)) (node (lf 131957033582820) (lf 1130493675819008012) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11678113930) (lf 3252619) (lf 1071965570347876384) (lf 11678113930)) (node (lf 99517816152213) (lf 954846689523728408) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965257) (lf 918829986730311726) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 1130511269615927332) (lf 1974385) (lf 1974385))) (node (node (lf 963853893275631750) (lf 112155286634531) (lf 1153030369411907652) (lf 963853893275631750)) (node (lf 106115288703129) (lf 8855355973274968883224) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101255833) (lf 7896071254737473241142) (lf 15101255833) (lf 15101255833)) (node (lf 135805189939383) (lf 630578716770140168) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274378863047984037892) (lf 819754099167117364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 1080969471201902632) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 954873077803106376) (lf 1876163) (lf 1876163)) (node (lf 3457291) (lf 9076861008551869251592) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 1044917583901622294) (lf 13355835527)) (node (lf 96218744414351) (lf 1008918479804039244) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 9298077842039919706156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 1130511268139532302) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 663561) (lf 3359103) (lf 1108016358136594464) (lf 663561)) (node (lf 31339772698647) (lf 9297933715856727310360) (lf 31339772698647) (lf 31339772698647)) (node (lf 102158438002440724053245970) (lf 9298122879135705120814) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419363537) (lf 1130538757541249062) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84626873552489231146975240) (lf 783720897659125804) (lf 8781695128555888640080) (lf 84626873552489231146975240)) (node (lf 2056383) (lf 9298239960631389061144) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 9298077847537477845046) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 6789077433839769534472) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 1008913530995081268) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 117653516173352) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 1080976068271784012) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 7231952416195958210572) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1062927584633028622) (lf 1335431)) (node (lf 2751766537) (lf 918839882200670272) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 7822203208151649861676) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 9298122900026426048596) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3318163) (lf 747687700647411744) (lf 9597722763)) (node (lf 532525) (lf 1008922877850550356) (lf 532525) (lf 532525)) (node (lf 61028331806791) (lf 810743595673223214) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057627309) (lf 140754333892628) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283283) (lf 900803493190197272) (lf 9076861025044543668262) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 9297969744653746339864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 9298023803242437673012) (lf 14295802005) (lf 14295802005)) (node (lf 68727329415253) (lf 1130531063107223622) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14765490316) (lf 1080958479508570156) (lf 14765490316) (lf 14765490316)) (node (lf 16980091053) (lf 1008901980485435432) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 8855337980866691924032) (lf 16980353237) (lf 16980353237)) (node (lf 25636552814) (lf 1153011673687425032) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8781478919489890746382) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1080969471201927232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 7379517379178834346028) (lf 14027399365) (lf 14027399365)) (node (lf 16577781959) (lf 1130511267736879112) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 3309929) (lf 936849882931986464) (lf 918828891447050372)) (node (lf 16308920467) (lf 1135030264486920288) (lf 16308920467) (lf 16308920467)) (node (lf 5436465225) (lf 7822284274044454305838) (lf 5436465225) (lf 5436465225)) (node (lf 7449960527) (lf 138001057775648) (lf 7449960527) (lf 7449960527))) (node (node (lf 3691175955) (lf 94568939094056) (lf 8707800052675719594040) (lf 3691175955)) (node (lf 35737953542169) (lf 8855301930079440338968) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038151) (lf 8265096207105371308084) (lf 14967038151) (lf 14967038151)) (node (lf 9298262528114529304756) (lf 140754334580840) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6510092321) (lf 95668451000366) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 100060793061416) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 9298113881832055013440) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 8560172030501967134728) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 6789077440436839301140) (lf 1543626759)) (node (lf 1062952877763674276) (lf 1080973869248479299) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 7527172396562072010796) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957033566408) (lf 1130512367516958732) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 122889) (lf 3449251) (lf 1062963868517138464) (lf 122889)) (node (lf 101716973625493) (lf 1134990677302902808) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 9298077843139431333934) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 1130534359360454692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870385950048390) (lf 116559171977256) (lf 9003056050843736145988) (lf 963870385950048390)) (node (lf 101717040857240) (lf 1008889885857792024) (lf 101717040857240) (lf 101717040857240)) (node (lf 14295834777) (lf 7527172402059630149686) (lf 14295834777) (lf 14295834777)) (node (lf 1112522164304265398) (lf 6051171642093026263048) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810742502000967812) (lf 900818886352986164) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 954873077803057192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 1135017065582280776) (lf 1892547) (lf 1892547)) (node (lf 3211543) (lf 1153056753664835592) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 6789140491931134230550) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 1135019267223158860) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 1080958476085739564) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792429613) (lf 1130533258372415502) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5570224147) (lf 3473791) (lf 140753998102560) (lf 5570224147)) (node (lf 65424633159703) (lf 7379481339386699038744) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 7084369478396991160372) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314385) (lf 1130517868027969592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84122774184073) (lf 878301994438541356) (lf 9003074071839315427408) (lf 84122774184073)) (node (lf 1126004373065187498) (lf 864785690750451752) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 1080963973643878454) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037532) (lf 747672307484590088) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 819750800901554310) (lf 1135014320561684532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 963886874261880872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 9298113888429124780108) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 7674728317161321299980) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 6789077437138304417806) (lf 548869)) (node (lf 2751782949) (lf 954870335600754742) (lf 2751782949) (lf 2751782949)) (node (lf 963880284776317062) (lf 1080981565829988392) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 9298167931624653324364) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926082057) (lf 3359063) (lf 7674674279463350894614) (lf 40134926082057)) (node (lf 1071961176664260750) (lf 117653516173379) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323589) (lf 9298113870836938735660) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091627) (lf 137998641659924) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 945853788350218387) (lf 107212584583192) (lf 1153012775078117412) (lf 945853788350218387)) (node (lf 101717107957911) (lf 8264925054926368129048) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 7896026217641687826484) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731804368) (lf 1130538758749208632) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12416393367) (lf 918828892922937388) (lf 9076861061328427384936) (lf 12416393367)) (node (lf 4094074925) (lf 963864884028997672) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 8265105215404137693238) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 1044909887320227848) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3277113) (lf 6789140487533087719438) (lf 1335443)) (node (lf 3825541129) (lf 954868685058244672) (lf 3825541129) (lf 3825541129)) (node (lf 12101532526851584983048) (lf 6715425585324827770924) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927719) (lf 9298167937122211463254) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3490145) (lf 1107975676205760544) (lf 13624500363)) (node (lf 925737) (lf 1135023662652096579) (lf 925737) (lf 925737)) (node (lf 12322920481182758551622) (lf 7379517380278345973806) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9298240007368016167084) (lf 1130511268676403222) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147925125) (lf 107212584894488) (lf 7305793459875714990136) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 7822239225953552613400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 9298059832039456702516) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 140754334302278) (lf 7852433461) (lf 7852433461))) (node (node (lf 19193397262) (lf 1135014320024813612) (lf 19193397262) (lf 19193397262)) (node (lf 1581121) (lf 900818886352863272) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 8265060184905422045248) (lf 15101321431) (lf 15101321431)) (node (lf 141304157569248) (lf 9076545756577952743432) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 8560181040999756775438) (lf 13221568645)) (node (lf 7315234853) (lf 918844286085726280) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 8264961094718503436332) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 1130534357481406472) (lf 7584161865) (lf 7584161865))) (node (node (lf 647183) (lf 3162479) (lf 891820483057057824) (lf 647183)) (node (lf 64325255864341) (lf 783709901133512728) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418185) (lf 7527172397661583638574) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 138004547862560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118207768879251) (lf 107214463729704) (lf 1153049060304551992) (lf 118207768879251)) (node (lf 4362543145) (lf 8265042148516679974936) (lf 4362543145) (lf 4362543145)) (node (lf 16577650839) (lf 8855446060660679245876) (lf 16577650839) (lf 16577650839)) (node (lf 974935) (lf 1130537662861443182) (lf 974935) (lf 974935))) (node (node (lf 1351843) (lf 963865983540813870) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1135007169977434152) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 9298167925027583557696) (lf 843877) (lf 843877)) (node (lf 3482023) (lf 9002947931467330224136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 1153022669609173012) (lf 4765048839)) (node (lf 1433647) (lf 112155421147203) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 8855337969871575646252) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1130537656284774412) (lf 16040943787) (lf 16040943787))) (node (node (lf 2214699017) (lf 3375485) (lf 1071984262045827104) (lf 2214699017)) (node (lf 6936804533563976614036) (lf 7379472332187444281368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131955422757064) (lf 1135002771931119662) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584194641) (lf 1130511269750145062) (lf 7584194641) (lf 7584194641))) (node (node (lf 18143619768329) (lf 123156241842216) (lf 1153035867104346182) (lf 18143619768329)) (node (lf 172627352502314) (lf 8855392002071987912728) (lf 172627352502314) (lf 172627352502314)) (node (lf 123159665246360) (lf 8855337975369133785142) (lf 123159665246360) (lf 123159665246360)) (node (lf 7986815033) (lf 9076437670186895654920) (lf 7986815033) (lf 7986815033))) (node (node (lf 1368103) (lf 107214463942708) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 112155421147176) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 9298122893429356281928) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 738667307118886924) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 738668406630514702) (lf 1106053)) (node (lf 3825541159) (lf 1008913531129298998) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1135039055815114792) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1008923970718318670) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803497552822404) (lf 3490135) (lf 1153035863883120662) (lf 900803497552822404)) (node (lf 385069) (lf 131948912164931) (lf 385069) (lf 385069)) (node (lf 130305886822541) (lf 8855446056262632734764) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1130511268542185492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 783715955561054232) (lf 1153049058962374692) (lf 46732801155093)) (node (lf 135802505339063) (lf 7084360455804573614104) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308434414017740820) (lf 7379562419573154644020) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577896691) (lf 1130531062973005892) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393353) (lf 107213927071788) (lf 1153055660864077932) (lf 12416393353)) (node (lf 12953559213) (lf 819750793317302312) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 9298167919530025418806) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131196) (lf 1107960283042938888) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3522875) (lf 8781388847497343172622) (lf 872488965)) (node (lf 1400875) (lf 963875884313002048) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 810742496161595436) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1130481580922486792) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988683) (lf 3195235) (lf 936839987327189024) (lf 11610988683)) (node (lf 3691421747) (lf 1080981571400237142) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 7896026214343152943150) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 1130533258909286422) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 1153029269094957112) (lf 7822230218758660702340)) (node (lf 3825655861) (lf 9297978751853001097240) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 8855355988668131672116) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 1130537660848177232) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6509830169) (lf 878301994572759086) (lf 6509830169) (lf 6509830169)) (node (lf 141300197744825) (lf 963869282075574312) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401323032608) (lf 963875879145553984) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 141303352131776) (lf 7674674271766769500168) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 9076734911060837531662) (lf 11074183301)) (node (lf 95119232770189) (lf 109964249645128) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 7527136367765052981292) (lf 15638012041) (lf 15638012041)) (node (lf 132506789404873) (lf 1130484879725854732) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95667109314694) (lf 3309935) (lf 140750642249760) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 900803493189976088) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965261) (lf 8265042160611307880494) (lf 7583965261) (lf 7583965261)) (node (lf 131957436268718) (lf 17181925408) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118209782145171) (lf 109955994943523) (lf 1153055657374416952) (lf 118209782145171)) (node (lf 106115288719541) (lf 7822338305145354944536) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150857) (lf 7527136373262611120182) (lf 14430150857) (lf 14430150857)) (node (lf 7986896951) (lf 140754334679156) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351717) (lf 1080971124630487086) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 954868679756480552) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 8265060189303468556360) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 9003056017858387312648) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 747680004065984534) (lf 13355786375)) (node (lf 7449468967) (lf 963882476215304259) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 7896125292435443646508) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 137998239006734) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 663565) (lf 3473789) (lf 1099008059235991584) (lf 663565)) (node (lf 9002857884217955877012) (lf 7895981166252251250712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 9298113871936450363438) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 1130533259983028262) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31338296188949) (lf 138551552344104) (lf 1153055658313941062) (lf 31338296188949)) (node (lf 2056381) (lf 9298122867041077215256) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 7896125297933001785398) (lf 680011) (lf 680011)) (node (lf 206716105818168) (lf 6789068426640514777096) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 88859811084653856798556166) (lf 963869282075697204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 1080976068271767592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 954875276826361932) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 1107962482066194444) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 891790796242812942) (lf 1597573)) (node (lf 57728185999399) (lf 900825483422752832) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 7379481350381815316524) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 1135030259721961550) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 109961364447364) (lf 3473755) (lf 1153052356557783062) (lf 109961364447364)) (node (lf 4362444841) (lf 963886874261880899) (lf 4362444841) (lf 4362444841)) (node (lf 8707854109071898132620) (lf 7084360467899201519662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 1130534358286712852) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190675) (lf 864780748853870616) (lf 8560118003799113007142) (lf 99516071190675)) (node (lf 135801968418983) (lf 7822230218754297856024) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 7896071253637961613364) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 1130538759554515012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12617678988) (lf 1008900885470511148) (lf 1153056760912593012) (lf 12617678988)) (node (lf 1548469) (lf 95662746484776) (lf 1548469) (lf 1548469)) (node (lf 16980386013) (lf 7822320312737077985344) (lf 16980386013) (lf 16980386013)) (node (lf 25636552814) (lf 7674584199774221926408) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 7305739393590442262542) (lf 2483134469)) (node (lf 15772000427) (lf 1008911876090257472) (lf 15772000427) (lf 15772000427)) (node (lf 15638012103) (lf 8855247897879028072492) (lf 15638012103) (lf 15638012103)) (node (lf 16577847527) (lf 1130493675550572552) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472325) (lf 3342691) (lf 140748628738080) (lf 13758472325)) (node (lf 16308936883) (lf 1080987063388209219) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 7379562416274619760686) (lf 5436465229) (lf 5436465229)) (node (lf 7584211023) (lf 140754333909014) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691192343) (lf 1134996726496591896) (lf 9076689898154307928120) (lf 3691192343)) (node (lf 3825655849) (lf 7822284261949826400280) (lf 3825655849) (lf 3825655849)) (node (lf 14430134471) (lf 1080962874132250676) (lf 14430134471) (lf 14430134471)) (node (lf 1135041812513980596) (lf 1130534363923857512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 4362346521) (lf 918829992434565166) (lf 4362346521) (lf 4362346521)) (node (lf 140750441922748) (lf 864791188308672552) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101321425) (lf 7896161332227578953792) (lf 15101321425) (lf 15101321425)) (node (lf 3219847) (lf 1153022668803866632) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3408201) (lf 9076897040647423164430) (lf 1543577607)) (node (lf 130304812884133) (lf 963880284506996808) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302214667) (lf 8265006130714777223212) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461640) (lf 1130494775330652172) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11678113926) (lf 3375481) (lf 1107994367903711264) (lf 11678113926)) (node (lf 134702322573461) (lf 963853888912687128) (lf 134702322573461) (lf 134702322573461)) (node (lf 7584096337) (lf 7822338317239982850094) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 1130512369127571492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386017198226) (lf 112163272884264) (lf 8560226106682844512324) (lf 963870386017198226)) (node (lf 864792845495992472) (lf 9298077831044803428376) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14430052505) (lf 8265006136212335362102) (lf 14430052505) (lf 14430052505)) (node (lf 135805928259798) (lf 6789032397843495747592) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 88255274414891845003001860) (lf 878301994975412276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128261) (lf 1135012667535654952) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 963880277192065096) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 9076870015751124008968) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3293523) (lf 1098960780235374614) (lf 11208417415)) (node (lf 131403384971431) (lf 1080976071694614604) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 954857684640317484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 1130512367651176462) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 663585) (lf 3383707) (lf 140753461166112) (lf 663585)) (node (lf 65424767508519) (lf 6641611576436974796824) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 8855446057362144362542) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 140754334040102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428900450345598996) (lf 810742501865848876) (lf 9003056057440805912656) (lf 10330428900450345598996)) (node (lf 1466539) (lf 783720896249823272) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 954863182198456374) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 9076473698983914684424) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 1080962877555081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848834) (lf 123151745400872) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 1135019264605536332) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 7674674273965792755724) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1071934784021987342) (lf 1597575)) (node (lf 7046766629) (lf 918841539252813888) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 7895990184446622285868) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 8855446078252865290324) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3375457) (lf 828752495148040224) (lf 11476770955)) (node (lf 7583834157) (lf 1080980469741125716) (lf 7583834157) (lf 7583834157)) (node (lf 44535523106831) (lf 7822230230848925761582) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590605) (lf 137998775877654) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268876933) (lf 900827138058944536) (lf 1153052357631524902) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 7084369463003828371480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416725) (lf 900818886755680308) (lf 16443416725) (lf 16443416725)) (node (lf 64329148440629) (lf 1130533262130511942) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 120958896734348) (lf 1080958476085649452) (lf 120958896734348) (lf 120958896734348)) (node (lf 2072765) (lf 1080959575597105192) (lf 2072765) (lf 2072765)) (node (lf 1810645) (lf 9298059838636526469184) (lf 1810645) (lf 1810645)) (node (lf 141304224686305) (lf 6789149491433807593480) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 9076626824669780443150) (lf 4630814725)) (node (lf 1417261) (lf 1080971125838446656) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 7527091331768779194412) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1130512367248523272) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3178861) (lf 1044936275599491104) (lf 1171471)) (node (lf 8929043885775664726162) (lf 1135039058432458864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192783) (lf 7896071250339426730030) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076637231) (lf 138001863180320) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47832446984211) (lf 107213926793256) (lf 8781587028970692018232) (lf 47832446984211)) (node (lf 4362543157) (lf 9298023787849274884120) (lf 4362543157) (lf 4362543157)) (node (lf 16577716439) (lf 8855392017465150701620) (lf 16577716439) (lf 16577716439)) (node (lf 1135041811574325428) (lf 1130534364192292972) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 303139) (lf 95662746656814) (lf 303139) (lf 303139)) (node (lf 565315) (lf 954863182198259752) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 8265105220901695832128) (lf 17248821469) (lf 17248821469)) (node (lf 3326211) (lf 7674737322161552801800) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 1153003977911222292) (lf 2617368583)) (node (lf 1062944631225090188) (lf 1080973874818842696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 900814488709169196) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1130517865075179532) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940873) (lf 3506553) (lf 1071971067906097184) (lf 5435940873)) (node (lf 134702591025317) (lf 6420241640352802766872) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 954858784151945262) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211049) (lf 1130537657895387172) (lf 7584211049) (lf 7584211049))) (node (node (lf 1253401) (lf 116553870237736) (lf 9076861041537218084932) (lf 1253401)) (node (lf 105565532897432) (lf 1080947480969461784) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101141145) (lf 900819986267308086) (lf 15101141145) (lf 15101141145)) (node (lf 135805122822326) (lf 6789041405042750504968) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1026919682631049378) (lf 900827139937992756) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 963880277192015912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 8265096218100487585864) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 639588115048153100) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3424597) (lf 9076536757075279380502) (lf 1122313)) (node (lf 131403384938639) (lf 1135019264605519939) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 1135001672419491884) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1130534357884059662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 3506559) (lf 6789149506826970382372) (lf 10134659219)) (node (lf 11437233557518980268054) (lf 7527055291976643887128) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8929188018558074372242) (lf 7379517383576880857140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014928) (lf 1130531062167699512) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101715094462613) (lf 864785697394393132) (lf 9076861048134287851600) (lf 101715094462613)) (node (lf 1548349) (lf 900814488306286632) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1135007169977630774) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037500) (lf 828737101985218568) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1035927981531652258) (lf 864791194952532022) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 1008922871206674472) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 8265105227498765598796) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 8707800028486463782924) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548871) (lf 3309863) (lf 7674521152677973508110) (lf 548871)) (node (lf 31338833174565) (lf 963870381587218467) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 1135024762163740712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 9298239989218691383372) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869319544422404) (lf 3408215) (lf 1153029266813255702) (lf 79791760605869319544422404)) (node (lf 1071961176664227982) (lf 117660831105102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 8265105209906579554348) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 1130493676355878932) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 774708756306296856) (lf 8560118002699601379364) (lf 1220629)) (node (lf 135802102669491) (lf 8855220865286147522584) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509879364) (lf 8264961099116549947444) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011597586640) (lf 140754334187576) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 101715094446217) (lf 918841537910636588) (lf 1153051262549065832) (lf 101715094446217)) (node (lf 8389107765) (lf 1008900880973791272) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 8855401025763917086774) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719069) (lf 1062924286098145288) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3359035) (lf 7305649321597894688782) (lf 1597587)) (node (lf 7046897705) (lf 954868679756505152) (lf 7046897705) (lf 7046897705)) (node (lf 114912455614661) (lf 7084360466799689891884) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 9298239994716249522262) (lf 7986798663) (lf 7986798663))) (node (node (lf 909820592747806859) (lf 3514795) (lf 140748494503968) (lf 909820592747806859)) (node (lf 925761) (lf 1135023667417153620) (lf 925761) (lf 925761)) (node (lf 12322785372643846045710) (lf 7527091332868290822190) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8855504637150434525356) (lf 1130512368188047382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408773) (lf 954846689523949592) (lf 7674728341350577111096) (lf 14295408773)) (node (lf 1515577) (lf 7896026202248525037592) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 918833285265195060) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 1130531063778312272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 19193315342) (lf 810743601377476654) (lf 19193315342) (lf 19193315342)) (node (lf 4362575929) (lf 918833285130780712) (lf 4362575929) (lf 4362575929)) (node (lf 15034212566) (lf 8855355995265201438784) (lf 15034212566) (lf 15034212566)) (node (lf 141304157569216) (lf 1153012773199069192) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 8707800029585975410702) (lf 10000375941)) (node (lf 7315234829) (lf 918844280247222339) (lf 7315234829) (lf 7315234829)) (node (lf 15638077641) (lf 8855256905078282829868) (lf 15638077641) (lf 15638077641)) (node (lf 7584161833) (lf 1130537656016338952) (lf 7584161833) (lf 7584161833))) (node (node (lf 5301985295) (lf 3211631) (lf 936856480001851424) (lf 5301985295)) (node (lf 64324987297813) (lf 810731499300388888) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 900815588220796974) (lf 5436448841) (lf 5436448841)) (node (lf 131957436268774) (lf 138004682096672) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 100615582834823) (lf 100066497314856) (lf 9076861034940148318264) (lf 100615582834823)) (node (lf 4362543129) (lf 8855337958876459368472) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 9298167918430513791028) (lf 135804116066455) (lf 135804116066455)) (node (lf 974903) (lf 1130538762373087342) (lf 974903) (lf 974903))) (node (node (lf 1368227) (lf 1008901984982138926) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 900825483422728232) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 9298239982621621616704) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 9076734907762302648328) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 9076861015148939018260) (lf 9597689991)) (node (lf 3154468903) (lf 112163272900684) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162573) (lf 9298059827641410191404) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 1130538755796418572) (lf 15772246187) (lf 15772246187))) (node (node (lf 106505) (lf 3391869) (lf 1099005860212703264) (lf 106505)) (node (lf 9002857885867424759972) (lf 7527046284777389129752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430988) (lf 7896161322331974303790) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584161873) (lf 1130512369261789222) (lf 7584161873) (lf 7584161873))) (node (node (lf 31338296188951) (lf 123151745310760) (lf 9003056051943247773766) (lf 31338296188951)) (node (lf 1564861) (lf 9298113859841822457880) (lf 1564861) (lf 1564861)) (node (lf 123159531028632) (lf 9298059833138968330294) (lf 123159531028632) (lf 123159531028632)) (node (lf 7852597305) (lf 1152999579059339272) (lf 7852597305) (lf 7852597305))) (node (node (lf 30239724216359) (lf 954862087988478004) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 954875276826345512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 8855446071655795523656) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 747674506507845644) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 747675606019473422) (lf 1138821)) (node (lf 2751782921) (lf 1080971125167358006) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 6641611587432091074604) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1080981565829988430) (lf 16443547845) (lf 16443547845))) (node (node (lf 109960357789828) (lf 3359067) (lf 1153049058022850582) (lf 109960357789828)) (node (lf 385065) (lf 131954482479182) (lf 385065) (lf 385065)) (node (lf 130306960629901) (lf 9298167914032467279916) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 1130517865612050452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182836929063844724740) (lf 810731500307120152) (lf 9076861023945032040484) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 7379508360984463310872) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 7527136372163099492404) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443662515) (lf 1130533261996294212) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 954857684640227372) (lf 1153056760375722092) (lf 828746454143238280)) (node (lf 1581245) (lf 864786790262095912) (lf 1581245) (lf 1581245)) (node (lf 8389369933) (lf 9298239977124063477814) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 140746615422984) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 9076536752677232869390) (lf 1409359877)) (node (lf 3154485291) (lf 963875879145463872) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 7822230229749414133804) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 1130484879457419272) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758472331) (lf 3228003) (lf 1044926379994693664) (lf 13758472331)) (node (lf 92487031301390908245950482) (lf 1135024762163740739) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 8264961095818015064110) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1130534358420930582) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1080947480969109528) (lf 7674737348549831868472) (lf 1237015)) (node (lf 35737953558553) (lf 7379562404179991855128) (lf 35737953558553) (lf 35737953558553)) (node (lf 1540295949585891398) (lf 9298077846437966217268) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 139104664461493) (lf 1130538760359821392) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 532513) (lf 864786790262095907) (lf 532513) (lf 532513)) (node (lf 106115624304824) (lf 1008905279020367912) (lf 106115624304824) (lf 106115624304824)) (node (lf 193520556802080) (lf 1008911876090347584) (lf 193520556802080) (lf 193520556802080)) (node (lf 1157563658807279808) (lf 8560117987306438590472) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 9076861011850404134926) (lf 13221666949)) (node (lf 130303739125925) (lf 954873077803057219) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 864785691690139692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 1130485979237498892) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597698182) (lf 3342703) (lf 936857579513495584) (lf 9597698182)) (node (lf 101716973740197) (lf 918817891967893528) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192777) (lf 8855337970971087274030) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436235950) (lf 1130494776941264932) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118209782145159) (lf 109962102112296) (lf 7674737355146901635140) (lf 118209782145159)) (node (lf 101717107974297) (lf 7896125281440327368728) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430150809) (lf 864791189248278582) (lf 14430150809) (lf 14430150809)) (node (lf 7986667575) (lf 140754334695542) (lf 7986667575) (lf 7986667575))) (node (node (lf 29140078370853) (lf 1135002774548742190) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 963875879145439272) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 8855355999663247949896) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 1153049057083326472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 828744798566613014) (lf 10134610055)) (node (lf 7449468943) (lf 1008918477656555596) (lf 7449468943) (lf 7449468943)) (node (lf 100344827939109294114947140) (lf 8265060173910305767468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 1130494775464869902) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 270345) (lf 3506557) (lf 1108015258624950304) (lf 270345)) (node (lf 9002857885867424645268) (lf 8264916047727113371672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718215763) (lf 8265105211006091182126) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363561) (lf 1130534359494672422) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759285257) (lf 783720896249823267) (lf 1153056757825585222) (lf 31337759285257)) (node (lf 1564851) (lf 8855446045267516456984) (lf 1564851) (lf 1564851)) (node (lf 190221686292554) (lf 8265060179407863906358) (lf 190221686292554) (lf 190221686292554)) (node (lf 206716105719864) (lf 1153002877594271752) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 88859811120682653817520134) (lf 963877534721294388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 1135019264605519912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 963882476215320652) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 6789140486433576091660) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 936826793187606542) (lf 1138823)) (node (lf 57727112241161) (lf 900827140743299136) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 7527055302971760164908) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1135039055815114830) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3490139) (lf 1153055655092715542) (lf 1138699)) (node (lf 368681) (lf 963886881576763476) (lf 368681) (lf 368681)) (node (lf 8707854107422429315212) (lf 7379508373079091216430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 1130537656821645332) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147925139) (lf 864774695835664408) (lf 8707800042780114944038) (lf 12147925139)) (node (lf 135802505322663) (lf 8264952076524132401176) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803989) (lf 8265006135112823734324) (lf 14832803989) (lf 14832803989)) (node (lf 2007157) (lf 140754334285892) (lf 2007157) (lf 2007157))) (node (node (lf 14765162636) (lf 1008900880973979692) (lf 14765162636) (lf 14765162636)) (node (lf 16980091061) (lf 954858784151683112) (lf 16980091061) (lf 16980091061)) (node (lf 1843421) (lf 7896107289032050409536) (lf 1843421) (lf 1843421)) (node (lf 3129462) (lf 8560027915313891016712) (lf 3129462) (lf 3129462)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 7674674275065304383502) (lf 4630618117)) (node (lf 11745452171) (lf 1008913531800387648) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 9297969755648862617644) (lf 13490512009) (lf 13490512009)) (node (lf 16040911047) (lf 1130494775062216712) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 3178857) (lf 882806686598234144) (lf 112711552835717)) (node (lf 12282388627) (lf 1080987068958376032) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 7527136368864564609070) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 137999715434528) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838675991) (lf 1134990677303123992) (lf 1153030368606601272) (lf 5838675991)) (node (lf 3825655833) (lf 7896071238244798824472) (lf 3825655833) (lf 3825655833)) (node (lf 16577650899) (lf 1135006070466002996) (lf 16577650899) (lf 16577650899)) (node (lf 1135041812513849524) (lf 1130537662458789992) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6509830169) (lf 918829986596020270) (lf 6509830169) (lf 6509830169)) (node (lf 140750441922744) (lf 900819985864507432) (lf 140750441922744) (lf 140750441922744)) (node (lf 17248821471) (lf 8265096213702441074752) (lf 17248821471) (lf 17248821471)) (node (lf 3260675) (lf 7305793433487435923464) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 1153056754067488782) (lf 2617319431)) (node (lf 130303739076749) (lf 1008916280780783688) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 8855301941074556616748) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 1130504670935449612) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95667109314694) (lf 3408249) (lf 140750776483872) (lf 95667109314694)) (node (lf 103916265447589) (lf 1008889885857480728) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461298487368) (lf 8265060175009817395246) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946257) (lf 1130531060825522212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026202252887867526) (lf 5234819107) (lf 8707800059272789360708) (lf 7896026202252887867526)) (node (lf 105565532897460) (lf 954846689524039704) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101239497) (lf 8855301946572114755638) (lf 15101239497) (lf 15101239497)) (node (lf 135805928259766) (lf 7674476113383164837896) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99517413499013) (lf 864790095440904244) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505150469) (lf 918844280247222312) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925351) (lf 1008916274136858696) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 9076897037348888281096) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 1107967979624333334) (lf 13355901063)) (node (lf 131403384971407) (lf 1080976068271767619) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 963864884029276204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 1130517865209397262) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389081661311385608) (lf 3408255) (lf 1108019656671526944) (lf 10035389081661311385608)) (node (lf 65424767508503) (lf 6715398552731947221016) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 9298167915131978907694) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 1130511270958104632) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330428900450345598984) (lf 878300894926897196) (lf 1153049061915164752) (lf 10330428900450345598984)) (node (lf 2056371) (lf 810742494416699432) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 963870381587415094) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1153003977105915912) (lf 2056427) (lf 2056427))) (node (node (lf 127005338427527) (lf 1135006073083625524) (lf 127005338427527) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 131948912164904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 7896161338824648720460) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 8707691942095406694412) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1098956382188863502) (lf 1204363)) (node (lf 31338833158153) (lf 105564055650368) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 8264925065921484406828) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 9298167936022699835476) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3408225) (lf 936838887815544864) (lf 13624254603)) (node (lf 925741) (lf 1080980466318344259) (lf 925741) (lf 925741)) (node (lf 61028331806735) (lf 7896017207143898185774) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 1130493676490096662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957909) (lf 918817891968114712) (lf 9076897053841562697766) (lf 12147957909)) (node (lf 9076653869361651925142) (lf 7379517368183718068248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 7822320306140008218676) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566565) (lf 1130534361642156102) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214780943) (lf 1080971124496269356) (lf 2214780943) (lf 2214780943)) (node (lf 12953575607) (lf 1135002771930857512) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 918839882334961728) (lf 16980353229) (lf 16980353229)) (node (lf 141304224686273) (lf 7674593206973476683784) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 7674728318260832927758) (lf 9463472261)) (node (lf 3020251173) (lf 1135012670153392192) (lf 3020251173) (lf 3020251173)) (node (lf 114912455598217) (lf 819749695416352812) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 1130517864806744072) (lf 15503777959) (lf 15503777959))) (node (node (lf 122891) (lf 3195245) (lf 1098979471933243424) (lf 122891)) (node (lf 1482805) (lf 1135039055815114819) (lf 1482805) (lf 1482805)) (node (lf 6510223439) (lf 8265006131814288850990) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 138001997414432) (lf 7449731119) (lf 7449731119))) (node (node (lf 3691175943) (lf 95668450738216) (lf 9002947957855609290808) (lf 3691175943)) (node (lf 31339638497305) (lf 7527172385566955733016) (lf 31339638497305) (lf 31339638497305)) (node (lf 14967038103) (lf 9298113875234985246772) (lf 14967038103) (lf 14967038103)) (node (lf 2023543) (lf 1130537662727225452) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 107214061289518) (lf 319523) (lf 319523)) (node (lf 581699) (lf 963870381587218472) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 8855401031261475225664) (lf 141302345474257) (lf 141302345474257)) (node (lf 3350935) (lf 8560181037701221892104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3440973) (lf 828743699054985236) (lf 4764852231)) (node (lf 1062952877763674252) (lf 1135017065582231619) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710789) (lf 7822320301741961707564) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1130531059214909452) (lf 16040960235) (lf 16040960235))) (node (node (lf 270351) (lf 3539321) (lf 1098992666072973344) (lf 270351)) (node (lf 134702591025301) (lf 6641602569237720039448) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 963865983540903982) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211025) (lf 1130538757407031332) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143619768341) (lf 116561319460904) (lf 1153055658179723332) (lf 18143619768341)) (node (lf 105565532881048) (lf 1134990677303214104) (lf 105565532881048) (lf 105565532881048)) (node (lf 123159665344712) (lf 7822320307239519846454) (lf 123159665344712) (lf 123159665344712)) (node (lf 1112522164304265398) (lf 7674485120582419595272) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1026915284114751620) (lf 918833290969448500) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 1008916274136809512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 8855392028460266979400) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 7674485122781442850828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2751668233) (lf 3473749) (lf 1153011674626949142) (lf 2751668233)) (node (lf 855780147877691534) (lf 1135019269370642508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 112713566560397) (lf 7896161321232462676012) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 1130537656418992142) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013707411) (lf 3539327) (lf 8560036937906308562980) (lf 12013707411)) (node (lf 11437512781245968695334) (lf 783709903281045528) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1744981) (lf 7527091336166825705524) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 1130533261190987832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268893333) (lf 864785690951942188) (lf 1153051260938453072) (lf 10268893333)) (node (lf 4362575925) (lf 918828887084204072) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 8265096208204882935862) (lf 2056395) (lf 2056395)) (node (lf 1711436585662906428) (lf 882780298318970888) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1035923583015338118) (lf 900819991971561526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 1080980466318344232) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 8855401037858544992332) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 9076861010750892507148) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p38538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6298fc54308114c76008800d02a14c6e0068152a633187c03081ee88070f1c2015317837e03e40b182f303de050c40287dd91961f7298ac44d01250bbe039840685d70bbc1b482eaa62746a40d1521b80f2486a988c54108054c3e9878d1b0712309a987c38306fe0e0461b4159807e022c00b80ba82ab056400c8154a61b0ce439e530ba6164c34850821f21794c36111822b21394c2e7c28f7d04423de2984c1c50092076a39ec349068a2c3239bc73d0ba21cda356c01f015e4712354c6ad0b9e1aa2405c8d110154c1e39187251b754c160cb80fd23894c0e08280288a2b14542c053018e1a1cd2186c60f0e690c1e186830706f54bfe0d481af16754bf60d481af12294bee1d1831aa5f303f40a952f7835206c458252f5898213542668df083a706f401a824903a54bce07e812ca5e303d406f80eb1fbd4b7e96f86df01be1b6482352ef82520ba2976c09b01994bae04d80ba8ebb1dcc3d447598eb217643ae52e9853e2bba973c6a10f494b9608c92d8a5c706a40d88b6ea5c30e8491452df81ea037c824482d91fe0d9441d882ca5bb0c0447c881f91b6207a96dc3c50c1e0fbc2ce852103314b662ce8198a5af173436452d5836206a40d78b38a5a7026c06752d1839208cc01452cf8c5a1b1a966c2f503dd4b2e1d083aea593099436552c7803617a2962c62b07f30efc1fc52c38c6e1b1a960c3bf00ca0fea95fc2b106f54af60e386390bd14aee31c806b03fd4a7e31c929e8feb1fd447187cc901f234c40752b98c9607b4470c6cf116d2036470880c90db212443648f391e623d443c52b78ec23b2295acf2d25671d8479752b18842105471e52af846209fa956cf0305823a5a955c7211d2d4aa63908baaa54f141c952c8eb10fb236c43e52a3878a110c02283eca5431d8486f529f8dd61b1a388c5e90eea1c442c0529d8c5a194a473c337068e352a3e0c8e70f82227c2d748d991d61db43e1c7c311b14a6e2c4877a87bb0ef41ee43f5877e0fd2424c8e110914a6694c90af040a428294cc21d0422426a94bc2f5176d4a560de81d2a52701a4046505b82d605940b8905aa52309fc365528f877a17c420d83dca51b0b042f9803903a94a2e11880a101994a2694480ed01b2405a944cfdd01c63faa943c7310f1d4a16229858708e14a0e09a81a2a503032c0d2527f8e5a1ca42f4527d8e8a1e5293dc3890cfa1e0223bc8a5114e20da239c4730ad611da93cc53324ef48443f547918b3e1e421dcc7730f1e1e4438686090bd10ede0e280430c220b740f0409587720d9c1db4093812a00340495275809e0fa2939c01f0032033a3dac7cd0f67002c3da87b2a4e3198c22d526f813e11f405d526d8b6249ae3cc9269a34e2272933c8a10fc3236c3f05265838e0c3c10052638be6074a923c3c7248d49862a084088eb70c643ad525f814209cc066525d85720dea92dc2b106394966027812ca4af03f40ab482591962092202c3c70809495627a8580a4a710ac9245251846209623ebc8e30fad231647088c4a49f39f42c0524d8c2601441f5484591362112925c8e30fe91d6e386875a880b150c2178404a49318c492052478a8610bc204524581fe0dea3fec5410eb51efe3df87fca427028c06747e7a4261f9a921c3c7080949061e38406a47f18dc31f8280a46f0f1c91b47c78fe216c43e388a8a45b48b43f3523d8d5e0a1291dc4a7237b1f143f64869a37a21a291cc65f0d8d48de31f8406a46b18f41004203838e080a081c10302a148ce07e8150a463165c8cd522f8732465a916c8f5113948ae0938119005148a61188284a32f16748cb52278c76102e1e3840aa44b485c2d85223878e18fc20547d9871e0ed23dcc7b90fb148861c883b48fb31f64088486591ea219290fc8cb0fb1230646988c090331f1c40c521d8ee61e4241fc8e3107d486e31f8200a43323044698840910b23d444247c58f8a21a290bd1b7113d4856442921391ea2392446c8a7111948463e18888a41f1684906c38f0335482e422889b0ff548261c691dea33b16848ce52058b464812903c83f11c622e2902c39d0335480e39183870efd47ee26e84d90b2647ea900c38f075d47fe32f86a4a3fb469c3cb51fba3f64674632829717c147ee152829f233a2df28fcc231050147de3a390f68cb717343ab46598cb2173432d51f58bb2177c36351f38b9a173c36351f18c6a1d5a8f7c79723db469c47251eb8d6a1e528f4c38d075d479e1a991a4a3cb0c948f1c375051147860e481cb06f547768ee83aaa3bf08c412f51dda33e1e628edc29b18c9476622c8580a3af1dcc1cd86a10f25475603780cea3a747241d5481591d220528e8c3c9079616028e7c4ed0a15473615891cb84620e4c1bd51c9a36e20ca8e3c395023e06628e2c19b032e0e5409651c3855a0c028e0c6030ca146be30783ec8d9f23843ff46cd8d9a175c36740d5818a46ba069c0d3002e03528dfc29f189520e63e3883891570a4c65a47b18f6222ac2e551bd91a223ea8ddc6b50f3146e607e8028a36f23a447351b580ce033a8d9c831236323d43f351af8d6a46b63cc91ab834a46a647e87ef914e1fba8d3c8f511e51f2647988fb0f921f1447288690f0215ac25451a587160eba8d1c39304b546862e588b711c222aa8cfc8f311ea20c28cec0b923370e640cd5199897a16c28cbc1210331) (ReplayFast.packedGroup 6 0x4d023ebc7d70fb54dae317936aa7931bbc32853c781ea40329e2ccdf028232a29e1c06b011d4f06317934aa4c7498c883821121f94efe2828dcaa77b4cec1fd456f8fe215ba9ddc521235d4ee6036924291b701b446d53b788b2029a9daced50b0147961d191e4a0f741ec0cf909ca767481c9b148e191c24d8a9c6d3630be200ec45c883f07bd4e1e30e83f8a7030174135861f03d94d8e2f8864aa6834b1499cd33726914cc6232928ea50b4a14962510b8c160faa816c3a12401409e8169027093e442a992c18301194c369da862b04d64a1295cc7a301294a1e2cb8196a05b127424d902ca50b214440481eca4c7089c10690fe91eb18e40ff48e98c7e102246dc6310811234e30f92b891a317b49c648cb8c464d0245ac3c5276522ce0c5933891631b649c348af80ae4cc2453c06526c522961df9324913701949c04899874a4c3244bc1bd24c522563b99286907712c494241d1837a07420eac1bd03a90f661de83d887b70ef41ed43e1877a0f820f8c1bf03e107a60df81e887f70efc1fd41ed837e07b20f5c1bf03d50fde1df83f6904720ec41147f190761fc23f2c83b0fc920ae453882a9103229c4524863914e220242cc8a710c520be45388588fc7229c3f147bd905e1ef23e8c82f0fa1204644d88108f77226c3dd484f9136213a04cc8d101312186468886090af234442b47d591a21f5240bc8db102d20a647488288f6f23a43db485d91d22172439c8f510e5206e47a881a8fa7232c3e942af91960aba438c8d310e1172e45a85ca912722cc2e548919162172a447c8af0b9515be44c856e90ef224c2b74875912a15ba439c88f0add20ae44b856e905322442b744f390ee13ca408c87509e51f4e43984f286cb20ac1b247b790520d92157c811055d02663e9809880171edc00547bb8f76002a3dec7bd00154cb63c2860926594ed63158065093a0fe29c1c05f27054d26032934885df0f1c17741d38bf2074a962c065258949c61e492708f231dcc3c8528d84424a3293ac3c524e947a61d091e8880b01dc202524780ee491a92fc07124bd1c563ba87148477072411d41ff838e07fa0fec1c703f9116e1e4845a83c707140f141e1838a07820eec1c503b9077e0e281de83f7071c0fd43e9878a0fa21f7c3c507dd19a63bb86688f1f1dcc3c7478d8ee61e323c5c7730f1510261e38408857b072c15e44fd879613f20edc1c503b51e4e3b9879287d70f141f543e7878a0f9a91ac0752469151e31d8546a68f01d49a3524d878a49328ebc59f23ad4ece24383ea84c70dd41b8831c84bb09741b58262a76310b492052b984224ae29d7c437275b01b495dc63724810c8e21b83c70a820c8a8e6c65f0d45122e305848a84f70e8c8e6420180d6071c95d863904ea09ec10053ab857e04b29d4c06b26ad20264178808a71b089c9c6420184024e9e181837aa74b18d43aa52b9837e09b436e92b8a747238432553a1808a110c94948898ade2224299539f81164e7600780d0a46b071c18c9234a737071c188863d03f91ab62d086aca6af071c9ab53118c764c429ccc89f10f723a443d522380f2488a28fc1010b01145628f851487bf0ef41ef41ef837e07ba9a0c1bf270609c49a0532f837e4cba9cbc51b0316158a9cac56f1113222446d8892a72701cc20553918be2186436e864aa6af18f49ab538f8c7a1d529c6c6e30c954df60c3937ca71720242e5882f116910d603b84348a27144c2c04547878e01dc2a3840891c71b04456c5cb118e238c456531780c24c5a9c4c631080f0f1c0368406a62b063498a48bf91c622fa464c8d311914e1e12385f708da4c7a9b4c18526d14e1628c8562a68b1b0484fc809105e233a814c6050a364d12413c8f5104e0d927f8c40d011d3e567f88f9500ce40a406f909ea68718bc32b85d10ead4cc60df820f26851a0632e86809f2b4cc47ca53838c46128c1fc538185e64d229bfc18926fb0104046537b8e1a1d5a7f8d09f01be03ac81492d31fe14de61e386310872101a90dc1c724354dde0bd8090a6eb14742b35373825a167490643ed878a0fb29b8c59d032d4dbe301862f0ca520361c781948fff20343ff536d86d609fa9b5c6570ba21d529aec633088a4d72245c3c50096122a9b4c545062605529b3c2df0a3a1ce216cc2d905a20dea966c1bf25994c7e32e8682886b18c41e38435263d0c16182837aa6cb09940685363877e0bec9929349266f4cdc427448b891a0faa23fc48b08fe1602930c3c70c5e10d493043178e1e0dea18ac315062e0dea9b0c8e3115a172a9afc1c7040110ae318842b26bb181432b535b909e1b0444d88cca59b18a4966535984da1b029abc31104014d561de803307bd4d4e0be9256a6a31ba431686caa69f1ba491c5345878a4d12995d32b0d454d3611c837aa6971c343aa5345809e4d129a4c1bf0c5607ba9a3c63324c94d1622083eca68709ac0f65341909e4cdc0f6533f831a024a99ec00d003a183c28c83eca67720fc42553398a3a0b7c09653379136201a99ac5df0da114fe29f85390b014cce42488b6a66303bc84f532f84da07b2996c6a52657177c399532980f248da993c60f0a324a8a8d7c3c5235d4c6617d9318a64b189c29683fa8f9f226c3e7529383064a4a191c63b00da1022190c32106de0c8a991c03f25d54c863018656a51b06f49465319837e)) (q (ReplayFast.packedGroup 6 0x526e3e188f8a93347b4a43482b905623f2a4bc87d0a0d52560838198a927376435f8ccea9230e841da5489a912204aa47c107291b165c9e3548b8e9e1e5aa44d1a7290f1d1c3cb51ef8e8e47bc90154858f8623aaa41c0430121520644688fc90b32164477547f8c220772a3ec8eb0f861dc2a3dc39f0fb151e622d8580a8ef23b44308474a217013c88554758c121cd42ef86a2a8e70e7c8d2c34d234951c65f083411a4551be28e8736a8db01340ed546b825e1cfc18f54698c0e0772a33c597241951962cb819aa8c701dc9215461873e0d441d948db8faa1fb23d9c5ff2871115630383658086077a17cc2192871090621c88da827b064c2c04099837a0efc3e687cb24961b3c424929526920fe41fd8241047e0be409e83650f66115404c51b980de46e2a2fc62b03d9517607f82bca8b709f4068545980e64aea9eac50527a921d63e28874a8af184c21d88b491eb01c447a54558bbe1ce2a29c04903bd50f6309943ca75f01349d753ab8bfe4eaaa28c61300a2503aa27c1ff04f64d7a932c07524c95136026861105c60782a25cb5d09622dba9e7c04b07d110a621493cea89317cca1c54478c2601441f74665813e49c211dc665047551160198086a887177c2e78738a88317cc30c86dd283250e2a1fc0fd05b604b2a1ec05107d950ee29d85350b01044608881d4a1df109c45a4fd38a3649d22e2c5c51fa603bc877542f8bfe0f7494a845d047a4baaa16c605087a22d2a09c05128214eee02793ba916b012c45a540188ea218443a53b38bfa50e2997c625265d4ebe303918b85b607828bec2c322f946162ff83dc886318c4218517d8bfa075222bc4570cd11fe6158831e82231fe408851698c0a110432b514785e62eda88dc6070cad443e2238658886310c4177504f8c66195a7a0c63f03fd094e16b82528b8b443c7a0803f209e17148a3818d089a4614108911b22bb01ac045504f9e8200fc2e29147031a413c8b4806d086e0232827cf41007e17148a3818d209e1874315918522361134848c06b0121413e2e29147209e4c548c2504f8b8a451c0c6942f212201ac033911b209e4e0436788b7231e462a848cf41007e17148a3818d011a50bc7a0840d0892110c8be915d231e424445b911b0d9e019498681ed209e09949765237a73a02328c7c6e7082a192a8c5d17d1fff11240494f419ffe443c2248f40a21f171499f91469e8303b48be45c59e8245f4a0985c5089a019c8879189807e023a887cf4122fa03b47ff4f418b8a3d04a0085c5089a13a2833c62d0de219422e2d1850ece462c993915d20ce45a420885c4a0cf462488d806b230a443c8be8449246d17168c4911b00d646148c7910f22fa17043b3918b264e457411385c5089250bc9bf84e309d2419c22e86d30076487e1ee92070c9546268c2918f221e45f42e084490ece462c993915d044e487c029806d00ce45a482784111196462290fd185231e443c8be85c108921d9c8c5932722ba50bc9bf9067243e45a4208806511a646268c486f309d1487e887917d0892089c2e28405243e4ee2887c76723164c9c8ae82270b8a1b9c20d93630a2e22dc7ff910f086e45a4848911b11c2413c992c06701364eca848c41b0dce145c7ff803f26c622dc424806b285a0fe403190910306022a887c2270ece462c993915d0b8a106c37385171ffe00fc88793c32235443e113876723164c9c8ae85c508361b9c28b8fff007e4d8c45b86cf11c250cc827909100ce4c922e2c5c5230a186430e9189275e45a22e2c617089a50ec8be85c50432195c303910ea877113432c8f418df6463a2e2c44d0b8a446c315862522d24eb48c445c5889a185c2e283271e8201ac9ae941f22ba4dfc990910f007a419c175918b286e0b042828ba50ff62eac207884522d20f8447484c30a962ebaa1cc03504864a52a1bc03b05820752a1ac44d00864a4aa19c06105e607baa18c543277150be2f885ef22ba4c9c8c5542d80d6126c24e918911ea413aa15c87d10ed50a630881e0a84f0ac41d1831ea84b173492054238726477aa10c1450209507e021806b2821507630381dea8370b6c0ca5419a49622e432554178c7e4ec23dfc8470f7e0752a0ac0650c564cba129c25303b5504e82780e121dd4f2631693c8a82318cc303940fa6be07fc0f0827b03bd503630981e0a817184c0ef540980d2060404554078086076a98bc06d26f1487e292931721211fe690f87f8a80b0114222808ea8070c9c19082f3177d50062e0918ea7ff047c9fec3950b4206629fdc03d0be6192c45c883f24960f7494a845d047a4c8a9d5c03d07be075427f93aa91c3187c47053f98c3e085c0f653d98d9e4ecc9a4801f27b14a16315806504da126c94253b38c560194367936503d923d613e88f48a2f4ecc99845138a2e144a3adc63d0eb54fde1a883aea7eb0e7c1d853f38b5e4fc6414889ea7df0ac417253ed847217a29f5d33b27054fa613786c08a4314841f753e789fe15829f2d1f325394d3e316934ea7c716849e353e189fe00ec1ef528f88c64a3a9efc27b06b94f7631b840aa61b017498648e1a7021b9c47053db88ba0f629ecc2f102ad4cc601b9330a7af1c349d253d58bf60f7a9e9d20707b14f4609c83faa79f146c1f653cd84d607b29e5c62f0cad4d069a080e31f294f1e1c78198a6834f1c7ca47db85e6) (q (ReplayFast.packedGroup 6 0xf2424855578d221a142f455558e561cbc2f45553a90e49a42d755518bb2173439c554fa40a168c1ce8199008e0fbc96d86910f2555360d8954b818a12fc0d29549a45a16caaa3c60f27760fb4aa2c0b50339550e0d29541a45a16ba7e0d1551f82104c8b0553f8bb2176c2ee873925ca00a2a9dc66108b554de1ce878ea8ef163ca3b8782a9f7168ca7d54718b4651c2a99c11f05d554860398548a91318440f142878b465222141c28706e20a0aa8dc12126e1542e1ca9520a98f1a5c248426384c60a0283dd07b2049526e3cb949b067a531aa49c597238d522608f947090571d1427684530b1620ac3cb5471873a06623b5c39d240a12243c8413d835e1dac09e8c4b052e2f1a3b5c38f0ed5378639187251bc1204e40d8812992f1654a8d476baa1604f43b594890b2e06640c585970332047c8cb92b9012a0ebc9fb8be128e2348c3d083a11aca524c64b5489871e54eca999489074206c4a9b55318c7a07f2a44d3f7075e479c1939531070a06c46f48d6317be1c8c15681cf29120b22a9ec589240554ee1c893f72a762f846b283350e8e521c8cb85a311f2377c0cc87c3023e1db43928d22aa771e7ca9cc0950722168ca625537999a0a2c5ef5535994a0a2c5db553398ca2df41c7919718be4fdc61d8335290e1d1c47c87c30eda1c5c3908c670b461e7c3c755319a42349467e919707121624a438d1f293d041627c8104aa5f08bc416476b827a1dac0d8829f18c51f2606284c10f9154b61c887a128c11dae09e950b053e1daaa95c391243954a63238be2982b0e443d083b48ed70e3c8cb85970332317c08f8c292a5251843b58c3b0742305406186b72a1e154c630550f8e9e543aa94c7a118ce52dc47291a7237631723b5d461076630ec1938b7d0e4a1daaa93c38f27ed549603881faa9e353c447555238f4a0252a79d4f30ee10b361c281cf06820b323e4c6b50f9246eaa90c11f0329547e30681deaa3b0e848f355138f421e3c90e94558c125154353550b827a542c0d49512aa371e8490e55198b1e1e02416c747055a20b43cb551783e60d6aa8ac30f00ea48caa89c29f15c954463b6949b0f2d543e0a0950d8f3646a40d3550b827a542c1c781a915ca2d1c3d19491051a2beaa85c1b103522d1291ec0bd2479542630681dc903b1edc40e82fcaa0f0e7c90052d9871e4b62a82c38f0765540e3cf8094aa0316142d554ff8c2218343c954fd86a602523c1c67d0b1e1e0aa7dc39d243949ee2c7927a86c70e748cb423f86c608fc16454f9820e142223ac45308e953de2d285c2a9eb14742b154f39032237aa78c87d0a1553be0f992faa9bf1eec44946898d2a1a242f453f7873e4fdaa40d4810a65365e156832d299104f60d4813d035e2cbc6cb94dea9c713b43a2850b11e61e5a6cbc3990b2e0664083919d1b2248bc6ca858b0aa653bc6cb887909da538c28554ef8aa6365ca76d1a729a553061cd94c0a9d7469c8dd54e98c160fb2a73c2ad0e4e5322a42c58d0eda52143bf54e588a611baa71d22f0332365408f87251a1953862cb94e08ed7191c3b554e1a462066402380ad022600a2a6fc1b11b31537615694c885ff079417f54c9870e5322a6dc1410e92069c18094d9903e1faaa60c5952981535e31c81fca9ab165c0cc476b8e8e1e5ca4d876aa9831e74a6054d38e8a1e5aa68c8e52405533e12f94cd84b2532e30681e0a9930b2c40b88eb0efd2cfe08f82e8827b2cfc09e81b1054a2f7a6eec38d29212cfe09e8ddd167d531e392876ca947079c17f4ddd871a06c46f39197233a37746e6858b29461e7c6f48721298e0ebc1cf8d63290e1d1c47c87c317be0cd43b654c786a20d4c6b191ef1a41528ea3083b5012a358c1d0832706a633346908bdf29270ab43a381e71b970bfc40f88f9290d35863a287471ac1332622984a893ff048c174413d967e0e348cb919d28ce165c0cc811d022602b408f94a30f421e8c09e91e9064e0d4466489ff054a2f8a4ffcd1f13fe23dc47c91b70f86372c1c38cfd174a1d1c323876a93ff0e841188799290e1abc50089ff25c20a048a4c071005133266b294992291325e6688c971992329496fd499296d45266ef8dcf1a4637ac2c59202827b0e3459f91972946165c0cc87a10f46519c0568113233a531c1d7837322924b7c35185df0cc204f296fc5d10b9e53228a4d4a3233a0e3459f94c7232e165c0cc811f0f461e8439b86cd01a60ebc1cf91490f46139496f51498d9a377c6918d651bd6524c393832d2291532622d813d8b6e154c27e813ca98f2cfc2cb838d298b062c0cc54a3967e165c1c68199076a02541d081872945530e1478be2a947034c06f80ef1ecd347e39087231a3d372e3be877f0ce616346e54b3f83522cfc5a382a515992cfe1c681a903622d148ce87a3167e0ed45a083a1073e031422984b515f6528c58f54c18d324872a5fc8ef110216aaa5ec74729775274a4354b9a90e1c8447b91b7253552de2c69202a96b0b7c39b4eb19c8e059475854b3a37a12a28d5c391292121ae8d587968fe3032c35f84a910ce21ac3e288290fe223ec0d3852b0f3521a643484a4a9471d1c35f94a2a963114ca5454af8d7e1e62a56d1b7240552ae5fb86bf173952a63cc88690951529e176837504b552962c687210efd528e25488690f3552860948198a93f47b43bf549d8eda) (ReplayFast.packedGroup 6 0x2e6cb328c08ad2b01fc72556938d7e384a169c2d306f54e7e033939ead030e4c034968101155a46110909aad03075cb40568f846209fc8fc968d817a1abc8d6568b80d64d7ab26d5f10d861b14b2695ecad13585c6e294732d123632b26c7752c995a263a3886b018a3852b32c6b72c5646a43cc565b872659b405c82db04b157c634a95f0ac2f585c59f82a12cb60e0cb3283aaad0f02cc12c5685826a0c02b41c08102f1583e2ce960eaccb20cc8db94a12cc95a0602082e4acff01fc7be567d87061dfab3dc75d1d992cfe08f9471167d59de16e825a967f2cfcb0bc2a118154bd697a9617096a384ab38c4cd1bf91e4634b8790967f2cfc1938383075620c48d3834f0542521c5e0560581862e6a59fcb3f2c8923feb0288fea8d71e5ca3581a2967f58341c996210542047cb3882b1074609ec59f82e50eea1ddc30881c512d217a4af681f523f159c61c9811f2cda0e0c5e08beb0b1e59c43bf96770e2e0dbc59f56778726047cb368beb0b1e25943c0877f0cd61c5caf88b3f06ee0ad4b3b523d8f3248f40d2567792d259dcaf6866b2c9d59e62369126acef1e042c78beaaceb160c8e356738eee08d41bd567191ca23c4aee9604acdf019c047566d8172591ab35c2b323955216390948490b349ec42c960aacd30494aa25667818a36bab32d5d117f9598e976800d25d5598639982e8a4334864341565f822e0494014564fabe2593ab2ec34706622ca2977c39525dd596e1a2834715ad582e2c7867d2c15596632f825aacaf1c8487c565585ce0ba402681de932b26544cc85e88fc71f8c41b5653988a0cbc577565195662adc2f4564f84620e4c8fc82852846096c0e3809b00e2075ca0791cb0bb60acc014564d8726472c8f082b50bd1592ea508db6abb701acaed5649a3620692b23c5a103395916150829b170d590e14096390509590686c8f95041642b2b1fc1992c6e066ab1ec11f05d94fb68f093ed06f558ee024941cac7301c49af5637808e02eab1ac19b0332011c9755633997e58c61478bd0ac5f031480b562d856a0deab15c0c30349584e1c99612ac53030c0628ce0ac4f567c94156258116113ab11c04b07dd588615082911735587e2d090e30912066ab0ec4e721c5586e24484e6ac3301ac0fd56178172380ab0ac3e30921584e12d9611859e0deab07c1290339583615082a71811582e0559609896a11d2b03c23508ad581641c83aaac070e6405c825eac030e6405c91deabff03140d255fd846a19a2a50c395294157ee2bd8490abf30e4c09480b9033954663399518abef08c48d155f58e364d82af9c395033157c61c981d92bdf08c412d55ed8d861b142f455a18c3e5682adec5850a1508fe1c2823ea31f18748c745178836145a470c41b11c11ab600786acaa8f183caa345fd8bfa56f2ad2c0592b492cfe1ca8b3ea8830874a2053cd80ba4f32408c3c310211f4e1e187d289e70f0c27942af83860abaae3c06d2b8d461601e9184a8bf0194a2f55638c22558a9eac03b27a954560be95148f070e243c154a18b3a52823adc5450eb510a6027842884a70124129538184224e02988c3c72621229603188a4abd7128c36c862304de197436055e9871e465aae4c60d2b9114863078520a8170144a054c978722325aa9bc5a32a6d23a603c88e8abcf161c26485b0abcb49342458258abc7066caae80baabc32394aefd1b1234e06941378798aa8f0f9c2d09546abbb46c48d381a305ee1e5aa70c39929c1576e0338282a4f349e40d155d9872a465aaebc137034548863cf9220abab16bcae9d2690f2d52062b4874529021e5a8a4c281050a026c8a455d187065292ae7c69b04bd57362d0819aab971a843c855c98092095c0f153f980ae4fe2ae3c43323110956306825503bd4eae41f924b275514860278520ab8b00f42ff83deab8701a407e817b02ad4cae304932aab831e14adfc5c10f4956f616381d4ab770afc39b55b9907e56baadbc505058e2eaa9d1d3a303d9482e2ff920a8f7f17fc01e87bea41700f490548cb80ca232a3dfd3d5058e1efaadac03d0bfe4a52963c01d258d482e1ee920b252950de2ff9436ab6704340ea55b188ba56be2f883dc915f18ac45746cb8cbe18dc37686caa44b48943c055ada42e1e02ad4c0492b515636300958cab5705ec04555a98c1a095c0ef53c584e2128c9e255a78a0a3372088c5fd058e0442ac2c60f2b09569620983f8ab4714b454355a18bda085c325559fa3660eaa7a0c0791e815676a4391a92505566e1358b74ab330c6c106959785e62e32acac2fb1821564e37886ccab1f1b7452e47b3807a17fcac787b2aae3182c022843f2ae156462258658ab1f482c1ee5419a89217cca0c558d8dea194a9a8c65f26a1562e1618b76ab130964354558588765612ac3c6330ca546668cc94eb11390b8e02682e2ab0b14641f355838bbe1aaaac0c06511a555fe31c86c6aafb1bac31a9238a8930874a24557b80b20feaabcc65f257955de1888756aaeb075c12c55738c1610ecab8c48507d555be2eb86aa97430bd45d044e18b821382ab6c8c3108a0f72ab5c63303fd55a62a0831eaacf09b49275565843a506444b48958b360e5c44a54518c7e01e4a28556385ba0772349c6870d2617a2ab0c1c9038e09faaafc36d03355576902804728e10b8e1719488aab708dc1425559878a)))) (q (q (ReplayFast.packedGroup 6 0x5c3c59f8c551aaa36943d490c32bba49eab87c39525964952b86c06d011d3f56390947c8a6715a42994f659faa127c7b2570b846e02bc9db570981760672b83c4890d51467e8cf9486ae0b2ce4b81c29b15dd5c06b2296fdadfa3152b77c6af017a0a0a839d073052e5bbab7fcdaf10b2369246fc6090d49208e41188deadfb0a5c5e856d19aaa2ce4b688db6adf707240e38280adf307cca77806f05055bde1ca960f02525b82b7ac0cf2ac15bce17296d903bd5bc603392d2addf2bbcace8c44a69b1ddc9a6427384e64beab76c6af0f3158b63ba962cadd75bac5c3829f18115bae14b82a5191959ae142827f0c724d7a92ac1032cd516662cc9254a7bf003c045423ba7be54da050c0a104751c6638c87b0acd316841ca9668add31c3432d8732adcf13d4291854d09155b9627c8580aca7594c62a41758fd61f840ba4a6f94de29cc01456e3a3a2168453956d18e8e5b42b70d6d928a60b92b6fd1b729495b76472877eadb71d1ca42546ba362469ca3556d985ca184417456d7896a131c6eb56d590ba21ec238856d0a0d5afeb5f8cbeada7041ca3856d1866e5212b67c2e70c1a5952b66c38929495b2e054920e82e71fac3f081728f3723f43cd56c78e8e5b16061886aad6b167cb5a56bf85225af61468c54ad6b1a5c3c956a991fa1fbcaeb56a580de0542b51c3492d3f01fc0bc569980ce022ab4bc63b0ead5a563a484ed028214cab43c63d0ead1ed63da8086ad033e747c882211f4159aeb33828d051e2e1ab33cb9b052e307ab10c87b0a154f7e16f947087631d2493c43338f5a4872081d6212cce0ccc1d881030ee64f7ab06d60d2cd559762d1947105be1e4ab27c6bf296312d4a5854d7acba535c5e8564d841642a2abad62b0fde23f4a578dae8667040c3b9962104f65884199964d2aea0ec408187732d02583415086992d6a593ab40cbd116725a7c6aa5575846255d4b3bc06700d609fab26c3b1167e28cc51b81032c421dcc199966b0d325934b27566b97a20a946e14333ac420dbc1d1966706660a84839433387622f4459c83331aa9599e1438102ac67051ca7756218762548eb1096328f1b095c0ce43b182061dcc1d8878d0742472c1689470a0d71dccb09478d8f1a0ec41a6835320e51e363c69522859f0e4c167906a8f1b1e3491081028f1b0ec40818371075a1e3434c95228f1b0e4cb3b878c876347a41d841d78726075cb4356178bb6178436354d7866a0d2459443b18762535ca399698a9af040c97ac79f0cd31a64a7d43b182064bd45cd962b0fde23f4b4b896512d20e4c3cf86990f220ec43c6952b06e21cac39785750e8e1e6c3578668a5eb0bc4a6b92f52a45535e08181fd29ae18cca91879f0d321bfaa91c28f2d8d19a638186ff0cd217a432684e28207585c081952307420e8c6aa87472cce21aa199c07f026a0ccc83796811ef9596e1128229041e4452aeed5dd11c954963a2886aaa47585cb198103073e548c1a99073051e32bcace8b04aa47040c1cf952502060e7ca918caf2c0b0a3c5e05523aa464bd604a96a72c0a0cd485480e3042242ec37d90bc82075a8cb2d961725ea040c118966b069e07cc59c957517a21ea4b4a827aad47596cb0b92f5146628dc081966b056207d413d96bf17a20764af896a50f565a8ab35d2f52c2e28cc51b81032cd65934081961725ea35541188285017a5a9a93cc4ed24f159ae97a96171b8603546d7565bad1e040ab1cd0b505ea430aa0dc6b521e93f3e7e7821d1f354bd6b5496bd038e040c11883932d764bd42ed86392cd64524a0d8258a5eb5aa408182312cb60d34b5e81c72c724d7cb21801d00d65934273928925ea3e0c06d9016acd7045cb3596c38aee57caabac3932d6655d2b60c7451b095afe13d87750eee17a2b5ec3932d7a0ed27dec4111f795af6081823104fe47e41c987a50dd6508c12d92d3038a0074b2656b592d22594b265575aaea022ab54d1e9020557e6158831a8207585cafc81032c660d4c1a6961903f601d4b61507395ae56745e04103ac2e040cb19506b849e0dea081d5f9069a0d4c08190732d6a5aa45cd8caf160a04d4836820520d55ad603496a917365afc582507382060e4c1da834d06a60b3cb5a96a9173632bc582807f026a41b474e8f71054a08441bd806719ea41cc12686fb25115ad61da80692d69040e1c983b5069a0d4c08196c12d8a096494596bd2d525b265cd96c7854a33d2b62d6b32d875aa45cd8caf160a01fc09a8f70ad830e4c1a9834d076a075c167808b2d6b5aa4b5a4103876a040c98e808b2d522e6c58296b52d7f01fc7bd82051ef15af612e86f925115aee1c9812501660652b5cc08b2d6601040ca56b791ca469ca4556b597362c1403f8e331ef60dec10882a5049a3e1467a8f530df603b47c156b3807e022ab58ce39044e3902b52c3932d495496a9895252d522e6c65783350e8e58a481e56af8e660b9ab56c293051e3022b55d28b25da097ab54c28f17825814b53c74710d557e6b0b8393075e57e465f5631807e0232afcc393075e58c27b0c0c31eb13d762ce95f89eb73d6c7ae82211ec15a960ec860305cd5a8e7838f3b04423b82b50c63d00e207fab4fc07f06663df2b4ec62f0ead5a66b4c8caead371fbc47e8796a627522c0a09312ad3359946c5509bad32087c109909aad333dec1038f78ad2f) (q (ReplayFast.packedGroup 6 0x4522a01c12f280548962c49224a1ff0b6cb6190fea4d749ac2d744098a861022349c3c7038e1a4abf7c2e727760b92159c3890efd045608a82b2afdb146417457eb8186550abf4c07525f13d5e06d80d901c63d5a7a8c0f301da3d42204c077081148b691685b09fbb18fc2f44f539ea63d640738fdcafcf5b440cd5623891a588abdbd7b71eb203cc80b4fab9f5210447d55131a252104c898478d87260b6c3c657b9af72148aae9d5d30b6151de0559476afcb007c00880ba9f3f081410d8f9eafb30714bec578d83765e32bf1c5a30f255f860db8902ac1f0e54b0757df88425102beec6992d115ac6b58822504523bf2bedd65f03315f660e4825aafaf161c2c28da0afab161c2c28cd4afa716242c28aa6afa3183435542b389f20acabe7c291182d1a4e31f8692af9b168c902809b2bc55f2eb2a85d90e655f26301860705cd5f1e2c29552af8b18141f6565d872e5972be1c5890b0a36ea431c863106d5f067aa80ed1f5929ae2c3858514d55efe49d97bd8536252abbbc3972aaa1e4a7f5cfeb2cb703d4bbb4f9dacb65ef410882271f395ef6b2d8fa1041a3ebaac1c5d12b055eee2d08490af73493417554218baa178c35543658c1a0d92159c2b3284155be2e6956eaf6f036c0718f82a4ab495484e57b5824604ac0455679acf244eaa53c393294d5ece30583e6ac47182cb114f5381b603647a95303830e0604981568180da5846021808ea45b48b40d15541aa82068a883c0432cdd43fe16b9610a1fb2b241988aca9f2743fc87e8f930416088cb4050fda1fe08ac10a96809f273e4c10b90fca1ff43fc8838207043e5a02883d11504123eba87fd10721fe084c7cb4febaf663fac0738f82af6703b40798f52af63176427e57af80de01c4afc57a7851a32f2bcbd7972f4d5eb62c485871b515eae2688dd0af53150c2af50b184de09ac85857a7af4e0a3c1468b7aaf4f304c14b8b8eaf4b17642e68732ad5f07140e585e70baa5ababd1d5d10706474abd0c5b1245a0692bcfd59f03495e762c485870b0a37eabcdc5a925a95e66174870d2cc35b64b30579785360a441508b74af2b190c380579381021344211579185220a6c56e578f98260e2466154778cfa0e24a3b578d836e246291ed1a7236208c41d1923c834f05040d3578b8bca174c39c56278356589a409c813059544860f391208a6714cc90157898b3649fc3c75787826e05d4aeb5785a3da1e020a3c14703e60c82bc1c1af17a15e06984946d03295dfe090819caefb465c39c57458c221cd269dcd3b2e8a351a69dc7231a751fd604387f5252940aeba4902b0bd148de0339236aef701bc0a95709803e0044b845779816604740ca577781de03ac7ab53df80ce4f7c0675775801e003406750398086022a815d2c7004603327adcf5b045640aa812d0252072088c7ad5509857a0deaa3fd47f2a121e2abacc0c72eb15936b26960caee7073c5e856eb8e8e2f029c5c5a1023a4e2ab26d64d2dd54b760a092dcac9b3774b26577186de5b82b36c3992cd9206e09a881aa37b46f4254571d87465c7269dc7211a755dbe0e790a6aedb04d40b9c17303455dae33a975caed30dfc8cf8276aecf0dfc165538b816a065a0f5c1bf271607aabb2c3830f015d8e902955d2bc64bacaad426784ce0bf2388c63b0e2155d6aba8cbeaec31cdc87c5685ad0a4a0a117c22f0fd15a163f5881f2d0908be11783850f6d5a163a39684aebf163c901575d8e461df2b01c69b2c055a16156832b2d095d6e224937eaeb31afc25453358bb24cd2babc38505fd5aa6b5494d2aeab003c00f812caea751c4aae812c905b02f44165751a3fe197c96b574fa3e64732ae5c39b2b955bd6010801b2de95d361cd837aae97183435157498042006c06657478e921db2ba2c7251c3d5d0e1cd86a12d82475ab95d7432e56345aba1c33d065a3552164c2ad05915d061d191f88e2b10cc04644fb89f61c52b9fd0232e7b036c7c74dcb865a372ab9dd1b1234e48f2b9cc37f04ed5cde1c395188953114c25a84a8ad275a4c67a97358d6a3382b49c6b72d255cce1c683b4ae6353b441842ff8e8e0bfa416c12f0e7e1abc8f242ff865a0ab43cb886b105a23e405e822d103e0bfc13f572f8c6217a2b96c4ed0a115cae1988d06ae531c34aa887569037206c8d882fd0342079405e827e84ef0cf41d540a184ee0282b93c4e921bd4b763a792dd29155c7e306971eae4b096cb91c0492e43181c0f0571f80860782b8ed1b1234e51ac1ba923cae3747b4a6957198fce480a815c21f205553662748f94a81b0144a06430182820c04a6c81a2ae2f180c39a56c98022006404556c184be096cb56c04928515936b5696c8abbb5ad43d65255ac9a42f259fc7472d81040eaee9255167e5c5408196eaae2b0e84910557f8cbe55fab89c5f303a95c3e51b829b13315c16969807300ce113ab80c285050201c496956d1802e003405d5689872e1cc42cd8792aca72adc35a8a8aa0e70e548394b3fad122cfcaeec1032e0141ce08f96e12a152cfea3990730206594c83981032bba52848398103167e4ffc62a8db71b4a1c84a4c8782abbb5674b824fd58c8e3f54a525073abba0d4c0819072abbb5c3c08195dd2ca7311414d8d54abbb5774b8781032ca652841c4829b2da1594e62a965315de0e0cb13571187164b2aaeec10327fe) (ReplayFast.packedGroup 6 0x18b4c5cc5493172500e1b98377064a500c7508eaf1d4639ac13584a3041a2e52a01d8bb1cde39c4a018e80b17762ec7718ef31dde14b417b826f195962ee9e28f011e8e500e106852d280562e62bb93af2be562de73c8eab033e3b0aaccceab1dd60dcc1bb95991df907661b983791fe2019c035827f003a1ddc3ba81c50bd207648f397969fe3010c7f846558dee1952c5acf1b315f3c342078f26b1070bcc1d48bb4b0a30db42bb81989c6310347189681315d43be1368b9c9c6338c4b9798511e1a5cbc87758519c621084c41940b304a62d43b2876130a261dcab98f2cb16b15e41e381c50aee1ddc2bf86130e22502cab98f2eb1071dd4c5998831e2962ce3b287611dee61dc78958b18ec23d12341c65d0daa1a0ac57c1c51c6238ec3098579078e15dc3bb857f0e223924b978e41081a50f428c98a58ec2391a718d8a5083e0714c578fdd081a106cb408e370eea1ddc1e385e90c6e15e42bb857f0e22392471f837306ee1014718832505f6391471b837906e60a0410898a6b15f629420f840d284b184430685cd0be20ef4177942500a601dc03c806d1c6238dc7218e471c5a187cc378e450cba09c42e598adb11639222e5c1bf0e120bec2e598ab901207c2c54c26f18416296b9798a51c821034b40572f838a181cb9758a5883a10341bc83731e4e622c79c84051d56629490d8eeb05f661bc79a8281041e629e1368b8cb14b622c1b9837731474ca41925569a43655a447458a18de63c92c4fc05502d25112c4ec13d1d85626e0778ebe9fbb1ddc3ba83c71fb957d645f95f50cfd5fb6a1e851b2fd962661b68373312f1704c4ac3af0eb9624e3bb86390da21b1c13e8e79093a3c9cc48c6f31e75623e2a2938f8eea4e3aa1fc04d287d6236c3b8ef131161d84779588b8eea620ac44c7611de1621e71b80ef1d715a5e3ba9696b10b10449ea58838c7615043aa58818be2107c9aa5879a7024cbcc3c587f9e4261f63b08f22b0f71d847a358799e563c64a2c8e76aae701441bc836d2ae561de3ba877330ed4f6629293d8a4af01bc92b587785ba5d12c3ac6e32b4161ce775877706f20dcc13f8e790da24c34c38c6371e3561be3bb837906e618dca2c827f0da155cea2b957304bd61b60778ec2a1df184c0738e5f21de03cc793586b810e05c476158698eea1d543ab852505e24ce2c33c7451e9d239e4738b1f06622cbac32c74526734ce496058638a8a1d52c30c6fb1c955cbe3bb8775078e5cbac2fc16f288961763bb857f0af215dc78a8f09078e1c42c2dc13d1d7961663ba87730e65615e3b38f2cb0ab184c3ba87733079614e31a8e44b0a31dcc3b08f030a325e92adfc7732b7d613e35a8cceb09b1d1c4d641398c3e015c45b88bb0d9e21243e7934907f604e4a22584bafda50f2c24c46d07b960f628c8732a5871ddc9615445883e51123fec3c70eee1dd40e285e90c2261243fe983cb0931dd43fe8f38b08f106420f8f08b08b1d1465658439e2e104c7254a0b8e8a282ac20c36d06e61dcc1d787a6ad3b1dd4b4e583f8a3a1ccac0ad8151e0a60f63b38f4ab02b1d94c0a583b9e5e60e63b28efab06f1d9477b58359e0e1d947a754638a86518ac19d833082a106c78458339e32104478558318c221ccac17c13d1d7160b63a792c0b0573be40328ee2a86310dca1858298b9a1d52c13c6350da160963bb8775038a0f1430985e8b0470994368581d8eee60747718ef70c3e4e449b18f010da64b0ac0ec3c70eee15fc3ba85790aee0714c0e87110bd218dcc1187651e29608e9c898218eca3d1ac0fcf3d27223c3ac0ec60d0c22606c30f87671de1606e46898198ece3cfac0bc61d0c3e3b9ac0ac7611e05604ec098e751cde560473e581390921b3c9c08eef27063b9ac08ceb9270239b2bfccf1b1e1a104c720563b8be217bc789561187225fe2a34c24525294f2602e821104d64e8a827c06b2c213e262dd943a9f0f103c23185f707f200041ee42d78c0e0b5c8278f7a85af181c9e48f8904da196430386d30dea1bec7c38f8305ae3e0484fc6310cad233e24f909e85af1974312806509361b0446388cf119a22fc404884f28be0fe4106840f1efa3dfc16b924d287a08f422e85190d0617d47c542d7a75e58eca3482d703294e8e30f93a28f374a0435f87ef0f355fd62c497f4b01f16142d75225871219d4912580d818a12fcbd0580b86620eaac04c0330bee0f7abc1c1b12f05601e22491888feb091410d87f4b00b0b74b5653db8abe138c27f93daa6ef01a40209376b0070bc49a4509f84de083431281ed213e4fa23ffc06504da4cbc3ff82a8affb5ff446152c18c564b02ab6c46d006e55b44585801a13a42a41048f7cafff0f3c85b57fd908a0f82bfdcbe101022b62bfcc7a10f1d5fde2cb819cafeb0e0c2d795d5113e22a48db88392fe759f43b183aa93ff0ac41a789fe91b32364b3e57f18e42163c2769501113a227c43d91b70a0e1dec22f8872adf70e349fb56d7875611dc2d956c387221e7c3c854f18c62100a345c5b308ee09da22bc68b08ad409634e872d0f253d6ea5b872729e11e367ad9024859f0b3c2bb878ca5e3132cb6b5289a5e24a22ae0c6f92b81238610888e0ab0f06acaeb45fd807217f227dc6032b0d0aee15d84fa8133019404c553f8b9a54faa89c5952a254f6603793d8a85f00f4a175149adf6))) (q (ReplayFast.packedGroup 6 0x517a7ffd44d0c2218740cf87750ee61ccc27f83df3102000401d83fb1c5e149422493db0ab23ffa751c61d0d72067c3ba877322361844a26875b0c961b4cadf873309fe3c5c7838e9b00760f7c42387d11d46392c2248f05827a3b32751c05930bd1d6ea2686110c3a1ae4293819f0eea1dcc1138f051dee3a2c01d873309fe0f7c41e88492aee1d6c9c78ea30a4a018c1fd55778c3a0fc40cf837306ee60ac77183fb042e149471c8759318a0c6a88dc19f1e06089cabb46b98a4e0d2c0cf98770d723cdc7a5861d2c763a84778911b116e0844abbc64b0da656fc7a6511b9d423bc4032861d0eea21241fd85250eaa18d4ac08f448d73149c35c911b1c9203bc765511b833e112474ac13d1d951ae61a5819f0d723a8474a8eeb22363a448c5818b0b9a3ffcc34820f1c81446ec288f0c9d2b3a84369819f0c3a3a54772911b1d1214149c682291c6e112499f511b9d2a3a840c58fff310d3a863ba863d2aed3a56c3b963b0da6067c75086f322360844ac098691e221734c42918b1d29446e30e883f117208443254ea1b0ee067c88d98bd258214943ac82f1317e08449a446b98696067c3bb87752b7e446cc60861d31861d543ab85250a8a0bc41888ea100ca1ae496086c910a20994c554ea19dca3a2475093d500c64ef2c61d5bf0c7a3bd431a863d30ee067c1a595bf2236630435c82f10eb21494c5e92c08d7361dcadf98bf00ca067c35c9387317b62f442558bfb17a200235cc06530ee58ec30e95bf033e07c435c98bf117262f641f98bc8d731ae47a458bfb17e11247188f48b1833c347489851a7aa20f436788493182185c31e86351dd63cd403292c1258a1494c288758b1831dd43aa87570a4a0c449608eeaa2370d2c0cf918b05b6062c2e6835b06223ffcc608e4122363baac60ce4b1dea085cc3458bfb182192ac28c2f10d7e07c2a1fcbe317b61c9c5d253e780864ade16d81872d9204b2293d2b70a4e0d2cc3b844927ce629472053e7b186149c95b98c909be189c1a5819f30a2462c0c585eb27ce632c45c88b7107e21249aa88a509fe50fc0778e9ca7cf462c2f5818b0e7e0fc40cf85790afa62fc2a48eab114a212c41f93e726a962fec3b8f372316173416d818b24ca62fc775883d06b61b3c178820f269163360818baea56f4adc29358cb8da6067c114864aa56f0d2c95b58bf8bf6067c9ea93551d2213fca1f52b7833e04f4761819f027a61dc95b45278a4e0d2cc4c8f3a92c7067cb58874b88926272293d8c931860d2c2938765317e17c40cf86f32d623c04ac08449209e3b8a293c5f10da6189c25683bf033e4d8c45c88b7117620fc42487cf114a1d9475198c51c720164019957b2b4a5114c4095af0a4e162c2298873113a632c3a58f070df21bcc2e08eff1e02258c32e9360b19706dc2d658c9869662cc78658c3ab7e630ac63c7730f49631602184492525630e1a598bf1e75630672582171de962fe39f989b30ee60d2c5ecf4d1e2e621474d518b809a462ac5dc44903120242c4dcf3b0ec23d32556caad0d6a2a1a1a5c4470695446e10798688e331c6441e434b8696626c32c860720ce067c3bb83790eea0dcc0e286fb223625442f48633050227fc77a511b8df6446c31998b9841e3bd2c4dc34b0c0e419cc30c0ef1d8d38c635f86b71bb127fe1368b9086970d2c30383f10eee0de43ba857906e615f4021844b2e42419c883808f00d2413c14492c70c5e62e21a5d861221d067e206819f069627fc9268e3130fa3fc4c21587db0fa105c2098f0ab0fb38fc2078e3a9c63067c20689ff249a38c41a58e3d1e12107478c95cf9fe23c924ffc34b033e38c4206837906e6573cc1286330c5a19644ff942d0502034cacc98471c7e038c7165847882e03bc76055cf869638c41b683732562573cc2383b51fe317047f858478ee63c9437d87a6ab9f0d2c95895cf09ba443aae7c19f06964ac47f89842ab33626c71e4ff18ee63fc2958c57f0aee124cad484909fe31bec3d249ff8afe15dc4ff940b09261bdc24b49ff86f20db4ae7434b8696067c71897f91c823c6c20b8f2728ae039c72f434b833e38c4206836d1d4e5034a1e834b1fe2106428c854f1e4227fc3ac987c9fe33a9c1b685190a9e391c4ff87590ec239221a5ce31033e3a9c206924d03b20d2c7f885c11c953fc620c85c11e493a9ec238e3d082238ea1a5d19d06953a9637c83b4869710341b6857703325e04094856683b34ac471f84191e31067e718840d00863fc40ec9721033e3c6c049806b00d20d2c753419f83b2503402197211fe2019c034806b081a024cacc819f1d4956661b9837904fe104473c8eeb04d60634acc58afb06662ba0cfce73033e3af2aafd573281507660ec8825881a024a402c5772abd07661b98ff100ce01a4035801d1c621ddc1bc877506ee07140ec8e751dce3a9c4028f1b0c0e17a413f862f04d60c9479182fb018a32a2402cff100d238c4753806b06973b9c0338e7506e60ddc1a5818d1df10d2e193821505e60c6c0628bba83b33fc40ae82bf06e6019c034806b06f20ddc0ec841131760c9c18d98bf042a62f444d82f3100a209413f834b05222e32c5ec36d06ee62f475258bf86da0ddc77298bd831262dac5dc36d06ee06340c48ef7316f4c9c17441d99fe20dcc033857900d201ac71883790afa09fc0ec98b70c5e) (q (ReplayFast.packedGroup 6 0x3baa24cc2e9005e4ac40cf87770eea1dcc24c8f290c1a1a8c36986b91e4e18743a5d38d09fe141438dc7331e591266174802f2562067c24c871b0f961d2c74c850517b6257c4a88f33119622224a8c7770eea1dcc0e295a90c1a397c2f4864d0d451d2e2328be70a0a3cfc3a5934f1e6d1f2e30e87cb0dce145a3e5c2e909321c6c30e819f1d321414373938c8e371dd43b9983089330ba4083802f2562067c2bb857d0a461844c3b84990e3615342a58bd717be12c45ec471b833e1c6c3e5874517ba155c60184b117e51f2e3a28be88e37067c38d95a90f9603b473347cb8eea4f049c787551dd618d49428f348e373ccc9e085c4893313fc3bb87730c3a4e3436986db0d463d0c77f8f3d0f4a1d942a593d70b890ba601792b1033e126427f871b05d200dc2328bd712aa0f6c2a68557107a20fc5f48beb0d9e22e43a28951174e1f2c30e8517097a2f925d3c7770eea1dcc0e286070bd218bc32686a30b8925460cf8ea312a21f2e79c938f0eb2600c77542e98e360ba4a26849909fe00bc958819f0eea1dcc5d38e8d0f9619ac2318bd707b215342ab883f17d222e43a28ea31e763ce43d293a50e013a8e30e86e126c51f2ea268ba71d1a13fc0cf87cb23161834799918f117222dc41f884907be0f6400084b5270d1f2ea268e99174e3a8cad487ca9d473bfc3b38f329d333cfcad48e649d1b17c42fd8f36974f01341f897210246254444493af0c0e067c2bc837306ee15f42269435159a4f2c2a4831f17ba2edc09b874f1d652546303819f0eee1dd43b981c508c62f5c4aa854d0aae17a45f4862f0c9a1d143d28f4e8e370ba4a268499009a00bc1bb871b1e4e4ebc97797208e370ba40178499256213fc4a88f290c3a513479685fb009a067c371864b117222dc41f86cf26aa38fc0c48ba689330ba4a26802f25620fc40cf877309323cb4746871b1cba3a642278ea29d335134796877322363a64794511b8c0e3ffe3bb87730d721a8a38dd44d005e3cb42fd92b1033e1ddc1bc877506e61dcc0e295a91e521c6c30393af1e063ffc4b685e90c6618b477482811e5609b45cf4fff8eee1dd479898410c9a17a4390895e9e071dcc751cbdb129b1c845f1471b87e20efc3b98f27089e18743718bdb129a2f8c5eb864b0e3619bc8d04e8d89323a341744e9988da3a5e5f7872117cd3a3602692b7005e4ac44a8944d009a067c0c48e8d1e4e113409e8ec09d1b3bec30e981b116e1b3c5d3c08b00ce01ac73b80df3021258e01b984892a3513479687770ee61834351918b1df61ae43b38f268d731bd4798449985d200bc95887770ee6126423184650d72181c44488cb2b521a8c482c6f51cd1232e303819f0eee1dd40e288cb0bd218cc3168eed250a3cf2465c44d12a1222640795a901e6390a407c0f31c551ae62328463289a1ae43e5944d2b523bfcc0c8f328f97395c73287671cbd1ae6a26802f07e2067c3b9918b05b6183479f86b9287d1266174802f25620fc40cf8bd717ce12649d786b9a7ce113a24cc02f25621dcc5f7872105d200bc958877317de16340cf944d0eee1ae479b861d09323cfcad4860d0d4639943698516893317c430e86e10c9622e445b883f10924a3c7c3800109320fec276942b239d1d2e7a2849b17c91ae678189550eee1dd41b98377038a181c2f486330c5e0c747788f4b05ea2ee2174c02f25623a3c3ad86b905d22f9c3b98bef30ee4aaa35cc02f1d1e1d6c958819f0aee15f427f85230c221d2cc3b8e910d723a2a3adc46308ca3a4cad48e4c8e972f5c2a68be927821d1474c46b98eee1dcc30e86b91c9a145c36986e10d463a4a35cc5f1033e56a4749846327a62342174c02f25623a3c35c87750ee61ccc0178e8f06da0ddc17481e10086012471780e91c991ae61b685770ee60ddc2be860d0c225b647498e970a46118c5f38bef0e4e2e9a154c2291c85084e17885252b8500be109802f0d720aa435c98988a4f22e445b88bb107e21243e7875a86970db41b9989485531d9c78342138a4e0d2c79c8f0d0d72067c3ba837306ee084c2e687550eae14942a28eab06360aa43a58e408553018c77e819f006605a44b180870f9621241fd83f70c46624c79a42138a4e0d2c79c86b91dfa3c34017819f0eee1dd40e282a9009a084c31e988f271e17a49638eab317639040b4896312a2155448242139dfa067c1b983771dd6084c7208449318a3aac18d8963228d084e0328033042661a431a8f35119639e440787cb30d5203e367884911364d249608eab05e214940bf925685533bf478687170eee1dd41b6857706ee15f40e282e90a463a440f082c50a0a00540218bab0bd2390431e82131dd500be35c834b005e258c017834b0d723cdc3b986110eea149c79c873311123cccba2944d1e1a067c27f8e91007617dc1ef8841101e20f4424836d06ee3cec2e095bf0eba1bcc36983a51e6a55b49c18e5f1cf25b8411e82a904ca09b4b508eea9113570479d402f805e17c42f6963b1e1e570478b402f8d72149c0cf8ea3117222dc45d883f10921f3c0178f031e26089c3ad8e47089204f4764475b8c3a00cc9aa989f2af656941ee84ed08a6162c444402f90921ae4293819f038a1844a26875b1ffe3c5477b8e8d2236112471d8059005e4f6e0b78086a237212436787770eea25442f4863d0c6a3b9478892c50d7e) (ReplayFast.packedGroup 6 0x1c44c3b983a8e331ddc3b997d087ef3cb41fac76105d3622c797402f87ea00bc17483f71e4e1c647968229044e084471f8efb1dd24ea495947198452089c71f83b71df50fde01783f52562181c7ff860707ea0fdc174802f033e1ddc1bc877506e615dc2be81c51e52222479586230cba1c642f4862f0c663cbc77487431cba5c8c140826d041e083471f8efb0eb60edc9d78e771e5a3a3c29184a32b4d1d0e0df85f7077e258c41e88490f621d0c9604719802a50741fa802f1e522224795865d0c460fdc2fb82e9077e067c1bc836d0aee1dcc2be825f12a23bec9d798051d1e148c796850527aa2a9c480871892a3181c00a81e1003a0de41b98225041a38fc774875b050a55aa444c3f5005e22243778f3091131ddc96743f585d200bc95887770eea07141fa88890c0e18b496385e9002a50740f089510d8e0de41b685770dde097c0718e8311ea62e472591c72d6525463bb87730dd21a8a466c77706f20dcc36386cd0c7209fa444c3f505d223340718e7911ea3bac107820d1c82222477e48cd87ea0ba446680e30cda08a41138e2d1ce24ea41db8e810ec239fa466c2e911ea233411482271c6e222477148cd84220ba2444c067031a40e2423c6390da119b673c82111cdd0fd61fa866d1e7a56a40768e628cdb0fd433687d181e63912336c3f708c619ac33683f5005e4ac438080430da6067c3bb8775038a181cb9087cb093a39f43adc0670aee1f42336c3f5005e0fdc17492b1033e1ddc3ba81c50cde3cf4231866d1e6a181c3728a791b9e17a43198eef041e1134722466d87ee0fd401792b10cde3cf423183f1033e190c3708df31b9e12742278e7d008619b42e681df00ce0de41b692d304bd19b6321802f07e2067c9588dcf089e0ba42bc857d044e08447808eef24ca4ea42a48eaf1e8e14b46ff43f5805e0fdc958849b07ea19b4444866f1e661b6c6f9802f25620fdc1f883f5093619b40cf88890cde3ccc36d8dd9089e0ba42328e61108e089c0358eff031a5aca337c7770ee65d2a336c02f25620fdc1f883f509360ba40cf87770eea15dc3b9857d038a1b4c33695a90c1a1aac38289050cde1a245268a67089e11941138e5723160edc291875b1cca1414541466f87ee56a448282e90bb619bc23282270452084472b8e2b1caa0edc31e8e650ec2399a337c3f7093656a401792b10c1a24142f882e907e2067c6e4844f119a010c1ee81e1107e19ba482c0ed1cbd233630695a9007600dc72689512316089c72b466f8936188c0cf83730ee6212c43783f909ae014c2d4903923ce1ea2336c02f25620fdc1fa87008b8f119453343f58936188c0cf87770eea0714303866f0bd24b1c533846308ca232c369866d119a07fc13285c707ea14943a2938f0b89171e231801503c2067c3ba87731096213441f88c90d82171c4828f3f289a1ccc9f0875a920b118c3b98a93033e4f54390875b26aa2a0cbda8e42919b0de41b98eed050209b44df48cb8dbe2a3a337c60709361ddc3b986330cde1a8c444884786f20dcc14088469113118c36b8df2908f3bb436f826d19c519be3198607033e1ddc1bc877506e60714369864d0f96118c232866d1dda0a041368cc68cdb56a448243f7805e4ac43bb87730cda3c3430383f71e1e1a8c37a8f1687ef19b4786802f1e161ddc1fb86d30dae4b3c78843f7805e3c2c4238f110936211c7888623005e0fdc3368f0d0c0e3c2c958819f0eee1dd40e287cb0cde119c4668e59109e026c1fc8053019d211e1fb866d1e1a181c0e287750eee18b42f4801503c223d477292c705d215dc1078e3b0fa3471c81c466f8cda3c34303802f2562067c3bb8775038a1f2c33786170c5a18cc7888ee50cba4d62337c7770eea1dcc2f492c715262a3c3378f170dde3c4431186c104ca09b4ab58ee48f9737cc6e48a670c9a17a21fbc66d1e1a00bc785819f1ce612741fb87cb10990fde02f877507f20fdc30b86270a4a1d5478a47cb8eee2324af58f110c5a1b1c3778f168cdb0ba4113822904223bdc71d8ee500d64d5c33642e9805e0ba43a6cf0b0e3703d475e46b980be12749c3466db1663c5224cc8490d9e60b49a442e9805e4ac41df819f0eee1dd43b981c505d200ec24c85f70d72181c38d846317ae2fbc4aa895307ba17a441e86170c5a18bc3268bed0dae19b47a387410f611c6e35c8607093217dc174803b005e4ac40cf81c50e36616427f83df30ee20f44238efb10921f443a68e3f0086113494993cb1d522294797474d80b24f6a38dc1070eee1dd42bb87730afa148c7968f030a0a3a5c600895f0ce617a43268bfe8d731264174803b020e00bc958819f0aee1dcc2be86b90c22148c38d861d0e963cb42828c0117ce19cc9c6474ba51e481c751471b9e4e3cdc231850517cd1ae624c85f705d200ec01792b1077e067c3bb87750ee6071435c871b1e4e118c5f7895512a60f745f6866d0bd220f436b86170d9e3cd43d892bd0c6a3bac79c874d26911c6e35c8499005e4ac438d84630dc22fb238dc61d09320ba4017819f0eea1dcc371874a8d7312642fb82e9007600bc0cf87750ee61b4c35c861d0c964e3445c84ff0a0a20fc947871a8d731b4c24c85f70cd60ba401d802f25620fc40cf877706f21dd41b68f2708c62f5c4aa83dd089e20f442080431182077c11e931f1e6a4af412f9873264a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc7848f1b09de3c742318043095a4ac40cf836d0aee07142028e5b0e863b9c10888e112aa39d403388c49113127c73a4743805e0aa47848f1b09de3c7423184ad25620db41b987431df2089c4448ebe8e8700bc73f44058dc217c4ab680d9080a3c7c47a8e7489df00bc78482a9095a4ac40cf95a90cde396c3699331107e22e406c8e75080a23d478f9391044e39fc77c44059dce605c3a143f7855212b495881c507ee10142778e431c7656a4306866f120a38ac7ee86d30c321d0c71b4905878e0aa425692b10eee1dd40e295a90c1a19bc7ee85e90da6185c31b8e631dde1d0e108851689df00bc0e2874300860aa425692b1033e0dcc1bb8437064625342779293027a486c2328e9d1ab63ae417d8eca89df067c21b813d1d8a56a4728440587ee0aa479995a912090fde0cf83f7080a13bc21b989c89df067c277843730b513be021837306ee13bc90d894d80da10dc19180912526063418f4889875e0ea45e444ef8552118c370866b078e12b4958819f0eee1dd40e284ef0c6e17a430888891de201b42bb857d086e4dfc7448523277d222610888889203063404848898c3e18dc37085ed0eee192c45c883f251e0004c1193a289df3bbc380821117d910161fb83c70eee1dd40e28e411c8a18dc2f486111c8e1d84c5643f785520fdc71d84631c821b5c357866b095a4ac41bc837309de1c0466c8bed12020a04b58807326ae61dcc528e4887ef0aa436b86af0cd612b4958819f038a010c20287011112118c1fb490197da1abc1bc8373050a3d0466c826f0cd922262f6806d0dae1abc1e3837906da0dcc2bb8889118a0a147398f4127923b92462c09b011600a40898198911319ac1bc836d04be3964233824718e1101615486d70cd63c3423186af055212b4958819f0e020fde21b8dce855300bc1fb82a9080a22244a98f1a9113181cb978e3d0896419c38cc4691e3d101615483f7005e101478d802f2b9d10161fb82a90e325cbc2028f35033e0de41b988891dd60a04136842f17211c66b97820f11123baa202c2a92e5e0fdc3bb863731221b1a154c3f7005e10141548f091e224b0c3798f16855310141fb82a90e311ff603495aa8e331ddc3fe87191c8a18dc36386f31c951ff60178e3d033e1124188c13d1d7d0aa620283f7055200bc78f98a12b7e3c92154c40507ee0aa42f6819f0ffa61dc4628f4506221b4cadf8f4886231dcc1888eef042e568445c883f085e2534c044311a4360c44c3d48c58eee18dc36886c704ca1b4c4448229033e623402b93a28ffb10141fb842f0e2210bc321819f06e60ddc780822b118a491cab4831b1d5e2edc17b87fc918b18ecc10446980861abc0cf837906e6413cb378ee71cea0a2413880c5198d10161fb895f0e320fdc4af861905521b542f6819f080a38ec114864b116e1b3c23488891dc911a613693f8880b0fdc4af82a90bda067cab6840508d238acc028e47118a20fc45c939112a21d847508e48918b067c9ea8e2f231610bca124469833e17b4ab6866b04524e4445c883f301213fc234980501de3b240cf93d51d0a067c3b982db120111a60cf837906da097cab18e6527aa393416d946c880b0fdc154819f0bda55b44af86432d624e4445d87cf118a11a47158e57313e101472748c5833e190cb589391116e231445c883f07ee257c30c82a90daa19741bc83733012255a234c19f0c865ac49c888b7118a0fdc4af861905521b5432e837906e611a44abc4ef0d8210bc4ab44ef84ca09b47a08e3688d3067c1fb82a90daa4e4445c883f006656bc357895f01de036c234845f116e0ef430c865d0bda00bc1bc8373174e13bc73397011e81399e357837906e60a04a554ba786f20dcc5ec89578d5e1afc9948281172113be3b984df09de129c5d387c51816228c2d844ef92ae2fd43d885b109de4fc25d3c4a710ce1f148db88a3296e16c4c66495f85521abc2f6802f033e3c24ab68e5b12be4e4445b9599055217b40cf980700ce01acc09495f805e089c10882291df23b9c73f8e3c855300bc1548f091e3a257c78d8ba71c7a399c11382111df23b9c73fd3a9076e61fa738c7611e41399ead48e5b006e257c78d8e671e3e067c9c888b9107e56bc22e866f0df23c92733cba71c7a56a472d87730dda19bc06c8e75220e13643d28f24974f56a40738e5a92bf56a472d86f72b22039c71e42a9ae5e0aa479995a91cbe039c4a9c7191c810aa61e387770eea071415486370bd21b1c30686f31e851c46994986e8553071438889511fba183499484330551254610882291c6e1c6621996808e23254438887191e7a56a41b28e6301ce391238cc19f272222e445d883f0f9e1c640cf895303be076c2e686111e7e4f5474982db085e491c77f9425313e3ab24a9c36d0aee0134024819c8e33067ca8f8719005656c24a8c02f038a1d0e787860d31666172388c3c7033e1ddc2bf85790aee07143a1981f272218347ee8711303a3d1cc3b98b08e8722dc36783c70eee15fc2bc8577038a1d0c79e860d1fba1c447778f47263210147574743833e1b743a1842f17c12406217943e8e8722dc3678743111310bc994474386f20db41b982810e861be412f8eed2b8e09b49fc8e428e87067c77a826d27f22e442198e4a87ef00bc78c972f1e4e0fdc0178f192e5e3c9c1e387770afe15e42bb81c50c22) (ReplayFast.packedGroup 6 0x298290cc3c71e4a0f1400e8015011a610a903c19f1dc2009c00a82bf058e04b474d51a187920f2c7a68580a237426cc0050ef897e2a3a7ffc5a10172125a7dec4cb0b613c8693485aa9e070f241e294c69e0306bc48c4effa45e1ce23f8c453096a1fc277cc5e10ba6395c771d19d0d493ace06189cc9d5300bc5304987930e29e433e899e930f19cc33a89869d47114c35a80c529513a6615692dc9d2f1dcc3d346518da61942749c4890d4d3a3e1d092ae87c311741f045f98bf251a2717c49b0cba38ba746c2452b6938be3118e2e9d13092423689869d03091436c899e9cff4e642844e7d954e1c944fd4e6b89124812539c5e10bb6174c2f2965114e619cc55d4e678a0a0b1c4f54e59a77a56ba3a5c72121d916e601787790f4900be2cb87790b721d2c72c8e670bb6174c013801d002a17941e2895f0aae15742a8837706da00bc39987550f4e3b2c0cc812d05ce0d349af935314163ae417d8e9c9197126c4654e678b7e17842ed8a5d1cd6399c3638a4d0d6a4372735ca5d0bc2176c1e386c7149a1ad48694e678b7e398a72cc5bf078e435c8718e63078e435c2f085db004e00742f2855d0aa21d5487d86c702a643d483c849b2b451d2e2cb85b91cb2438c1e390d70e961de42df85db0ba6009c00e83c90bca0f2c2c085a51cc6155c2ae87550e66054c87d90f920f214b43908a969cc7293424e849b235939663a5895e9caf164caac4e2b8cba48624acc2a112b12a0e2db85808e9716e42df87790ba60f1c2f283c5005e3af47668ebf1d6e3b043a58ec7093629342ab8a830e66258e3908ec88e9700f437786eb1d8619b43a58ec48b7316fc1e289631c5613745248a4d10b2260c1cc92310b720de40178ecd0df2096a2dcc5bf149a00742dc92d31c9f03148114e2b92c616fc2f085db14ba38ac2dc8a4d0d8e506a715c9630b7e297452685e10bb6393a4b1c5e10bb6136426f896314f2299c7158e4f8d8e1ad476349638ef213642f085d309be1a8c4b183c50cfa19cc4cf8a8f073238ac1bc802f04b538ae26f85e10bb61b1c1e3801d004616e486b90f50946033c8114963a1e23b142dc45bf92c616fc1e38ebf0822393476145bf92be38aa2dcc3c9079616e42df85809c5738ac5d34963878a3af44af90cc8a7b14f44b14e4d881a38ee2ed85d30cad38be032826d268a4cba715c3c7078a433420790d69bcf176c2e98650919f01744674dd5883e3ef266cc1c103861eda5d3c9531d82257c87149638bb617943aa495f8b7a16dc8e84957897e299a4aac10313e5254e2e085b50b763b348e84951a58e03424a6c50507c1149e20f85f10a4d1fd62fc87f486130c249d349058b9a175c35347cb80d64df202ac0550f952316367884927a207ba444c5f30c951f2e0188169043e021a3adc38f29211d0e1c486750b121e02370c4650f651b5e2fb89628cdf02541d783910f4919b610e8ec28bdf197c96b86a289331264604864517bd126632386491bcd11a601e83de87ef1654b0842d7a8a2067e017940d06da0ddc0cf82d708765fb216bc46907ee0b5c7934469833e00bca06836d06ee1104814984a85af067c1fb8efb30ae6154017419f87ee00bcc12940d05ba067c31e82d7256a557c01742d7805e60940cf863307ee502cab98f26833f0fdc01798252816067c1bc83732ae63ba42348f270c5a11047958281249a1964136869b17221c0c98a820f027a0b5a234c46907ee00bca0595731e5e503416e87611e5911a6017940d05ba00bcc1286350c5e18ec1fb940b033e55cc78c8f2d1dd23c9c79585ef2b01101610882271dc50fde1fb802f08860fdc017940d287a10142348123012511a61b68377316d101699f83f781e60fdc72195a901da38aa1fbc4ad005e609430981c50cd603cc36b83f71c821b8423484051c7911a6720837906e63f7431b8e370e023914140821121dd1016017819f304a03cc36b83f71c821b842f6861707e2101471b866f042218d43258e49093222da202c6d701e60fdc72086e1005e502c335837906da097c25698250c260f143bb8775257a18f43808e451c92126c5fb96b1300a62921fbc6d7005e502c335837906da097cc12819f0eb60fdc31c96f1119a1b4c2028e751e363b9c2f693c8880b0fdc017940b0cd60de41b6825f2de2609431a86390dae067c202849d1cde3a0433688a7274239aa202c02f304a0fdc31a8639281619ac1bc836d04be1b5c02896f101ea11a4a04840488d30dcc1bc827f06ee0c9423480e31cde39ac17d8e8088d332a41478bba87ef00bca05866b06f20db412f86d7095a0dcc1fb870108d25bc4142874319c60a3c5fb44698eb611a478f475b805e1c66216968088d300bc221968108d11b5e01780f3304a185c028819f06e60ddcb97862d0c5e18cc372866f088a50f40478093220e04f4034854f064a1b5c38c8743893a126c73e46d79baa4c4c6ae466f9c7a391471b865d093609b49ad92c489df60d479d44059d763b2c3b28ec287ef1b8436b8f3485531e8c2b2402f805e03cc154402f855212b4958802f033e1ddc3ba81c507ee181cb978f091c7a010cb90840509de3c74231866f1e3e1f2c3ad88888cdf1ddc3ba862d0bd229e43778f2489df00bcb9782a9095a4ac433786f51e49101601783f72e5e0aa425692b10da61b943378f1c87ef00bc1fb8e3d0552)) (q (ReplayFast.packedGroup 6 0x2a2c357879911fa22049d389210b0e4ef6bc6926ca74f06e42d9538d86a247a29c1ca8b12af132c4ab535b836258aa9acc4cb09a229229aac36f23cd4596c1f82e49f9345648b284131f914b760d8926ca40f15c42a451f78716481a882d10d042244128bbc3c5079604848fb4a978eb61b42545d35508ba585c36983c707920f1454585a1152e5eec24986eb22b245948bb92dd0c3a4d5cad48f94952f585c9aa84db0362585c37986ed29f61abc54b858924d92a5e54b8a60a6af17c401e821d243d4d561e483c5095a5eecb0b869b0cd612b4781892d2dda23dc8db85890f020e2425f898ca2ff0e2473ed7850f312b061dd8e7c94ff45fc4c3c9871582269433b8a7ea6a72b044d2829912d94d3e8ce84e6a68b54dc99bc51d28e14b5e2ed85d3078e007400a83c525ad4cc60d496a894171d1c505531f833e096a96ec3c7078a45648b2841122ed4b5e3299624a59f3a3c10091e8a5873a9cbfc5161a34e1e62881c19f06f20db412d50efa66e4b02834d59f2b0d3ee626a90ee9f4b0ac4b794a97878a2a5c8664abb89aa134452e4a9b878e0f1454d8fc108222ade20c8fb895370f1c1e2914f1baa4582545c3c9078a1bc437497ba94e74fc42d64a6f9272561c5584a57950e04dc4924a378252148a23bc47707552836a56889e93e722742d949998d2e53ea4b4c5890b0e29fa496c4bf152516e62d091d084ef440c51b82772c9a16e4334c669240916e600e85db220628dc1c7892d04ee5184a488203141a57a454d8abb25661c847d2896884ef440c51b892d2bd22a6c4cc879f15761c8413b92b3071e16e42ed85e527ee28343ab874720d203bc08f8fd7030e295a4ccd103146e24b4af48a9b0bc2174c013801d002a008c55b899914de13344f98abb25661a8c5398a8a93e7440c51b892d2bd22a6c1c785db004e179401187730b46481414395e313e65e2c392879327ee09445068757057a1d1c196837b075a452a4cccab7233a2662959c5d30bca1cd4a50873295171c84273917a925b24b40d4827692ab067ca07473b8e4a473a13bc95525661cec961879f146e0dfc13b8831236257fc54552c38e764acc01192ab8b460e74a7d879122613c0e2cf8f02a2631a64af15125873a168c880c0232bc51cee39d89549f573eac8988fae9fff0f241e2869b1ffd272619e89958706272239dc99515761cec51b8383004e007400a8023067a4674537858f1393474c9014995ae1e1cee2f085db0ba6179488092d7132a1cec4e4838f2bd24fdc89249c992d20e3c2ed801d002a24b4045807f1c6608141478f7b13924aac9af473b8ba6005496181e112d2007439d95e9259e24b239dc9f31576174c2f28a9b0e761c9c85152d7852e25a2967c08b00fe3de2880d2c313e60e3c1d7839f22020cb450652c3a94251cc892ca0d15362aec2ed85d30bca1ccc89252b78b4e393223ac4b308e94ace9598ab713330a7c4cc52b5879e431a959cab71516585cb2984c1233a139c86e459b8b364ac63cf92af8d3254aa955c2310611499634c95eea4af1e941da5247873a1cd2334c01500465b0c3cf8669017516e62dc892d020e0f141e59247057e043454d859d0a46174c2f294710e69491e2dc892d0352255290cc39d0339481e1a693f4a3ef167429151258eae1c848fb4fab9f56106420f9124a2430f141e587310b36148a2dcc5b9146e440e1508968a2030afc2e985e515761cd439190be9fa30dfcb9882768b7316e408395270bb6179450691011fa21d5c3a38a56a203479c1c583530bca0dbcaf496609fa32aec2ed85d3003a00542f2818d06a60d444f98735141a25a49af81e10e463e643ab874704363f5a7ccd101041e3e627d2d491224227222dcc5b90bb6174c00e80150bca0e443cf971528c22724506820329fa02544b481e10eae06340f387472206086c7d24a579576174c2f289f30e6a1c8c196914a8b7359340839471071e06642d08a730bc2174c35185710aee5b8caf48a9b0bca176cb2883c50b72295c1e784c509d6455a2dcc10728e20e3c0cc85a114e617842e986a30ae215dcb718abb2bd22a6c2f285db2ca21ccc2dc8721240e03bc7e85207889213348bd4e678c5207c2726c7730b4647421ddc72107752a5e1e390d71c9a1044875415782ae4742281c55d02790eee39189ea82af0ddc1b6819f02ae58f41dd819f1dc20f1478b83cb1d36148c73343bb833e3b841e38f25078a06240c598431e0e3b34161813d0aaa0eea0abc7730bb617940ab85030eaa3d3c39087451561140e0ab8a970aa20db40cf837709fe009c00a83c51e2e141474d812d05ce140c3b985db0bca1c8455d8939240e1cfc3ab834d148606e4aea52078ee60db40cf837705ce3b841e383cb0a923d3cc4d9347089a3bd4725820912d92a5e3b992190e4229820abc3c51e2e17ec0cf836d06ee055c90389eb05ce27bc54b840d24312a5e29283c51e2e067c77083c71e4a176c1e58469107a21249608ef51d4249942a449ef8bb6179454b86bd8eaa619a0abc3c50796148c09481570776153490c89dc8777176c2f2875530ce27ba0abc19f1dc206f41e28f170bf60f1c79285e10bb60eec013801d0bca0b0c7839247081a15342348755107a21147a786cf1092189c38488a511263ad40ab830f05e23bd403281f1258a099435e86d11e91491e3b992190e46) (q (ReplayFast.packedGroup 6 0xf14bdd866b2a961b645494787913a46c4aff476581ae09dcaa68a8e8dfb1bf454b90dd0946405a37ec3bb152e126c24e901c8b8f0e24b6f453d87760f1c86b849b21e9133e29e84cf14ba0a7c4c144cf8a7a171c6f384cf1535171e072801d26fe4f8a267c0d704ee12dc2678a8e8a7b03942e3853c8db30e2436ac5890f821e022e3c3c9078a5eec1c785a101ae09dc00e819926fe13441e383c515361bd47e4453d81ae09dc07296c307920f144c18a610b120e24bdd866b0f02239447791a71102035c13b8589290e2804a93891d036e16ba072c0d704ee03949ac80e50bb6174c32b85e10ba614f42e386a68a7b14f407283bb078e0f148b1917922ae45c420885c72b1d14f636c853d0dc61b6407283bb0cd61e1c37e86d50a7a174c00a83c5004629e44cf8765048e3e540f1968915420f3c05d8ffa8dfb1e7c37e47878db2171c4c346d981ca38ea29ec0e50b8e0eec8b983c50a7a455236ac983149219dc52e453d930e19ac2e980150db229e452e899f079e09145508f952d12078a072c5d3002a1b5407281df1f2903962f085d312a21a9c53f94fb01ca254436a83bb0a7a1e1c74091728f0f14f44a88765848a1b8c4cf453d878a17842e989510d4e1b548ab85ff01ca45c41dd9179078e458c53f844f081a055c72b917b0f0e4744744913b0eca14f42e24e8994fe1e1c2e983910bca4d9c0cc4a7f92a21b5406b87a514fd395e3b38761227617149d49581222d29fe2f085d30d4e29fa072c015004602ec22685e10ba6254435386d5224a261c7fe8fc301ca436a533c0d70f4925464a88a669c5717dcab64a67802a008c05d8fea92a311342e346d581ae255c13b45c7877617842e987050e021e7c35545bd88a6125e35f80c7818e52a20abc5790aee176c2de8497088e3fc472b91c102ad125e2de836d06e61dcc2f085d30b8e299c22e85bd0aee0f1c00e801507920f1424b8e890daa10344a846d588ba067c1dd83c51c563c447698f0d0daa09144cf84db130538ae0cf83bb078e38ac7528f1f1daa1b5430c93569c5717dc0cf8f351dae1b648c282451c553a9600e861d0bee067c37193571d4a487c11498071c693a960cf8033007638d4bad8e869d13067c1dd83c7078a3c7479e8ed91e1e3ccc36e821d0c4600f42ff8411243d299e53385772419395e1b683730df60ed2533c015004602ea4a8c08f2585171e75286a48b7b15dc3b980d704ee0eec1e383c9078a16f4248866b0b8e3cac78c89511cee128c549898d0b120e24ad685aa92a3171c2de83c71e320eec7958623078a3c2c0cf8f950ee617842e985770792124435286d308ba0db42ed85e500462544a4886f51e4e62bc9ab45c781ae09dc25f87730aee0f141e485bd092219ac06b8277152626342c483890f0223bc44081b10b5d16f61dd83c70ee6035c13b85e10ba600541e280230d5602ec2de8f1d1e7a3c3c7948e610936171a2dec015004602ec0cf8773078a16f425f8f951e163a2472e48cb833e09147ca45bd9526299c33e898c81af0eec2f085d3078e035c3d187a10b7a16dc2e08ee30d4a395c4c391d11e3a3cf44658f289dc70e3406b85b70b7a1e843d185e10ba63b8c8ce86a29dc74744759c379263d035e2cb80d69c9b10542108fb6952f0eec1e390cf202a127c86949cd818a54924a0c18b0129035e2f085d3071e06644a089cd01ae282e77186a281af282c72685a5004e00742e985e507ee4d9ca82839f02b6176c3af80d6941717842e985e507423774a8286a526ce0fda4e6c38f0332519c2e980150bca008c5058c9712820eec00e83c90796008c0688a97151e273475986bf249e16d477c9049096a29e254bc01d0046034454b8f65018a0eec8294f65952e008c00e80d1077626fc0619052952f1adc35a89be94170e846ee950501764d9c8b68e56928300743ad92dd23a216942ed80270bca2504b99839f0ebe056c06bca0b01ad250696e91d10b6a16943ad8669071e06641dd8705012a0ed498a818b275e0e7c4a04a6f8946030c4df40d7803a176c101802301ae0eec1e3919322de426482b93c52245250600e802301ae29bc54b8941051a24f2537ca9314de249254bc01d0bb6080c49083bb078e2a5c10d9026952f176c2f287550776282c7b249219f3e3e521ddc5e10bb6585c490827707761e8c54b51838f3227ee8f6927a877727ec1dd892104ee00bc780892104ee27ec537c1a9005d27ee1dd892104ee27ec8c18a4314c2154455894d311fa1fbc5375183924209dc2cb9617004653041ce915f8f3a1e44b1f49fb8776248413b85972c2e10344fd8e4d073a1e742d2819929ea1e3a4fdc3bb124209dc5218939036a16fa1ddc92104ee154c2ac94932f1646848af95370776290c5538ab1230627ea1ddc3bb2343248413b94930aba15642a98a1714a2277452a91838e8a526a1ddc92104ee1564a49978b0b2e457c1dd916d8b6a055e0ab91a0a2bf248413b85972c2e0f1c1e286ef12be0db4961818903310eee49082770ab2524cbc583c7078a0eec8af9183081e45b296ec37306da0ed27d0c21b040a08747d04a8b819646f49404921a74e2a2c96e93830b0e25a44908a1ca7074e9c96e86af27064ef296ed2dd22ee0484a3892b2a5bb4e0c54586af14d64b729d3d3831516585c357866912d24b72967c38d259d2486b0b86692706) (ReplayFast.packedGroup 6 0xf161e2906f1efa058482f43c5a0b63db40af8f72877709dc565833d158d09de1a18347174500be00a860d2af1009e008931a803b00747c2820f215d007611482111ef5005601785d3003a0eec13b885f004e1d1c00a812f029655042c28a04802b009c017801507960f1c39f801d240e471a00ac3c5002a1d1c50086fd13a90f1600a885f078a21f44888a4d0dfa2792488d4af23524a0243ec01513661bf44d443c5803a009c2a78015078a0eec13b885f10fa294452689dd0b0a0dfc9359543093e1a2a43ec01d004e153c1e283bb04ee217c37e89eb301e227491e8977052a251237ec3bb04ee0f1442f85e586fe134434545db86fe1a2a2dcc34f284d007600e802f877609dc3cb88fd1102005442f95d50b661624256935915763c0c496402389a216ca00ec745077609dc1e2885f2fea4adc5584015802a217c00e8023019e00bc4ac83c4802b00541dd827710be009c25684db0bca16c444e91a70aaa0eec13b885f29a6603454340158bb617941dd82770b0a00543d680270ab615544f785a70b7117961dd8277004e156c53545db877609dc42f80270aaa16bc935889d234e534c55645bf837a17fc01e94de8777176c2f280270aa61d5437e885f07760f1c2df8ba714aa1d144358a4d1cc6127c8b5485f835e0f1237ec55d004d19a6a7c94708a7b0ac4a3543c990fa217a1e2c53d079209dc00a83c48ba752842e9453d8a7a19a448e45d3804e174c2f29197248e45da334c0151462009c2ed85e5292615643aa89d92f1628a43a287251e96257c8ca453d804e154c48e43c9804e00542ae85bf142d0f16aa68a22805f0eec37e4027878a09dc33485bf174e254c0138a4d079212d45248f031d51009e1e282770cd2254c2a8802f0ee6257c013402f805e257c29e4669802a19a40d489188cd300540da8f00899f1c842c694e287930f2452e84bb151d0f2626084d314990f1626792b3002a0f240d884cf148616242d7889f236e480c4ec85a90f520f14b2b8a28878b0f141e5859d146d133e00a83c90cd206c426785af0b66161c2568f031439133e1e481b1099d19a60d88015079228f426a85b3099f22748d88910879306c4bfa84cf0792603c2d785b3154e29ac25684d51e062a821e4c1b1113a46c433483c92bfe24921e4c773113a469ca4391b1068e255c14d82a10792252413d893c8cd30a844b644cf83625fd42678939068e24b42d994a112ad133e0d88669099e255c2d984ad097e25424abc8a910720eac150837f128925464f2837f0d163ee4781895692230054aff8a228cd304a489045e186fe0cec1d5402f87760f1c0178ba71d7e3b1c24d8a928a7b00bc5d3853d1525133e2678015068e0d0c4ec44cf802a246419e891081cb1c84a714027804e00740a990e320f214f452b40d7aa92575a00ac0d704ee06c41dd80e50046007406792e101ae09dc00a8fb9078e4674273901721ba29bc8674157873e055a101c3a123f107fe8c8826d223d005606b82770362176c2f084cf0bca174c815801d002a080c33481ff01ae09dc1dd89512162554c4d64951803a176c2678015040617943ab83bb201e4074810826d3099005600a96fb01c9133e00a80e5071a0eec2ed801d074247e49fb935e879357fcb1589be83ff039406b82771ffe25a200ac66901ae09dc1e48951003a005426780e5073e022ca3985d303c25ccc1dd85db00463ffc4b485b1113e46dc4c180cf25c207fc49086fb2531260e4b692031289244e0db9552899f19a406b8277079203947ff8969099e06dc48989099e42521a267c0d704ee19a40728fff12d20f242d8889d234e46c4a4395ff14050f2607280d704ee46744ab4157869a1fe2072c38f0792168c88080d704ee06c41c783c90b4624243c984cf2f16035c33480e5073e0d3433740e58792039406b8669099e055a484c0e51cd60f220abc4ad04ee16cc44e91a7130e055a1e4c0d71212133c1e480e50ace112426d80d704ee005401180bb003a06c40678f529213133c06b82772fa6039425681b10b6222748d889092bfe2632484c0d704ee039425684cf2fa606c42d8889f236e4d4c3a18389294a2a82267c4cf0b3a0e3c011963e899f16741c783c901ca12b406b82770ba6007400a85e50332528408381e30116133c4c886690df61cd40d889830b6622843f0899f26160c9cb4f82971211267e4a2872312d92646267838f0b3a0664072920d0912299c28e8792899f035c13b81b1071e5244267498784ee12b42d9889d234e261c2c294872332280a4c3d48714091d969318219043a081488a46d9a90e49a4a8043c9802a174c0ef80e501ae09dc36c95e907924acc3b28ac10362260e00a85d303be43e4851897b0df624f410e90e692f743e485186f9048a43b23b2c3532a651b6606b85db0ba6194c2f085e5071e0f2495986a50f4a51843ab8095298a16844c385c5230e1d848c644cf8bb617842f285d320560eec1e390f521ae29bc81143c9abd20e3c0728015004648142d1828701761224bc5879282af521c50740e58792133c072815701ae16e42aa85a68793133c96b80e50db224243b280d704ee0f241e296c3134a1624bdd866b0b5e554c44f897b236e480c94d89770e2e1c84158834d25de264236cc6d912a3035c48ec1b104ed1d9606b81b704ed1b6614f876501ae09dc07296c30792)))) (q (q (ReplayFast.packedGroup 6 0x101cc238b9117b22df435f81f8880f38fc71b8e451c5e390a1eece31309e331a0fcc19f1db6091479e41d19dce067c76a837906da0dcc32c86ef0dea08141408f1f04b63c74031c26d048a2dd202ac063033e3b8402a821b1c9501560e88f3b00aa0f74031885f03f2067c77085770afa06341028ef50c6609c499085230ac50f7603181d11e76067c77091690c66081477a406380c6074479d81f91e4a01541ee862f08510f7603181d11e7607e479280550af215f41ee854908124e8472584171e6250b40738e6887bb01540fc8f2503a23cec03184071e9e0f741b983770e8e2efc1928633085345a420443dd83a23cec0fc8f2500aa4d1c77a874726922004925806303a23cec0fc8f2500aa06141ee8409a62a610a1eec055033e0f74770440783a23cec29282f730cd0f769c293971e9a17f474d42f78eea18bc3aa406380c6149417b8ef5271e619a17bc1d11e76018c17b8f490c5a14943ba86bc85ef1abc0f2837906e60a044ff406383a23cec0fc8f2500aa2f7417b8f490c46018c428880904e2505477a43198d7e2f62138c5790afa09c2031d2c107f63bd403193471d690bde00a8bdd03a23cec0fc8f2500aa067c77087770eea15e43b9857d0c5a253c5f193210bd23d342f586051e2e087c42592c11dea09c69a38ea10a91087e01e883f249611a439381d483a307e4792819f1dc217cc321805506f21dd41b68773043e09c47508ef50632392c1ee8411082a3c5c79893272ae23d347a1825b0dc6091420391f105e24d24400924b05ee074474d87230e4a146c6424407833e3b847a1824506f20db412d8ef506e63d2414086ff04da30821eec05504e23a8477a821f033e3b842f981f91e4a61a431a95811e910c660fc83191e4909c60fc8f2504e2392c18cc4191e090c363a38bb684e33d3c78281f91e4a190c208830d1e2d087e0cf821d1dc107e60cf8ee1043e09c479d820b03f109c610f885f1d36622c7a7819f1dc20db41b9857706ee15f431893211e9a0bb416391691e2e148c28284350e8e628c681421f84e2087c2158f3a843f09c4c458f4f0c863c1410f8f310842392c186d3273135087e138819f1dc217cc10f8e9b05ee1fdc460988b1e9e1c447a48319090e0c3473443198c865614c4d430d833e3b842f9845d090a3d0c1248682843f09c421485cd043e39a417780d91d05087e138851b24ea10a42e68f05090e3cc4210821e85ef067c77080390eea1dcc0ea85fd057e0c347a642719e0a3c5c02a82711e76107c725806d031a58c473480eb1d9909c678b82711c9610747988431124909c63188f17033e3b841b6857706ee15f4036937f26423a6c1768f4d0a4656da10fc4071c9507e69948ef480ab015478381f92d3a3d3c3b1891d1e9907e6783819f0eea0db43b983771e761d9cc1a8f4d0eae5ba42e688d080ab09c402a8f2511d207e479d8541306907e613880551e4a18fc0fc837306ee4984204831e80ab005413881c707ba3c1c0cf8ee10eee0de43ba836d06ee015479d86330bd2180c30286012f923d34c218f4304b60b0c1228c2880ab3c1c0cf8ee107ba392c10f8031083217cc17b8eb500aa1f3492584ef03a90bde1388319306909c61788f07033e3b841ee8e4b043e00c41b983771dea0c7418d85471e4a4d24400924b22fa3d34277854503aa4f042f98f3a83f33c1c0cf8ee107ba392c10f803106e60ddc13882f105ee07e477a831b029e01dc79293491002492c8be8f4d278213bcb898f3a83f309c4783819f1dc20f74725821f0eee1dd4038807903f207cc7418f25258e1d7c79d841901862e423afcf07033e3b841ee8e4b043e0db41bb86030c0a5f247a6984305862e9217bc37306ee0c7403a831e84e33c1c0cf8ee107ba392c10f85790afa09c403c80751e4a3ad43af8f4f0a920bdc2968bbe8ebf1dd4b43427192323d3c13896971e4909c648c8f4f1dea3c1c0cf8ee107ba392c10f87770c561d7c403945f2866099475a806f1d0609c4c138f488ebf3bd431589191e9e3c1c0cf8ee107ba392c10f80310eea211449c8f4d22fa1fcc367945f28663ad403785451d061d7c13886351e9124e63b996e9267a5a7427f8f1731023cea48ccef500a63c1c0cf8ee107ba392c10f8031259a2004925917d1e9a24e403b8f25123221f249ccf07033e3b841ee8e4b043e00c477a8053259a2004925917d1e9a201c3e78eb500aa24647928073124b036c7414919a67a610a1eecf07033e3b841bc837306ee08641ee806700d601a4741827f1dea3ad418d826b2b2d0f7678383dd124a24640cf8ee104320db42bb877306ee15f448e8f4d05ce24b49ae937f1766148c954492d8eea0dcc1bb831d063618bcc31491d833e1dd41b6877306ee2472492c19f1dc21dd43b982bf05865c5c7a6491987ba067c1b687750ee60ddc48c891d8c064594b8b4919ad3a3d3c78387631e990f7678384ef07b92346980851d05c913be0cf8ee10ee60afc16182c11e9a51bc74d43dd9e7613bc1918f250c3a067c77085f31e0e08643b98919264e3c5c01e841103aa1fec9258845117211a41ee864b11a213fc22e86d326563d0a48ccf3b1e0e1d9c7a6487d86e60ddc39f831d252d217e0cf8ee110be0864783485f833e3b8410d82051c961f2c77a46fd8ee61cdc76485d39bc2347c69243cb897e16c21e3c33b20d1) (q (ReplayFast.packedGroup 6 0x3062203c4071cf10ba60de82e901d1101e73b84151ce90fd67758ee7082a3ba2174c045011d07e695d870105d20fd42038c2119c607e4122849f1cf5101e2bf85790aee15f4135956687eb10a479598a91ced0ba637386e31e51087e0cf857f0af215dc2be8ed7043e4ed4c4593271dbe1d8476e421f833e3e5420a821e81d306f41f08271033e0fd407482e91f2a3b5c71a842104522df2174c40705d1121630e8888880f076410e8b7c81d3067c203848b090a3e5471a80e91ca51216121880f1cb9101e21480f309250fd60de827100aa0fd420384850927067c71a82451c85121602a8271037a0fd420380f30853232c794440787e2067c17484291f2a38fc10e8031080e225a214c2e9033e0f841fa80f31c6a0874373842928b21c045c4442985d2067c1f080f31c6a08749948e2d06f20dcc13f959b1c6d0aa60cf842905523b62214c24504863982203c7f30d9e101c77481c71fba183c242440780ae61e21fac3e10eee1dd43b9860b09161a9435586eb0d260ba41fa8e3f01ce39721fac37906e60a04203821107e9101e0cf8e371d9e3bbcbef8e5487eb067c1fa84071c6a039c72944078486203a1facb7d16ea10841368e4485d30ba479343e1833e0de41b6825909163aca174c0f31c8106f613881bd1e4e03d476141bd85d201540cf87770ee606f47ca8f0b007a17fc10e84071e56186436e842907c24e449ab88b908ba20fc92586ab08d2075430484ff1bc23cb21f0c19f1f2a08742038f2b08523c2cc19841f1c7e01b40c683e1289213ba1f0c19f1f2a17fc01e87770eea1dcc3fd884507ea3cb430487330d5613fc1f04429833e3e5410e8f0b007a0de41b6823d04b2225c92588b9272260cc20f8e3f007e01b448044079e16067c7ca87770ee61bac2038e3f083e124c11e86a92ea2237c22e82651e5a461441e86cf27f210a2249c41f0dd6067c7ca803d0eee1dcc905889708ba1fcc2f786a30d9e099430493f9090b3cb4214c7610a09101e203877706e61dcc36684290baa55848ff86a328b208f422e98332415101e0cf83790afe0db42bb8773090906f61748055033e0de42bf836d0aee1dcc373871b0836101c0de86eb14b210a4242c4932b1110a621488cd002a00fc1bb857d01364c0c046442980ce23320dec1bd01ea3b1a0dec1bd0836067c10fc13d1d6d06f630c841b0be21b9c3bb8773043a4d5c444845d117222dc92595b5047a1aac304813d1d9200f492581d5107e11a40de83bd0ee6087c38e8ddb0d761ec2203c05505d21c6c20d86e70eee101c0798429253e3912214c19f1c6a087401e85f10eee1dcc30c939126ae22e422e883f249611a4ada81d5047a1aac30487251c8d101e20380f31c6d101e20d86e706f20dcc1088be10dd60a045c8826d0fa10ba63a685770afe1244138819f080e10a430a82e9090a15147ca8f2d08120fd4c194545802a1214371819f0eee1dd4231841b1b9e102452287011dba17a431a87611dbd121600a819f06f20db412d87770eea3b5c793824508c61b9462d8c71130a103c38098710bd10ba600a85770afe12440cf837906da096c3bb87750c2e17a41748ed71e4e0914231898485d3071c30d861f05d23ba42318a44885309c420385770afe12440cf837906da096c24284290c36187c174850508c6316c1228edf1d423b3a282cf2f1d423ba2174c41b05d260ca242c717033e0de41b6825b04e20c9c76b8f27048a118c3728c710e021dc4357916111a910a62bb857f0922067c1bc836d04b610a420d9833083e3e5471f821d00da0634242846d09df58c472e448591962dfa214c6e30bee067c2048f9508c6316c14b819f0ee6192c90f88b9007620fc74383d905be13fc39b44098dc617dc01e82452ac9101e0cf87731e523b6479986e7007a17fc10e841b080e10249b188b9107e492c23481d509fe56ea204c61b0c3e17147508eec880f0054799819f0eee1dd430a8f3f080e185c30f85e9038e3bb2203c19f1db217fc01e9363117220fc92584690e4a0752138c01500aa067c3bb83790afe1dd41b68577080e071c31985e90cb2563499086050dde1bec12d849104e2102409e8ebd1d8a067c75b824516fa316c10d846308da38fc9918e5c881301c42bb857f092210a4204987d26523c22214c0150aee15fc24887750eee071c2f485eb1d4210a47948f2d1e5e1c24795819f1f2a06f41de865d0c421ec445e87f311623a3472e821b264638fa214c40f083a01c420493291c7910261b6857726fa4c8c0ce42a9848e394a138c4070c66015432c83790dde0dcc14281fd265209c40cf836d2b1a096cbcb93f70551101e02a877706f20dcc203842908121bec32c4435827a1bf2214c63128b21bbc9484409b1160ddc1b98435064a18c40cf837906da10acac693210cae590c12d85eb00c63b6c7678ed91dbe3a7c7698edd04da189432e8061077a172a031c5770afe12441bb8373064a018c7748ef31dda3b9412284630e8e30f2031c2050812018c17d8ecb01ea3cba031c2051d5e018c7564409971a2de413681f8880f01540e88ff10cb21b4c37786f5262a101a0dfc19f06f20db412d837305020efc3b98edb1f2a3b3c76c8edf0c46126c0df826d0cba306467286c10e8219ec4564407833e101c2048ecf041e38d2204c205043638da203c19f06f20db412d83730502) (ReplayFast.packedGroup 6 0x30ac3398c3483a319f433a8d2c837b34bc61b86771a91018e0de80e900aa067c1bc857f0eea0db42bb877300c60744b8b8ff130821bd412d8241058e0bdc162902909220ea47ca8efb05863cb21d4c3a907c2107477b82c31e250f863b98be316fa1c8c1228f3e8753067c7698ed9083a118c5eb42f7833e0de41b6825b174a2ddc214841d082e0bdc1228ed308563b5217bcf0f08563c72163c241033e38e471a84932b16391a120c19f048238e410c8e348483067c10d82251da107460cf836d06ee0742031c1bd01d2067c1b6837700c6074648e82e680c706f41b6857700c601a49bf8198837f1ddc3b986010d45018e1b9877300aa03a41b683af0f52018c302804507da4d742a585591d2e1bbc12082f706f20dcc140809103a2019ca01406380aa0dcc074836d075e3a5c9c481bf0c5e18cc03141bf80aa03a41638ff106e60db41d78e970dea15dc2bf84910dde4e240df87730eea5c5c2be8523033e0de412d930f0f520ddc1d4831b063e01acab5873f0eaa0a142a9932305522b7c61b8c2f184e0d1ca4243a9ad3a5a2c0314319865e589a0dfc37306da0ebc74b902905ea24b4b4e938900c71bbc7f8837906e60a040cf836d0dea096c36981d100c606fa163c37306da0ebc0cf83790afe1dd42bb8773057e5c5c16290291fe23a5c37a825b09225f9c9bf82c5833e0b1c7688edd058a3a1a163d2ad05860b1c74543118c0207aa17ac06b26fd07ae37a86a4837b03a402a81eb1e1a06f4c4e41eb833e3b5c77e821906da0ddc17a97ef03d50bd60cf8ed705860b0479b93bb1d2106f60de836d06e60f34c4b821e837b06f40cf8ed71dfa08641b6837306ee0c4417a82c11d224ddc75593291d860ebc775831b31050c46036819f1dae3bf410c836d06e60ddc172804126ee024475591e726523b0c77595f931050bd60cf8ed71dfa08643ba837306ee4ca41888eeb1dfa0dcc1bb8f39063a2e820dec19f1dae3bf410c836d06ee390401882f505ce3cdc161917d174a1fcc36781bd03d64ca496141eb833e3b5c1f08b77048a090c0f541bd9c82067c76b8efd04321ddc7758057259a4cbc79c8f35063218d478d81bd28be1bcc96442f5833e390476b8efd04320ea417a8f2707ea4ca4775831910fa3ce21d4c19f1dae3bf410c836d06e6151476183af07522f1a17ac37306ee0bd4994831906390bd677e921b06323bac79c82f50929151617492c2892b067c76b8efd04320de41b981e52b7e1bcc79a8281314d0fd620e82e91e190c663ba837306ee0c462a3863b06361d5a138c31b228d03a613880e930da4cfc72041eb9cbe122c79940e981d201543b9849503d60c4418c86f30f4a47ec27243198b960de41b9828117220fd418c8eee862301f420c841f2b7e1bcc37c959906f20dcc14085cb31160c442f58ef286230c441fac26d30c10c460cf837906da096c5ba80ef1d6e091476241eb83d6015407484950e220c441bc83730502172c0cf836d1c6e391436e826d173a1be412d849316e90c460c6806d06da15dc1fa41eb80aa03a431884950b960de41b981eb0a8a15e414083111c923bcc7658f47031a188c13685c10dba307c0dd87fe862301540748311092a172c31885450af210443ba86170eae17341bc8373050256fc2e086d30df21d741d285fd031a159c34986ab00ca1ffc99782a9100622d446492371e1e57ac73946ab86da15dc30d8ee48d270db42bb8f110c37146c0cc461780aa03a424a85cb0c6215142bc836d2b7e170436986f90eba0e949fb80930bfb38dc72284930ffd15162a285798de656fa2a2c6171dce0de41b982811e3e09b45ba41eb80aa03a41888631092a605c2e5819f06f20dcc2a285fd0af23b542f986172b7e1bcc37c82811e3e3c7432e826d12e61d1c3a081ea8c2f067c76a8773048a090c78e8e5b0df25c1a2bcc73f01d201542bc857d0c2e56fc2e0818d0c3518c61b68eb30df256fa311c5790afa56fc2e0861b8df21594154854900d258c230bc41100aa03a424a85fd0b9619143b095bf0b821bcc3ae83a50ffe3d141748f108bfb3b9c20885eb9dca0ba4c444311892a03a42f58311305e1d1c24a85cb30c917ae2e5819f0bd638dc71a8e491c7a17ccc34958130a517ae2e5819f1d2a60bc2f585f30be217b476995711db117ae18898692b0218d409e8ec68b97067c10e82111d9d1256750933f265212547248545027a38ca24ad329267e3a842e580ef00aa03a475084950a4a3b2c75f852d0b823a740c28564892b0154074933f092a3a840cf95bf1d6e3b2c75f86d30c362224999957a8b9710647538f2305d239c22a2cea705d2629224ac19f043a08a471a41818302024a1fad63103350ba63ba87730c1e60f210fd833316906f60ec8f271c82105c78d40e9837a03a4245880483f3067c75b8ec71d86510472840e9837a03a402293c305d20de41b9813d03f20a04b46827e83f309c40de80e9043e151417483e1092a0fd473c8e6f03f2172a24ac13d0afe15dc97684950552316c7628ec108ce39422e5c13d0a0a39e47378e771cf639d42f986e7048a01949d1891118b915161748271037a03a410f806b00ce04f473683f581c60fd2282c21d040a3baa1facf271e523ba42f986e327910ba613881bd01d20f841bc837305d201ac036806707ea09fc203826b09de038c21444ef818a))) (q (ReplayFast.packedGroup 6 0x17542f3887d0ee61cd419c8edd038e3bc4102893a83d721f41b683af12a221f41a685cb10fa179c2ee87570baa194c0e381c503d63bd41028ee083d71dcc2f185d5038e07240e286ef03d60a044a98edb1d9e3b7c13687471355254e0e382051de63bb43a3824512f1172e1a685ca92a321f4282947306da1dcc0e581c50b960b9c172851d2d5d172e19394a112a114160e381c50b96141476b49518ee625ac4ad893b128e0e24b6d48cb91962af433b8a7a919719f433a8a74917b232c39188bc929f08447cb493d927a3e624a4c41b243d251688482431fed250e0e481cb071a0dea4a0c9f50e462af249ec21b040a3e8a0b6c16d1ed124e651c80d5143d24962f185d5233a0e6435197d8923b0a6c153899a9233266c14689ca91bf52dc8e485e091b3004c01094c10f2202ea466c58b0fe121b62c58453280121463b988cc867325d439189a0841321b446c833912760824150897c867324ec46f88510026008405d893b038e006c0e2909b2a0e5acc4be93ff067225d246cc29711b2541cbde48df838e07147f28fe7040e3fa246cc2972f7a08262ea81c70026072400d85e7039607141cf838f06a20d341bd808b0ee63adc75c8e330e6a082476488d192861c8c4b5486d91a221b405580a911b20d9c14695cd13692366468886d11be23642bb887c91bf02a490688d985360a344d848d187465bd2436c86d127523361ce91e0919727dc3928aa2917b1c844f348ad873e21f61c791e090db0a5c150828f12fa25c442fc3a12de921460e381c5213a0814854428987460a22017c3a304620a141cc837b056e0ae401780ad016600a2423c4b31991203e7ab8f511ebe039c7ef480989aa12fc5ae44c98b521324a258b52899312f42648b4a900b2b4406a8ad890070a141fa827e8fff5cec44e47e3833e0de475982590dd610123e8c141065a1d248e147c1ab3e068a3b1c58d10511d76238856d0a11115e11c84568e9b07dc141471b826e550235ec74d188e1c6c35e474d8cc2362c8ce8d710b0e1d72330c6611b1e1f0438d8d57035e51c4083839d0fc62cac1a396a90fa2361ca9b85510b821d343b186fd233a0e0462347e38e36355ca4985531a123f446c347d18e36355c0d781071b020d1cb548d870aa23594aa380810dfa0e041bf8c471a12467416f97ff1ae119863e08d810e36355c2c687d11656524c2a98d091b0e1d1433047d18e36355cae888f110720e0c0da834707551f0638d8d570ab2152c5958d87036a52847e88d088f63142408395f28ebf1c94a71471b8f62362c2cb871b071e066408395e91b021d7c3d08d8f0b1a524c684872729c6154c6c347b18e3657a46c085850ebb06c4c068d7a8e371c6c2cb85a30f4a1d7a38dc75d1b161c6c595875d1b1606b41c78199020e16cc45087e12d462f0a3aecb2b0ebe06a4b548d870b821d7c3d08d8f071e0664906854b1b0215442c687210ec602e462382b30eba23923b1cd651b0235c493a84c725691d7e3af876303522caa3b1c75f071e25040cc85970362362a3afc38f292235ec4888cb08ebb46c4aff8d7a8e9b15442a98d6501022caa093c39d0b46049caa2471d8d42580238dc4bf1af51c462c287c1296d142e9cc850a805f08c413f91df005e096237ec1790fc60eaa35ec29b1aad19b60d4962a837f067c7598eb7037e19b2355c4491f1d1a4e35792e08d1306ac0bac17503451986391833d11b1195609b92788c63083c9974623882a135c43693868c2f01c4a2d45fd8136011c00a45eb8c6a487432f827088d300e441f924b2b6611a22f4c073248515f60d583c68af3180432a45478096588c1f7860f0f251516330809f08b5005600a91b8892b0054bed4493802a5dda248c0152f1110d600a965e880f00549f64405802a45221fac0152af10f8600a94e08773005434443a9802a57b21a5c0152aad0ba600a9554858f005491542c5802a4b42161c01525790b0600a927e84e300541dc41f9802a17a2014c0150051076692085d708b503a63d2964c80c701b49d8405580aa03a403181f904e262640ec946303b20dcc1bb831b2d2e0b0417482c31e5e106c78a42c38586106cc1c42c385d260da160c1d906e60ddc18d96973029087e0d88bc083b30ddc1b681d90c86087c993877506e60ebc9d0875d063660543ab87590b9a152c9514271827a03a403181f9080a0dcc1bb8eb91d760b0447e87ef034604bc13842c181d2018c0fc8405027a3ae475d887d0f2d07e616383a9058e0b1407480632652190c0cf836d06ee01ac1f0818905ca04f41a58eb71d763a140fc82c125da0b0a1f0c06b058e018c321813d069658c40fc434b858a0f82163c2c500aa03a4031836d06e60d2cc4b86432652087cc20836d06e60ebc3ae804500d60b1c1f0c777108d0d2e031932903b201542e080e906950b1602a80e900c64ca41b68373058a0f84c4b81d887c30b141d4c0630c8603a4b58877317c601541b68373075e1d745e383a9159a0d1c0da8eba875315642a98bdb17ba0bdeb8d95d0858b01540748063033e0db41b9837700d6626416283af0eba4dfc17280930ab210d2162c6432652087c022806b30820db41b983af0eba0b1413e82c78e0253a42ac8090858b4ca4321840701be038c76042c3827a347475f8ec7094639b2120c58d1eb5074607e817b00824eaa0dec1bd03a2) (q (ReplayFast.packedGroup 6 0x249200dc0cd00360aa401081c886730ce4829826b223907261c697d90cd607240e28259015202e42ee84c5139e269c4da83870b1e1e0447688612c1226ea262c661073e178c2ea84c50d4519862f185d50d4619ac33089cf134e26d44d583870b1e52643c04661838e5d2433086eb126117762f185d5071a5f640e481c504b202e435181c728e6177426294a12d5e5d241d68661a16a09ac81145dd93562544ace890c8553006c2ee82a88bcf1dccba645dd85220a8449f42a980360aa2262d1e1038e3ae4766826d0dd62502154c9b103970a3c4a5401b819a0aa400d885f03960e64bec41cb804228fc0e481c50cd6131434d8a190b1e0e6412c80a9039623b44309609143d072e0e581c50f021dec1c387172c7a275a262c0210bc617540e481c50d4602e41cc8258874f250c88181c704061bac3ad401b804203340e381c9003607141d3838d1d1e4b4c12c43a7855203342f185d50392071448a83992fb2096405c86a3129617740e38013003601fc04583a7040a3e84ac68fa6874f071c0e28f9b1f221bd44a742a9819a071c0e481c50cc2131419383a700420e64bec82590cd602e42f382a9123223922f3c347126913162f185dd0baa071c0e485e70396071401083992fb2096405c86a3098a0a0420386eb1d99131601083a3098a0e0c49a959d1421198606682a1039207141cc97d904b202e433083830e6625a44b547338bc617543994661839207141cc825901725f642f185d50cc21cce01086a28cc307141cc89692dea0e8c262832711a2251a262c1c709890aa60e581c50efa5d9438b858f05ce0aa2066c0cd0cc1131649d83aa85f7467cc0542cb80c24cbc879931921c90826102821d223107ae26292b482a31eb4a7d4021873a21444ad81510e6600841d1895712b225c4104402182a2256c39981eb13ae00843f489572bfe287a0f5c95b0e6627f40a88a33050e528448a81b703d5008640a89390e2e256c399839d0b4600844a982cb143258fcbec815112b61ccc51985871472135449c89fd038e1e144ab95e7245a42d444e82fb23f90b2e4ad873312721c5c4fe82ad28e2041c165495392b627f41569471020e254c165d19d12fa0e1419682ca92a70e742d1802112e524e61ce85a300421e4c49c96b5226124e6399895b02a2255c49c473392b605444ab8732923b0ca415697668e6724740a882a70e662aca48ec1c705220a9c399891d139646744a98a750b0e5e84b77926c8e670a6c1ce85a30baa179c01089712bc60824b5a8733232e0a1c39c4973ac7e25c634c97d892d30e6c932495b8042256c3cf96c30722168c957963e92b721441d0895b13960a9449f495b92b621441d097490bc6177436481c71261256e0a8885103620e842f185dd0baa179c4e382932ca1250e1d089429263030c807826d20391986bdf82a1052e25f20a8c0210b2a0e740a894c122bd05460a883a510a2256c4b483a325fa0a9c330959d126125a64b4815083ff1c940ff495b82a2256c4b4c291054e272a4adc85107460544a49839d232e25a44ad82a7153925a615389f492b705441ce89730e4a06bc2f385dd0eae43dc153895a82a321441ce85dd0bce05443ce87a112ea524c8cb897328e2275c512872512d20e8c4b889fd0eae0cb487b914b030e03bc7eb49698bc617744d897490d9225a4061905092eb05443d0879d10a2245497e959d12b20e8c4fe4151aa6e0e743b98151115a02544b988d984760d6a0a8c39d2a6e481446c815110a125ce2ea85e729265df20a8ca390bba17542f38151052626c41d189fd0eae1d1c87d92fd29263bfa4b8c1c703961cfc3a3874513fa28b40a5896d87460c924b4ca390d6e26c24afc6ed050523663ce88d892b71d1c33049599362599451c4957836206bc51949538996135453a495186a623424a3c33d0662274a4a0c1c903963b1c1bd48d183960714468493b906224668d891a710f9241eb1c90fa91a30b9409196ae9197091c1228fe4876305041d8487d834a5bbc3cc4733920e56744bc46e5a36e54f2352c5890b5d0a2e1ca97f683d75f1c51241e78b4648620a8c91d14720a7c4be40cd8bce07ac1cf85dd0eae1a9406683a1038e006c01286e506a605440f3893f12061d1c09a908104d609b4a8641e7838e07143a381e7121a04d483e82052101079e0e3828b03ce241c09a90808dcb07140f58367019a072c17282e70baa179c37281eb0742540c48c8293053e25c2352c1eb073e25e435289468dcb04a439946a5873e0e8414589aa8b9723948d8935a83ff1d1c0ff457f8b120aca066c0cd051a0a3c49d40cd83d60e8400d8021019a25c44d3839f074226ac2ee85e7038a1d5c3a3857f039e24fa2bfd02f01be4292214c6bf0196543a19cc26f04da40ca154c72313bd07ae2ea80130bce008443e87730aee0db42bf81eb0e6a0ce421483b50f4a015436985cb117a1b9415486a501751b960f5887d0ee617542f3873506720db41da84290f4a1b4c2e585e30622141446846a589b658522e5c055081a1dcc2f181c7038a3b747788243048a399479f9421062211742468f371e26187c9ab442990fa0db41da833903d6175443e87730bc61e8c02a86a5081a250446585cb23f62af43728428928317542f387730e6a3cfc14f89408b9717542f387730e6a071433a8941048a3b7219cc1c503d6) (ReplayFast.packedGroup 6 0x90c2e28fed09124c8a068c03521aa00c47c6806d01b23fb401f80e321c210cc04740658a0a43ca018c03101a243a2018c031219617fc02b803521aa187c20f840900ca234c07985c504ca43cc36590e08063015c01a90d5040a0344874861f00624cbc9c090f3204251642138086806300c440086cf2496084ca2485f9081a3fb424585c48223036c81040d1806a435406d90210862021e07990e080cb081430f841f27f21b3c1094035810e00d40328f8d082e104c87090cb013350b40684065806a1034043862b00ca081404c90cb007a17fc20790e1262a43040888801249650e42fc95b522fa3fb42e2823d21ee1bdc2448905238104460f693cd28660994810907700ce4e749494099810e181401a840d008a0fb427f820525264c54993902920ee430487b9061007203e40b18110806b021c3158065040a073404c8f8d006a43842258181219655c4a1685c504ba3fb446581d30fe61b3c99781ed21e60a4c3788c648303021c04c8f8d006a438422583f1040a0be40e881812181026607990e1013203460738fec813300c40438205285a432c2ff80990fe620f406d85f9252a461481085c5047a117442040998c560194367932f03da43cc1329592810f43a406880991f1a03cc073808721c1026687485f301a256043158205006a438404c944905861fcc3fd86e30d9e212442285c527024b14960957121961eccae2846b08c2211c276887481a343a43158205081a106420a84111f1a43848658099008a023ca2480670fe6408436793cc813343a47f68087081a10642088f8d219600fc243808f2da24f3c2ce83990c35021e7f685f30c56019410281d51f1a00c410986cf115e4fe48108265013603440379077118a02640434213806217cc3f988b7252a0a7c32541d58be618ac10281ef0fe620f445b864b0da61b8c2e290fb2ae2432c01e95b52b8a075411e84ff0e4a4cb487b41ef8d9e4c949c09020806b18ac102930d204200d487485f3231e07bc45b93251fd900d6102930d2042019c01a8fed007e4c943f9883d285e50148654035840a4a14879862b00ca073405486e10486432c2228213006a1fcc36781ed04ca4d4412e8c650dde43ea01ac0350c5a17e49d985c521ee1ba48e042138c5607bc874862d040a1b8486586050ca107be37382c283a3074483094370fe61fec42488452582571429284ff0306158a0e8c62b00ca0744400884b03de084c9604529a7124a4c17cd0d5262a41dc2ff82052182226c3ed82f310024ce441f924b0a5257148c28e8d05f221b625a886c90e301b4216808e90831bdc975955d0d511b6e3b390c08007118c32e86db0c32106c2f883bd093621047c3928f230a0f64425800300764294afa9061289a43da420c49b0cba210446088710cfe135c2c495d4917b03cc7c648ad801a490a452c09f08fa49c242fc39d2fc50fae1f583ed10a3120c23c85110b01201628d96228ffb229499d93d48efb010c84842c3843a5062017c3a32ac208c413f81f3005e0e8c118827f24521dd43bb910305861a548f9457d86fe15f2399c03b12991a0e115989e8bdb17b434146b988363752351c06b2d651a3e0cf94128cc3067ca08463180ae18c22f2c0410ff90bd622682f48bc7105435c45dd833e507a2a2c4810a89175634796068a0b10cc9d64099840a026224ac3912a250f1e1ca8494857706ccbd042a98366550a093c3852ed5008628280cd00420aec09382a9004214140d880cd0b0a0f1c5fd813729010f1e8ce94a104ee2f4c6028b8917620e041e34277a8e20e7428e96b4824f0aa40108505036203342c28127019a51c4a50839d02ba16a41af827721861eb42a693752d690aee153829f0bc62dea093cbcd0bba0a9c5ff40218a0a06c406685852d861984aa680cd055214141c88583204a049cb6181b100422fdc26a85b3113a46c48d3928326b62eec5ca81a503461e643cb80bd025e1abc39f970b08ae47940f981f500520b0415d81f88a0b161c2ea42a98b0e0aa428285e517d2153c56745e58a0a06c406686a30d2e5b0cb4487330a9a55345e58bd90bca2ea2399c505019a1a8cb6182a915aa2f3c090829b17091a8e28282a90d462b5460295e9054e2f3a351c5050362153c402466197fe03545f845e3a3ae1a8405c966d289a09722eec39d2d865ad45e6829b170659b4a268bf112d224445cb42a98b0e0aa42ead54d17c90aa615485058b0a55345f844c5873a587ca7d42a98552553456842a9819a0aa434b9689073a049cb5a94290e2e1b4c0d885690e8a534caa6886b11f223f405e80c124221f0c440852f0ed216cc20a93870c3a12b442788bb11124d02154d5e9055111de26a83a78b6653b444e42a983920486090966c839712fc26a8bf6839307245e9829b17110726153829f16f503362c4954d17f100961189602803711dc2d740138042072400d80cd03960e6400980252fb2141415483a7098a06a448643a7874e57a44d589511382273c96f89a68a0b14140d789b08a0b4bf4bec869b245e255cb7a859729260e8c0cc88bd020e14140d78a3e8a0b06bc50c89d713fa163c6cb44c5a9220e843f189428397249406641c9803603340e48291039507260e48265051e037c0779749036206a44b28903291a4ae43d181871ecd0aa6a9388ad073e0ed43d186f50a0a5f844b241c98042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e3401a90cb00ba20fcc4084ff0ece4f5486090fb20c217040c5856682230bbc08841c780c643a430f8050808b00e4022412380c643a409186e721c1048e01c8f8d00ba018c8748035219600cc41f95af08ba048a04cc06321d2187401a90cb00723e34019805d107e56bc22e988109fe17c41148099231e4d8c87081238da6138487d40998c3a016445b88bb10921f3cabd94450a4a05742b1405f8f0a4caa02ec8b910961f3401a90cb00723e3403190e90be208a49c880db21e64084a2c90d500b218748c783fb288a4384292815d0aca170487d4039806a432c03190e90be20174859806b0132435430e80390246212c45c918f27224384879918911ea43ec81085c100be0fec292855f2a361592091c03521960174859806b26fe418401d803900c643a42f888bf107e492c1ef93d509fe43dc09190c1031a0edc56684692149048e03580352196018c87485f1251a429487d80430c22077c4aa823d0c725e9487987790f0a1b7434085c48073018c8748039020b0874852403980ba42cc035806321d2010c01c40d1843a00e402190a4813301740284087856e041202ec06321d2084401890a5006a432c03190e90be2021c2e2860d00ba4354ac090f30cbe019487086ed0132408406c8fed04ae3a4a04cc031220e4292032c06321d2187c01a90cb0be2463c37388b70a2e07bc7f6405d80ba0264810405d806a432c03190e90be2238402e90e111a6019204cc06321d200d486585f128b243cc46980610399021e01890a5010e5a0486a4087806a432c03190e90c3e17c4043864b117220fc36b8fed03de22da043c0630dc643a2031c0872166048c04c80631f1a00d4865860700864c5c86a844d038e4184068818d076e024432b90f700ce18b49ea902127d643ca068c0631f1a50d483b844d0132021c06890b2838f018c7c6943520ee113404c808721664ebc068d0c106420bcc1068bb68133103404c90a50c0e034484f90d481a3021c85980d12182018c7c68099214a010c303840d006a432c20790e120ce59bc87990210946083404380631f1a42cc860943520ee0bcc1908bba81a3018c98a8f8c81330344043c1d5214a07440e380991f1a00d4865808720c200ec06d821b204210c486a841300b21fd43df85c521ee1bdc27d41d581323e3407380db1fda408402480710cc1074604c8044838f02647c6808720c205bc0b090c1268e41da04cc0991fda071c06c9020838f02647f680352196177485285ff0c66021c83088f521e603b4870844b0af2171423688b111862114990873321ed026603580990896462204cc03f00d6438404c937921a90266035844d12021774852808720c218cc8608099089a4c8487b4099806a432c20782190f7d021e03182f51f19018e043910f0df643ea01ac03500c640a4874406380c602642218f8c8133071c04c90e8838f018c21d8086824700c48524063806a4eec87b8767006a018c852851b2879018e86081231f1a00c485980630832084a031c0312166071c0318035277643dc027818b0a3649d41f694e917b617342e785670b261c843928be309262e92091c0350f96034601890b280c700d403190c101a24294111820b1f1a1f2c85940d18c26462a031c035009e08ac11082151f1a4294859877d0c2650f409181e080a34ca48594039844e074201ac035214a00e422180d12042019c028808e808b021c7c640399f1a00d485280f301ce4384a2b8fec806b0344810803521d2418401c821d008a0b0c2e280631172492ca2488971fda08f4025848d25d5018e7c68031216643a410e81d521aa018c07386dd1fda43cc04d861683ab00c485990e9043a18fc0ea81ed0c7e09f432f86d085873e3401890b321d2087401c86e30bf2492c45c806321aa18fc0ea88890c32090e47a90f283ab1034177406388321212022c031216643a410e804503aa492c45c80630b8a1b8c12190d50c3a2224206966e848701c4a0b4063806242cc10e85f32ae243848c790d50c7e018a0eac21d2892225c2fc8fed047a1714246932281a300d487481d5214a17cc10e80d101b63e34216843f21aa43842f19333231d07b687986190dba2222068c1d5214a07b40684213a65243520f6c04500624f0c85941d58c26014401a90e901b63e340ea806b05ae255486a863900be43cc251904f081a4e1c06c884d1fda2324ad495eb0b89075606d8f8d0c2600d487490b32702201c427871921aa178c870843f116a0752068c0db1f1900d601a902101a24384a1681d581b23fb2068c03501c6408201ac03500ce3e3404cc099010d00d601a90a500a21104926868f24a64354a0e972103da0754870942d2cde03447f641ed8c5a45a20ead0b321e6075432c869b25a6508a0eac26d0936331c5ca8417041a3e340e8c901218100d601a90e1285a10f47f680e71f1a0114b3740d181ce3e3201ac03121664d7445e403181a2432c0188f8d006a435402288708303163c4e440d181a2060487040d181a240840188f8d006a435410281d121e6516420684390dc243a47f6861f0dce4fea0e8c0d1204200c47c6803521aa081431286df03a21b847f6803f27f643a421c852883a300d486a80311f1a01b4206841b249243a20c0c0d1204200f40188f8d006a435410284310a0a43a40c088970fe61b3c16581cda86241da0c0c23d048a) (ReplayFast.packedGroup 6 0x2a943ce94fb2f66433221ec59700c60d2c15383c307820e5421e8831106a21cc3e1858b0b1e2a7c5278aa5068e1e743c787170ee219244ae443d86960a9c21e858b0b1e2a7c552834729820eac1c0898e887b0d2c15383c3078221cc16188e511ee1e5c21e8a9f068e0f841d58aa5070253044c7443d87820f0c43988790b2e0ef43d8434b80c615642a583dd087a294c1a584af08c30314230446f8ab2154c1e38a94879311bc1e48506890b22b41f4446d90625ce2235c107021a57cc4fc44698f465cca230c3bf078248ec0d2444b8d6a1304a54434b86962a1221fd1bb0d6a21a21a5c34b2bad109e1e183c1084d10f6ac3834b8fd648441a54439906210d61a3843387060eaa218c3472f4510b6534919d0536263a213c56f034510261df83c1018a129a1fdc36515290fb61de83c30e42163495395d087c30e0cbf943a987520b0213cc3c3077e0f04414827880c715442ae806307bb0f1c49443658b1a0d921e3c3c3077e1d141d4852e87730ef4137c3f70e2e523c17a40638aa2155c031887b04de0ede1a583a9a42223e4a69426f877a0f0c54a826f155e0da6390858d0a0d09be2ca83690b1629b41db8a2f03560e74137879d15560354542426fab961e444c9829d1555018e2ab855111ee1fa441988870752160c1a58a950b1a2abc3b983b7145e06ac0318347034a2824b9c8799075627b41378381138a09ec4c943b7877a1e8464b948d241a20140d490cc8753155c2a8888707860f041a58a9506ca2abca158369877a0f0c3344365877a0f0c1e08721292e21da1a5c3c3077e04dc2984279910e09e218bc07f067e05e217cc38b257d0bd628685690a1d0bce06180c519c5093612690fe85df0ac4a2982ec85d308c41b482b704b6477c024802885af5eac70242cf91320eea165c4790a3e4962111c2230ad6125a163c58f1f790b0e1e083c310510b062b482798e8a14ba138c8ef1102603a12ac39d0b465d8a129c331066e0cb4586424f8706474cb3e424383623552115c58923dd088e25f86bf24d908862c38fbc843b0e74be6421382063482100c36f23c507e61ee90f483df024cb3f4013802617f20f6c0130bd50056009801483ab004c1e341d18026124a0e6c0130921071e0098434838b004c1dc418580260ea20c1c013069504e600982e88247004c163411180260f82082c01305810366009827081a3004c0fc4029802600a204cc3170f1d02460da86fc80cb073c818406383564a0a02fd0eb041642d202ec5890795014626a9224808b1d1c00140398b1252fca5b40378e8a000a01ad49f29a500c60e790a2805f167c3c94003805e018c87480352196000c20f8f8d08224354036840d01a100be03190e9006a432c001841f1f1a106c870841121aa1414879840d00da00dc860802f100222fc3b390fb21ee57042e288b123123fb2017c06321d200d48658003083e3e3420d90e10822435401890a500861414036840d0072150c83b82cb216618fc177968b1e8202442dc802f280d00e603190e9006a432c001841f1f1a104486a840d277100c601b90c10006103401a90cb00c643a420890d5038e107c7c680310306062483b9061251a1fcc367943300a100c6001840d006a432c03190e90822435420f8f8d00da58c47f6806321d200d48658003082243542068030806f018c87480352196000c20f8f8d08224354036840d031a58c47f69483214a00c601890b30c7e03641779020800700dc85980031f1a036c810807101ce4b4c7f6403780063e3407990e1007200dc21790d4806f000c7c6806321d2187c01a90cb00be00dc45b81390a4e1b3c424907721824e04abd818527b2408201bc031214a000c7c6806321d203cc87098750b8a039c06d8fed2042012412b848925d5000e01c8045006e171400190b3006242940e2806321d2187c02f803521961b9c28b806511c23fb486a90210136572412b806d2646123c1e3403780c643a400190b30c3e017c01c8035219617c4371864b279222e445b9021107e019c36b8fed264a026c86a843321c24a3c00093652745000e01c806321d2000c30e805c800700e403190e900061b9c02240038006017c01c80352196018c87485f10c96487c45b845d109200dc87084630a2e17147f6843721aa178c81093fb2646095c8524037889200e2001c06321d200d48658037007600f47f69061214a5134ad490f70b8a000c36d405f8132017c7c6409980c608a4874405f80c643a4082805f0b8a0264859806321d23b2cad4860d00860d947f681e104aa093c11390c1059e0c2406c961904f2408204cc063042243a202fc06321d200d48658229042208741138f8d2166429486080031fda036471582432041000e01c8ecb04a60804879800300bb10dc86a40038072000c022c44921c1000e03190e9006a000c865403980723e3401a90cb00c643a42f8805d107e620427f809921aa048c02281c7039a43dc02f85c50dae3fb40e8864b11761f3c08890c10d0643ec83b85c12f51044604c90d5038e00d4865806321d2017c2e2811108124292088c09921aa00d4865806321d200e47c681cd21ee017441f988109fe0b74aa8811083a3018c874822b04464304c0290a480bf073487b804500c643a401a90cb00723e34019805d107e56bc22e988109fe43ec37c805e839b011403190e90072)) (q (ReplayFast.packedGroup 6 0x2a641ee800880c70014554806306fa0edc1b2892a876f168c0318005076e471c4f843b7800a0d044b3437d800a2aa455c83b71256153c1be8a98876f018c00283658692259a160d5e906c9018e0028063146a0edc55c8433106246c416043b7876e00140318a35087e27c41bf842523ba2ad435a8a88884b00140318a35076e109c41a87e1106246c40d280bd266e0014212885f2a6e153c08386f9125605e403e97b6887f13d42ce854d0e625a24094960f0916148a213c00507565ce41c089f12fba265a1dbc00500c628d454c84271572040ca3889f1020e0eda213c3c3078210cc3b1883280c700141c78063125657a42138ab90b4651c49028773077a0efc0c590b9216e14d429d847f0a8d109e002836586ca2a62031c005087e2a64031810d084d10fe96c8107000a2a2400295ff0fd61f84b51896680c700141de843f0206018c4f8443f800a220c3f2817900fe259a1dbc3bd076d10f6b11885e86fb16341be8427820627c21dbc37f0e4a0edc1d5442583ce168cb73885e884755345404409877e0f0425e84a487f70f0c1e083ed836229ca1f3c89f036216b21eec00507ba2a642c58a7087bb16142c38a6887932a4425f83e68773161413c42c383620f041e1858927e50b06aff8a8884f30f0c1e093f284df135425f8a8c81231eacb264063821a12e2002c26f079216342c58279000a0efc1e0806301220b0453e875b077226dc43c80cb0d7e219425542c1800a0f242c6806304f25b0c8ce875b13460a344e8409195225b0c5324063879216342c5827907ba001427f8063077a02445488a6507220fdc3b5954722b102461ee809110f221942044091879216341ee8005077e0f04048888b0f8a129435a83b9157d024604883bf058102461ee8005079202441de8597278e041c161858d155e0fdc54284090e2e219c43d82f4858702441ee82c310ce1024542427984f20fb41e484ff01220fea13cc3c907da163413c43ed800a1e84048842287bb00141e4809104de16341ee87a108450f761e4826f0b1a018c1ee8a5f09762a421eec00507ee1c5c1c8826f0b060f242c5809100c60ef41df93c7020e0bd443c888507ba0b0453643dd8f22109c52d84bb151909be2cb800507920ef41e193c7020e14241378878879302440318005078e294c54a95e9294224a44f6834306d22abc3918961077a0efc0428649084a0f743b843698f424d12002c091000a0f1c517434b8c8a1da2137c3c3078221ca048c43d0aa6152c1de843f07da0f240488a69123e0d2c42a887b06d209bc53e409187920fb421e85530a960ef41e08091124e0d2c42a885d28ce02a423884730b1e19ac64b8aa4812310f41de83c30b16024443f948f0a1102461f6843d077a0f0404843c987da10fc21e854b00c60ef41e08a47149e162c1e48a5f06d221fc048c09128cd0f262c5843d077a0f0c1e08c9707ee19ac38b83c887db018c21f848f07da291a247c43f098e12ec532443f8a9610fc2478a9f233a0a7c4c7448f8b2610f4230c5a50f4613742e14369877a0f0c1b4443f8b2610f42d2806306ca10fc25685c30f421e8c52f84d3157d10fe1b2843d0b264f1c083855300c60ef421f82f50e2e0fdc52f893703521c941a589f910a646c4a399283142510fe21e855300c621e443f886510ae10fc3d08a5f069624da21fc5930b4a170c3b58409152110f60028063142a10f425d8a20887b00145108553000a245c0d48460885b127c0d243ed896a292a1eec82f11b9024643080a908e1001e14f897e800b00141ee8091091e001a1eec091000e467421e829d13150ede43182f4812302441e380070aa610fa048c09107da0edc493854b07b90ede04883ed000a10b42a583b7000a29b48ce829b13250246249919d01220a6c4ce44b98e4a0bd2048d19d0b2e001c25c879d13460e041e38aaf0a96154c5528937068e1384083809089c346744d183812be627e408680918102024225cc4dd0b2e170c2d289990845124e2cb800500c60ef41df8a7714fa0f1c3ce8773240a51c4a7d8a6d0a8a442c2d285810a6a454a21fc43f1509001e031813d00c60014523919d13020e0402a8593077a0efc1e38a530aa6152c48d8a4f000e0d1c90294710756041c419887b05ea1c5c42f8481091a50ec86244918f3a2252247ca65087b12e421e443f897610fa237c0550b0110fe0d78460887b0efc1e0843e884f134c2608a4a88470f1c55743e788c22a421bec3bd078652dc39392a686970ef41df8081084505860cc819b0cca144a003ca5f07da293a002c00502c2154c2a58007036a249a003c2a700c60f0c1e0858b069606d448d83ed098e24dc3ce920529f602a4003434b836a24ca0b0c2a708ba0f1c555816109fe0fb4557879d00c6158c1de949328e2553c4f6818b067a44b20b0c00508de06d41ee410f87ce5ecc307878a801350ac28440078cd65002002c2a708ba018c1de83c30b920efc1e0834b02c2165c24788730586109c418885b10f223dc3f487990f2e069421e8509020e00142a99287033202a49e7837d08e243141d588cf11d242aa002c009000e00141ee85252e721d1c08787d7028510f6237892682c3018c1a582a7077a0f0c1df83c1087a123c43982c3084e20c4429887911ee17843cb89e913b6141c284876102c21092247c45d00c60ef42c5858f153e) (q (ReplayFast.packedGroup 6 0x1eea2b7c291036a0e0c66f95ff068e567a2b4c7471aed12de00484b7166e15a42b783c316d6467457683890cea1f245ac456f8ad212dc59b8009169e15bc1d0846916b22164576456f896e2dac0048b37169e519c054853b16b115a625b8b0316b20b045a7919d051a2bb22afd5ff18ed0c161d0838d04620c148f44547a50614beaff8d76896f002425b85470786034c3d181a90a5e408a2a3c547233a157c64482971809157e0d4919d01aa31dc14c8bf28a8f00240d494670152151c6ff8e0f018a12d428f807f1809151e0d480d5054a2fca29dc6730b1e5824a75885a8a5f030c0628cde8a3f069446d80f6896f14bc29d84b7004a147c629453b8a5e12dc6d1858f035236b406288592bfe21ac62987e9073246dc3a392031a2a14c61e48d52896f32f40d484b68a5f36fc0d480d51b5914a69e79275250d149e8ce8da3058236b2291c29b190d147e14b8bce877f0efc6c242c185825d6228bc4bf099637ba283d62d0ea912e625f84b8858f13542658dfe844712fc111405d877e3622004c00925aa01745b48dbd020635042f08831236257fc706405d8a0e002496a97f500b9018e8d8806280bb002496a805d0a0e162459b82c71b7e135402885b118a62274118851e858f2cdc132851718a608c428f889d058e46746d1451fa3625cec94183a31aa5145e3698a2b0a1a12fc6d64509800a0e2444e889f234e46dc28487988a1b00141c485890b6249b444e889f2362469c8db95ff0a131e5c15987810e1218842fa867111c5141e00484e19b820a84603405d89c216242838cbd26b646c444e805d1b59141ec06829119bd13866e0829119e512de4888dac89270a6cbd340098012124c1d08e2516d206a40818d41094a08c4b9d88e5233a5d7c6fe44a5990e0a5c601449399de2da40d484e0801306c42528009092512ae8d387970e7e46c40d1812f064207cca3582b7015d124e1c783a124ad00261d081b100122db41c7920109262bb4118919d2e762d3c44e82c689270e2424982712362469cb9d8b6110fa08dca50859d2a2e048c0cc4009874206c4004823109561ffc35244ab836212da004c1b1001112962558b6d094a2c0a255c4ab09f733cc4888e1089c3244470644bd9c4e035470844b989aa383a25bc025074208c4700973b113a0882255c4ab096246c444e86a4896319b49418cac89571624352889d113e46c48d391b70cda068c3cb9203025e1cfc0ab8c9e894b577c249c89d00ba2d62004c6d30012124c252959d000a0e242c48a072a8649acaea954d0daa18843a086710cf64d8446393e8894b56746c44493ab3a310a004c009069a0ac4b8e96f7113a603c2d785891c3500262498297180e2eb406680088927322c618848f8b120022235c46b183a0a5c5cc446b851a0a3c5c2443d8c8e0b341a094f2802751c4009920485d30714174442da9325292133c7e90fd61edc40f82668197114c94080cb0d7e52ca213c35f0641006e1a3801a84e309c4a5244258b62102645488392e710fee418849f2c910fb6069902287bb0614b8042fb87060bea1e4c231074609ecb47962d078f440c0fa81c487871e8c3ad43c18f4237721dfc75900890ef61b8946a87730e7c1a6853c85bb0b748d143b7869a5c421bec1ab2e710d961bf980a858718bc13cc24f0ca509be1ce83ed2a8e10f40f3408981124814057c0af016a00a2127c6030c02217a031c0e30349001e194824e800b00141618006801328342d74007878e0d940038929155e00140db8009152a5b4c0314009801229b41378aab2d861a5c5179689037227b41bf83b70d1509be137889d10ca2a1435a840884df1b4c13781b70b65002600483b8800f0014003837d036209e4b61954d04de2a342d99665113a26f48d891a7034a1e6405e86af25c20a7c4c54279836209e4aa68a6486fb0d940028937036e0f24002400786ca00140038a41126e06e41be8a7d04f3161c13c437d86fa2a940dc83bd077e153452f8a91096e16cc45188572f250df62d081b908d6018a003c365000a51c4083800707ba06ec1e0806306fa12fc268854d14950f060dd83bd077e0f0421f85b3114622a442b88392e72243cbc9854d13b50f061e081bb0b650f06083889f10f60f0c49381b9115220e42f089e9113a469c3cc86af10ca168c1df83c115020fec8dd84a7295e2a7c05e89c30d2e115c3a681d087870ef41e185850a110fee4548839113a21948d383bf0782249c54081b90bc2129ca5789e9017a270cb8581c687db013c9dd94e910bd0f7608383c307820f741fd858707d9108e217856687f7247c0dc80630b6629a4454843f107217844f043dd820e0f7448f81b900c629a421f89e106760dfc2f091dd106246c42168a6487bb161c2588923037209e2003c005000e286c1dc84b114410ee62c383fa800f48141b2891728e2041c1ce8005036e001c51d96b50a3a018c51340078172001a1b2c00503620d921dbc4bf15090d9600283b9078e00141b2854f084600121bec4bf1501018e1de83c300c50d961de83c3155e51c41b18107152a018e2c28e7f301d00262588a84800b0f1c0028063001206bc51a42c18f8a23eca574009878e018c00281a9125657a454c83bd05822ae4a388287020e27c4004919d132e1c9417a888310320b344b342c1800a06a4160892a801300141de83c30782) (ReplayFast.packedGroup 6 0x1e5c2aa83e109c6376c26890e28d03187c08a950b015a00a40a4919d0732465c34145758732465c8ce81b10d0215d42c285871a525ce441891b12bfe37b22bac57528e206c48ce85a90b5e22748d881a5017a15540c484e32f6d15d60d88399232e46742d487a9301a16a42ba90e30aaa138a2bac4cb1bea15d469346818c3e0e648cb919d0d0251c49028113015a00a40a48683afae60342e5926d0d5e5754aa195530e7e02f40618d4f09c232e2340d19d0732465cbeb980d0b521ea46d985751a2119ee1cc857309f2466c0cc80b3025919e66cf80d51b4d19a66a7827b1971194e03687148c970e642ce819921861eb43d4851d0d32217a204c4091f79186e25f84cb169517fea9b885f0d321eb22e5c4bf0996367a2bac779057e1c8cbb0455f866a528a1e3c3c70611124e0898492828b05140144531a6aa5e62258c0ad014e15d48cd446b95f20b045994161801211ac0c3953902c111ae2358009030e1e7c298446b830e0584a938009030e0584aae94710226168c906879f0f42471c1c8877308d60e84118837b092710148fa945c88d7172c0d88e23052633ba0b0c0090b46061c0b083bfa5625c5423541618a6200240c3839102c20b1e1da8095073e23620b0c009030e4674a3885a307221dcc3d08493074247a411882c728e60c241bd828101fe5d4c2d38160858f1e8416383bf036212c41d082310abd0efe1df81a916d112c60d884b08bf30c242a38185050115be00c800d0259157e3ff85b289630b1caa4935b09622c0a25ed267062d0b1e25e82c71c4514be5b586b516b1140611882d923d112963ce8998830f00240c3850129821292291c1f512d9145e1af946a89c307cc8f24471818a57fc35a91bc830f061c6de81af030e36f428080090a46168c1ce81030d321e4c1488cef12d25ab48ef4187836215bc8ce818708e213842c3829b18d9138628b85b10abe2272238c50100121a641cd885f08e2477c28b84e1046216c4936889d0d5e46c48d39701290e0e8c29744e187361a648ef896900921384bee94288adf17e40c344e18b0a161c6fb4187aa9636b20a1c0b30051002e0a187dd001505de3d690e2812301fc19f817680bb1a7c34680d0801302440048c8b052e301a004c187012213841d0800908d215ba004c0910012061c1c68e2503624fdc02e456f9c4e0a9460344e199e60a3c603418789c202460488187094a11ac1e181870a6112962b784a48bfb1d1c6a9456f85420a5c62944a5970a0a6c5e74187812200242b784a5074211a48f4951d04620e349fb95e928ce523421c864b0e6e044c0c384050bfa03bc72386688bfb3b2433444a58ade124c004809125720d4caf4948d0c961cdc0c384a48b971d6400185fd05261d1c6c3456f88e2024411880092926467491792310c96194c2b782a12cfa23c441c81af2e722eb22b7c0910012524c68a920311ca469ca4387991aa61abc1d197008a0315bc5e782a51b7d129625280df01de034c7b144a59f16036c069901e88e311c45e78291173111c6150828f1979024623884a5001202442388501074257a41c7952723ce192c39b87592f0206c400190a30c1e0a5c1228bbf29722fea298c531170a0a7c6024531854a0a5c64445018a02321c1468cee8a0357a4a93861b0362172a249c49317320a94678449385260a3c6024471892638340048091233a37f425a84532a4e3614af48e190ca610e41c6853119de0e848f4951d1bba0c9c6a0864b0e6e149ca5b82ad21be239447694c901d621cc430850108e114c68ce82c11bf9124e0048091233a145c21c95272bd20e3424983a12a3a377432587370a4e06c486f45278c2e139a249c0910362124a25cc0f52301124e004919d0bfd024604886d30926099425c85271b7a28ac6298dad036212fc28645278536321c63b81b10b12603225cc4b90542300c25c81bb2fe912e62498091004a36f46d181b10a61124e004849309720e0c1488cef183a06ec917827119cd12e62498cbd0a4e314a048c4b9012219e225cc29b053e36fa048d19d09ce02443d584b921c606ec0758dbf1b5a14ec6d1467998a60a9c644446dabfe46c4236466da8ea5b02334d1f52a11198635797008ca716342c78df68ca30f3c238464b8e461c8469c461f87325de230dc61f18da132c30d461f8712187c33e828d19ce52e4656461f9bee10b46b6461b98fe1b64621461784621bcc37c964304b617340f045798af217221e5ca0d079514c62988c5310b236b2298c4cb0b1216c444e889f234e46dc9018d150732521c29846138b1216c490b927a8b97172c60e838904e257a467345cb871e4ffc9fb85890c26172c9014613ad8e3412307c7471885180e32383410ee118061c482708bff549c3ac80030bfa4d6c8d887ef113a23f411094871ad917f63a3984489f71f1c9ad44bd89aa59c221cc11d016620321f6c0c307d9002621c84e108722db40d48439001213ec1e184bc887310e425b82a115a910e621c85f9096d157e8d8855e8bf30a6c1508b848abf0a6c2af45dd8cba188438486790d8223242ee456f854e0a8460245478eea497221cc4b70ade08c40da84392362151c2f9c3a32e7516fea578e0e8adf15bc25b4005800a16fa2f5c0050f69002e002800a8bc700143de45dd800a223a2e4c0051125171600293608b7300144484579800a)))) (q (q (ReplayFast.packedGroup 6 0x136c2268706860f00740d890230f7e1bea108c305003a10241088092860b034c00e81b12e7d0c0e00e81b1060615543d54303803a06c4204838d076a0e7c06987ab0ec6408c179d0e301b61aaa174d28b25da0962108c18d0129053e06d841f08264112058c2352cb1022e1cf8546803b467400e406183e6022c1bd401d803a02c4204938d00c102c6204801d00c254741d08231071a06c42d480b12eea49cc3e39701029e0af42e891f5016f0784375825a81630e34a8e823107424b84747966b0c725a2c00685272f6d01860308409003a16a4058920904620e840d891e92e0202dc379821104fa0e84b4742119d1e1a8cbdb40b78162482411883a12e0202dc1c6825b0f4a47cc83581e080c3102400e83a104620e340d885a9042247a4a398061019a5dd493987e30f8e0c1c2fc970100061a5437986ef04b65b04a0697050db21f32066d2e11d1e0c0c0a740618422102400e91e928e60bc41188265071a06c411e85a90f4a139c3708773061203341838305040642b4bba800320e247cc94e80610c5207c43e381e12c82200412d8f95249651c4ada8805218d05360fa814c8423102400e83a104620e342d491e904220ba487f962d2be20f7492842e986b647a2108d1e9074208c43d2877306b60b64a38414f874208c42f3814f0d8a1e920a7c3a104620e349a6837b0d8e1bac88140cda5c24b3cbdb40b18d364b9a045c2b903ea0ba200ec2f30aaa007202ccf71041e41b200ec0d305e6022c02c84db08121e7c256840d071a06c406680b1073e51cc1d7801d1e824e6c001854d089210ec2d9979d0e6e227445091b10fc24d6c306922d00fe5a8c7c08f7f0ffa3e2a00ec4ad003902c60d8808b095a102402c879f05e6136c06686f9016207f4b0c854d2f4a3d4c2d982112f3a227445083ad06b609348d887e1294e041cb5195530c0e0692058c1b1011612b420480590f3e0bcc00ec01d01990166069808b0b52139c22e82f308120e340d885250efa0e7ca3983af0d9a1e9437d85d50d42475cba183750162053c9cd8058829f0c943a8875326de034430892988163053c05880b71ea640e412e477d811616a4273845d05e606c429286fb0efa54c402cc0030f7e01623eec6b515fd1df637d801d8892111c00e46fb80421fca108c4ad09b65e742d8889d234e1f7422486fb0efa54c40fe97a504211f76bd094870c0f030c57b421180fe0d247d78fb30ec23ec2045c0d308121f740d8808b097e132c8ce828f19a5022e1c692892f6e00fc04590ad041a42ec1d68210811701acb0c93f70115084610282111f2a4364303824d03c11f763ee84bf099646745f247dd88120bcc1c681b10a4a405c94497b70fea4fdcb0c90ad04d61f723fac40d2d6601ac036844d215a433c86c90ef2701033606684fb0ff51fce0e587f48fbb03145ca47cf81b6412a179c0d30b521f3c179465b8ba2196a179c4090fe6024c1c681b127ee58643ee901710321e7c32c86cd05e6436436e90dc8fbb12fc26887dd051e331a40cd289202e42b413587fb041a081410890bb1f2a43641a997228ff703343ed47f589f61f6a3f9c1b10b525edc7a980b909c51f96aa98ca88fbb12fc2688bd88fb760345ca47d7a5ca050a0a6c7530641021e0a680868f9f467427147cda54243623e5d01f01b63e2a3b1c4cb097e2d2cace8d6884bf030c3b14215ae4a097a103d255040e0854b484207a142081c857416982d23daa3e3c231071a533490447bf854a0bca33dc5890b0e2d52306cb0115ea1c4458445ad84be183412c44b189ea19ea053c0290286029a119c233096112f608684bd0b591ef62d4961c8f77035459947b7abfe2f2a313c0d30f02405a02cc40d089210bc21d84471eb24054809901900b2189c0198e588f6b12fc26a8db08f0303143c047b38ae657ea058c14f029a02c23d8c06720711eae2d484e30db2438a3c8c2a705220a845ce478b8b3e07423c0c0c31971192e1cd857309ee1e3c325921c8db712fc26884d51bb102c636d80b100511df637d8f9c8e9b0e640cc4195a4ea4f3c0ca47338cc6028c22d42538e9a094c399474d84a61d323b3c35921851d8e0628ce48e9b0d1c19e8b0a8e672c741a18cfa8e334c1c68d87211a251c5619b8bb48dfb0e641bd967304621b42374c2b106491b6e36d80288c83113432046e189aa12fc2658df285a7067c16946df9f821ae455b914e8db70b149db46d989a212fc2658dc88daf4ca4a2c91f88d9701040f3468f803e13e4a3c4669a90e353a0a2c1490289050e05681428c971a7c39c45758d32477a204c5a9036259ec8ce85750cd21024a50868f301a16bc44e88a123621f849ad81a52fea554c325834701b605e4083947119ca09ec6be464b95fe09ec59144098812161c8ce85a90d1e5534693833d0c951a3e2c385852a9a37b2204d80d233a16a43478409068e192a204cb1308122d2a347d80d0b5e227444f88a92362469c8db883926b61e5cb9c83e10e8e326c69b8d010d1708c41d197530d030adc2f346698aea16a40d8967b233a1a04a5097d72a86553406195530cd11a068ce86810b0e1a0eaa68d9e8d031a04c0685a91a222ccc1a1864b86be192a340d80d0b5e22843f08d111b562ccc08696a3179515d68ce8399036216a48cb8575050e1ea4340979d301a16a42d7889d113e22a48d391b71072) (q (ReplayFast.packedGroup 6 0xc766a783f31a950b5e18e82b702a50aee00d8160855f16a42b041b9846e17ca0bbc2af0b7105463a295d4820b491409640378eb200da016c29b1661006e1f082bb00362cc400e829b15cd006e00d83e10d0600b41a3801d037204141c082d7187a10fc3759552820b06e41d586ab1062469ca4384bf1ad100b62d482bb0d0606e4016801b240a0544b0d86e102ed006e34183e1003500b601683a30b520aec34181b92cf600741f0801b0b460e74902963f2fca08dc2a385f32ea6095436286c30306041216bc38106fe30aa00dc01d037216a430697f50d56006c16b854d2f391bae2c28c6a8d070aec1f0868285770f8415d86eb16a60074399c29f15cd1bae0db86ea8df32d4c06a8b4a8dd70f8415d86eb053e007406a8c688dd755346f945098b96485c3a142bb87c2142415d86ea8a1300b4b8a802d07c2007437586d304ca1422372c6e5113d142625f85088dd71bac3ad802c8dd71e7c1f086eb0cf6178c5a546eb87c206c400e879f0da600b413285090f0e16ca284cdf514c631a42c485090b95108e599885916790f7639983dd08b50f860d884cb08460f8400e85870b6222748d3843523761b2e574829915a110d62f18b5c87c3108c21a83e1003a00b4265858724da574c35782550d960a6c314425587460952365cae30c270a8456143e1803a161c26585b12ba61bac44f88a9236e20e41f0829b15e510d6211802d2e2a10d22eac4cb0c2510d600e802d0b0e10d426586130bc62d7a21ac58715e6132c11095d3113a227c3a391b715c2480cb8e834d15bd108e0db87bf084616a426584350f5a1ef221ac423113a007401684350b521e9426587bc886b469c3cc86af07420952211c1b70442132c21185870baa10d22f9c3a3257d175600e889d23624a0c01685f3113a46c4aff801d1a9e0a6c2ea45f3a40a0e742d1963f013a17ca21ac5a908461ea444e91b1250622a441c91a7003a00b40d181a50f321e5c09780bd0d5e1cfcaff86cb086a1be2365d1e50f9a07cc1ca96b92e7d108e0169715005a22748d8889f236e00742d495ff0fa61b2c1d0973b046e469c3cb873f2362069405e81a3025e21f41c781f32d7258fcbdb85730ae2108c2a447d387425cec11b838f003a1674b1f464d8d8a19321eec23905010bbe14a8bb080c3067c03041d18ee60e741d182b106f608dc9a685a303ea07cc0e8813907ba071c34882ee8f9b0d7c861833f87760cfc39e47bf835a08823d5d73b29a11e56a3e92028f270a34573477d851a2bc23b1d4710ee60e3c1cf82f9248a5d4a3a8c85915fd092e083824b01522032016c1b100591a8e790879482eb04d419b817487db032c574402d8d4600b4aa68cd2805b1a8c01682232cca37ca016c02d0d465fac2c482231bea1e7c1f6471baf024a62385d55318911c16a508b008d97161c382927b0d951c166be891316bd1b2e61f891315d1192e325845a8d772bc493d8b728d4b19cc33b8af28c9b193438246a38996161c00e85b1113a46c435186a5052e1f6a352c4ef03491a8e2c384fa8ccf0a7c60c464b8cce0dea306c381070631ca053c2c5014d13ee0d884fa8be313d432545e383626032293c5270c190b861cc87d685a70b8416944b78ef212da167c3a5059d0be61cf82f88b9706b43524579835e57fa2bac39b0ae913ce00e8160884b019cb59440986e61f8a1ebc5f112910f568819612821706b438d40c987361a643c9405b8216006a016c0c9003a016c016829b18d100b625f802c857712fc5a54105820a217a064c4cb0059016e2e5802d8d460f54016805b01921024bfa86cb184504ce339976481935fd4584405b805a0f54351805b0b0e5f5421f85db1931016e064802d07aa1a8c2d888a91072178402d86ab07021024607405b819200b41ea86a30812016c3658c1680b71a8c1ea802d019210fc204805b0d56042e1c08c1880b7574c2d8889f08a620a4385889d2362068c09882bb00b621ec42e926d0c421aac1c08c1b12de15e2064c02d07aa1a8c57e890b0b0e10942d882bb24da574c57a889d113e18843a0843f2362217443d8b010346016c57f84530af213c4414402d87aa1a8c65b802d1986184c2048c12805b0f5457c86a3196e161c2d8889d2362068c098813311421f8444f95d324da1884bd089af0a4a1d043a88c95068632e443d885d0b0e114c06486bb0af220a427987d30bc616e408583d702f200b441d475187aa1a8c65b85872ba61d0457c85b1113e217443d889d2362068c098813324da1884bd089af087e32ec65c85798b0e032435d83d329ca20ec33580a910be079c38b81070a1d0f5635195df13e50f4e1ea83d30af11bee4888b4a886b10d46be46f9af5a16c444e91b10df2227c8db86eb2506356493d8c388df32cc49418d4c8dd72cc459e861315c51b662c3858516991b2e1c086ab868e5b5a351c1bb003a06dc57c8639851a2b8a314c747163918363068cc1053e304a306c293051a315a303cc13015632da2fcc6b71b61175661f87472ba5149e1538291053630821eec1c703cd0c1e0738f7c83c7078c026804903cd0c162d1955d03365b440464303807e1b2a030c23100c102de11880b72c85084692695e504b50076204801d1bba0842174c22904364432108c01d08120e34182821100ce4e7c17496ab29fa5c7a108c01d06060c1410883070d36) (ReplayFast.packedGroup 6 0xd2072c2a515b502c6a33948d008e041c054838f013a0024072828906d20e840c091e904620fd4b808e8f23e649cc096824d07aa02c450543698a760a4c57f40e596ca2dcc2c580e4813b02745a982930fae2bf204ec36902c2519c3d083f7192e02746ee868d04a202543b1823b2aa21b241e38b65160e23345ae409da8ce0fdc64b86090f4216541c887732c7e1a9c24a809d0cbe0be4a4883c70ef9129e2ca87a10b85108e5af8b6d161210a459642e38ce6163ca8c8e7d11ca1ad48d382e2878f1d643df91930e8a129a18ad48b060b46a40d342e3a9a62d620c0c28905c606045b542e38512163c352818115da14bc8bf428996be2db44158b668303163ca6985e711ee2bac43d818083db5c6c257413b80ba0f1c2ba828903da2cc42a88b2f098e48c40548b3308a6031416094a915f21abc118970107462c74a4388f710ba04ec2a58b34851307b42a88ae30b4a2cc459980c50846165c3ce839d2aba4814a3894fb2a6e087418285c32fca1bdc17188b30f1a2b2a0f6cb31030e07b4a608b3d0b1e165c1cc8199020e534c47b91b724062c34a5080e5166907b657186c50b2a1e745998b3115c60a3457c84b5030e0e7490294fb2556087406297e52da202743a2815303da413480486ed0282095458e41ed8ee607b43ac83150511179e4fd94d28aeb06bc016455f960212ce1608b56895f163c93d920315bd129e3a38b2687db2bfc580882b16050f1e01683c716624bfc2668ea316650f1e15392fe8697534c479972c8497534c3a288f90f860d2a0c0c721239d04fe14f8ae28277162c22984af0ca1031e2c5875e81171adc22984b3018d017609d805d16a206045b8813f15de163c0458b290e8e521c47b88f9236e207c9018b1729422d8ca52872106c21dec3358ad70abe2c1411fc3a104620f548f4408b871e04fc577858f073e51cc1d78b17240623948d387990d5e1f6c58282310406022c1e3418182760174b8a92f50bcd04fe1c4867d0aea2c5c391878311d623b440b880b15ae0d040e782cd047e092a09dd2d5005901765b782a515ad00b602e8181005a04ec09f87a31bb904fe09f86fb15f9053eb8c962a827f0e343d1946701525ccc1b8839f01a604fc57f96c7164504fe22984b52bfe031480b87ed0a3e137c3e282112eb2129c809841315f504ee016818100ba0f0c09d8afd0f461f645a5839f0f0e1e6a09dd4670b2e0e3cb1f80972da2598ca4687a3059e48cc09f813b08e60a343a8413b808e0e3ca7d953725b60b8c09d413f95ba2ba425a83ec827702a4146890b15fe2bdc0628747096a4034801901300060a5c80b851f027e04ec01e937b0c761bdc0a785ea88e70a34584446b8e8a2bb217dc74516d90b3e3d1947a805b060402e802d08d60b3c59894c1167a163c17d862910d6031459942fb84620e8c3d583c916190b3e23982cf05f60a8456442cf84620e8cb9d8831059e10ca239d4c108e50b3e16783c987260f22239c2a115b511ae2358afd05222cc2235c46b05220a8456241cda36257fc57f402d8302017431c81cd005a2b9a0e6c61315c60734211436b86d608dcb1f41cd8c262b8c055879d073a53ec33586851666114c25a95ff018a1fa43f6851f10ba1f14b048473094e162c2098b35165e073426f864c8c270a6c30945e98bd2100a31cc6392f222be231cc2910c71060602e81810d861bacb8a8b7116a2163c0818b1704620e843d5474ba5c25c04bba87c68dd72d443ed8b048d871b0c0818b168d872d443618aef16e21c8c3c188ed10c2582c5ad46c380ba0604b8a85e795de0a345824575a8e62ca44fd948683032ce45a88103162e15d40c08b708aeb179c0818b17167215d4bb48b288aeb01740818b1706fe0cf434083a32e0608c4b8085748d031abc8ee45e796720a44582415791fe1e5a02ec6c30dd6055c3a587dd160a0e8411885e70556040c58b968f03ca017459487471b95017611883910d02022c0fa81f30286017490447dd8dd62d443edc2c116b51d2e37592e916dd1bae0ab86c30fb60f043758b07182a2d741cf874b0f351f6e37587d70efb1df458346eb8fae1e8437547d78f4246aa3e9c0d515d11a2e13d868a8f7b114c22547878e8e2c823a5c74716550986a2382608e7b0d7c2f9835c8bd317a431b4733854e2b2a340c23107461a02375c6cd0f7e43d231bc63726520a0a1ddc3bb06821cf2238cb2306622cca0abc47102ae1e92238c15716a22dc45b786730d861d6c58286b70fa5055e36186eb02ae1ccc5a941578d861bac35484710f0e2bc435d867d11ca46c48d381a329a6521c3cb812f16d62cac39f854b02ae2d9439b874a8f0f11c43759467053e02a429d8ae88df303145ae46eb8df211c43de858f0f0e1bac5834787a8ce02b4a4683a104625cec8f4968f11ca480c58c878705be258c16c47d3a1e217bc87a47bd8f7a0a4c1528ac48f7f1adc3ee47bd84620e8423886730b1e5a3cb9d88e52e6e1deca33948d015a1c843c3c3a124021e1ca8b812316291e1e1d0920104620e34a5082d9037e2b4a1fac2312e0247cc8fa83f50e87462c12d46eb92222d72238cb7316aa11c45af46c588462cc2361c6c30d8a1eea370c14324611b1615386c396760a8456c46a389aa35c2341d7e52da2054a306c7450d4516e60db801b0ac35aa40b0443f846e00a21f0c1c70339))) (q (ReplayFast.packedGroup 6 0x582017d0d721d643347c7861d00661aea009c2bf0d1a0e841c583b5005e0afc34685a9318e59a4939801307420e2c1a697af087e17ca009c2bf0d1a0e84009925f04fa5c049074013a4e659a4b4c85a90f4a631c15f868d07425c4490794710cba004cb2e92d3091a56a416c8073014208dc02c8921101204d426a86bc846f072c8568f831f2a437486790c70c62104c9d58800805f0afc34683a1071600bc1da420984124412017c5a90f4a167cc6382bf0d1a0e841c586c9005e1a7415a96cf069a0dec11b966903aa483c32e81df09021bac14181f72d165eda375c5a9318e4a7413a92990ace14fca1d840d2afa072c867800320e2229c85646c98b521e943c2965d0b520afc34683a10cdd0b9e15885f3033e0b9a362c225045242f2174c5a909d21b6c871416985d23f3a0b1c16302d11b0e29280368cff10fcb35423984720a12134c2690f51197690784892cb917de2fb865d2ffa19fa35dc4e9088e10ec206844921d643347c795af267655ea353c1b10d191a9635d8b528d3f12fc5af468d839a14f4330c7452d89197e2c281508cab1fbc47e94d280a32cec57180511679157e2d487ad0abd14f629e81608abf2254157453d836214f40e691c70b065faa29ec55f039a14f40d881cd0caa006cb61962b23622274bf58589004624442a68dda8cab073400d96c305770aecbf5453d836214f2328c0c3204514f62d480d30a7a153436d84e90186405a29ed7eb0b0a599429e455f8abe061a31dc5b9169d17f62c384fa8abf17f42af863b2bb2006a31dc1b10abe18ec0e644fb899613ea31dd7d72fd518e626884fa8bab24445af42bb92220aea2afc55f0baa17f614881cc8bab07342ea94a12f865faa2eac5a904d217542c297ea8bab24446d545659b6636ac3008c4e8abf4ffcbcd453d9222382215dc5890b0a382a0e6c1b104e2073460784f304e246743098c98839b09c414d8c95039a57a464e8585057509c60d8853d0b1209c40a884f284e3073429e855f2bd209c4aa68c1884e30e2413885d527fe33522afc1b10a7a5fd40e6853d2bb2047c3bc85fd197659b4279855f196d14f6264828703990ee6b6185b88577178c64d41cd839a553464d41cd8aca06c40e685b9057608fe3098afc839b08fc1dc81b12d862c242c485af039a22721dcc23f036214f42e5889d077206c429e85890bc61f9229ed6c309935534672423f836208fc2dc82bb05f313241d3423f847e0be42798f5d0a12054217cc53d2b3a0be41cf82b1069a51ac44e85cb0b66135467c453d960e2b740288b088a1316242c28cec85f332cc6088509196108fea50877305f22c04c07889d234e1e5c3a3823f15ed0be617c980f0b66135467542f98ee622748d892830a7a1614655823f869a08fc17c453d913a46c4941853d069a18e229ed1b1250614f431cc639196114f61cf853c8c7303543f24637870609c2309c58702a115962b2979709e618dc30985b916122bf426597f10e0918debcd979709e65f743098629afaa0542309d19d2f2d17f665d8cc32f1e09c22b2c527003a15922fcc28d184d0cce26a83328bd7134425f8d1c8b871afc2fc45758e8a17f22b6c28d189d1596a5082ae8abf132cbf84533a9162c72297d4d309e511c61d2834708e112de19894bc866712fc69a426b8b3e1a841994269872e1cc4aee889484cf16a42b241a1826a099c0d0826b04d22072259c7230eda235446b8885236e14ca257c7d110465d1a130d7b304c111ce2a6865888d31a7c396885e884713b49ca969487eb235c3b8414d872e5ad4395872f0d2e06140a684570f150fb63a2865487ab18dc92043c78eb22cfc00143bd8d6e5cd2199c3970665019619e806486c31a743c541e3873a168ca7f81e286035a5493b81a685c71d14a4e94d2856b0dd415a880285131a4439c41c1869e070211fc3750779070e193876e83830ac4839413b8b46471c1b194fb28aa54da04ec30106c21f02032c345175d01760e081c3104d00b6016805d027601942d2809d0f46152c11f8b4d0b2e519ca4683c31696170c08381ed15fa12b45aa94af0e42125c2c688f70ada588211fc065013a1e8c2a583c30aa2034c09e852906d241041e7855e83db011ca6083f72fca22cc95c409d80ca07b45a9809d16961e8406291bb16aa0a7c22588f715ce15ac8db9203162252845a687210ef619ac149823f15f907b6a3380a900ca02743d081ed08a60b0414488590a762bc458380c504620e8433094b085130b8c5b941ed96ba02c61528ad0813b165c2d285c30aa21392032c09d0f4602c40f68b4b169e0314a3383c329422bf40698b1108522c841cf8469159e4c240328ae683db02743d180b107860584a5080d3051207b4234839f06d21d643a2905686d3030c0628afe851302741e18289298211a41cf8422851302741e180b1051211cc57942898f464d12058c0b1169e02741e18b4b15fa10a4590839f08d21e4a058c09d01620e9425b948d0786041c26784b307d902c604e83c302c202c45b38b5f119a2c22058c09d28ce1e8ca6097e52ea608ec95c409d813a00240588b5316aa0a24a508b11049a15ac5a582e3818a112a144c09d01622d540048b4d291a039608384ce8163027400480b101ca2dcc2c794a1049a2c62072c09d01620394a3380a9294214ec1718387162509363918181870e) (q (ReplayFast.packedGroup 6 0x5b0c0f1875b043a06c48539023301a030c0e680d9839e2e5202fc00b0b0a03e4a38810700be06c4c07889f10f61cec02e405f8b0a017c2f18d3480bf161426a81b10b6222748d394d300bb15540b0400b801604f402e980f113e46dcb66829717c50176005813d04120e3c07c85a303c6481402e879f2d865c54a7d953728c2429cb6886910d0a55440fd80d90cae017c186800280bb51c4083813d301e227c40a805d0e4a0b3414f8be080bb0a7c691400b84120e3c2c280f909a2002c39b81b10b56227c8db805d2d9a089439290df2f0225ea112d5271212342a02ec4d10b520174392972680bb13442c285ab113e46dcb6680f9053e3522005c2090b0a03e4a389205020e02a41128639052e002cb6197151725002e26885850b56227c43d889d236206c4a38810702ba09e41c28725239e042417a83d1121206940d1805d001509e614b829f176109c6319827884d70cb474c4269852e2f32005c0bf0182002a084c72509e20424ade4267852e2f5211bc725065a12ba113c0c51b6508962c384c3079e0f9c42e887b0eb90826113889d041208940d8980f004631442ad8c4a844f082411281b1236257fc627422583620824112980f0b6612fc2688dab0ab6364a112c1b1041222748d895ff04370a5c5e5420983620a6c104821b0ab608947e8854f030d089607c8023185108260d8829b0436082441891b10af2603c63a4209ae7203e4104421b913a22a441c81b1236215e414d80f92e7230b210cd1b110620d92106c727296e4a942874209b01e30ba0f4c6e50b61077e0ef8c3505462dda0efc29d05dd074660d829b1975072ea698160837706ec7e841c7997605de1468c5082d35c6ca5b414d86a64b2a09cd2152d2903e60d880132cea0afc07c97eb04e104ce057819c826316242c28c8481f7178c63d40f980260a1ca5080fb00265474be180f881f7528407d411b85420a6c5c040fb85420a6c5c58637170503e6c06856480af44bc296914080775f2432b401380260afc34685a9007659ec13d80130d8613ca01dc01309e60afc34683b70d8500be2dc801307260afc3468231005e1a6c2799103007500be2dc801307260afc34682310b5200bc3d28ddd09e659ec01dc5f30d8500be118826b23ae1a8416e971080275284009802f0b720afc34682650da6006c01d86d901f2074493595d52a8620b4aa0402fa94200ba01dc0570b5e227c8db926b2baa5504aa1862105f611ac1c486d50efe336433885f50e1217242e288c70d8212849f980fb0a565294408402f823600bc02b82bf0d1a16bc44e91b1234e068c0d28797025e02f439f93fd2e16071c09880572aa600ea02bc5890b0a2d9a01dcb2d164a1804570402f80260afc34683972d6a00ec395818500ae4ff416a82df02c200bcb7c86c280af0e5c00996b5057e1a34395803b030a115c09c811b27fa0b7c02b83972d6a1c5c09582bf0d1a1cac01d818508ae04e401781330b0a12dc5924133880207dc2d482a92a82575405e812f0e7e159c320807a80af0e8c0e8805682575b0caa68b328237046c15f868d2b3a04ac2c485cb2fea5504aa195d5113e04bc05e873f236e59a4a5093fd2e16045c014813118723544390857e82575674b548013057e1a340958347072a52849fe81070d1204bc099858502d2008414a8c852d6a0b7c0a68c7e82d30d1cace8c4107020eac8ee86ab07f635d2099c3470b5e550c45087e101b605e2095c11b00260afc346839529424ff409585852f8635446da87732d6a00ec0e883a305621cac16f8057080d04ae9fe81172cd20afc34695412a86575409780bd0e7e5c2c014812b02630e8c0f986e88257178c6a7411ba8e6046c15f868d0b12244c1d0812b0bc630fa095c5890b5e22748d387970e82227c8db891307120acc36a871f0ce2469c8d8973b03461e643cb822d0262188466c8177104d046e00994732d865674aa68d7c80a346646d94013802604ac2dc867b0b5e227c8db811b00a21a9414e8af302662b9a095c0130036157c08dd473002616e407cc01b01431b0c3ac8045164d015e3a9925a807717342e78360805749ccbbd401388ba004c0b481cb112a0024133840d07c6433415f868d00561b0c1788ecd09fe09942d485a70076418c08d851d0a2643e422c85fb00520f6402981f3107a42d436781f103d2189405090f48077103401d83db107a1b3c02b8809074d015e178813720f203e4861831328120c3c0018f8f216a015c73340f9843205bc81196991f1d00ae27f82bf0056009c09583db20f2418c42180f9026e1ee20e5c54d05d105a62d4801304d251cc02c80130b52153427486db012619647c185b321b2227411491a72ff61b743cc40a1a7ca47cc0ef820922ba05a2017c5a10d5a0752009c5a90026159c15f868d01420e8c157852508ba089c05e85a90f5a5dd4b4c8f8f041a430c01790e30396083c10d90b5214e497c87f420d844a0832113c5a90f5a159c157852508ba408c01780e321c500be8878449087610bc0174219843208941138f8f089a43aa10cc1cb05e502862d480130f5a159c1ae90c3014202f4106822504323e3c3d890a6841b0084aa140a18b52004c3d6835d081a0abc29282bf0d1a408cb3493fd0d5a071c1fe90d701424574b9e40a1a18642d4141820d267247d48f88906802751cc00980598d86) (ReplayFast.packedGroup 6 0x2fda028d54d000a135414f8c75017e2e02010c10b01ae575c09b858509aa1fac3f0809117fd006e247801b2a9a36ca00dc021000a03ec13b801a8043006c0108051113a469c002815d01f600bc12983590b52159c33484db097e42ea010c005004236ec086980f11421f8418b8bd480430084028d80f0b6612fc6d54021800a00bc0ae9753056e22748d880132bfe36aa00dc02109e6006c02840218042016c6e384d50b6622748d3874523d636ca02dc5a90f5a4d12028cdc7053e3162010c01b1b8e5f0c028401b800a03ec2d487ad0f6a1312009c031074600bc0ae980f0a2e2272002c01b000a004c0108b1b0b12178c589402180425fd4010805b000a006cbb48b2c8043016c09584bf004200141158b22825707a4010c01b000a2cf434f80050036016c01883a1165a0084bab8af28043008400d8005006213cc012874f0412574a02dc48f00b6006c0028af3052e2b6a02dc0310746008400d80050462009410482790ffe16c2010c00500b6202400d800516e60084578892f00620994286405b804200140dd4021a33a06da00dc03100361c740108005002604ac418805b234e12fc2688151039615345a04151800a004c010803100361c74095805b097e20dc440980f16ad04ae14d973915bd016e018801b0e3a0084002801300b60a6c56f405b8bb6008200dc021000a006c0b080131fa205442c38b10804300140e6812b039a0084b8a80308043001459884cb0b0e006c0b08021002607341ce85a300621834357805b04aa00c20e6c1b7039a0014018871d15e2004c58c8ad9039e2024002801300621c740f185a9074e3e540b081d10a9a13a20e8c00516ca161421a41cd836e0014018871d03771f4c14c80d5000a2b42010c53300422cc20dbc01b02c2001417c4121a3f20184b8081f303ea003c92885ad12a9042608f834f27de067c2f94021a4d20882002c2a905d2001408485870b0a162498980211ad635ccaf48d4d02425f740dd8cfe82430ba498981090b0e1a8c1d34021821200841508120826334b406a8d26824300c400295270212161c1cc82f32fae0b7423480ad019219e2084c15105d1032611883a30a8e0614030c2310746151c8fc81f500c2071412d405b8d32032411896c0807b330435a8cb8806300c402d803d0242073426485890bc60b7c57f403d86c20424279816126b646c444e87e9236e0014018805b122200f42e5935b2362227400287e9236e244401e80230a9a0aca01ecb132a7a1752018c05b006200f4090813109e6058400d96c32a9a32e414d8c18826304c413e96c3047d04c629281cd2d520ad2090c1cd000a0484af484f31fa2184c65b403d873a1de402d84ff00621b4c9ad85fd01861fbc47e879903a204c429781e306c205840db854d0d2e5ad4069901b201a51c49dd9013007a17da0e8d35b0fde23f4189405b80b6074428485e319ba07343888ce483a30aec02dc2fb00621a5cb61885f0e2e0bfc111805b0b0a074202dc0050bc62bfc02d8cb884475b0c9ad822323622274c0782911b550bfe279966d020e0bfc33081cd1fa232ea17dc01b02c21984314403180620becaa68ce285f700c423b84f301aa199a018c36126b61fbc47e96650062088c17d91b1113a16cc2df854d0db50d8632a935a862714bc002412182420012186c3990286477a179c58905e62cf217fc585301e13b4285412d820204b217dc5851c11006e00d801d00090bcebd681212f8507a62c481e885df08c43a542e989e6001216fc6e50b950b762ce977e85ab01a40a942cba61251b40cb42b596063f4457c42b399a224446ed41b383665e7a157c7710cd65e52154d19d000908362c6820c84c34f3c13042638746098a14ec58d29cd09f60ae83b8836f006c31d4023836e008a13cc61b005906b60d69282841319ec01641bf839a3282017c15d005d04c615f86a682130afc29e40fb82ba16e207cc3a30955030624182ca817f161425e40998eea026204bc43b07d500e61b681be80170db42044005841257a40058005007204c464281b101f230bc1e58c74807300e4005800504121e7cb618c6b0b0e13ec3ad8c1a8073002c00281b11906035463a4005801608242c28005007206c4c07889f236e52dca93870a8073082407c81b12a4e554c6124005800a1614005820901f20e443cf96c3240a1d6ca9b94612da207ecb9481b12fd642d400195952a8100c60d897ea800b002c07c80050062324461a81b10e2100c6002800b00621c940d884d5301e00e445087c30c062e2a002c585001603ec018820928e2041c2d1838f0b0a002c39280052c7e025c0d885e3301e49acaa195d5113e1acc35880c10e8221ec084850f18d226241e940058b0a1c94a38810729c60584089920501f2078c2d480af00a606c426a980f24d6550caea889f0d661ac405f874110f61554084850f000a5362018c585001603e42f18c2c801703e4104800b04f209f40d887370062549c14e8589240608ac47295df19550a761c28ced2a5e360a018c385071e0e84a93978105fe360c5de8723006109f669f85890bc634c213cc2790412002c07c81e30f3e5b0cb8a821d0362429c81180c3039a073c5cb4279801609e414b8bfe84f3002c0d880d505322fc202fc0d51a61002e005855500be00240d8865e844b178c69b405f8b0a082407c805f0f3e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc07295272bd2524c0488d0b00b234fa048c02f01ca5234a338181012212940f64091805e0fdc64b95e929260244a2a4181805e524c07295e907ee5544a2187a12a4e4bd436381fd01a60ce2072c02f00be06041488597292617e41cc922f033203946894181805e017c14894931a3617e4a4983631a26467468788cd1a210546b5b877e8257001408181af030100be02f812b037e0014081828719ee52846748721238e160c9ff8cd72a1602a40d78cbf2a4e32bc18084232d2a038444396d5236e00ba095c00500be06cc09595e902a235fca6980c3060905460d9800501860c04b02412b8346054409541b3aa4e06c60029522834700140d181ad035e040a0d6c0052c95068e00282911a2d06060028dc5050e345a0a8c15102fb06bc0bbc005020505460028d07035e0ec2095c00500b23552085c0052c1903ee6d282c11b5d017e044805f021603eca46818b2571017e08585590256071c0b4805e8257017c8ce922f025636842c7824c8257017c2c6922f057e1de438c81808217042c15f812b00bd04ce002962882570014af487790a4a34ec39b95270eb20f1c09380df01d603bc82a900102663f5a093c005167d042e0028cbf00be0e1c39180350b1a36dc91796bc81f7054407d805f025657a4a46810702ee042c02f948d020e57a406c8c1b29a647b4093410b8216017a0bbc4cf19d5042e8ce95e9070e042c0bb8cd48257054407d805f0a4e48bc0958cba82a303ec0a895e900be05f4149810b051a320a0bed5e9070e4674149810b1bf205de391815b8b1e00d2085c10b2919054607d805f0a4e165c1cc922f0332041c14984cf1b7104ce03392ec8257165c1cc81990217041c06c40fb800a017c3bc80e881b313b4120408b8b16582202fc05f011306bc7e8405f800a017c1c795e90112022c06c8cf719da1e8c12f9461060232ca06cc05f0112022c06c80d3071e1e8ca30825f01f6042c21482ad034e08bc63e410b851a312207dc38f0f465184a4695e90a4a46743ac92b902fa02fc6b98d7d119a360a06cc0c3000a57a470f83012a4e3632045d5e9071e0afc29285a32d864814a38955d0f3e4bd4054811329f651840ed96352da219ac0ad808b0a4a1d6407d810b02821d3c05f907d018a0362085ccab194e014465440fb89de02fc60840d7800a599a045d471071e1e7ca3092052d864bd4b6881130a4a056c1c7879f28c214943ac85a32d864bd4b1a95e9018602fc146808a817f05043a79008811730f461f88cd1881022602f95e9011616848ce93c7020e022404880bf19f233b46118725087a2e7a05fc05f01160224048919d05260a3464840918b42035c9e34089800a017c045919d011238a414f8c8e811300142d093c7020e4674af4808919ea33a460f8725087a2e6a044c5a1278e044c083919d2bd202fc00280c30e8a1c943af94d310d615ac1d488f711f20fc443d87c305ea1da41e684110c8604f4044844f095a125c1468c788117017caf48091291a041c07d808b19da031c66d408b80be024407d948d020e57a40858e211bf6022c705410b8e4a538c171858b06822fba07dd48d01af044c08e87a107ee22cc04a4091800a017c0488e29052633da048c0052bd251c4083809119ae031c67440bf800a387414f8c808123001404882931c050246a388107018e00141498e1c80bf017c8ce8091017e129406b8cc2817f001402f919d2d7d02468ce852680bf017c05f8cc3012248bc06bc28d18b102fe1b19205015202fca60879d29f619ac06b8cb71976014465c40d781ae03e61468c4c81af05dc2c587f10ad902fe0029471020e36940638db680bf017c66182931b8d02466d48dbb0b161fc46d9405f86c651c4083805b052632dc0638cba80b7369c0638db880b3030c180405189da21b201ec0052c9900c60028dae805f117c3bd40058362001200ec5c30079006e14d8c3680270a7c6134005800a004c01880fb003a009400d802f2a9a0142009c0130062001407d801d004a1b4c00d802f04ca01642c4810b0bc6058461689e30a1a15342f54059803a006c002802f2a9a344413e8d36802755340098031000a03ec00e8025003600bc028c29b1859004e018800501f60074012801b005e004c2c485e31a6218046164013803a006c002802f002609f469f85850449004e00d8005005e057468d8d1328e25d4c2c280ff1226004c67d401d800a00bc00d8333003a16ca011c05f1a790076002802f003622748d895ff1a6a0a945d4401b80a2008c00280fb00360e9413b802f0b521ea400e40518036001419d837f075620dc440980f03660c6402c801b000a0cec1bf83ab10620e9401780fb02ba00c42d4801d00a248143d44059818a35d2028c35f01f1008e002801b074a00bc2d487ad074a00760ae87cc8037123c018800501f6007400d827d004a553463e8021852e2fe200ec005003a0084ace86bc8043008400d801d00a2001407d838f0062016caa6889d004615346ec40518ac2001200ec051000a016400e84d50b6622748d880d5035a0a7c61f40518062008400280fb003613542d9889d071e014402dd1a7236216840d281a30f321e5c05e812f0d5e1cfcb8584e10246021c0994051800a13542d988a10f8622748d3816106861d1493e86dd0edd0086002954d004213cc0288e09021a603c45087e1062e) (ReplayFast.packedGroup 6 0x26404440af8dea0852044c7010a8a022204ecbc117362ebc0ff8bfc81331bbc3328089a8760222030c439233a57a40304091800a00bc97a919d00260584a38855509d6062424c86592d261b347e5917301e24392044c0f50dbd018600283e909d6126432c90e722ea456c09e840f083a459cb868fcc80b7001467b8e052c9e385202cd5fd01a100be00981610aa600ba028cd93196a0b046c84049835e1c62017c0050026058402487a9005e5cac028854f1a760d5c8a640518a9e1cda017c005005e012407287a904620e6400981610746151c028806500b2153c69d914d1e9a0c240d7968e80b31cd434a96c080a30014017804901ca08c41cc83a3004a36946d78453096a0314a5486af0c3e0184b808281002e49442d681f512a90126002802f04620e64b0685ff0d325b02017c049035e008c8d9802e809300148ce80fb197d00de2c78994806b0014aba402fae720a440df4023800a15e4b158ce08027004c1ca802f029a006e002801b0026524c15f812b02064ffc0e081af035a369462a82430e4204e43c1401b800a006c0099493072a00bc29282310212040ca8580ad024e1d643d480df01de415c8da8fda80370a1c009c02f006a0124009801b233a016ca4681072bd20f0c0118037053e133c69e401b805e00d4009805b291a041caf483c30092006c0de8023006e0e2402887c90bce34b2028c4cf1a6100de2678c2e8047352414f8c36803700bc01a8013291a062c8f44013809200d4009802300a2467400d8559006d014601a8013233a008c252809c804700d4009919d0092008c9878d1b29a623dc8db94a50ab2344a011c049005e004c01a938b0a4a0d8ca389205094a344c0898d190e8a02bc3cb88f924221f0cb4a8cfb1746191c0e1814680270124011801305420a6c5bb403785ee0a6c61740138046012404c80490046309c68780ab006a004c1b1879d1a2653ec688866b00a1008e0178035002601242cb8399245e53040cc8107004606bc2928059006d008e68984cf1a35004e02480890122004c01186a9037a1e9c063402380920d8c13780228027024402480131a3102460448049006a165c0178399046248bc1308199020e0364011c1af09ca008c0988091105634d2048c09103d6347206ccd0f1a1a344c1e7858b0695031e0d790f0813b01240ef40999a36343c6888859184d02262ae803480930124af4802f006a016ca4681070786549c04483870e46036404c86bd054a2ef204cc2ad065a204c3e84089a9a623e440f87c30fa21af45e28d830c8e0d04392877080b75234089811d07421e841fb88b32a09012604480990092534c12688f90b1a207c3e88d510ab60c741d44049806a012404c87450a4a1d6402d80030b2e0e74a6084a50f3a58d406f905680b30e8c02c81108133022404c80350ab21c8c126858d0b2e02741348c50813300bc01a804907460264063922f04ce3162063c7450e3254441a08bd48133165c1ce8363298212943ce836b013254dc14494fa80931d1401a852500921d6406387790f4e1c8c8ca85590e6d031e0448049006a031c02dc05b1ab104ee1969510818f09ac1b18d510d7a1c94125855d1a95016e19682ad044e536a024c0350ab201243bc87a70e6e1c8c87c81af006a156402487790e6e1e9c38c805b02d236e204ec387073246740cc810701b2056c6d04049811200d42ac8049018e371c6dc92050e4a0272063c049018e0a7c62840c7809200d439280c7240a0276a3881132aba00bc292813b015e02740a3c3a32c66051c1ba82b9274a101209dc03528e2044c1ce8773005e0e8c2cb852506d658fc09d8547013e13f454140c78f4e1cdc02dd0f90496140a024c0350b2e00bc1cc8111246246740cc810700b60e640cc8049054a2f32024c107233a1c9402480c71b5101260f9801907460e6411885470c3e4674b3b840504fe02f48f980490e7224f45e587bd1791027619382e2806b001401a81811a0e1d240a8802f013a0e3caf49715259634ec0d1c3272a2102760028d0702821d2468b972b035e02720c0c005006a549c68b81af000a00d44e68d3282a300d40028d45054a2eba01ac005005e149401a838f2bd2068c0c09715259634ec39b8759024e0c9c0dd8151038e5e040d981cf2221071e0028035005e0604b8a95e907421cdc69d852503460e3c3ac81270eb60f1c21c8617097106ee0028525024e52ec6c64151800a0e1c5e0815117f906ce0028387188a32040a8c7270b1a05420c0c0050366068c01a95e90a4a0f1c0c08005037635fc5fe83411d3106ee14b8237043d06ce0d1802f006a0e3c1d08231087237743e398c703660dea0dbc01924e659aa0d9c2310f4a124ca3841a3aa4e00d20c0c005170e3204392834105c501660f9968e806b02240028059070e1c8c01a858d1b6e156c6cc83a907e636ba072c7af007901260f08049023a079a048c0c50f79016602c8089000a0e743a291971b6e1c94a88805f86822f4202cc00501123712017c05f005e524c02c80e52bd2523464e81070122133c6514091805e524c02f805901ca57a464e952d1926024418040e580be00bca498059192a06bc3a2886b0123031464d4059805e017c0728059291a041caf494930122534c26788fd1a061fbc06181a68123523408395e9071e524ca3087a3099e0a4c69e405980be)) (q (ReplayFast.packedGroup 6 0x3fda0c0c6df030210742078fbe83033eec20b915082e71734be5412f825e35c4189802d2b3a0c4c098412f862e369c1cf91a5062e369c189802d030205cc0978137026a37fc6b885a5073e0c6470385950f420fdca9586090a96125439c83c10be21c3438785491e820c9218cc313005a05cc18b8da7030204dc6ff808d291a041c1a181a90632373cb4187df236e152ca5b8df886330c4c0168181026e15446ff4173811a0c5c6d38313005a06041a1948d020e06a40b9807f17d90c5e1508bec86270604189949301190c4e0c083070302154c0c08da7062635c4a968e071bfe5234af48107099e37e2189cdff0fa2208444696952bd237e2183c3a502550be61a182f8860b19143238bdc86071d142b442f98e8a12ca161c6552b0d09c61a992b8840f081c88d82712615081ea3882f90bca081c161832082df0e3cbc095e9213a035c39b82bd214505b61e2816f02da3dc20b7c16f20b64162180c1a923590bfe3d1949085f72ee41808be685cb0ddc0cf82e481af5b0c3cf82fb01ae07a414681e681af0a3c06b42fb871e168c3c7948d28ca011cbf288b285f30c0c8ae42df85260b7a17bc297036d0bd614781e685e7010401f880c85b70b6c16542df851a07ea15dc29f056d05f60dd817b065605a20a5c7a90e6e0af487c405f80be052c0be82ba8297017c16f814b067a08bc174d2d502ed052e0578327010d017e16f83270496017c0f0833504d2021e1588013023e0e54839950b245e471c1438161010e5e642b985710296050c2a4806d031d0b8e1c4842c85bf0d1c1a1822b035205da16ec6050c161c1a002c005077900b6002802c8427001410942c5800a188a15ec0051a750aee002972a85730014a6b42b7800a2bba15ac005183d0ace0028b048553001467b4289800a37c213ec005195d09e60028d0684ef00146b7426b800a358a134c0051aa9099e0028d8c84c300145b14255800a36da127c00519d109360028dbc8497001459c4243800a3712120c0051b4908fe0028d98846f00146e14235800a30ca119c0051a5508be0028b168457001468b4227800a351a112c0051651088e0028b6e844300145b8421f800a2d1210ac005188908260028c8e83ff001463c41fd800a31ba0fdc005191907b60028ad683d700145d741e9800a2e6a0f3c005170d078e0028bc083c300145e841df800a302a0edc00517f907460028bea839b001460441c7800a2f7a0e1c00509ad07060028e14837b001470941bb800a35e20dbc00517e906ce0028cd6835b001467741a3800a33d20c9c00519c106260028cbe83030014701417f800a362a0bdc00516b505a60028d3282b700146f44151800a375a0a6c0051b9905260028d20828f00146664139800a318a046cd35000a02340a48b19028e3514aff87eb0fc2053409c948d020e02541938178829b052458c807f176102360a48b19028e0234b548d42811b04e40028149028e3514a33948d0f42011c0028d49163235142a585511a7a15bc39b8d23011a1c840408f8a829305240098d42829300142a98d44828f00146a281a91632051c2a98d42828f06a40098b188277004c0b041399a320a845d8406980ee01a42274131800a06a4016412b8b2e471c07440d18eea1ddc0684127860e3fa208ec945048a091c7f741038b2e57ca07dc07327b903a605780b78026154c0b0408f811e1f2a057c0610026058405780e9020603ec2a7800508aa1cdc69d80b68227044c85f4103831251c2074c01302c203a407d8102822703d489f40fb8f5203a6057824f06c6017407495372aa2195a074c0af01d2217c37a87ac81d302bc02e83632aa2093c32b40af802605842a7800501d202bc03087371a7603eca0380b7a22602dc87c40fb815e03a407d4111813e02ea084c00518aa5bfc6e241038a9e03ee0028d3b0e6e43e40778fd881d302bc3d440b7835e02da057d471031602ba06cc13d01b102be02e94712aba01840f180af02f6017cb3780e8815f004c0b0806128e2044c02e836304de55740f192050b461dcc0bf805f01f63eac2a0943b013e00a403c8f9306425e0c057800281f7001409e930b17bd0176009805c81d3031c05b907a81b3001469097691ac5031e0029644816f001462a97731a2d019600296fc80bf0014032805f1a2d018601780611bba47a4a938399074208c421c801302c2154c2aa818b00aa51c43d2837b016e06dc15e40b78ba2176405b4061802605842a98060813b02746008723175502763908725176502461cc82c502860962044c00501d1018600280890e7e00bc21c801302c257a42aa806125ea549c69d95310cb607849e581a3000a549c3b28bc102762eba030c0050026058401795e90aaa024439b8d3b00c1023e07780df1ec50226002802f2bd2024469d87370872467400981610732155403095270112034c2718233028a00a408984f9251206642b881fb011e152495d809c815f0014b754089800a00bc04895e90e6e34ec00981610aaa0184a93919d073200640a480d309c64a2404c8089031606642b985710aee152403c8401013a4cd436880af038a08d41d682150e0d027604e893d2b925c8c380409d800a0272057d335057a1bf2044c4392bd246742aa83e90732480404a837106e602bc04440998292062403681990ae6481a044d2890aaa063cbdb8193027a) (q (ReplayFast.packedGroup 6 0xe6402a966519a208de1d0823123d24914b47830d05b20184a8b41f983de36443398d9c808b07bc022823706ce519405481f91b22367429d8d9283f3165c11b836703320dc402283a1027a02540fc90f10416096c9d786e321d507e636985ef03f108de3ec821d83de0a945e34045827a1b4c0f780451b22133427290e2808b4d14a9b839d076a02541cf823b03a65ca4022420b866619cc33a8c5a84071e7426e94f683df0a6c1598203049607bc69282a71bd601541058cd1004a09ec12481d28417092ca61820383de080c1508ba48407080c1d2802f046d07be10183a50256092c09e81ef0bc220c48d8820b027a07bc46f813d0bc220c48d88203043a08e20f7c2a7168e00b401281ee843b0e942be821c8497092c101837f07021dcc153826704920a440e982bf29820aca15fcc65011a09ec667424b854e04f415f824b168e0d1c1d588350fc22f84b6996a2857f080ca60829b05670a845be4273a36209ae09e95fe84cf0a9c10184a5233a476a12ac745030d093e06a8dda84970c1c1014249827a080c1d2959d025600b2101c13d04260e940bb80e9043e178441891b1040508de09e82bf042604f41c18237075620c4bd191b1027a0e941168239834a03146e94237868e0d1456641ef85222bea0b6c1b50059059e19b94bc81b307bc06c816d08ba57a4016854b027a5aa4004816729820f046f19665199507be06c845d027a07bc0e9959d0ab200b20f7c1ef08ba0994148805083df07bc65a82a1172107be0b6805503de08dc686827b189508de02a82a1174a09ec5be41ef81b205b409e822d10625ce462580d9027a08b402a845d025600b4418973904622f1c1cc83410e7a07ba116d1a70447534c10ec54b030d03660b6813d0272084c15f821d047e5ce406c8291106248f40a3421d827a084c10e815b0b1e480c47291b1234e0694b158799017a1a4c0a3421d8b3608660438207854a071a0b6c16d03f70a5c0e3416d840e1fa4419845d02da07ec10c416d8bce05b2103c23d08ba46dc93d8207236220c410c8223027a117410e815109c64bc4b174223840e1fbc47e94d302d9086611e815b0b3a04f4a508d252e7236741c79467291a57a4b1f8107005a027c1a197871bca169427a846e840f081c8db927b027a082eaff8dda840f04f422e81fb040757fc0a841fb827a0d8c01695d702db152c0b04167827a5aa46304163878a05b40b3816283d304dc09a8bbe805f524c01741d3827a074c6a5826b03d246746ad81fb1aca0f0c6ae8ca50d7e2a2a0f4cc3b03d235940fdc0d51ab907a60e98d4b04d60f0ca9a41d383f607a40e941fb8406359c0f483a51ab607ec2c783832f460eac6af8833294246dc9018cfc83d30e940da81e9163d080e135829b187653041538d6483f7239c0f4c12b04d5074e6ae8911194a03546b2829b004a30ea0decb2f2b3a352a0d6c45b0cc608e20d1c7591ac2000a0c7c20b03a609243fb88c10bd902be057818f056606a43bc808901a604cc0a29022815f062405782b306fa06ac41891b102660692057c2bf015d063eaf49527049e4b7c13e4145835205dc0df8193034a1fa48d891b7106217840c4879f05525aa490194b7035a163c12781b3028a12ec2a68146828b07a403f81a902ee06fc0d291b1106217840c496cb0a3d045610181e8813303bc07a8fc6805310e4af4838d00c2004c143811f2a160d4c0b080ad022a0514014818f0a62026206bc087034606f406b802d2d86092c14d919d056d035e04381bd050e018414380e90f3e1d6c06b8094839b07341468215065a08d20e6c27d065a06fa0dec1df034608840de81cd06a65c4414782a8839b068c110806103be0a5c10441bd83be0a8412140c782ee03a2052c0a506f5019606380648347021c0de81a303525c540bb96c3039a5a143a381bf0f3605a20e6c27704fa58ac3f687c52eb206ea0dec1cd037a09a40ae92d502ee09e419d8766837b05740de92d5039a09a40bb82790bc220c48d88579037507360ae92d52b3906f6043879f0347099c0d4959c82ff209c116881a810f068c971808702fe567411141a3834606f41a981cd00c207ea0dec32501c9068e10381a3037a086481682368433021c0bf81af02ee069410c808c837b03140de4207851e0732043c27325c6021c12a80e8810f09cc9718207010d09ce0bb808d04aa08dc23681bc84ab09cc1c8839f075e081e085835104460224971803d039a51c40838255040e07ea139c7a528f507ee14b81fa84ab1e843cf81cd0f421e7cace817f073e1c5c0bb808d037a57fc06289110fd246b40d188150d5e0b3417781fa840f1e843cf807f02ee0d241c8815d0ee6217c3c4920d0332572412881072eda5aa40bf81610ec6081c1848473253109361ba82728037160c121859d0b42095412083610672006c054824d00be1c840f08555047e131c1e786492daa0fd21b0c59d049606a40bb814a86b31d1430743578ba260a21a7c34f06860d040f6434f83d60d24117434b8c8a54a219ec6350ea65be497c4339aa1603a20b5c16b02ca41720afcf6f02be3dda199cdd10cee319a197c32f067609e20a4c1490e46056a17ac28d05e90c9614380e8863b2d7435b8afe86330d1c38a42ed8dd2109a158c2ed05620d7218bc33f0f9a41940b58fb48303060436f86b91c990c4e895913b08ca) (ReplayFast.packedGroup 6 0x1e440e140af815e06fa149c08705be0a7c15a42518e8a05820e4c1c905420a9414b8c56846f08dc864821921a108de11b80132189093e150812b2f05092e23e845a823f047c074416d89b200b2000c24f04a2000425a824a800f09dc0bb8331070608cc391816d0756001c4198583102a0e64a4a891c82db01840b6428785422dfa139c2dd23e509c60aa802725f23e92135c083010207b2133c1a903d9096e39b8f8a84af0c140b78c048387095c0e18293171d095e0e18bd282af1d140ab4251881a0f62127c40d07bd092e20683f88027107c00940838106004a124c4c7002508fe25d8012847b134c009423b883a004a11cc41b002508de20c8012843f105c009421d882a004a10cc4130025084e20880128417103c00942078842004a0b7c6490025008e0d7802282d748fc0b74151882a05420afc16b02bd07ee118836a83f3057419f41a78922022a0a0c36d05c9028e05183dc8083165c9438041238904e6197813881c3467401640bf80de5482050c231071a0e841bd40998c961602040c08100250246016809109ba02645ae80c503f6028418a8160814300b404884d900aa137404c94670912325c5b9919d15e207ec2d281f905c62d9204cc02d233a0a9414f8ac2812300b4048919d0d9602842cb855100aa169404881fb0026031422584510b0214dc06a8747104a0262050c1fb02c21d3c178815501421d640a0908b291623f43f780e1034d024605f81fb05e202440b081550e9e05043ac908a8123081c016919d15e207ec2d2854b01222d941718b72840f02fc0fd82f1005a165c1e1846101a60da40b081550282401a05fc38f017e0da417f86f8817f07ec178802d0b2e081c00984bb16ba0f0c23080d302c205543ac80be840f07ec17894670aa205840aa80a10eb21d140a080f1017e5bc47ba41fb83f600b48ce8207054a2b0a103c29f03f707ec101cad9005a467414b8af083f700b48ce83c3059e2b841468af683f311f42cc41ef84e207bc1a99201072a542c08f81ef06a65dc20f7c177023e57cc04581af0035074e07797b681cf039cbe041cf84820a6c0fe41cb85365f3a0e1c2a10385071e0e38b7f05362f220e3c297054231320e1c2a5051e33020dec6450025068e09e827b067d06061f68bcc82eb119cb3c416fa4464e4c13f415b853e0a940f3415183860b1443780012b7102be05782a8829f0b741f7414d95c60fb462841478eb2051c2ba829b06b105267fc80ed2281039e07980e71fe9051e8a080f31f6504f609e8349068a0cd458e413d863243f2042c085002504e61128329045d03661898ff308c63fd2055c44f0302004a045c7790116035c369828702ee1dcc96a947101560e8433782d1239606a415d40ab82ee4bdc3bc829301ad022e143817728e64b52028c3cf002501161ca83e0805f1654101401380a2022c055802f002654b42a98008805f0144045813d008a00bc3d180d8805f01440458045005e467457280ab073e523409e838f0b420ecc8fb82db161e5dbc56640d9968e03545a04045808a04f42b08051011604f401785a10b4a1184048824f1bd5011601785a100a2022c09c846101b200bc8ce813d008a03540a38c64808b00bc8ce8c5d071203640224147827a0354aff8ddf0b8e1fa2022cdd317b201146ec4139827a158206cc08b027a152c2b040ab83a600bc028808b027a068c2d280910a96154ca468107233a05d45a18ae505c62d22048c7a10ed6129a045c219005e071c0458025052e04e2045c051027a084c0e3834102ee0244030808b02dd024601781c7043e01fc049813d02ee084c2d0919d05963de4045c1cf027101460f78d9304d61fbc47e81cb03de00bc02881ef047e022c2a58d94811700bc0f7823f053e366c2528d9d1b265b3413988e480a34674625402f827a07bc0488d91005e364c0f782c1196900be048805103de04ac0178d9b1b22364c0458c4b298236742c795ff0fd246dc0f78d9d240601540de827b1a19022e0f780911b2601440178d9b1b22165c05595ff0fd22174b058d9d0f3a0e7490e80d90cd6022c6ca4091828e0e3c028809105fe034c3d18650828f0144048838f05fe034c3d18e4f198d0246028838f0b2e00bc6e78091047a58fcb1a828d199e0e84aad8c150d5e460c6f54091805e373c028948d18ca024466783a1078208c48f48deb0b1e015416c87ab1a4502460178dcf2c561fb43e297591bb101460f7823f00a2051c1d0813d029a084c048858f029204e411887aa829305dc33e80ab0b1e1de40a4878311da2184b048150812307bc11f802f010e056c97a81fb027101460178087029a0144146813880a307bc11f813d04264bd40ad858f029d01161a48fd4805f081c10e9467291a011c09e838f005e014402a86d3008a0e840fc80d904161cdc2e990ed0d52094412b91e900c24914b4795170121082e028802f043a01140fc820b027a165c36991c7005a2f8c32c834b012601fc7c2420b8742523402a858f041649ec3bd872101b2347c2808c5e8417163ca3380a911da218423a82a517b107e609e80d51b91011614982a5172100be09e81ef008a1e8445580450f4207bc6c8802f237d014609e81f9008a1e840f78d910cee312c028802f805e01540f781bd01b21a2a0fcc66b00aa082c1cc81f9291a04f411c86732cca08dc6624239827a)))) (q (q (ReplayFast.packedGroup 6 0xa2201ac1690b7a08ca00dc4df09b6001c06d801b00ca0e8c1cc82310241006e0728029005a034c0999023028a0a4401a400789b600a401681a909be006c1d286d301ae136c01b8007039d00de00d84df0da6035c1c18177005204e401b8169075620c48d88578806f137c0bb8029003604e4369803701ad006e26f81770da6035c06d84db095a006c084810f037609dc229812704fa0454a3b8214824f137c08781bb09b609dc25680ca821f006c26f81770da6035c06d84db021e05a411980c52bfe1fa43f6885d0f8a582c2548235022a1afc0df411587420bba087c4df09b6036c36980d7003604240938029005a0cac1568387026a57fc0d087e90fd6205442e881f0592043c17e81e5040a04540f3412789b6137c014802d06560ab436980d7070e042400d8177051203d40c9858f074205fcb6e410989be05dc08484df0da6035c39182788213136c014959d0059006e26f817704561b4c06b87230052136c0168269065609042c7877900360424a6e8399292903d60dd816902fa0ab41c381a081b71abc26d84df095a036c014802d0352049c14781b301ea064a06dc0db0de61d6a093c1d101ea06da089c1eb052e08d207ac45301e9043e14b81b72c16074206dc6f30dda136c26f80da81eb0314a5995fe81b71abc014802d01b606d407a40db82ee53ec02f86af01b6089c121837f0d01036e06d80f5805200b401880eb818a0c02072c02925a9037e01482e881b70e0c8ee405181b6026c02840db813600bc0e4806501b60a5c06f8c5101ca13742c681a906921c8462780c52bfe0c043f487eb0d5e46dc3e182af0ef5039606d82970136037c6288065005e071c627858d00fe06a406295ff096a1fa43f5851f236e1f840549203184e5a8c083828a81bf019404d80db052e313c0d495ff0fde23f411140db8352026c03296a9030e036c2a58bcc81b706a404d802f16f60e24a5288e523621eda04dc02f00ca0a6c15081af01362b0c1a384332f4620c41168b82813704ac032402f83920194017829b05422e2c04d812b1585026e3ce81af02ba5aa40c38551012602047c7402f83920194bcb806f005e01440ae809b052e316462885950f3a069c1af947f2a6e53ec3968729030a060c0fa87650c5e098a04dc15d07462f345ea879d034e0d7c252839d2a6e53ec3968729030a060c0fa82830502098c1ba824d067a1d4c01392eb2fed0146032809b052e014204dc0db00c900be032802f01360a5c06dc12b15c5026e017806500a304ac565402f89fe0724032815d0352026c5ea85950f3a06040c38551012602040178bc9021e014204dc1a902ba13fc0e48065052e01fc62c814d030e154404984a504de01440e3406f8136031c06f806f09b200b40d480c706ba037c04d806f018e137c06d818d027a404206dc0c706ba036c04d80df00de137c0e181c90462031c26c802d03ae49ccb52969903de111c2a8906f1efa1b140f440db8136037c03784df0386072411880c72eea49ccb5296990732533c0a184d9005a058c2ab856e80df031c96a80f501b6031c15c80eb2d323df4072807100de42a4837820f03da04d40f140e581b6031c15c817701d65a640938f7d0362019411880df01360394016807f05c207840f181eb03b60a9c086829d01ad0396ba184db01c903ae03280c7057200341cc80b32d72049a06dc0c725aa03d406382b901be026c80880db08923df206fc0c701d60ae406f92d501ea404407190ba81bf051c0638113084a037a0a3c0c701d60ba41aa4113818e03ac15c97752d32039cb2d80f481d7031c0758149028e5acc0894147818e0d7407580670292061c063813d028d05262a8809a81d7026c2a880c706ba03aa08dc14905420a9459d40eb81d6061c063813d023505263998ad881bf04f407580df2175051e3ac8745207a038c8a0411b8eb21d148a04113818e04f41ae81870eb21d140a440f5805205dc1aa40eb805203cc07a813d1ef9026e014835d013501460288f7e813700a404d802d010207bc0e981a91ef9026e04d919d00c9037e07780f51f5902fe85d80f31ef9026e014835d013607240f781d30172049c07780eb1ea9026e0e984dd01be026c03981ef00520d7496980e68137092c0e984dd0b2607bc014809b0d0e1a5c1ae814701ce122c055831129ed026e014835d0496074c26e80df03de039c04d81470b4a02d4252854b017e1c0405588f5235e3e7408982bb023606bc11f90ba85772f343908bd4817f5f143d980cf268602fa125c1d309ba07bc014835d0172039a0f7c0290279074e014809281bf074cbdb80df01ea3d7a0e9c07d03a5073632c811e831b073415382a1031907360628bcb054a36c20c6c0c517ed017606a81fe8053017406380b70052056c06380b7039a092c07a80ef00521b4c06b8779031a07bc01482f5015d06361c795e907424b2c8f3818d03160af439b8fc527c6138a125d527018d073606380b7005207340adc15b010d073606395270276153c05b80c7049605dc36980d70ef21cdc15e8029217e40b40e6424b8da602dc06b87790276153c0bb818d049e020c0f581e325be076a11bc09f0495047e11b811e84b703cc3e7424f857a096a08fcf7f1f0a084c7c040c7818e04ac08f824e818f04ac06342b387361e14b60424f849e03a48e3947100350aa638987548387) (q (ReplayFast.packedGroup 6 0x1842a8805e80c300042d2863d0c7e152202fd35f00aa041200ac01500a7008c037403d810204dc7b9403980020e64a6a401580020e642cb8015033100d614080fb04fd00c69188000802b000400a80b32461005600080e900460d7c00083990b2e066c05682310746151c074828104fe0054190831b06ee04142a593a4804700041cc8231291a0e841e191e9233a305401180312e8247cc8e68742806300041e18399074230548ce8231004619b4a3380b3015a47a40748091291a45740f983092a2a048c017809d035200e2017ceb11d91008e00091e901d20d6a000c1a1000200a4090803d0da600c400280af0046035c0d4891101e9008e01880010266034c1c793f70242008c179915d0352403c147826d00bd008e018838f27ee048400080d300ba0182000c03104ca068401792732eea00a4090803525a6014c033807300e2021c04582f1004606a4018805d000a093c7c08f7b1f063e2c27f859d0c564f1c0f88801100e20fc427851b1efe082c2fd8000811700c401e81a10052048402e86d301ae051c0d487231f15021e01881a1000a1cdc2ce946f278d00be01480310eb606841c792cb005e03341ad402f824200f4018875b03420e3c0d4802f2f6e0bcc8ae82830d5e1bbc38d805f81d606da018c08b007a00c406380e501be048402f835f03265b242a68087030d022e06380e501be017c01e835f0326001c05f4089832e06641cc8158810f0b5403ec13720dd00f601e807d0f5901860d48f6080bb0174030813b02420014004813700ba018409d812100fe001400481a103d60be40ef407d800a1e92030c05d00c203bc0bb4061810e017400280892bd215340408221045e1c8c030854d010200b42ce807d04b6203c28c80b9016a0adca44817b047e031473b8f95207e091410c904720861204a1d4089810e017403e8005057a1cdc047408780ba001405e81a1010e02242aa808b00ba00140d0834f00fe088411782610b1a08a40bf408b83d6077c13381db296e5924472408980ba00a4135408780ba57a42a6826a80c300bc274405d80ba02dc048405d8102154402e800500121d643a280ef00050176040807f28ce52340238005071e0e7c2ab855100120ebc0ae834d0e6e027497981a9026e41d2011c03702b600dc9a74005871e00143bc83b5073e008c01e86d301ad008e00280b7071e0b1a002c00500ba0184118877301421e8413280230d420e843cf9471240a480407f814309ce0424095967700e618b40c540618f421e7c0ad405d81a600163d0879f010e001413283a1004604e40308089053e0172044d2e12afe3a3a030c29f011100163d0879f01160014149806101c100163668087000a04cc0d4901c806f001c01784dd006e00b404081a90f4612b41c79467291a0f0c95c83b50152041c193839f0a3e06a406180c52eda32a201bc0b7005f00a40878177006e5b0c003811301ee1fa446b95ff038257fc0db834f005d044e0878177006e5b0c0b480c5235a244435780af022a044a07bc10f006e5b0c00384ad01ee08840e08081018a57fc1a1851f0fd602a43f081b102f103de8db80f706ea06ca07bc037021e580c0dd91b7000e12b407b41bb800e09aa0d9c00704d6043c00384ad036603de1c38177069e06ec06295ff0fda1fac3ea87c301ee00bc0f382472eb900be391802e83770bdc0ff41b386f2043c0bb80372d860284057828f122206da0d8c107071e591a087c03703524674014810e829708c436b827e821744dc085912c81d3524c0304089805a0adc350869b011100c606f80e925aa052c0d894712eaa06cc0118911006106c607481b0829703a496a814b01d251c4baa81b30522008a0d9c39d0b461a5c89841b1a5aa052a052c5910aae146c28885192f7102660528098834f0684a498130834300a40d0813102ed06860bb93ff233a056c96a947329421b4c06b81a9056e098417182248327024c1358f7c831b0d7c0a4418b900a02aa07cc1cb01f105f611e817c830306048634189a24e44bc10c8fac83075b4440741819f060864867417f8e461e520bec249025d05d67bf821f218905be1438c4c829b0ac41af4145828a3ed48a1821f040e44dc2159144829305340a4823b04723eba0a6d1271f5a004c89c41499f52081c89441459f6a44b411d9142826b1d641818002814b02942c040d9862605d406c410b84323ed2017c16f0ee1008e3bc94fb0046042c3cf802e8217042c09a8023010e05240a2829903da06a406a81b68293051404382b700bb06a402e4147845e06a413c959d045d05161d08139a402062ca384135804653ec14982b50f3e0a6c0c4402390be0e742d1808b0ef2018409a86d32562035c02f92d5240a02b409c81bf03120dfc1d588312362008a09cc9690c22032209ac0870116018409a92f701aa064a09ac23129f6217c04582b2825748e4084412781220486070810f856e0a5c0f6410584620e8c13d810482130e84118838d25c25c04bba91df04b243fca6540db81260732032c4790a29016e1b3936c80b3126c24e903a806f001c2714035a6e6203200dc1c500b1001e00380db09b6137c014802d00360e7c91081a9006a05dc0898037052e08240ff81fd2bfe1f9cbaf403783ce077c0e88859036d00d60bb84ad022a4bd4057813300b606943f491b7006a480c2b5858f092e) (ReplayFast.packedGroup 6 0x48141b383952eaa1cdc0678073021e008c27b804d00f61bb4142407b850a1bc430a818480e7006c01e8029017e0e54baa80cf06ce00c403381ac80ab014c057802f00ce001c0149241019a175c0ec823701fd006e029802f0062001c0148019001a006c994807312be01542b191c5019a14d420088a500f5015605685e8803700f401b803100aa005c033801b0af649c422d953b0bae01ee057805f000e04b437f401b801a006400b8053015e00bc03380070052043c28980230ac6471429f84f72c6e01ecaf881f7030a006a02ac00d00a602bc02f802f007a012c01b803100ce001c014805503f6008c1ca85f306ba04f40854055802e015402980af007a00c4033800701420e8c05140a188b6175c2ef857b00aa475401487570a92158c05183672c7e04a400a403d80a602bc017803d006e00a4033802d0142065c0758017003e027c2c080e506be058a072c53902a500f6bba800f0062019c01480af00a600f4072931d0a720e8c0d6810e81cb00dc0148067005a058c01480eb06bd00f601480070079012e033800701ca00bc0578fd3009500de00381d2806300dc0148067005a06a40038081095a00c407c83990262147c05480be8263031c014802d03521b4c061878104be26e4669858f026220c441991a7236e1e643cb967d0bba5d92098c781070604c41d540f9806200dc065c0cb189e0a4460c40cb85360a3465c40318052019c01681a9000e020402484ad018a57fc28f91b1015220c401882910536466c05f83950bc2303a018c0370052019c01681a9000e020425680c50a3e02a40188607019603e204bc25d012d0476ace8d4e812f047404b4133aade560c3aa4131868e1e02097c49f2069048624d84a3206d044609b900482130d140ab40d981b2060206dc7590c6a1d54389831a80c712b402480db01ea12b404880db01d2018c0848d9e80c7024406d807500c637d4084c08b0491040e1e4805080c700a40168347035210cc031883081d3012403580f481b7058401493310059024606d80e9005200b4081800501220424b548e0e8213022c0be410584f60722081c4cd01d200a40be802d0352022cb548dee8203022c0b040e9896a03a206dc17d01b600a409840db81160024b548102814b06bc59940a18e9a02ec05b4091836a36c2043d08d0472423a041c109211101c60d781a91595015603880ce807f04ec01ec56300070284001803d0352049a01ec03d00be015404880810142024ca50835f07763ed201ec09100aa020401f803d0142024c05694a106be0eec082936b1f6501560568187007e00f405080910126020c02a94a10775020e0168643037a080c03394a1020901563b794ed11a900fe0568250800702840568091007e0154001808101061d1456a4055807a02840488093015a015201fc03d0142024404980ad007e000c02ad36b2622047a01fc03f015a021c02a8745077e002202ac0a1015a049c0488093007a196406d8f8528c604047b8403f8122028404994a106be0eec7be403d8122144428d803f0166015401e803f01220154059851b0097144404393710e9a16040258110807b00f41f28120807f00fc28d80d6807f0284097803f014904be097802f015e2142052c51b01420244049802d014a0c5a097c12f0a361464050966d281604e4097851b2cda502c28c80a1012204ca097c51b0a320284048924d025e04e61af8395029904be050809101260294097413381260bac097c3bb0289040609b825681b305d4105823b1f01025e06c816e811f0d7c0fc8188807f52841af4011802200fc020404f805e014c0578fd3009e146c2438479012e043c2e8812f0202023c27e412f809e04048e2412d8cb2012400b810f00ce116c2e78656825753c4924800d015a5f12091c02d0142023c242411380a602bc23c8113021e14d4921840300325ec2090c0870e9a4dc423f80ba823311ec0ec4113810e044a08ad3290295044e0578511021f1604017c36d005d0426843820b211904161dd818c820700a401640ff8d1e003c8e240fd818a030c66940e9898204ba01ec03d23b100060748000814b029400040418082000207bc22d000103d6a7b800081d7040c00040e58a52000206fc3c30001035ea468000819b3e2400040c7a982000205fd465000102e6a338000816f4a1c00040b58b4a0002059c5b7000102be2da8000815b152c00040a18ab20002048c5570001023e2a980008117154400040878b22000203ac79d000101ae3d1800080cf1374000406189b2000202fc5c10001014e2dd80008093165c000403d8b26000201cd39324460a0a017c001005e5284a498577033201540b680010b821dcc76680550892111c725816502e23ad478394b531364da47a7402f800200bc2ab8054805f000405b85770336066402392f300aa154426c8161005a04dc0d48e9c80471604289812c802b00042cb83990332000400a8039073208c402983a3248a1b8200ac00101d2008c1af805f00724be41cc96b9002a0ddc3b98373271e018418f80ad017202cc9af8253024600b475d953f009200ba01cd19d000203a401c856f004600540f9825306aa01ac03a805f030e00b42ab803c80bf00041cc859703320004074805f0a9615ba02fc00100be1b82030c23106f6067c928405f8002005407483990022006427c811901fa))) (q (ReplayFast.packedGroup 6 0xc0ca8031047e00a4049802d000e0164047400da4261602005c06f009a002c007800d0116488c91393dd04c5003e006800b009a00a403b83ff00f20ff401c806f0746036c176400d80160094024804d00520d741d1800d00f20ff40fd8034801b00a41ae835f072a0134005802501160e8c00f804e8017009402680290116002c008800d002e00641af83952d7200ac1ca80070c9a0124022960f001e06e401e802701a100ae014801906be0e54005804d0116004400b8049001a5ae496981d5000e1934aad81b901a209cc013c64f0155007e024802b004e054c97c830f04fe007c0ce823101750066026800b000e19340458011001a01040148011002e0064025804d002a0142025c3950ff24be41388141289d0106026800b000e1934045801706ae4d2c15480d100820e5413d96548083002c026808b000e19349a5953705521d541ab8017002200340148025005a00541dd81dd02661c0c383804125f609d42a3804b02b206441e2404b8882025a020c049009a00a4015815325f248d402d970880330b5c1764017830e00a4012802d0062001c1ae813d02aa1d6402a8003002e02f49ef804b0e8a0bec25a9140802f015c088849d2109004602683a300dd0036026808b00de07cc01280110016001c32680490052000c00682ed01b60d7c0fd83950a0d0036012800b001a00f4026808b00de07cc00c8017000e00a401582d500d2016c32780c9030500f6003814e8023013400580070c9a003401480252bb600441ae813d2c8600f4073823125d5004602481f303f60a02005c01101160094024804d000e00a4001804100160194013930500ce00543414067809207ec1ca80eb05ce17cc97c97e90a4224b4034400b804a013402481fb0062001c014835f034e0e540758125022e1cf40cd800b1d7e3b04975849d1cd9019602680410746009402481fb005201941dd8395284e57e49c785f280cb00a4012802d035201f40c34041830e00a4012802d06ba04f40aa804b00e201f2008c08b030e00a4012802d00920134b6482d5000607ec0208011011205640c880530016068c09b873d20dd0096026802500a1018e0268029064e4bec09e403d800e00a41ae813d007901860268029064e53bc09e404d80c201ac04a80070052049c074838f02c20ed402681370025018601480612f2e031c01880d3000e031480b823f011654940044061af2e06a4070404b86ba04f43ac807f009501660d380d880a7069c00a404f8746102c913816b06ea148a021c03117ed00f6018803d225e048489e403d80b204bc8994033806236c200dc029024d004e009908f0066423400d80610079004e019908d0036018475a8029015e004c844821300c6421a009c0290066423400d806108ba3ad4009850500da4ca432993b9212a58c4841800f008603347f1907f0232063c849401b8066423483c801b089203bc7bb401b8066006c84640338066421c027806500ce422410f8f770052014a033c065009e00cc095908680cb013c0199087211e081c10e8f7721124c9c19190970ec24262027c03300ca421a019c04f00660f34256823b01064c5c7bb404f809e1134019c07300661b9c8474033895a021c84783cd00ea1174045807b1eee02ac01980dd201603ec84a861907ae488c033407b80ea117484784ad010e00a421b908902a21274212900a80eb12b4043804f086e02440189089093a5bc4805404f809e3dda039c0ed1fc5019e10b908280cb110c21d8f77211a013e078907880273ddc2178013210e013c089812302be41e2027c42f009e004c8434063890e02fc05b839500ca030202bc52d00ae127481e40558e8a44d2029c44501250136185815480971d147d9403d800e196201dc105038500de2928134806300c4014802d024e2ccc1488aff004a00ea018c031000e00a401b80e9071e0ed41cf81550eb20c0c0b08137213100de01b8031000e012407a82c3030d00de0248007006203d40c38029035200da01dc29b15d100c6018806b005202940d48031807601d40358029006100ee056803b00ea00a402582910079012e0258075007600a45af83472b3a35f41d1804d0756477441886af236206945fc80bd24520a5463e404d80ea0dfc1c08d37079231f2025c03b015a01d4014838300965e8ca52804d064e11c4472971d0079012e01d80ad009633741c180ad00522d5c1a383ab1062469c8d8959d034a1e646ba80bd0d5e0e8c9148bf1052a31d2026c3832bc25292025c291007500f657f8ce50862337201dc06b000e00ec3138063233a032a01dc06b007652846d580751b661c840148b3302ce040c6a7403b80d600a45998075000e00ec01b8dac807736cc6888723068602b40458dab0e6e163408690df02fe08e4106403182c200c401bd6a9166500c6b548b5f07060424568401b89ca001e01880df0006006c029803d00620134023800724de027c0ea8014800f00f40268047003600a4003856300aa014c057805f005e012c01b8067004600eca7d86f700e500ee0188029007a0134023802f00a602bc011819100ce07ec2f9835d006200dc01e802f0036019c02981fb009a4b4c0238029015e008c00385632dca06442f9804b00aa19fc1b780a7034e05cc01d811e80e7069c08f404d803600a400385630062019c02981fb015e00bc01e804b017e) (q (ReplayFast.packedGroup 5 0x314a92810080070004062800501aa5a9c0208003004a0014001800101aa00f414b8018800700a400080d5008a03148d68003003a00bc00c803b1d0601fcbba96991c95000e00095ff236220c401480d5008a0d1c2199739007e001c3b98002800f0a8400080d5003d001600080c500ba02e4054851e800300040028013052e010a002c001053e0a945c040018052000402281a9000a017405c919d0152012c026800d00460042002c029000201140d4800500660e0c1a384310756013c00b4001805202c40028779054e002c0698039000200ac3c0801d20a5000600581a907320124002877900ba035c05c919d020e02a4025800d001e147c06180fd19365674b54858f06861c8ca648ca900120aac1cf8001000d003e8ce804b035200a4002877928e600dc018808b0011002e00287790462005400580d701720e848ce96bb022e0b4cafb80470809002e15382a517950016002802916be06a40108c7d001e4674ace9665009635f4672800d005d00160108005004e00b40058013054e313a005c773005e002c02982a70239002e019800b008100b6016803305220042016c0532cca0a9c65c402780a600a40168ae90e3a009c1b491ac804300840284053835200a405240518536086a010c0050041013e07b8830809b030c28f403b8ee600aa001c0030075012e0018090808f000cba740458006080a003c00701310076001801c8083000c35e403f8006023201ec00318ad00e600186cc806b000c09f8202806302040498f8f00be3e0a011c007009207ec06b80b9071e0e841d79701008e0b643328022805f09ec00a402b80061e9a013c0310639000600084b0804b0e9404d401f8006303200cc00317a5005e0188e08802700c463d40118062338a007c0311c2d00360178ec0801706acace4007801602d40068007073e002c1c780b3076900363a280b502c1002e05a813b0006002c05a8187001a5aa4005800d04061eec15180c515a100360d480c50149002e005969b034a06a408d400b816a0952003c007003604dc0b040078eb200a40aa8007211603cc07680e31eea3f84b789008800f00a40aa805f0025000e02680df009a001c0148049004a002c0498003001e08c400a95f1042200fc00881150a8600341b7837300c2100439e8657029100460268025001600a40498003001e08c41088053000e0362006c0b5022a14d41ea83730019000e1ca839d00620094005823f0052024c016800700060d7c1dd87371f5a44fc042809c801f009402497e70052002c0498025009a001c001803f032a02fc969800f26524aec92493110a8608048f2806306ba0522007c00b004a) (ReplayFast.packedGroup 0 0x148001035206bc00d80e1006900060008003047e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38538 : (runProg 6 (evenMask 217) (s38538,get4 s38538 0) p38538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7034,(R u1 Z3 1)⟩,⟨(R Z986 u84 84),Z4476,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,(R Z5401 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2549 113),Z5805,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3713,Z7330,(R u8 Z159 8)⟩,⟨(R Z1196 u88 88),(R Z4623 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1960,Z5489,Z1960,Z1960⟩,⟨Z2756,Z6164,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z441 65),Z3946,Z7498,(R u65 Z441 65)⟩,⟨(R Z1383 u31 31),Z4972,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2145,(R Z5590 u103 103),Z2145,Z2145⟩,⟨(R Z2889 u88 88),Z6520,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z599,Z4331,Z7815,Z599⟩,⟨(R u29 Z1502 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5689,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6784 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7080 u80 80),(R u65 Z29 65)⟩,⟨Z1004,(R Z4523 u103 103),Z1004,Z1004⟩,⟨Z1837,Z5427,Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z5848,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R Z7405 u80 80),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4660,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1993,Z5516,Z1993,Z1993⟩,⟨Z2780,Z6244,Z2780,Z2780⟩⟩,⟨⟨(R u78 Z498 78),Z4088,(R Z7631 u64 64),(R u78 Z498 78)⟩,⟨Z1410,Z4993,Z1410,Z1410⟩,⟨Z2182,Z5612,Z2182,Z2182⟩,⟨(R u60 Z2958 60),Z6592,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u31 31),Z4362,(R (R u15 (R Z745 u13 13) 15) u31 31),(R (R u15 (R Z745 u13 13) 15) u31 31)⟩,⟨(R u93 Z1581 93),(R Z5340 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5718,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3306,Z6812,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7136 u64 64),(R u65 Z63 65)⟩,⟨(R u24 Z1106 24),Z4547,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u108 Z1858 108),Z5447,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2626,Z6008,Z2626,Z2626⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3813,(R Z7442 u80 80),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1321,Z4716,Z1321,Z1321⟩,⟨(R u8 Z2040 8),Z5538,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2810,(R Z6320 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u15 Z531 15),(R Z4260 u84 84),Z7710,(R u15 Z531 15)⟩,⟨(R u60 Z1428 60),(R Z5013 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 Z2223 108),Z5638,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6684,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4394,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2478 108),Z5741,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3331,Z6857,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R Z7200 u80 80),(R u1 Z102 1)⟩,⟨Z1146,Z4584,Z1146,Z1146⟩,⟨Z1931,Z5467,Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z6084,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z362 8),Z3866,(R Z7466 u80 80),(R u8 Z362 8)⟩,⟨Z1350,Z4954,Z1350,Z1350⟩,⟨(R Z2077 u103 103),(R Z5561 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2852,(R Z6400 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z567,(R Z4291 u84 84),Z7770,Z567⟩,⟨(R u29 Z1469 29),Z5036,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 Z2291 108) u124 124),Z5666,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R u60 Z3054 60),Z6742,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z933 u84 84),Z4435,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,(R Z5378 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z5772,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,Z6930,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,Z7066,(R u1 Z16 1)⟩,⟨Z992,Z4491,Z992,Z992⟩,⟨Z1815,(R Z5408 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2553 113),(R Z5819 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z176,Z3719,(R Z7369 u64 64),Z176⟩,⟨Z1200,(R Z4631 u103 103),Z1200,Z1200⟩,⟨Z1966,Z5495,Z1966,Z1966⟩,⟨Z2764,Z6184,Z2764,Z2764⟩⟩,⟨⟨Z469,Z4064,Z7517,Z469⟩,⟨Z1391,Z4977,Z1391,Z1391⟩,⟨(R Z2158 u44 44),Z5594,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2895 49),Z6536,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4337 u103 103),Z7844,(R u108 Z606 108)⟩,⟨(R u29 Z1509 29),(R Z5323 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z5696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3198,(R Z6789 u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7087,(R u65 Z34 65)⟩,⟨(R u24 Z1008 24),Z4528,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u108 Z1846 108),Z5433,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2590 49),Z5864,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3764,(R Z7412 u80 80),Z247⟩,⟨(R u24 Z1223 24),Z4675,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2001 u47 47),(R Z5524 u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2784,Z6264,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z504 78),Z4099,Z7691,(R u78 Z504 78)⟩,⟨Z1414,Z4997,Z1414,Z1414⟩,⟨Z2204,Z5618,Z2204,Z2204⟩,⟨Z2978,Z6612,Z2978,Z2978⟩⟩,⟨⟨(R u15 (R u8 Z782 8) 15),Z4372,(R u15 (R u8 Z782 8) 15),(R u15 (R u8 Z782 8) 15)⟩,⟨(R u24 Z1623 24),(R (R Z5344 u84 84) u103 103),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2435,Z5723,Z2435,Z2435⟩,⟨(R (R Z3313 u124 124) u127 127),Z6829,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7148,(R u65 Z67 65)⟩,⟨Z1114,Z4556,Z1114,Z1114⟩,⟨(R u108 Z1862 108),Z5452,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u60 Z2648 60),Z6024,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u15 Z315 15),Z3821,(R Z7447 u80 80),(R u15 Z315 15)⟩,⟨Z1329,(R Z4940 u84 84),Z1329,Z1329⟩,⟨Z2044,Z5544,Z2044,Z2044⟩,⟨(R Z2835 u127 127),(R Z6340 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z547,(R Z4268 u84 84),Z7727,Z547⟩,⟨(R u60 Z1433 60),Z5019,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2241,Z5648,Z2241,Z2241⟩,⟨(R u60 Z3009 60),(R Z6700 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4404,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5364 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2500 49),(R Z5753 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3341,(R Z6862 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,Z7290,(R u65 Z116 65)⟩,⟨(R u24 Z1151 24),Z4595,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1941,(R Z5473 u103 103),Z1941,Z1941⟩,⟨Z2731,(R Z6100 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z366 8),Z3875,(R Z7477 u80 80),(R u8 Z366 8)⟩,⟨Z1356,(R Z4958 u103 103),Z1356,Z1356⟩,⟨(R (R Z2081 u72 72) u103 103),Z5567,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2867,Z6420,Z2867,Z2867⟩⟩,⟨⟨Z573,(R Z4296 u84 84),Z7789,Z573⟩,⟨(R u93 Z1485 93),Z5042,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R Z5672 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6748,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z957,Z4443,Z957,Z957⟩,⟨Z1760,(R Z5384 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z5781,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,(R Z6935 u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R Z7071 u80 80),(R u65 Z21 65)⟩,⟨(R u24 Z996 24),Z4506,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1821,Z5419,Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R Z5826 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3735,Z7390,(R Z191 u84 84)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z4643 u103 103),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1971,Z5504,Z1971,Z1971⟩,⟨Z2771,Z6212,Z2771,Z2771⟩⟩,⟨⟨Z483,Z4072,Z7564,Z483⟩,⟨Z1395,Z4982,Z1395,Z1395⟩,⟨(R u108 Z2164 108),(R Z5600 u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2933 113),Z6556,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z714 78),Z4344,Z7849,(R u78 Z714 78)⟩,⟨(R u93 Z1530 93),(R Z5330 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z5708,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,Z6793,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7094 u64 64),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4532,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z5437,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z5968,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z3771,(R Z7419 u80 80),Z283⟩,⟨(R u93 Z1281 93),Z4688,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z5528,Z2032,Z2032⟩,⟨(R u63 Z2789 63),Z6284,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4106,Z7699,(R u15 Z513 15)⟩,⟨(R u60 Z1420 60),Z5003,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5625 u103 103),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z2991,(R Z6628 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u15 (R u8 Z786 8) 15),Z4378,(R u15 (R u8 Z786 8) 15),(R u15 (R u8 Z786 8) 15)⟩,⟨(R Z1654 u88 88),(R Z5348 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2459 u47 47) u64 64),(R Z5728 u103 103),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3318,Z6836,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,Z7167,(R u65 Z71 65)⟩,⟨Z1131,Z4564,Z1131,Z1131⟩,⟨Z1871,Z5457,Z1871,Z1871⟩,⟨(R Z2675 u124 124),(R Z6044 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3830,(R Z7455 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1336,(R (R Z4944 u84 84) u103 103),Z1336,Z1336⟩,⟨(R u8 Z2048 8),Z5549,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6360,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4276 u84 84),Z7735,(R Z559 u79 79)⟩,⟨Z1445,Z5024,Z1445,Z1445⟩,⟨(R u108 Z2273 108),Z5656,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3041,Z6713,Z3041,Z3041⟩⟩,⟨⟨Z905,Z4415,Z905,Z905⟩,⟨Z1727,(R Z5368 u84 84),Z1727,Z1727⟩,⟨(R u113 Z2508 113),Z5759,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,Z6875,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R Z7299 u80 80),(R u65 Z126 65)⟩,⟨Z1167,Z4603,Z1167,Z1167⟩,⟨Z1946,Z5477,Z1946,Z1946⟩,⟨Z2743,Z6128,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z371 8),Z3879,(R (R Z7482 u64 64) u80 80),(R u8 Z371 8)⟩,⟨Z1360,Z4962,Z1360,Z1360⟩,⟨(R u45 Z2090 45),Z5573,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2872,Z6440,Z2872,Z2872⟩⟩,⟨⟨Z582,Z4314,Z7803,Z582⟩,⟨(R u93 Z1490 93),Z5049,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z5676,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6764 u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z962,Z4451,Z962,Z962⟩,⟨Z1765,(R (R Z5390 u84 84) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R Z5791 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,Z6951,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R Z7076 u80 80),(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),Z4518,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1828,(R Z5423 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z5838,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3741,(R Z7397 u64 64),(R Z218 u13 13)⟩,⟨(R u24 Z1214 24),Z4655,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1978,Z5512,Z1978,Z1978⟩,⟨Z2775,Z6228,Z2775,Z2775⟩⟩,⟨⟨(R u78 Z492 78),Z4080,(R Z7622 u64 64),(R u78 Z492 78)⟩,⟨Z1406,Z4987,Z1406,Z1406⟩,⟨(R u108 Z2176 108),Z5604,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2947 60),Z6572,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4352,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5334 u84 84),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2360 109),Z5712,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),Z6803,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7122,(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z4538,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5443,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z5988,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3794,(R Z7435 u80 80),(R u78 Z293 78)⟩,⟨(R u93 Z1293 93),Z4703,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2036,(R Z5534 u103 103),Z2036,Z2036⟩,⟨Z2797,(R Z6300 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z522,Z4116,Z7706,Z522⟩,⟨Z1424,Z5007,Z1424,Z1424⟩,⟨(R u108 Z2219 108),Z5632,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2996 u124 124),Z6668,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z796,(R Z4389 u103 103),Z796,Z796⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5354 u84 84),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2469,Z5734,Z2469,Z2469⟩,⟨Z3324,Z6840,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,(R Z7173 u80 80),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),Z4574,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),Z5462,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6064,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3860,(R Z7462 u80 80),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1345,(R Z4948 u84 84),Z1345,Z1345⟩,⟨Z2067,Z5555,Z2067,Z2067⟩,⟨(R u24 Z2844 24),Z6384,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4284 u84 84) u103 103),(R Z7747 u64 64),(R Z563 u79 79)⟩,⟨(R Z1462 u124 124),(R Z5030 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2281 108),Z5661,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6733 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z927,Z4428,Z927,Z927⟩,⟨Z1733,(R (R Z5374 u84 84) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2512 113),(R Z5764 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,(R Z6882 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R (R Z7306 u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1191,Z4608,Z1191,Z1191⟩,⟨Z1951,(R Z5483 u103 103),Z1951,Z1951⟩,⟨Z2751,Z6148,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R (R Z7487 u64 64) u80 80),(R u1 Z408 1)⟩,⟨Z1374,Z4968,Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z5582,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2880,Z6500,Z2880,Z2880⟩⟩,⟨⟨(R Z591 u44 44),Z4322,Z7808,(R Z591 u44 44)⟩,⟨(R u93 Z1497 93),(R Z5315 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R Z5682 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z6779 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z982,Z4463,Z982,Z982⟩,⟨Z1788,(R (R Z5395 u84 84) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2529 49),Z5798,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3493,Z6990,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R Z7053 u80 80),(R u1 Z6 1)⟩,⟨Z988,(R Z4484 u103 103),Z988,Z988⟩,⟨(R Z1812 u103 103),(R Z5403 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),Z5807,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3715,(R Z7331 u64 64),(R u8 Z160 8)⟩,⟨(R Z1197 u88 88),(R Z4624 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1961,Z5490,Z1961,Z1961⟩,⟨Z2757,(R Z6168 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),(R Z4058 u84 84),Z7499,(R u65 Z446 65)⟩,⟨Z1388,Z4973,Z1388,Z1388⟩,⟨Z2153,Z5591,Z2153,Z2153⟩,⟨(R Z2890 u88 88),Z6524,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u108 Z600 108),Z4332,(R Z7816 u64 64),(R u108 Z600 108)⟩,⟨(R u29 Z1504 29),(R Z5320 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z5691,Z2329,Z2329⟩,⟨(R Z3183 u61 61),(R Z6785 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R (R Z7081 u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z1005,(R Z4524 u103 103),Z1005,Z1005⟩,⟨(R Z1840 u44 44),Z5429,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2587 49),Z5853,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R Z7408 u80 80),(R u65 Z233 65)⟩,⟨(R u24 Z1219 24),Z4666,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1996,Z5519,Z1996,Z1996⟩,⟨Z2781,Z6252,Z2781,Z2781⟩⟩,⟨⟨Z501,(R Z4091 u103 103),(R Z7632 u64 64),Z501⟩,⟨Z1411,(R Z4994 u103 103),Z1411,Z1411⟩,⟨Z2187,Z5613,Z2187,Z2187⟩,⟨(R u60 Z2959 60),Z6596,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),Z4363,(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨(R u93 Z1590 93),(R Z5341 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5719,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3310,Z6815,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,Z7137,(R u65 Z64 65)⟩,⟨(R u24 Z1107 24),Z4548,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u108 Z1859 108),Z5448,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2628,Z6012,Z2628,Z2628⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3816,(R (R Z7443 u64 64) u80 80),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1322,(R Z4937 u84 84),Z1322,Z1322⟩,⟨Z2041,Z5540,Z2041,Z2041⟩,⟨Z2817,(R Z6328 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z536,(R Z4262 u84 84),(R Z7711 u64 64),Z536⟩,⟨(R u60 Z1429 60),Z5014,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2224 108),Z5639,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u60 Z3002 60),(R Z6688 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4395,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5359 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2485 u80 80),Z5743,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3333,Z6858,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,(R (R Z7201 u64 64) u80 80),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R Z4589 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,Z5468,Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z6088,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3868,(R (R Z7467 u64 64) u80 80),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1353,Z4955,Z1353,Z1353⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5562 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u24 Z2853 24),Z6408,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z568,(R Z4293 u84 84),Z7771,Z568⟩,⟨(R u29 Z1477 29),Z5037,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u108 Z2292 108) u124 124),Z5667,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨(R u60 Z3056 60),Z6745,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z934,(R Z4437 u103 103),Z934,Z934⟩,⟨Z1749,(R Z5380 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z5775,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3437,(R Z6931 u64 64),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R Z7067 u64 64),(R u1 Z18 1)⟩,⟨Z993,Z4492,Z993,Z993⟩,⟨(R Z1817 u103 103),(R Z5410 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),(R Z5821 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3721,Z7375,(R (R Z188 u72 72) u84 84)⟩,⟨(R u24 Z1202 24),(R Z4632 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1968,Z5497,Z1968,Z1968⟩,⟨Z2768,Z6192,Z2768,Z2768⟩⟩,⟨⟨Z473,Z4065,Z7535,Z473⟩,⟨Z1392,Z4979,Z1392,Z1392⟩,⟨(R Z2159 u44 44),Z5596,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2907 49),Z6540,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4339 u103 103),Z7846,(R u108 Z607 108)⟩,⟨(R u93 Z1527 93),(R Z5325 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z5698,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3205,(R Z6790 u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7089,Z35⟩,⟨Z1009,Z4529,Z1009,Z1009⟩,⟨Z1847,Z5434,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z5956,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3765,(R Z7413 u80 80),(R u8 Z263 8)⟩,⟨Z1254,Z4679,Z1254,Z1254⟩,⟨(R Z2003 u47 47),Z5525,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2785,Z6272,Z2785,Z2785⟩⟩,⟨⟨Z505,Z4103,Z7692,Z505⟩,⟨Z1416,Z4998,Z1416,Z1416⟩,⟨Z2205,Z5620,Z2205,Z2205⟩,⟨Z2979,Z6616,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z783 15),Z4374,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R (R Z1629 u31 31) u64 64),(R Z5345 u84 84),(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z5725 u103 103),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨(R Z3314 u127 127),Z6830,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7149,(R u65 Z68 65)⟩,⟨Z1120,(R Z4559 u103 103),Z1120,Z1120⟩,⟨Z1863,Z5454,Z1863,Z1863⟩,⟨Z2651,(R Z6028 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u15 Z320 15),Z3823,(R Z7451 u80 80),(R u15 Z320 15)⟩,⟨Z1330,(R Z4941 u84 84),Z1330,Z1330⟩,⟨(R u8 Z2045 8),Z5545,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2836 u103 103),(R Z6344 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z548,(R Z4270 u84 84),Z7730,Z548⟩,⟨Z1434,(R Z5021 u103 103),Z1434,Z1434⟩,⟨(R u108 Z2269 108),Z5653,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3011 63),Z6704,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4406,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5365 u84 84) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z5754,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,Z6870,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R Z7293 u80 80),(R u65 Z117 65)⟩,⟨(R u24 Z1154 24),Z4596,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1942,Z5474,Z1942,Z1942⟩,⟨Z2734,Z6108,Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z3876,(R (R Z7478 u64 64) u80 80),(R u24 (R u8 Z367 8) 24)⟩,⟨Z1357,Z4959,Z1357,Z1357⟩,⟨(R Z2082 u72 72),Z5568,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2868,Z6428,Z2868,Z2868⟩⟩,⟨⟨Z576,(R Z4306 u84 84),Z7792,Z576⟩,⟨(R u93 Z1486 93),Z5043,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z5673,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6749 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z958,Z4444,Z958,Z958⟩,⟨Z1761,(R Z5385 u84 84),Z1761,Z1761⟩,⟨Z2522,Z5784,Z2522,Z2522⟩,⟨Z3463,(R Z6938 u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R Z7072 u80 80),(R u65 Z22 65)⟩,⟨Z997,Z4507,Z997,Z997⟩,⟨Z1822,Z5420,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R Z5828 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3737,(R Z7391 u64 64),(R (R Z192 u72 72) u84 84)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z4644 u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1972,Z5509,Z1972,Z1972⟩,⟨Z2772,Z6216,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z486 78),Z4076,(R Z7565 u64 64),(R u78 Z486 78)⟩,⟨Z1396,(R Z4983 u103 103),Z1396,Z1396⟩,⟨(R u108 Z2166 108),Z5601,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2934 113),Z6560,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z715 78),Z4347,(R Z7851 u64 64),(R u78 Z715 78)⟩,⟨(R u93 Z1531 93),(R Z5331 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R Z5709 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,Z6795,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7106 u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4534,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,Z5438,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R Z5972 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3773,(R Z7421 u80 80),(R u78 Z290 78)⟩,⟨(R u93 Z1286 93),Z4694,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z5530,Z2033,Z2033⟩,⟨(R u63 Z2792 63),Z6288,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4107,Z7701,(R u15 Z517 15)⟩,⟨Z1421,(R Z5004 u103 103),Z1421,Z1421⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5627 u103 103),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z2993 u124 124),Z6656,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u15 Z787 15),Z4384,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R Z1655 u80 80),(R Z5350 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R Z5730 u103 103),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3319,Z6837,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R Z7169 u64 64),Z88⟩,⟨Z1138,Z4567,Z1138,Z1138⟩,⟨(R u45 Z1873 45),Z5458,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6048,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3854,(R Z7457 u80 80),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1341,(R Z4945 u84 84),Z1341,Z1341⟩,⟨(R u8 Z2049 8),(R Z5551 u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2840,Z6364,Z2840,Z2840⟩⟩,⟨⟨(R Z560 u79 79),(R Z4277 u84 84),(R Z7740 u64 64),(R Z560 u79 79)⟩,⟨Z1451,Z5025,Z1451,Z1451⟩,⟨(R u108 Z2275 108),Z5657,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3045,(R Z6716 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z906,Z4422,Z906,Z906⟩,⟨Z1729,(R Z5369 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2509 113),(R Z5761 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3366,Z6876,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R Z7301 u80 80),(R u65 Z127 65)⟩,⟨Z1186,Z4604,Z1186,Z1186⟩,⟨Z1947,Z5479,Z1947,Z1947⟩,⟨Z2748,Z6132,Z2748,Z2748⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3880,(R Z7484 u80 80),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1368,Z4964,Z1368,Z1368⟩,⟨Z2107,Z5575,Z2107,Z2107⟩,⟨Z2874,Z6444,Z2874,Z2874⟩⟩,⟨⟨Z586,Z4315,Z7804,Z586⟩,⟨(R u93 Z1492 93),Z5052,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z5678,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6768,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,Z4452,Z979,Z979⟩,⟨Z1770,(R (R Z5391 u84 84) u103 103),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z5792 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,Z6982,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7077 u80 80),(R u65 Z26 65)⟩,⟨(R u24 Z1001 24),Z4519,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1830,Z5424,Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z5841,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z7398 u80 80),(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4656,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1983,(R Z5513 u103 103),Z1983,Z1983⟩,⟨Z2776,(R Z6232 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z495,Z4083,Z7625,Z495⟩,⟨Z1407,Z4989,Z1407,Z1407⟩,⟨(R u108 Z2177 108),Z5606,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2952,Z6580,Z2952,Z2952⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4354,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1535 93),(R Z5335 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z5713,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z6805 u64 64),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7124,(R u1 Z44 1)⟩,⟨Z1091,Z4539,Z1091,Z1091⟩,⟨(R u108 Z1855 108),Z5444,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2615 113),Z5992,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3799,(R Z7436 u80 80),(R Z296 u72 72)⟩,⟨(R u93 Z1299 93),Z4704,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2037 8),Z5535,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u63 Z2801 63),(R Z6308 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4254 u84 84),Z7707,(R u15 Z524 15)⟩,⟨Z1425,Z5008,Z1425,Z1425⟩,⟨(R u108 Z2220 108),Z5633,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2997,(R Z6672 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u8 Z797 8),(R Z4390 u103 103),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1659,(R (R Z5355 u84 84) u103 103),Z1659,Z1659⟩,⟨(R u108 Z2472 108),Z5736,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3325,Z6842,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,Z7177,(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z4575,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),Z5464,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6068,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3861,(R Z7463 u80 80),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1347,(R Z4950 u84 84),Z1347,Z1347⟩,⟨Z2068,Z5557,Z2068,Z2068⟩,⟨Z2846,Z6388,Z2846,Z2846⟩⟩,⟨⟨(R Z564 u79 79),(R Z4286 u84 84),Z7756,(R Z564 u79 79)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5031 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u108 Z2283 108),Z5663,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3049 u124 124),Z6734,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4431,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1734,(R Z5375 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2513 113),(R Z5766 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3424,(R Z6883 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z7309,Z139⟩,⟨Z1192,Z4614,Z1192,Z1192⟩,⟨Z1953,(R Z5484 u103 103),Z1953,Z1953⟩,⟨Z2752,Z6152,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z421 1),Z3884,(R (R Z7488 u64 64) u80 80),(R u1 Z421 1)⟩,⟨Z1380,Z4969,Z1380,Z1380⟩,⟨(R u109 Z2128 109),Z5587,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2883,Z6504,Z2883,Z2883⟩⟩,⟨⟨Z593,Z4324,Z7809,Z593⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5316 u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),(R Z5683 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6780 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4464,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,(R Z5397 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z5800,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,Z6993,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7057,(R u1 Z7 1)⟩,⟨(R u24 Z990 24),Z4488,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1813 u103 103),(R Z5404 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),Z5809,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z161,Z3716,Z7345,Z161⟩,⟨(R Z1198 u88 88),(R Z4627 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1962,Z5492,Z1962,Z1962⟩,⟨Z2762,(R Z6176 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R Z455 u77 77),(R Z4060 u84 84),(R Z7500 u64 64),(R Z455 u77 77)⟩,⟨Z1389,Z4974,Z1389,Z1389⟩,⟨Z2156,Z5592,Z2156,Z2156⟩,⟨(R Z2891 u88 88),Z6528,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u108 Z601 108),Z4334,Z7835,(R u108 Z601 108)⟩,⟨(R u29 Z1505 29),(R Z5321 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z5693,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,(R Z6787 u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7084,(R u65 Z31 65)⟩,⟨(R u24 Z1006 24),Z4526,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1842 u44 44),Z5431,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2588 49),Z5855,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R Z7409 u80 80),(R u65 Z239 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4667,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z1998 u47 47),Z5522,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2782,Z6256,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z502 78),(R Z4092 u103 103),Z7688,(R u78 Z502 78)⟩,⟨Z1412,Z4995,Z1412,Z1412⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨(R u60 Z2962 60),(R Z6600 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),Z4364,(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨Z1606,(R Z5342 u84 84),Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z5720,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6816,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7139,(R u65 Z65 65)⟩,⟨(R u24 Z1108 24),Z4554,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1860,Z5449,Z1860,Z1860⟩,⟨(R u60 Z2645 60),Z6016,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3818,(R Z7444 u80 80),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1323,(R Z4938 u84 84),Z1323,Z1323⟩,⟨Z2042,Z5542,Z2042,Z2042⟩,⟨Z2820,(R Z6332 u80 80),Z2820,Z2820⟩⟩,⟨⟨Z542,(R Z4264 u84 84),(R Z7722 u64 64),Z542⟩,⟨(R u60 Z1431 60),Z5016,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 Z2225 108),Z5643,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6692,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4399,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5361 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z5745,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3335,Z6860,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R Z7247 u64 64),(R u1 Z104 1)⟩,⟨Z1148,(R Z4591 u103 103),Z1148,Z1148⟩,⟨Z1937,Z5469,Z1937,Z1937⟩,⟨(R u113 Z2720 113),Z6092,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z364 8),Z3873,(R Z7475 u80 80),(R u8 Z364 8)⟩,⟨Z1354,Z4956,Z1354,Z1354⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5564 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u24 Z2856 24),Z6412,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z570,(R Z4294 u84 84),(R Z7775 u64 64),Z570⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5038,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R (R u108 Z2293 108) u124 124),Z5668,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R u60 Z3061 60),Z6746,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z936,(R Z4440 u103 103),Z936,Z936⟩,⟨Z1756,(R (R Z5382 u84 84) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z5777,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3439,(R Z6932 u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R Z7068 u80 80),(R u65 Z19 65)⟩,⟨(R u24 Z994 24),Z4496,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1818,(R Z5413 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z5823 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3722,(R Z7376 u64 64),(R Z189 u72 72)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z4635 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1969,Z5499,Z1969,Z1969⟩,⟨Z2769,Z6196,Z2769,Z2769⟩⟩,⟨⟨Z475,Z4066,(R Z7556 u64 64),Z475⟩,⟨Z1393,Z4980,Z1393,Z1393⟩,⟨(R Z2160 u44 44),Z5598,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2921 113),Z6548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4340 u103 103),(R Z7847 u64 64),(R u108 Z611 108)⟩,⟨(R u93 Z1528 93),(R Z5328 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z5700,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3206,(R Z6791 u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7091,(R u1 Z36 1)⟩,⟨Z1042,Z4530,Z1042,Z1042⟩,⟨Z1848,(R Z5435 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z5960,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3767,(R Z7415 u80 80),(R u78 Z281 78)⟩,⟨(R u29 Z1255 29),Z4680,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨Z2786,Z6276,Z2786,Z2786⟩⟩,⟨⟨Z509,Z4104,(R Z7696 u64 64),Z509⟩,⟨(R u60 Z1417 60),Z5000,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,Z5621,Z2209,Z2209⟩,⟨Z2989,Z6620,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z784 15),Z4376,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1639,(R Z5346 u84 84),Z1639,Z1639⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z5726 u103 103),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6831,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,Z7150,(R u65 Z69 65)⟩,⟨Z1127,(R Z4560 u103 103),Z1127,Z1127⟩,⟨(R u108 Z1864 108),Z5455,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2660,Z6036,Z2660,Z2660⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3824,(R (R Z7452 u64 64) u80 80),(R (R Z347 u72 72) u79 79)⟩,⟨Z1333,(R Z4942 u84 84),Z1333,Z1333⟩,⟨(R u8 Z2046 8),Z5546,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6348 u64 64) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z554,(R Z4273 u84 84),(R Z7731 u64 64),Z554⟩,⟨Z1440,Z5022,Z1440,Z1440⟩,⟨(R u108 Z2270 108),Z5654,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u63 Z3012 63),(R Z6708 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z883,Z4408,Z883,Z883⟩,⟨Z1712,(R Z5366 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z5756,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z6871,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R Z7294 u80 80),(R u65 Z118 65)⟩,⟨(R u24 Z1155 24),Z4599,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1943,Z5475,Z1943,Z1943⟩,⟨Z2736,(R Z6112 u80 80),Z2736,Z2736⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3877,(R Z7480 u80 80),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1358,Z4960,Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z5570,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,Z6432,Z2869,Z2869⟩⟩,⟨⟨Z577,(R Z4308 u84 84),(R Z7795 u64 64),Z577⟩,⟨(R u93 Z1488 93),Z5045,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z5674,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6753,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z959,Z4447,Z959,Z959⟩,⟨Z1762,(R Z5386 u84 84),Z1762,Z1762⟩,⟨(R u49 Z2523 49),(R Z5789 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,(R Z6944 u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R Z7073 u80 80),(R u65 Z23 65)⟩,⟨Z998,Z4515,Z998,Z998⟩,⟨Z1824,Z5421,Z1824,Z1824⟩,⟨Z2574,(R Z5830 u103 103),Z2574,Z2574⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3738,(R Z7394 u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨(R u24 Z1212 24),Z4651,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1974,Z5510,Z1974,Z1974⟩,⟨Z2773,Z6220,Z2773,Z2773⟩⟩,⟨⟨Z488,Z4078,Z7582,Z488⟩,⟨Z1401,Z4984,Z1401,Z1401⟩,⟨Z2171,Z5602,Z2171,Z2171⟩,⟨Z2942,Z6564,Z2942,Z2942⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4350,(R Z7852 u64 64),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5332 u84 84) u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2358 109),Z5710,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6798,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7119,(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),Z4535,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1852 108),Z5439,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2612 113),Z5976,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3774,(R (R Z7422 u64 64) u80 80),(R u78 Z291 78)⟩,⟨(R u93 Z1287 93),Z4695,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2034 8),Z5532,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u63 Z2795 63),(R Z6292 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4114,Z7703,(R u15 Z518 15)⟩,⟨(R u60 Z1422 60),Z5005,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2217 108),(R Z5628 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2994 u124 124),Z6660,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u8 Z794 8),Z4386,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5352 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u108 Z2466 108),Z5732,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3320,(R Z6838 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3653,Z7170,(R u1 Z90 1)⟩,⟨Z1139,Z4568,Z1139,Z1139⟩,⟨(R u45 Z1886 45),Z5459,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2677 u84 84),Z6052,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3858,(R Z7459 u80 80),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1343,(R Z4946 u84 84),Z1343,Z1343⟩,⟨(R u8 Z2050 8),Z5552,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2841,Z6368,Z2841,Z2841⟩⟩,⟨⟨(R Z561 u79 79),(R Z4280 u84 84),Z7742,(R Z561 u79 79)⟩,⟨(R Z1460 u84 84),Z5027,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u108 Z2277 108),Z5658,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6720,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z907,Z4424,Z907,Z907⟩,⟨Z1730,(R Z5371 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2510 113),(R Z5762 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3395,Z6879,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R Z7304 u80 80),(R u65 Z128 65)⟩,⟨Z1187,Z4606,Z1187,Z1187⟩,⟨Z1948,(R Z5481 u103 103),Z1948,Z1948⟩,⟨Z2749,Z6136,Z2749,Z2749⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),Z3881,(R (R Z7485 u64 64) u80 80),(R u24 (R u8 Z373 8) 24)⟩,⟨Z1369,Z4966,Z1369,Z1369⟩,⟨(R u109 Z2110 109),Z5577,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,(R Z6448 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z588 u44 44),Z4318,Z7805,(R Z588 u44 44)⟩,⟨(R u93 Z1493 93),(R Z5313 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z5680 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6777,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,Z4454,Z980,Z980⟩,⟨Z1786,(R (R Z5392 u84 84) u103 103),Z1786,Z1786⟩,⟨(R u49 Z2527 49),(R Z5794 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,Z6984,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R Z7078 u80 80),(R u65 Z27 65)⟩,⟨(R u24 Z1002 24),Z4520,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1831,Z5425,Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z5843,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R Z7400 u80 80),(R u65 Z226 65)⟩,⟨(R u24 Z1216 24),Z4658,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1984,Z5514,Z1984,Z1984⟩,⟨Z2777,(R Z6236 u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z496 78),Z4084,(R Z7629 u64 64),(R u78 Z496 78)⟩,⟨Z1408,Z4991,Z1408,Z1408⟩,⟨(R u108 Z2178 108),(R Z5609 u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2956,Z6584,Z2956,Z2956⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4355,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5336 u84 84),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5715,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3304,Z6807,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7126,(R u1 Z45 1)⟩,⟨Z1095,Z4540,Z1095,Z1095⟩,⟨Z1856,Z5445,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z5996,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3810,(R Z7438 u80 80),Z300⟩,⟨Z1304,Z4714,Z1304,Z1304⟩,⟨Z2038,Z5536,Z2038,Z2038⟩,⟨Z2803,(R Z6312 u80 80),Z2803,Z2803⟩⟩,⟨⟨Z528,(R Z4256 u84 84),Z7708,Z528⟩,⟨(R u60 Z1426 60),Z5010,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2221 108),Z5634,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z2998 u124 124),Z6676,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4391 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5356 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2473 108),Z5738,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3327,Z6848,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R Z7187 u64 64),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),Z4576,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R Z5465 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6072,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3863,(R Z7464 u80 80),(R u8 Z360 8)⟩,⟨Z1348,Z4952,Z1348,Z1348⟩,⟨Z2070,(R Z5559 u103 103),Z2070,Z2070⟩,⟨(R u24 Z2847 24),Z6392,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z565,(R Z4287 u84 84),Z7761,Z565⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5032 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u108 Z2286 108),(R Z5664 u103 103),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6737,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z931 u84 84),Z4432,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,(R Z5376 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z5769,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,(R Z6886 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7318,Z141⟩,⟨Z1193,Z4615,Z1193,Z1193⟩,⟨Z1954,(R Z5486 u103 103),Z1954,Z1954⟩,⟨Z2754,Z6156,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),Z3885,Z7490,(R u65 Z434 65)⟩,⟨(R Z1381 u31 31),Z4970,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2133,Z5588,Z2133,Z2133⟩,⟨Z2887,Z6512,Z2887,Z2887⟩⟩,⟨⟨Z594,Z4326,Z7810,Z594⟩,⟨Z1500,(R Z5317 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R Z5685 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6782 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4470,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,(R Z5398 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2531 49),Z5802,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,Z7011,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3505,Z7060,(R u1 Z11 1)⟩,⟨Z991,Z4489,Z991,Z991⟩,⟨(R Z1814 u103 103),(R Z5406 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),Z5812,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z165,Z3718,(R Z7361 u64 64),Z165⟩,⟨(R Z1199 u88 88),(R Z4628 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1963,Z5494,Z1963,Z1963⟩,⟨Z2763,Z6180,Z2763,Z2763⟩⟩,⟨⟨Z459,Z4062,Z7516,Z459⟩,⟨Z1390,Z4975,Z1390,Z1390⟩,⟨(R Z2157 u44 44),Z5593,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2892 u88 88),(R Z6532 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z605,Z4336,(R Z7836 u64 64),Z605⟩,⟨(R u29 Z1507 29),(R Z5322 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z5694,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3196,(R Z6788 u80 80),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7086,(R u65 Z32 65)⟩,⟨(R u24 Z1007 24),Z4527,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1845,Z5432,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z5858,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3763,(R (R Z7410 u64 64) u80 80),(R Z244 u77 77)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4668,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R Z1999 u47 47),Z5523,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2783,Z6260,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z503 78),Z4095,Z7689,(R u78 Z503 78)⟩,⟨Z1413,Z4996,Z1413,Z1413⟩,⟨Z2203,(R Z5617 u103 103),Z2203,Z2203⟩,⟨Z2965,Z6608,Z2965,Z2965⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z4370,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u24 Z1617 24),(R Z5343 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z5721,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7147,(R u65 Z66 65)⟩,⟨(R u24 Z1111 24),Z4555,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u108 Z1861 108),Z5450,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u60 Z2646 60),Z6020,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u8 Z310 8),Z3820,(R Z7445 u80 80),(R u8 Z310 8)⟩,⟨Z1327,(R Z4939 u84 84),Z1327,Z1327⟩,⟨(R u8 Z2043 8),(R Z5543 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6336 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z546,(R Z4266 u84 84),Z7725,Z546⟩,⟨(R u60 Z1432 60),Z5017,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2235,Z5645,Z2235,Z2235⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6696,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4402,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5363 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2491 49),Z5748,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z6861,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,Z7285,(R u65 Z115 65)⟩,⟨(R u24 Z1149 24),(R Z4592 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1940,Z5471,Z1940,Z1940⟩,⟨(R u113 Z2726 113),Z6096,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3874,(R Z7476 u80 80),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1355,Z4957,Z1355,Z1355⟩,⟨(R (R Z2080 u72 72) u103 103),Z5566,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u24 Z2859 24),Z6416,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z571,(R Z4295 u84 84),Z7784,Z571⟩,⟨(R u93 Z1484 93),Z5040,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u108 Z2294 108) u124 124),Z5670,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨(R u60 Z3067 60),(R Z6747 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z941,Z4442,Z941,Z941⟩,⟨Z1759,(R Z5383 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2519 113),Z5779,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3460,(R Z6933 u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z7069 u80 80),(R u65 Z20 65)⟩,⟨(R u24 Z995 24),Z4500,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1819,Z5418,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z5824 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3733,(R Z7387 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z4636 u103 103),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1970,Z5501,Z1970,Z1970⟩,⟨Z2770,Z6204,Z2770,Z2770⟩⟩,⟨⟨(R Z480 u14 14),Z4071,Z7559,(R Z480 u14 14)⟩,⟨Z1394,Z4981,Z1394,Z1394⟩,⟨(R Z2162 u44 44),Z5599,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2928 113),Z6552,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4343,(R Z7848 u64 64),(R Z612 u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5329 u84 84),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2337 45),Z5703,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3207,(R (R Z6792 u64 64) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7093,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4531,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1849 108),Z5436,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2603 113),Z5964,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3769,(R Z7417 u80 80),(R u78 Z282 78)⟩,⟨Z1278,Z4687,Z1278,Z1278⟩,⟨Z2031,Z5527,Z2031,Z2031⟩,⟨Z2787,Z6280,Z2787,Z2787⟩⟩,⟨⟨Z512,Z4105,Z7697,Z512⟩,⟨Z1419,Z5002,Z1419,Z1419⟩,⟨(R (R Z2210 u44 44) u47 47),Z5623,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z2990,Z6624,Z2990,Z2990⟩⟩,⟨⟨(R u15 (R u8 Z785 8) 15),Z4377,(R u15 (R u8 Z785 8) 15),(R u15 (R u8 Z785 8) 15)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5347 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z5727 u103 103),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨(R Z3316 u124 124),Z6833,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,Z7165,(R u65 Z70 65)⟩,⟨Z1128,Z4563,Z1128,Z1128⟩,⟨Z1867,(R Z5456 u103 103),Z1867,Z1867⟩,⟨Z2666,Z6040,Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3825,(R Z7453 u80 80),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1335,(R Z4943 u84 84),Z1335,Z1335⟩,⟨Z2047,Z5547,Z2047,Z2047⟩,⟨(R (R Z2838 u103 103) u127 127),Z6352,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z558,(R Z4274 u84 84),Z7733,Z558⟩,⟨Z1442,Z5023,Z1442,Z1442⟩,⟨(R u108 Z2272 108),(R Z5655 u103 103),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3018 63),(R Z6712 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z894,Z4414,Z894,Z894⟩,⟨Z1723,(R Z5367 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z5757,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,(R Z6873 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R Z7296 u80 80),(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),Z4602,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1945,Z5476,Z1945,Z1945⟩,⟨Z2742,Z6120,Z2742,Z2742⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z3878,(R Z7481 u80 80),(R u24 (R u8 Z370 8) 24)⟩,⟨Z1359,Z4961,Z1359,Z1359⟩,⟨(R u45 Z2089 45),Z5572,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2871,Z6436,Z2871,Z2871⟩⟩,⟨⟨Z579,Z4313,(R Z7796 u64 64),Z579⟩,⟨(R u93 Z1489 93),Z5047,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z5675,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6763 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z960,Z4448,Z960,Z960⟩,⟨Z1763,(R Z5388 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R Z5790 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z6948,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7074 u80 80),(R u65 Z24 65)⟩,⟨Z999,Z4516,Z999,Z999⟩,⟨Z1825,Z5422,Z1825,Z1825⟩,⟨Z2575,(R Z5833 u103 103),Z2575,Z2575⟩⟩,⟨⟨Z194,Z3739,(R Z7396 u64 64),Z194⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4652,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1975,Z5511,Z1975,Z1975⟩,⟨Z2774,Z6224,Z2774,Z2774⟩⟩,⟨⟨(R u78 Z491 78),Z4079,Z7607,(R u78 Z491 78)⟩,⟨Z1404,Z4986,Z1404,Z1404⟩,⟨(R u108 Z2175 108),Z5603,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2946,(R Z6568 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4351,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1533 93),(R Z5333 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5711,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),Z6800,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7120,(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),Z4536,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1853 108),Z5441,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2613 113),Z5980,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z3793,(R Z7434 u80 80),Z292⟩,⟨(R u93 Z1292 93),Z4696,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,Z5533,Z2035,Z2035⟩,⟨(R u63 Z2796 63),(R Z6296 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4115,(R Z7704 u64 64),(R u15 Z519 15)⟩,⟨(R u60 Z1423 60),Z5006,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2218 108),(R Z5630 u103 103),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2995 u124 124),Z6664,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u8 Z795 8),Z4387,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5353 u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u108 Z2467 108),Z5733,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3323,Z6839,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R Z7172 u64 64),(R u1 Z91 1)⟩,⟨Z1140,Z4572,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z5460,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6060,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3859,(R (R Z7460 u64 64) u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨Z1344,(R Z4947 u84 84),Z1344,Z1344⟩,⟨Z2051,Z5554,Z2051,Z2051⟩,⟨Z2843,Z6380,Z2843,Z2843⟩⟩,⟨⟨Z562,(R (R Z4281 u84 84) u103 103),Z7743,Z562⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5029 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u108 Z2279 108),Z5659,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6723,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z926,Z4426,Z926,Z926⟩,⟨Z1731,(R Z5373 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R Z5763 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,Z6881,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R Z7305 u80 80),(R u65 Z129 65)⟩,⟨Z1190,Z4607,Z1190,Z1190⟩,⟨Z1950,(R Z5482 u103 103),Z1950,Z1950⟩,⟨Z2750,Z6140,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z375 8),Z3882,(R Z7486 u80 80),(R u8 Z375 8)⟩,⟨Z1370,Z4967,Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z5579,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,Z6496,Z2878,Z2878⟩⟩,⟨⟨(R Z590 u44 44),Z4320,(R Z7807 u64 64),(R Z590 u44 44)⟩,⟨(R u93 Z1495 93),(R Z5314 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R Z5681 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6778 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z981,Z4462,Z981,Z981⟩,⟨Z1787,(R (R Z5393 u84 84) u103 103),Z1787,Z1787⟩,⟨(R u49 Z2528 49),Z5796,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,Z6987,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7079 u80 80),(R u65 Z28 65)⟩,⟨Z1003,(R Z4522 u103 103),Z1003,Z1003⟩,⟨Z1834,Z5426,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z5845,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R Z7403 u80 80),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4659,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1987,Z5515,Z1987,Z1987⟩,⟨Z2778,Z6240,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z497 78),Z4087,Z7630,(R u78 Z497 78)⟩,⟨Z1409,Z4992,Z1409,Z1409⟩,⟨Z2180,Z5610,Z2180,Z2180⟩,⟨(R u60 Z2957 60),Z6588,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u15 Z729 15),Z4356,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u93 Z1580 93),(R Z5338 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),(R Z5717 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3305,Z6810,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7129,(R u65 Z62 65)⟩,⟨(R u24 Z1096 24),Z4546,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1857,(R Z5446 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z6000,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3811,(R Z7441 u80 80),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1307,Z4715,Z1307,Z1307⟩,⟨(R u8 Z2039 8),Z5537,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u63 Z2807 63),(R Z6316 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4258 u84 84),Z7709,(R u15 Z529 15)⟩,⟨Z1427,Z5012,Z1427,Z1427⟩,⟨(R u108 Z2222 108),Z5636,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2999,Z6680,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4392 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5357 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2475,Z5739,Z2475,Z2475⟩,⟨Z3328,Z6850,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3674,(R Z7191 u80 80),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),Z4583,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1930,Z5466,Z1930,Z1930⟩,⟨(R u113 Z2708 113),Z6080,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z3864,(R Z7465 u80 80),(R u24 (R u8 Z361 8) 24)⟩,⟨Z1349,Z4953,Z1349,Z1349⟩,⟨Z2073,(R Z5560 u103 103),Z2073,Z2073⟩,⟨(R u24 Z2850 24),Z6396,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z566,(R Z4288 u84 84),(R Z7767 u64 64),Z566⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5034 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R u108 Z2289 108) u124 124),Z5665,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R Z3051 u127 127),Z6740,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z932 u84 84),Z4434,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,(R Z5377 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z5770,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,Z6893,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3712,(R Z7319 u64 64),(R u8 Z158 8)⟩,⟨(R Z1195 u88 88),Z4616,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1957,Z5488,Z1957,Z1957⟩,⟨Z2755,Z6160,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7495,(R u65 Z440 65)⟩,⟨(R Z1382 u31 31),(R Z4971 u103 103),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2136,Z5589,Z2136,Z2136⟩,⟨(R Z2888 u88 88),Z6516,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u108 Z595 108),Z4327,(R Z7811 u64 64),(R u108 Z595 108)⟩,⟨(R u29 Z1501 29),(R Z5318 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5688,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6783 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4474,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1801,(R Z5399 u84 84),Z1801,Z1801⟩,⟨(R u49 Z2532 49),Z5803,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,Z7029,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38538 ok38538)
