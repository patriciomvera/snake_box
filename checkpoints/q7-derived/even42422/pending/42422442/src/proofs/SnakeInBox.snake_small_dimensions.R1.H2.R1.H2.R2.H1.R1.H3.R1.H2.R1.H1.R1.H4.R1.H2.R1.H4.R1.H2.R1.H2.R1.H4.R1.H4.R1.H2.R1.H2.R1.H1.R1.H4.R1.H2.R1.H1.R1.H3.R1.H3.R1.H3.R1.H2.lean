import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s38353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 8707800041680603316260) (lf 57349)) (node (lf 127005875298439) (lf 963882476215304259) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 7822284272944942678060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1130531059885998102) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3490127) (lf 9076843027138708570180) (lf 1006739467)) (node (lf 131404458746023) (lf 8264925054926368129048) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 9371810779537410097204) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389501005) (lf 1130511270958104632) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 774702703288090648) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 7084333436405832597532) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 9371954905720602493000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101521842143284) (lf 140754334580840) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 101165338640532) (lf 14227767363) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389140541) (lf 139649654702126) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 828747552983023628) (lf 1810587) (lf 1810587)) (node (lf 114852565098911132447113276) (lf 1071984262045827080) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3457325) (lf 1153051258119880742) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1135024762163740739) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6912811079) (lf 8265096202707324796972) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 1044925283906158628) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758472331) (lf 3195235) (lf 1153052359779008582) (lf 13758472331)) (node (lf 11879702701) (lf 9371765728147973521432) (lf 11879702701) (lf 11879702701)) (node (lf 112713566560397) (lf 9372080995515052818484) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413527748780) (lf 1130512371275055172) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136348821) (lf 963853888912908312) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 7527091322972686172188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 9372081019704308629600) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1130538762775740532) (lf 2023543) (lf 2023543))) (node (node (lf 990878240020267148) (lf 864785690951942188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 109964048269376) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 140754333827084) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 1153051256375050252) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 8707800048277673082928) (lf 4630683653)) (node (lf 97318390243469) (lf 7895909108658213191704) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 7527136368864564609070) (lf 5436416071) (lf 5436416071)) (node (lf 7986864231) (lf 1130517866820010022) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154239499) (lf 3309941) (lf 3154239499) (lf 3154239499)) (node (lf 31339638579237) (lf 8265096191712208519192) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436399631) (lf 7527172407557188288576) (lf 5436399631) (lf 5436399631)) (node (lf 7449976913) (lf 1130517868967493702) (lf 7449976913) (lf 7449976913))) (node (node (lf 118207768879251) (lf 864776894858919964) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 8265060165114212745244) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 91269867290632) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 1062931982679457800) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6510092313) (lf 1135006073083625524) (lf 6510092313) (lf 6510092313)) (node (lf 12819292335) (lf 138552156323916) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 1107970730014720014) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 7674584207470803320854) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 8781695115361749106744) (lf 2617434119)) (node (lf 25841409253391) (lf 6420241640352802766872) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 9298113871936450363438) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1130511270421233712) (lf 1908841) (lf 1908841))) (node (node (lf 5570207763) (lf 3506557) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025317) (lf 116558702215196) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 9298122889031309770816) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 1130533262801600592) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910025) (lf 11677319203) (lf 1677910025) (lf 1677910025)) (node (lf 2056381) (lf 105564659515436) (lf 2056381) (lf 2056381)) (node (lf 5839069209) (lf 130852286480392) (lf 5839069209) (lf 5839069209)) (node (lf 135256306679992) (lf 140749836845064) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 99517413499013) (lf 1008911880586788928) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 6715425585324827770924) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 827459) (lf 1130531059751780372) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 1153030366324899862) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 1153035864822644772) (lf 155655)) (node (lf 1035927981061849222) (lf 1135019269370642508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 9371810775139363586092) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1107970730551590934) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3211609) (lf 1153052359644790852) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 7084360455804573614104) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 8265042163909842763828) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1044936279022436408) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108257235091) (lf 819738699561877528) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 7895990175650529263644) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158341) (lf 9298113888429124780108) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 1130537662727225452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12349284502) (lf 15033720928) (lf 12349284502) (lf 12349284502)) (node (lf 4094009373) (lf 112162266251316) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 936833944040112140) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 140753326931976) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3457327) (lf 1153022671488221232) (lf 1597579)) (node (lf 59926672416805) (lf 1144037461594194016) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821732469624815622) (lf 9298122878036193493036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1071946881670430756) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537246853) (lf 3260777) (lf 9076861048134287851600) (lf 10537246853)) (node (lf 1466419) (lf 7896071238244798824472) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 8265006136212335362102) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 1130531062973005892) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309074) (lf 1134990677303123992) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 7822284264148849655836) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 129752774959212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 140754334695542) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 188431) (lf 1008900885470511148) (lf 188431) (lf 188431)) (node (lf 4362592303) (lf 123158187999296) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 747682759824424974) (lf 6241755165) (lf 6241755165)) (node (lf 141304359002337) (lf 8781587005880947834894) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 1153049059767681072) (lf 13221601413)) (node (lf 130304812884133) (lf 94568200896536) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 9298023799943902789678) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1130533259983028262) (lf 7986798631) (lf 7986798631))) (node (node (lf 95667109314694) (lf 3252619) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339638464533) (lf 9298122867041077215256) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 9298059838636526469184) (lf 7449665551) (lf 7449665551)) (node (lf 7449747505) (lf 1130533262130511942) (lf 7449747505) (lf 7449747505))) (node (node (lf 118209782145171) (lf 918823944650850332) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 8265096193911231774748) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 101165472088072) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896681) (lf 140748494503944) (lf 16577896681) (lf 16577896681))) (node (node (lf 352291) (lf 1135007172595253302) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 138552693194836) (lf 1581121) (lf 1581121)) (node (lf 794717) (lf 747682760227078164) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 8707655918795945803798) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 1153051259327840312) (lf 11208351879)) (node (lf 91277957880799342247591950) (lf 7527046284777389129752) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114362699792580) (lf 9298167915131978907694) (lf 114362699792580) (lf 114362699792580)) (node (lf 128108541542600) (lf 1130517867491098672) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 139648446742556) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 9372081002112122585152) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 1130537660848177232) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910025) (lf 12080021539) (lf 1677910025) (lf 1677910025)) (node (lf 2056383) (lf 117659287601196) (lf 2056383) (lf 2056383)) (node (lf 6510157849) (lf 135250333057032) (lf 6510157849) (lf 6510157849)) (node (lf 1040507) (lf 1062957271447273480) (lf 1040507) (lf 1040507))) (node (node (lf 1026915284114751620) (lf 1135014321366990912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 7822230229749414133804) (lf 581699) (lf 581699)) (node (lf 843811) (lf 1130534358286712852) (lf 843811) (lf 843811)) (node (lf 3195157) (lf 1153051257046138902) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 9076861023945032040484) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 963886874261880899) (lf 3154468875) (lf 3154468875)) (node (lf 125908377182341) (lf 8265042159511796252716) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 792723704772952100) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3359067) (lf 8781587036667273412678) (lf 42333143932939)) (node (lf 8781505959233624260750) (lf 7896017195049270280216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 9298077846437966217268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 1071957876786708536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321931657349) (lf 900809545872900120) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 7084360458003596869660) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704818709) (lf 9371954907919625748556) (lf 5704818709) (lf 5704818709)) (node (lf 16980549813) (lf 140754334613612) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269899) (lf 16912449603) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 105565330604086) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 1062934733606715404) (lf 2056395) (lf 2056395)) (node (lf 1720444884832141422) (lf 6789140486433576091660) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1089541) (lf 3375413) (lf 8781532981377116962864) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 6346382606463792283672) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 963880284776317062) (lf 9372080991117006307372) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 792724804284579878) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758603405) (lf 3375473) (lf 9076861061328427384936) (lf 13758603405)) (node (lf 12282405043) (lf 7822320290746845429784) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 8265042165009354391606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452463) (lf 1130534361507938372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 9371810766343270563868) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839151175) (lf 85221680726024) (lf 5839151175) (lf 5839151175)) (node (lf 17114783975) (lf 1044916484389896200) (lf 17114783975) (lf 17114783975))) (node (node (lf 532509) (lf 1144008871808360492) (lf 532509) (lf 532509)) (node (lf 516151) (lf 116561655005256) (lf 516151) (lf 516151)) (node (lf 16980386013) (lf 882790748645785614) (lf 16980386013) (lf 16980386013)) (node (lf 141304358772929) (lf 1153003977911222292) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 882795696851353733) (lf 3350935) (lf 1153051258790969392) (lf 882795696851353733)) (node (lf 8707655931444491223180) (lf 105563317338136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 8265042160611307880494) (lf 7047028805) (lf 7047028805)) (node (lf 15638257863) (lf 1130537658029604902) (lf 15638257863) (lf 15638257863))) (node (node (lf 14027202701) (lf 3449251) (lf 14027202701) (lf 14027202701)) (node (lf 93091568025198314593337364) (lf 9372080980121890029592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504262754050555918) (lf 8265060184905422045248) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7047094321) (lf 1130537660177088582) (lf 7047094321) (lf 7047094321))) (node (node (lf 963870386017198226) (lf 963859940924637212) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516139) (lf 9298122869240100470812) (lf 516139) (lf 516139)) (node (lf 1108003719927611542) (lf 108862053597192) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577798329) (lf 891809487940616200) (lf 16577798329) (lf 16577798329))) (node (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 138553498501216) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 1130504671472320532) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3514795) (lf 7305739397988488773654) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 8560181070686570725444) (lf 13356032135)) (node (lf 97318524510351) (lf 9297933715856727310360) (lf 97318524510351) (lf 97318524510351)) (node (lf 127557309112516) (lf 8264961099116549947444) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906726091) (lf 1130533260654116912) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944596496403) (lf 3539327) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 7084324429206577840156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 9298077857433082495048) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1130533264412213352) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 698136016963354636) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 1044943972181000200) (lf 2089211) (lf 2089211))) (node (node (lf 30239724199943) (lf 963880282359513160) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 9371756731943835041836) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 140754333892628) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7674674287159932289060) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1153022670817132582) (lf 1335429)) (node (lf 15772000427) (lf 1135023667417153620) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 7896125292435443646508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 891802896575283236) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797112474035109892) (lf 3539291) (lf 1153049061244076102) (lf 9887797112474035109892)) (node (lf 4362477615) (lf 7527091320773662916632) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939107644646129676) (lf 9371900851529957670964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413930598572) (lf 140749837656120) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235077) (lf 954852741401444376) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 8264952078723155656732) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 9298167936022699835476) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1130538762373087342) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038557708) (lf 783720904101576748) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12685058205) (lf 117659958689846) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 1098963530625744908) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953199) (lf 8781478918390379118604) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 8781541988576371720240) (lf 4630585349)) (node (lf 97318390292621) (lf 7084252369413516525592) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 7379517380278345973806) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1130511269750145062) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 3178869) (lf 1153052362329145452) (lf 112711552835717)) (node (lf 16308953267) (lf 7896125281440327368728) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 8265105215404137693238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663150) (lf 1130538759554515012) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3691175955) (lf 783712101566103580) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719541) (lf 9298059818845317169180) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839052823) (lf 85222217662472) (lf 5839052823) (lf 5839052823)) (node (lf 16577781943) (lf 828744798566531080) (lf 16577781943) (lf 16577781943))) (node (node (lf 794689) (lf 864790088998453300) (lf 794689) (lf 794689)) (node (lf 1040447) (lf 139651399532616) (lf 1040447) (lf 1040447)) (node (lf 14832803997) (lf 1130531059349127182) (lf 14832803997) (lf 14832803997)) (node (lf 17248821441) (lf 8707754996888236507156) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 9076689898154307928120) (lf 2617319431)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 5436416009) (lf 9298077843139431333934) (lf 5436416009) (lf 5436416009)) (node (lf 16040911015) (lf 140754334040102) (lf 16040911015) (lf 16040911015))) (node (node (lf 114361021612172) (lf 3391869) (lf 114361021612172) (lf 114361021612172)) (node (lf 134702322573477) (lf 100066027552796) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 8265096213702441074752) (lf 6510223437) (lf 6510223437)) (node (lf 1657385142991847472) (lf 140754334302278) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1253401) (lf 1144003926019784732) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 9372080982320913285148) (lf 1564861) (lf 1564861)) (node (lf 5839167561) (lf 127553751547912) (lf 5839167561) (lf 5839167561)) (node (lf 17248886969) (lf 891813885987192840) (lf 17248886969) (lf 17248886969))) (node (node (lf 10773132750418740527108) (lf 954870336271843392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197695665) (lf 7822203208151649861676) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668560) (lf 1130512368053829652) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211529) (lf 8781478923887937257494) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188989884648439812) (lf 3539277) (lf 1153030369411907652) (lf 1188989884648439812)) (node (lf 105015240155279) (lf 7084333434206809341976) (lf 105015240155279) (lf 105015240155279)) (node (lf 614411) (lf 7822284277342989189172) (lf 614411) (lf 614411)) (node (lf 9224444023324234301610) (lf 1130537658700693552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004497941) (lf 10200834072) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 7895981168451274506268) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 9371900862525073948744) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781798452) (lf 1130537662458789992) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 204809) (lf 13690830883) (lf 204809) (lf 204809)) (node (lf 1548349) (lf 116559910174766) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 738675560435449868) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347548) (lf 140750776483848) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10847144907794593103878) (lf 1144024264971190339) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 882790749182656534) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 7674728330355460833316) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 8781587017975575740452) (lf 155653)) (node (lf 819750800901554310) (lf 1008918477656555596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747322053) (lf 7896071249239915102252) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1062934734277804054) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3539279) (lf 1153049061109858372) (lf 2885804043)) (node (lf 131403384938639) (lf 9297942723055982067736) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 7527172400960118521908) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 891813891691561016) (lf 8389500973) (lf 8389500973))) (node (node (lf 83418980840616371656237060) (lf 783715955561054232) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 7379481341585722294300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 16980549875) (lf 1071986464089030764) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268885140) (lf 14228676692) (lf 10268885140) (lf 10268885140)) (node (lf 4094074925) (lf 100067638165556) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 882790748511567884) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 140753058463752) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597575) (lf 3506477) (lf 7305739412282139934768) (lf 1597575)) (node (lf 1417261) (lf 1144031961552699459) (lf 1417261) (lf 1417261)) (node (lf 4899528711) (lf 9298113870836938735660) (lf 4899528711) (lf 4899528711)) (node (lf 16443580645) (lf 1130531060825522212) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3309923) (lf 8707908152260916215888) (lf 95118293049483)) (node (lf 12953460911) (lf 7379562404179991855128) (lf 12953460911) (lf 12953460911)) (node (lf 130305886871693) (lf 7379562420672666271798) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 936856485035114564) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 1008895936929988632) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 8264961085922410414108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 90170356359204) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260727) (lf 140753864188020) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 990895282651873428) (lf 878307491996762156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 112163071557696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369941) (lf 698139315632504846) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 8781325797102559870990) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 8781587024572645507120) (lf 4630814725)) (node (lf 130304007577765) (lf 8264843990133075312664) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 7822284274044454305838) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 1044926383417786406) (lf 7449927751) (lf 7449927751))) (node (node (lf 385039) (lf 3342709) (lf 385039) (lf 385039)) (node (lf 64325255864371) (lf 9298113859841822457880) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449747471) (lf 7822320312737077985344) (lf 7449747471) (lf 7449747471)) (node (lf 7449976881) (lf 1044943975603830854) (lf 7449976881) (lf 7449976881))) (node (node (lf 100615582834823) (lf 878307490923020316) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 9298077833243826683932) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 137999849668616) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310192311) (lf 1071939182068416520) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1297089473536032792) (lf 1144013272338382900) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17114325175) (lf 139651667968076) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 140754333843470) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 6494001593950499291158) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 8781713129760258621496) (lf 4764917767)) (node (lf 34637770711055) (lf 6641602569237720039448) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 9371900848231422787630) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 891809493645049904) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 9371909865326282195008) (lf 6510223437) (lf 6510223437)) (node (lf 7986896979) (lf 1071971070926241872) (lf 7986896979) (lf 7986896979))) (node (node (lf 3825410071) (lf 11678277678) (lf 3825410071) (lf 3825410071)) (node (lf 1564851) (lf 109962706092076) (lf 1564851) (lf 1564851)) (node (lf 6510256201) (lf 138004682096648) (lf 6510256201) (lf 6510256201)) (node (lf 140753999036600) (lf 891820483057057800) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 125906229502117) (lf 1008913531800387648) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119024) (lf 7084360466799689891884) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 827427) (lf 1062934734143586324) (lf 827427) (lf 827427)) (node (lf 3178765) (lf 1153035863883120662) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3227941) (lf 8707908128071660404772) (lf 548871)) (node (lf 8486322024707295297670) (lf 1144026466477916236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 7527172396562072010796) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 140747891458070) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3277145) (lf 1153055658179723332) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 7379508360984463310872) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132727140365) (lf 9371846808334429126708) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104127639725) (lf 1130531062167699512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 864780748853870616) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 8264925057125391384604) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 9298122895628379537484) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 1108015261108060268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12349284500) (lf 15033172035) (lf 12349284500) (lf 12349284500)) (node (lf 8389107757) (lf 116560312827956) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 1130517865075179532) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 140753863868424) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3506479) (lf 7305793455477668479024) (lf 1335443)) (node (lf 59926672416781) (lf 1144052852273938499) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 9371909854331165917228) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 1098968479434702884) (lf 15906676933) (lf 15906676933))) (node (node (lf 11610988677) (lf 3309929) (lf 1153051260938453072) (lf 11610988677)) (node (lf 3691421747) (lf 8265006119719660945432) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 9298023804341949300790) (lf 130306960629957) (lf 130306960629957)) (node (lf 909359) (lf 1062957274601717828) (lf 909359) (lf 909359))) (node (node (lf 7822230218758660702340) (lf 1144003925751349272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 7896071240443822080028) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 130852286586990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 882783596853706760) (lf 17114783987) (lf 17114783987))) (node (node (lf 516111) (lf 1008913530458210348) (lf 516111) (lf 516111)) (node (lf 532543) (lf 138551351017536) (lf 532543) (lf 532543)) (node (lf 8389369885) (lf 792718756098211854) (lf 8389369885) (lf 8389369885)) (node (lf 141304359002305) (lf 8781713106670514438158) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 8781713125362212110384) (lf 11074183301)) (node (lf 130303739076749) (lf 95667712540696) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416069) (lf 9371810776238875213870) (lf 5436416069) (lf 5436416069)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663))) (node (node (lf 11879440525) (lf 3277175) (lf 11879440525) (lf 11879440525)) (node (lf 64325255864357) (lf 9371909843336049639448) (lf 64325255864357) (lf 64325255864357)) (node (lf 1504262754050588742) (lf 9371846814931498893376) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7315726417) (lf 1071965573368102982) (lf 7315726417) (lf 7315726417))) (node (node (lf 118209782145159) (lf 918820090991370268) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526425) (lf 9298113862040845713436) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951430) (lf 138001057775624) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896633) (lf 1062940778772611080) (lf 16577896633) (lf 16577896633))) (node (node (lf 417827) (lf 900825489529700416) (lf 417827) (lf 417827)) (node (lf 4362575929) (lf 123159664394326) (lf 4362575929) (lf 4362575929)) (node (lf 794705) (lf 1130494775867523092) (lf 794705) (lf 794705)) (node (lf 3318163) (lf 8781442895090918227990) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 1153052358839484472) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 7822194189957278826520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747652) (lf 9371954891426951331886) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 1044931880975925296) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 6420241642551826022428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 7822338331533634011208) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 1130538760359821392) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410071) (lf 12080930868) (lf 3825410071) (lf 3825410071)) (node (lf 1466539) (lf 123156845821996) (lf 1466539) (lf 1466539)) (node (lf 1549285556453179416) (lf 138005219033096) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 1007731) (lf 1071964470836232200) (lf 1007731) (lf 1007731))) (node (node (lf 1026919682161262724) (lf 1144019869408149568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 7896017206044386557996) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1107970730417373204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162391) (lf 7674593222366639472676) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1153051257985663012) (lf 1106053)) (node (lf 7181033515) (lf 963886881576763476) (lf 7181033515) (lf 7181033515)) (node (lf 8412670172896167502018) (lf 9298059827641410191404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 828752501791981604) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932933) (lf 3391835) (lf 8707908146763358076998) (lf 42333143932933)) (node (lf 1450033) (lf 8264952076524132401176) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 7896161325630509187124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 1130534360702631992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339658901) (lf 900803493190197272) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 7379508363183486566428) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433429) (lf 9372081008709192351820) (lf 7852433429) (lf 7852433429)) (node (lf 16443547861) (lf 1099009161364930670) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 109963377180726) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 1130533258238197772) (lf 1663131) (lf 1663131)) (node (lf 1720444884832141374) (lf 7674584201973245181964) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 872488965) (lf 3391797) (lf 1153029268558086192) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 6420169582758764707864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035937878814244998) (lf 7084360467899201519662) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1130500274633703462) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758734477) (lf 3408241) (lf 1153051262549065832) (lf 13758734477)) (node (lf 12148170899) (lf 7896107267041817853976) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 9371846809433940754486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017663206) (lf 1098986071620747332) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1677910035) (lf 774708756574732316) (lf 1677910035) (lf 1677910035)) (node (lf 1405154423445291032) (lf 7527172387765978988572) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 7986667603) (lf 137998238859272) (lf 7986667603) (lf 7986667603)) (node (lf 17114783959) (lf 1062930883167813640) (lf 17114783959) (lf 17114783959))) (node (node (lf 794653) (lf 1008901984982138926) (lf 794653) (lf 794653)) (node (lf 8523341879) (lf 117661166649416) (lf 8523341879) (lf 8523341879)) (node (lf 15101304989) (lf 891797947900542990) (lf 15101304989) (lf 15101304989)) (node (lf 17249050849) (lf 7674584206371291693076) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1153052358302613552) (lf 1105927)) (node (lf 8707709976289488486540) (lf 109961363914776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4899512329) (lf 9298059828740921819182) (lf 4899512329) (lf 4899512329)) (node (lf 15638257831) (lf 1107976778201088038) (lf 15638257831) (lf 15638257831))) (node (node (lf 11812323468) (lf 3187075) (lf 11812323468) (lf 11812323468)) (node (lf 93091568025196665124454420) (lf 94568469331996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1504262753647902734) (lf 9298077853035035983936) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1657385143260479568) (lf 1107994370387132486) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7896026202252887867526) (lf 1008895937198424092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 9371909845535072895004) (lf 417835) (lf 417835)) (node (lf 1108007568553853078) (lf 138001997414408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985321) (lf 1044931877552914440) (lf 17248985321) (lf 17248985321))) (node (node (lf 1466531) (lf 918839882200670272) (lf 1466531) (lf 1466531)) (node (lf 141300197744817) (lf 139653010145376) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709958095056) (lf 882790749048438804) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 7674674279463350894614) (lf 3547567) (lf 3547567)))) (node (node (node (lf 891803995751956615) (lf 3391821) (lf 8707755023276515573828) (lf 891803995751956615)) (node (lf 105015240155303) (lf 9371720692151699734552) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1071953478740197424) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 734172511369134104) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 7379472334386467536924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718215763) (lf 9371864833728054919240) (lf 7718215763) (lf 7718215763)) (node (lf 68727329415253) (lf 1071984265065775208) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677893641) (lf 12885450816) (lf 1677893641) (lf 1677893641)) (node (lf 2056363) (lf 105564793733166) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 698139315498287116) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 1062958370958917640) (lf 2056435) (lf 2056435))) (node (node (lf 56628540203047) (lf 963880277192015939) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 7084369473998944649260) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 738675561106538518) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 8707691955289546227748) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 1153029267886997542) (lf 1597573)) (node (lf 11745452171) (lf 1144030864524427348) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 8265060173910305767468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1130512369127571492) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121270128132100) (lf 3318163) (lf 8781713137456840015942) (lf 9887797121270128132100)) (node (lf 4362477613) (lf 7896026202248525037592) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114897932) (lf 9298122882434240004148) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 140749837393976) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136316053) (lf 954846689523949592) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 9297969746852769595420) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 9371954912317672259668) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 140753461534830) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 103914386137229) (lf 878297596391964716) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 123157516910646) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 1130537656284774412) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887615) (lf 1153022669072302092) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 9076689893756261417008) (lf 2483134469)) (node (lf 130303739125925) (lf 7379400274593406222360) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528773) (lf 7896026214343152943150) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 891803996086911014) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 3195253) (lf 9076897092324469669996) (lf 112711552966797)) (node (lf 16308920467) (lf 9298077831044803428376) (lf 16308920467) (lf 16308920467)) (node (lf 5436432455) (lf 9298122883533751631926) (lf 5436432455) (lf 5436432455)) (node (lf 139654017630382) (lf 140750642962500) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5838921751) (lf 810737553593761820) (lf 5838921751) (lf 5838921751)) (node (lf 101717107974297) (lf 9371846795140289593372) (lf 101717107974297) (lf 101717107974297)) (node (lf 7986667543) (lf 137998775795720) (lf 7986667543) (lf 7986667543)) (node (lf 16577650871) (lf 891795194289242120) (lf 16577650871) (lf 16577650871))) (node (node (lf 4362313753) (lf 900818892459933748) (lf 4362313753) (lf 4362313753)) (node (lf 12953575607) (lf 116561923440716) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1062934733740933134) (lf 16980353229) (lf 16980353229)) (node (lf 1157564759124213952) (lf 9003074038853966594068) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 1153030368606601272) (lf 4764803079)) (node (lf 26941189316623) (lf 123155503644696) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 9371864819434403758126) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 828759098861748272) (lf 16577781959) (lf 16577781959))) (node (node (lf 13960085646) (lf 3416479) (lf 13960085646) (lf 13960085646)) (node (lf 134702322573461) (lf 105563585773596) (lf 134702322573461) (lf 134702322573461)) (node (lf 663629) (lf 9298113881832055013440) (lf 663629) (lf 663629)) (node (lf 1657384043480219696) (lf 1044949473161969744) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 13745439023113) (lf 1144000075715338268) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 95669054717996) (lf 1548467) (lf 1548467)) (node (lf 5839167513) (lf 138004279394312) (lf 5839167513) (lf 5839167513)) (node (lf 140753999134952) (lf 936849882931986440) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10773348923200854310916) (lf 963875884313002048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 869299194305118384) (lf 7895990184446622285868) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589652176) (lf 936833944576983060) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227913) (lf 9076626829067826954262) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205143286557491204) (lf 3359055) (lf 8560226106682844512324) (lf 9740205143286557491204)) (node (lf 131404458762415) (lf 7527055291976643887128) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772262603) (lf 7896071253637961613364) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1107982275759226928) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 10939990040) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 8264916049926136627228) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 9298122893429356281928) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781667380) (lf 1108013062084804712) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 466969) (lf 13691543628) (lf 466969) (lf 466969)) (node (lf 4362575925) (lf 117659421818926) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 747682759690207244) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347516) (lf 1044949469739221000) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10847144912192639614982) (lf 954875276826345507) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926090784102505085681668) (lf 9297978762848117375020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 891797948437413910) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 1153029267752779812) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 9002947946860493013028) (lf 548869)) (node (lf 1035927981531652258) (lf 1135019267223158860) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840344261) (lf 8265006130714777223212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1071941933532561430) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3424597) (lf 9076861041537218084932) (lf 9597722763)) (node (lf 131404458745999) (lf 9371729699350954491928) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388921869) (lf 7822320306140008218676) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 1130512370469748792) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730988573316399126) (lf 7527055294175667142684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704933445) (lf 7896161338824648720460) (lf 5704933445) (lf 5704933445)) (node (lf 16443662549) (lf 1130534364192292972) (lf 16443662549) (lf 16443662549))) (node (node (lf 101165338640532) (lf 14362894422) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094074909) (lf 105565196386356) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 891797947766325260) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 1071986461069115400) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1204363) (lf 3359023) (lf 8707691961886615994416) (lf 1204363)) (node (lf 24741897609229) (lf 1144031966183538774) (lf 24741897609229) (lf 24741897609229)) (node (lf 6912925767) (lf 9371900847131911159852) (lf 6912925767) (lf 6912925767)) (node (lf 15638241477) (lf 1062939682415673380) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3178857) (lf 8781695128555888640080) (lf 112710479093899)) (node (lf 12953460909) (lf 7527136356769936703512) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323589) (lf 7527136373262611120182) (lf 130306155323589) (lf 130306155323589)) (node (lf 909419) (lf 1130517868833275972) (lf 909419) (lf 909419))) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 7379562406379015110684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 96767426125872) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975031351) (lf 140754334679156) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282651873420) (lf 918828892922937388) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 698140415144149006) (lf 6241820701) (lf 6241820701)) (node (lf 9408965512754617893054) (lf 7674584203072756809742) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3309881) (lf 8707908134668730171440) (lf 10000375941)) (node (lf 130304007577741) (lf 9297861658262689251352) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028807) (lf 7896071250339426730030) (lf 7047028807) (lf 7047028807)) (node (lf 7449927719) (lf 1130531060959739942) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 3162487) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 9371900836136794882072) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449698375) (lf 7896107289032050409536) (lf 7449698375) (lf 7449698375)) (node (lf 7449944145) (lf 1130531063107223622) (lf 7449944145) (lf 7449944145))) (node (node (lf 118207768879239) (lf 900809546141335580) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 9371864809538799108124) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 96767425511432) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372058511608756486326) (lf 140747554865160) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 900819991971561526) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 117661971955796) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 698140415546802196) (lf 17114587351) (lf 17114587351)) (node (lf 3260675) (lf 6789194535126662774806) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 9003074058645175894072) (lf 4765048839)) (node (lf 61026049777679) (lf 6715389545532692463640) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 9298122879135705120814) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 1130512369932877872) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 123155772080156) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 9298167925027583557696) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 1130534362313244752) (lf 16577896691) (lf 16577896691))) (node (node (lf 204823) (lf 11677491246) (lf 204823) (lf 204823)) (node (lf 1564843) (lf 112161729380396) (lf 1564843) (lf 1564843)) (node (lf 6510256153) (lf 134150821412872) (lf 6510256153) (lf 6510256153)) (node (lf 140753864818872) (lf 936856480001851400) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 810742502000967812) (lf 1135012670153392192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620096901296) (lf 7379508371979579588652) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 942183) (lf 1130533258775068692) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 8707908120375079010326) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 8781713118765142343716) (lf 155659)) (node (lf 1400875) (lf 1144026463994478659) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 7822320301741961707564) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 140754333909014) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 8560226107782356140102) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 7527082313574408159256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 7822338320538517733428) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1062950677531951160) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670547) (lf 864774695835664408) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 9297942725255005323292) (lf 105015777091735) (lf 105015777091735)) (node (lf 7852499029) (lf 9371909871923351961676) (lf 7852499029) (lf 7852499029)) (node (lf 16980549861) (lf 1108015258960576620) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286299) (lf 15033983072) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 117659824472116) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 1044920335097200652) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 8707502790911056789516) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3522863) (lf 8560172052492199690288) (lf 1597587)) (node (lf 33538124849165) (lf 1144052856904466556) (lf 33538124849165) (lf 33538124849165)) (node (lf 118210990497927) (lf 9298167914032467279916) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 140748495478820) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758472325) (lf 3342697) (lf 1153052360450097232) (lf 13758472325)) (node (lf 3557187603) (lf 9298023787849274884120) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 7527172402059630149686) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1130533261996294212) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957683957892) (lf 1143997876692082712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 8265006121918684200988) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653250196) (lf 85221546491912) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 675621309442588680) (lf 16577880279) (lf 16577880279))) (node (node (lf 157234323701774) (lf 1135001675037114412) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523358271) (lf 139650862661696) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 828747553117241358) (lf 15101305045) (lf 15101305045)) (node (lf 17249067233) (lf 9076861011850404134926) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 9003074054247129382960) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 98966247473176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 7527172397661583638574) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026924173) (lf 3309943) (lf 14026924173) (lf 14026924173)) (node (lf 64325255864341) (lf 9298167903037351002136) (lf 64325255864341) (lf 64325255864341)) (node (lf 1504246260973486094) (lf 7822338327135587500096) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7315726385) (lf 1130534361642156102) (lf 7315726385) (lf 7315726385))) (node (node (lf 819738705199775878) (lf 954852741669879836) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 864792845495992472) (lf 9371900838335818137628) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999917328870719638) (lf 107762541953032) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001705) (lf 828759092217905160) (lf 17249001705) (lf 17249001705))) (node (node (lf 1351843) (lf 900825483422752832) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 138552827412566) (lf 4362543153) (lf 4362543153)) (node (lf 141302345490641) (lf 792718756500865044) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 9076590800270807924758) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 1153055657374416952) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 7895981166252251250712) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 127556839325892) (lf 9372080992216517935150) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449976939) (lf 1130531061630828592) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 6641602571436743295004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 7896125307828606435400) (lf 123159329734856) (lf 123159329734856)) (node (lf 16309182643) (lf 140754334384208) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893641) (lf 12215148598) (lf 1677893641) (lf 1677893641)) (node (lf 1466523) (lf 138550008840236) (lf 1466523) (lf 1466523)) (node (lf 1549291054145536024) (lf 17181138952) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 1007723) (lf 140750642249736) (lf 1007723) (lf 1007723))) (node (node (lf 8412526040113556504708) (lf 1144019866924638272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1130538756333289492) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 6789194542823244169252) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 6789194543922755797030) (lf 1138821)) (node (lf 11745468587) (lf 1008922875703066708) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 9371846803936382615596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 882795697320525860) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3473755) (lf 8781695123058330501190) (lf 42334217805837)) (node (lf 35737416622125) (lf 9297969744653746339864) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827885064449117683724) (lf 8265096207105371308084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 1130537659237564472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 918823944382414872) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 7527082315773431414812) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 9298122900026426048596) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 1130537662861443182) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946329101) (lf 17046986878) (lf 1946329101) (lf 1946329101)) (node (lf 16980123837) (lf 112162400469046) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956932425629850) (lf 1071941932861472780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1720444884832075838) (lf 6789194529629104635916) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 8560181059691454447664) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 6641530511643681980440) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466154191170060422) (lf 7379508373079091216430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 1130504672680280102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 3457393) (lf 1153052362060709992) (lf 95118293049477)) (node (lf 16308936883) (lf 8265042148516679974936) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 8265060179407863906358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 1130537660042870852) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3691192343) (lf 774704902311346204) (lf 3691192343) (lf 3691192343)) (node (lf 1405158271937331224) (lf 7822320292945868685340) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5839151127) (lf 85222083428360) (lf 5839151127) (lf 5839151127)) (node (lf 17114783927) (lf 140747420631048) (lf 17114783927) (lf 17114783927))) (node (node (lf 532505) (lf 1135002774548742190) (lf 532505) (lf 532505)) (node (lf 516143) (lf 123158724870216) (lf 516143) (lf 516143)) (node (lf 14832804045) (lf 936833944174329870) (lf 14832804045) (lf 14832804045)) (node (lf 17249050817) (lf 8707655917696434176020) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1153029269094957112) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 112160387203096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 9371846805035894243374) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130538757541249062) (lf 16577847527) (lf 16577847527))) (node (node (lf 13959807116) (lf 3219847) (lf 13959807116) (lf 13959807116)) (node (lf 101716973740197) (lf 95667980976156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 9371864829330008408128) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479536) (lf 1130538759688732742) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 963870386017198214) (lf 1008913529384468508) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1007659) (lf 9298167905236374257692) (lf 1007659) (lf 1007659)) (node (lf 9076798001593970114710) (lf 114359611817992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985273) (lf 1062946276330831880) (lf 17248985273) (lf 17248985273))) (node (node (lf 1351717) (lf 918841539252813888) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 7379481350381815316524) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668572) (lf 1130511268542185492) (lf 140752589668572) (lf 140752589668572)) (node (lf 3383707) (lf 8560117995003019984918) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188963496369373188) (lf 3457357) (lf 8781541999571487998020) (lf 1188963496369373188)) (node (lf 97318524477583) (lf 6641611576436974796824) (lf 97318524477583) (lf 97318524477583)) (node (lf 630859) (lf 7379562419573154644020) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 1130534360165761072) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 702645109250031640) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424645268) (lf 7527046286976412385308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 7896161336625625464904) (lf 5704933395) (lf 5704933395)) (node (lf 68727329169461) (lf 1130534363923857512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825410069) (lf 13423108168) (lf 3825410069) (lf 3825410069)) (node (lf 2056347) (lf 109962840309806) (lf 2056347) (lf 2056347)) (node (lf 1007691) (lf 1130484879725854732) (lf 1007691) (lf 1007691)) (node (lf 2056427) (lf 1071965570347876360) (lf 2056427) (lf 2056427))) (node (node (lf 10846928735012479320070) (lf 963880284506996808) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728707) (lf 7379517379178834346028) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 747682760361295894) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 8781478931584518651940) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 8707908129171172032550) (lf 1138823)) (node (lf 15772016811) (lf 1144030862041055299) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 9298077842039919706156) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 936838892849070116) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246859) (lf 3514795) (lf 9076861042636729712710) (lf 10537246859)) (node (lf 1369129474381430828) (lf 8264961083723387158552) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724082829) (lf 9298167918430513791028) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930401964) (lf 140754334187576) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339626117) (lf 954870333587488792) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 9371756723147742019612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 9372081013107238862932) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 140754334629998) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 121506572181645) (lf 810742501865848876) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 138550679928886) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 1107970729880502284) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106334) (lf 8781713105571002810380) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 1153030368069730352) (lf 4630618117)) (node (lf 130303739125901) (lf 7526974227183351070744) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 8264961095818015064110) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1130512369261789222) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 3228021) (lf 1153055660864077932) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 9371864807339775852568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436432399) (lf 9298167919530025418806) (lf 5436432399) (lf 5436432399)) (node (lf 1144045712696983726) (lf 140754334285892) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546404981246148614) (lf 819744752848519196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 7822338307344378200092) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 90170355646472) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 936831191234035720) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6509797401) (lf 918833285130903604) (lf 6509797401) (lf 6509797401)) (node (lf 12953575599) (lf 117661435084876) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1071941932995690510) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 9076861015148939018260) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 8707800052675719594040) (lf 2617368583)) (node (lf 61026184060967) (lf 138548666662936) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028745) (lf 7896161322331974303790) (lf 7047028745) (lf 7047028745)) (node (lf 16577781927) (lf 1130504673351368752) (lf 16577781927) (lf 16577781927))) (node (node (lf 13960085644) (lf 3441021) (lf 13960085644) (lf 13960085644)) (node (lf 103916265447589) (lf 109961632350236) (lf 103916265447589) (lf 103916265447589)) (node (lf 663625) (lf 9371900858127027437632) (lf 663625) (lf 663625)) (node (lf 1990771) (lf 1130531063778312272) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301653) (lf 11544059948) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 6510272585) (lf 129752774836232) (lf 6510272585) (lf 6510272585)) (node (lf 1153056760913526968) (lf 1062950674377408520) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10773348927598900822020) (lf 963875879145463872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595545776) (lf 8264925065921484406828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 843877) (lf 1130517865612050452) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 1153022669743390742) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188989885655097350) (lf 3408207) (lf 8707908145663846449220) (lf 1188989885655097350)) (node (lf 131403519221903) (lf 7822203197156533583896) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980235) (lf 8265006135112823734324) (lf 13758980235) (lf 13758980235)) (node (lf 8389501035) (lf 140749300785200) (lf 8389501035) (lf 8389501035))) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 9297933718055750565916) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 9371909869724328706120) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 1130538761970434152) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3825410057) (lf 13691805772) (lf 3825410057) (lf 3825410057)) (node (lf 4362575917) (lf 123156980039726) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 792718755963994124) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675216444) (lf 1062963868517138440) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059360903) (lf 954875276826345539) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 7379562415175108132908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 936833944711200790) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 7674737337554715590692) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 9076734923155465437220) (lf 90119)) (node (lf 1035923583015338118) (lf 1135019264605519939) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 9298023798844391161900) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1098963531296833558) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3178841) (lf 1153051260133146692) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 6715425574329711493144) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 7896107282434980642868) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 1130517868027969592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190675) (lf 819744752580083736) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 7822203199355556839452) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433491) (lf 8265096220299510841420) (lf 7852433491) (lf 7852433491)) (node (lf 16443662517) (lf 1099008061853302892) (lf 16443662517) (lf 16443662517))) (node (node (lf 101165338640532) (lf 15033172003) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107765) (lf 109963242962996) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 1130512367516958732) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 1108015258624950280) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335435) (lf 3408175) (lf 9076626843361478115376) (lf 1335435)) (node (lf 26941055082509) (lf 1135030262339436640) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839052807) (lf 8265105209906579554348) (lf 5839052807) (lf 5839052807)) (node (lf 15638241445) (lf 1130533259848810532) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3211625) (lf 8781713142954398154832) (lf 112711552835723)) (node (lf 105564995961004) (lf 7822284261949826400280) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724033677) (lf 7822284278442500816950) (lf 114912724033677) (lf 114912724033677)) (node (lf 1040495) (lf 1044942876092203076) (lf 1040495) (lf 1040495))) (node (node (lf 7822122132367603810436) (lf 1134996726496591896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 7527136358968959959068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 107762542403652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386390102) (lf 140753998405750) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 8117414155484147122316) (lf 918841537910636588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 117660629778496) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 738675560569667598) (lf 8389369933) (lf 8389369933)) (node (lf 17249067261) (lf 1153022669206519822) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 8781695110963702595632) (lf 11074117765)) (node (lf 103915460010125) (lf 9371648634557661675544) (lf 103915460010125) (lf 103915460010125)) (node (lf 4899528713) (lf 8265006131814288850990) (lf 4899528713) (lf 4899528713)) (node (lf 7986798663) (lf 1062940781927301158) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222791) (lf 3211639) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 8265105198911463276568) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449698319) (lf 8265042170506912530496) (lf 7449698319) (lf 7449698319)) (node (lf 7449944113) (lf 1062958374113345606) (lf 7449944113) (lf 7449944113))) (node (node (lf 118209782161559) (lf 900805692213452828) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526453) (lf 7896161312436369653788) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 138000520839176) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001717) (lf 936838887815544840) (lf 17249001717) (lf 17249001717))) (node (node (lf 319523) (lf 1008906383028650038) (lf 319523) (lf 319523)) (node (lf 1144019871287656622) (lf 123159530176596) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 738675560972320788) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7305703369191469744150) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 9076861034940148318264) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 7084324427007554584600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249747652) (lf 9371909855430677545006) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 936845489918836784) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 138548935098396) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 9371954901322555981888) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 1098992668690514000) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301641) (lf 13087653934) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 116559775957036) (lf 1564827) (lf 1564827)) (node (lf 5704851481) (lf 138005084798984) (lf 5704851481) (lf 5704851481)) (node (lf 1024123) (lf 1044942872669356040) (lf 1024123) (lf 1024123))) (node (node (lf 1026919682631049378) (lf 1135012667535679552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 7527082324569524437036) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1071941933398343700) (lf 843843) (lf 843843)) (node (lf 3244301) (lf 9076861016248450646038) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 9003074047650059616292) (lf 548875)) (node (lf 3154485291) (lf 1144026468625399884) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 7896107278036934131756) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 747687708499165220) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3342681) (lf 8707800060372300988486) (lf 1155085)) (node (lf 8781505959783715618958) (lf 7822230218754297856024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 8265060178308352278580) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1130533261190987832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283283) (lf 878307490654584856) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505339063) (lf 9371729701549977747484) (lf 135802505339063) (lf 135802505339063)) (node (lf 7852433477) (lf 9298167931624653324364) (lf 7852433477) (lf 7852433477)) (node (lf 16980549845) (lf 1130538762238869612) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269907) (lf 16912769148) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 123157382692916) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 8559955859918876213260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 8707746005082144538672) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 85772107743256) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 9371954890327439704108) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 140754334023716) (lf 16443547845) (lf 16443547845))) (node (node (lf 11611119757) (lf 3285391) (lf 8781713156148537688168) (lf 11611119757)) (node (lf 7717953587) (lf 9371810764144247308312) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132676) (lf 7896107283534492270646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 1071964473856475204) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957885309060) (lf 10940022812) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 9298023790048298139676) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 137998104625160) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 828743699054886920) (lf 16577880247) (lf 16577880247))) (node (node (lf 237593) (lf 1135014320024813612) (lf 237593) (lf 237593)) (node (lf 4228309039) (lf 112163608428616) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1130504671069667342) (lf 15101305037) (lf 15101305037)) (node (lf 17249067201) (lf 1153051256509267982) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 9076861030542101807152) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 100065759117336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 7822320302841473335342) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1098969578946330662) (lf 16577798375) (lf 16577798375))) (node (node (lf 14027202703) (lf 3342711) (lf 14027202703) (lf 14027202703)) (node (lf 64324987297813) (lf 9371954879332323426328) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504262754050588686) (lf 7896125303430559924288) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7315529777) (lf 1098987171132375110) (lf 7315529777) (lf 7315529777))) (node (node (lf 963853893275631750) (lf 954848888547205148) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516147) (lf 8265105201110486532124) (lf 516147) (lf 516147)) (node (lf 1108007568553951382) (lf 138001863180296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001657) (lf 882802288551657480) (lf 17249001657) (lf 17249001657))) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 139652339056726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474257) (lf 828747553519894548) (lf 141302345474257) (lf 141302345474257)) (node (lf 3482023) (lf 1153018271696814102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 7674737355146901635140) (lf 13355901063)) (node (lf 97318524510375) (lf 8264916047727113371672) (lf 97318524510375) (lf 97318524510375)) (node (lf 127557309112518) (lf 7896026217641687826484) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960235) (lf 1062946279485440048) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 6715389547731715719196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 8265060189303468556360) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1062977065811017832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 204821) (lf 12885426211) (lf 204821) (lf 204821)) (node (lf 2056371) (lf 139649520484396) (lf 2056371) (lf 2056371)) (node (lf 1549291054011318296) (lf 17181925384) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 2072827) (lf 936857579513495560) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 140747891441684) (lf 1925349) (lf 1925349)) (node (lf 3326231) (lf 7674638258362913259556) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 9076590809066900946982) (lf 1204357)) (node (lf 11611234443) (lf 1135023662652096579) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 7822338316140471222316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1130511269615927332) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887652997285959254020) (lf 3490139) (lf 9076843028238220197958) (lf 9887652997285959254020)) (node (lf 3288719405) (lf 9371756720948718764056) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 9298113875234985246772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 1130538758749208632) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190661) (lf 918817891968114712) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 7822230220953321111580) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 9371909876321398472788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 1108016360619688046) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537050976269) (lf 17047249022) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058221) (lf 116560447045686) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1130534357749841932) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 8707691942095406694412) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 8707755012281399296048) (lf 2483101701)) (node (lf 97318390292645) (lf 6715317487938654404632) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 8264952088618760306734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 882796796832153638) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3482023) (lf 9076870070726705397868) (lf 112710479093893)) (node (lf 12282388627) (lf 7822338305145354944536) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 9298077847537477845046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 1107993270875504708) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838675991) (lf 878296495806578716) (lf 5838675991) (lf 5838675991)) (node (lf 1405158271937314840) (lf 8265042150715703230492) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 7986667591) (lf 137998641561608) (lf 7986667591) (lf 7986667591)) (node (lf 16577781975) (lf 792716001010696200) (lf 16577781975) (lf 16577781975))) (node (node (lf 794649) (lf 1144009971319988270) (lf 794649) (lf 794649)) (node (lf 8523341871) (lf 138551887888456) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1044920335231418382) (lf 16980353237) (lf 16980353237)) (node (lf 141304224555201) (lf 1153022669609173012) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 8707755016679445807160) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 116558433779736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047094345) (lf 8265060175009817395246) (lf 7047094345) (lf 7047094345)) (node (lf 16040911047) (lf 140748629696550) (lf 16040911047) (lf 16040911047))) (node (node (lf 114361021612172) (lf 3375485) (lf 114361021612172) (lf 114361021612172)) (node (lf 99517816152213) (lf 98966515908636) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 7896161332227578953792) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260282928) (lf 140750777180230) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 963870385950048390) (lf 1134992876326379548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104751533025017898) (lf 9371954881531346681884) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510272597) (lf 138002668584968) (lf 6510272597) (lf 6510272597)) (node (lf 16443580601) (lf 140749299908616) (lf 16443580601) (lf 16443580601))) (node (node (lf 55528894341157) (lf 954868679756505152) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728433) (lf 7527055302971760164908) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564942032) (lf 891797948303196180) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178761) (lf 8707691947592964833302) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205143286557491204) (lf 3490125) (lf 9076689904751377694788) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 6715398552731947221016) (lf 131403519221927) (lf 131403519221927)) (node (lf 876619) (lf 7527136372163099492404) (lf 876619) (lf 876619)) (node (lf 16040943787) (lf 1098975076504469552) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122323) (lf 878287699444989976) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 7822194192156302082076) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 8265096218100487585864) (lf 14430150867) (lf 14430150867)) (node (lf 13724936101522781798484) (lf 1099005862830047336) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3825410057) (lf 13423370312) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150015983770) (lf 112161863598126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1558312547454173258) (lf 698140415009931276) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 2072701) (lf 1107994367903711240) (lf 2072701) (lf 2072701))) (node (node (lf 10847144912193109418018) (lf 1135017065582231619) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 792718756635082774) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 1153022670682914852) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 9076861025044543668262) (lf 1204359)) (node (lf 15771984011) (lf 1144030866671910996) (lf 15771984011) (lf 15771984011)) (node (lf 5839069255) (lf 9371864818334892130348) (lf 5839069255) (lf 5839069255)) (node (lf 6778560549) (lf 1130517866685792292) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988683) (lf 3162467) (lf 1153051260267364422) (lf 11610988683)) (node (lf 106114751783085) (lf 9297978751853001097240) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871749) (lf 9371954894725486215220) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 891820488761327684) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 963859940656201752) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 7379517370382741323804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 9372081014206750490710) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 1108019659154571380) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 846763051944411276) (lf 864785697394393132) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 139650191573046) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 140747891376140) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099734106302) (lf 9076861010750892507148) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 8560226095687728234544) (lf 2483200005)) (node (lf 103915728511141) (lf 7822122132363240767512) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 7379562416274619760686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 936839992360697894) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3277173) (lf 1153056760375722092) (lf 1171471)) (node (lf 1482805) (lf 7896161310237346398232) (lf 1482805) (lf 1482805)) (node (lf 7449747527) (lf 9371954895824997842998) (lf 7449747527) (lf 7449747527)) (node (lf 7449976937) (lf 936857584546742342) (lf 7449976937) (lf 7449976937))) (node (node (lf 100615582834835) (lf 864780749122306076) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 7896125283639350624284) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426780905495) (lf 137999715434504) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1044917583901540360) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6510092317) (lf 1008905283517022260) (lf 6510092317) (lf 6510092317)) (node (lf 17114341567) (lf 123158993305676) (lf 17114341567) (lf 17114341567)) (node (lf 16980353181) (lf 1130534357884059662) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 1153051256911921172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 1153035866164822072) (lf 4764852231)) (node (lf 61026184060943) (lf 139648178307096) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 8265096203806836424750) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 882802294390292528) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 112160655638556) (lf 101716973625493) (lf 101716973625493)) (node (lf 794705) (lf 8265105220901695832128) (lf 794705) (lf 794705)) (node (lf 7986913395) (lf 1062963871671484496) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677910037) (lf 13087637548) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 100067101294636) (lf 1548443) (lf 1548443)) (node (lf 6510272537) (lf 138004547862536) (lf 6510272537) (lf 6510272537)) (node (lf 140753999134904) (lf 1071957873766367240) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 9297942734051098345516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1044920335634071572) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 1153029266813255702) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989885655097348) (lf 3457359) (lf 8781695121958818873412) (lf 1188989885655097348)) (node (lf 131403384971431) (lf 7895990173451506008088) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772246155) (lf 9298023803242437673012) (lf 15772246155) (lf 15772246155)) (node (lf 7315693645) (lf 882806692436803640) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801187861) (lf 774708756306296856) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 9371720694350722990108) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 9298167929425630068808) (lf 16309182611) (lf 16309182611)) (node (lf 112434676543674628493180980) (lf 140753058881640) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 101715094462613) (lf 14228414548) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575901) (lf 138550143057966) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 1130500272888872972) (lf 2056413) (lf 2056413)) (node (lf 14020088513050138345532) (lf 1062977062656868360) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875364007) (lf 954875284275494988) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 7527136367765052981292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1044920335768289302) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 8560226089090658467876) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p38353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc42175235915e1fb2919c06b08650bd6399873502a10bc617a835b05e148c62d6922f8b82174a896c071225948b608a85b90a4d48ae27286a0918f17ac39388a111aa231a914d22718fe0e2c5f1522787020dec1be8bee82ab15fc2bc83c30f4105460aa801f02a1465639a9194a44b073402381e4a447038c09246a18b5a174a34ec6a10bde1a72910c8df104322dc410521f8c7a198a90ed0090e8e401290dc20f04d5486631981eca42f146c2ca521584d6236646c88db104d0c3e3aa85d886130c3c1848376a4270f0418e52118c5612b4350520f90e6236c43e50db84d61da486d520590a222b240ed20510394836315911683b7071401d822f03b5482e071812aa413048417752078d4e414a821c085005d40fe82090430d7e40fa8e8c35723a2235a902c8db11d147fe08691fea407197410552018f72176224dc3bd0935176e1f785ad0b5e106a2ecc5db0af21762475c8f1109f0d5c42c884e907b23ac468883ca3ff16e486141a5831a06928fec8691177235445d51fb8f321aca8fcc1d1042e00ba8fbc2fd03f547d61de83daa3e7008430451f184ee1ada8f7c3e900ca10a237fc61d03be1bfc8f6c80d117f22bc45f51eb85620dda8f4c35f06e209328f3c1cf0cb218228f2c1c702c20c0403a91e383f6478635d87d6a3bf01e4404c80923bb23543ec482f919220ba8edc6bb1149476603c91d790ce475646987d6a3a70854143488591ba234444250cf8ece433a374c6090ee61ba42ca51d191ce211a8e7c3a9079d47361c0877aa39716743bc51c987ce0ff28e3c8d310cd47162c085930961470e17e8b92a38307140ed51bf964a06d451d477b8ece1dea3bcc7670ef146f63b383870ef546ee1f38611089a0ff28dcc2c90c2600fc0ee51b78c221144331483f8666204c469883ea36b16d420184b08e331dc42e287430f411c2638c87090c1146ce1c586870efd1e2e3b883bf0b861ec43d08655072a16c43c5866f025d46b62e191ac8937085414f828c892b12542b8849aa3631dbc2db870f0f1946be2d38681219d46b63b887b1077e1e8a1f2c5bb0f1504be3b787890f161b943148608825304a400b812e87c70f941ac83e28f87013420a47c180221f0c3e051ab8cea12028d3c06f234d46a614f9104a34f0fc42a4865b086d46961e287a4a347189420951a18c4e19a28cfc56b22d21f728cec61303b5466e52586ad14bd46660e783110411465e1a18762a32b0f0c3cf4843839e194c10347c78a0610623dfc83f10861efc3e388c51152464e39485df0cc5464615c8376a31f1c5c3b0518d87e2118c3288434a3170ac418f5189809a148409542e78c5e013c11f82e703d921068b88840a30f234c452488b8f8e222c2b5518581c6054a3d2c7710f49460e4578842a3030fbc0e6804f005d45fe27b8594a2fb140c2b5517b88c245aa8bcc62b0956106a88ec21504992306004800122391fa646a87e88f971f2c4604dbf9b7e36f42ca5177a2e2229a8bac633009e105a8b9c89b10c54476080911d0ad545c646a8808a2df14bc2b5516d88c645ae3289164902303941bb47cd8f9a2042046c191011909ce139826f06ed45a6457888aa2cf0fc4218516587e210ca8b1c65722c3197c144515787e2455a8afc02502ad45763e787fea1b300940a647958ed21a9c268879510ff436443f515b8cde1aca8acc87b11ad455e32f8432a2ab19741045153839e082a8a8c0e30299453e27285d2a29b0e740d1411f823e0434017514b8212046401741a38b72068a8a4c5b50a49451e1f88436a28b0fc432f8436a25306348945143839e197c105514187260f8289fc5af09ca12c289ec7ad0f5e1e9c672485f90be1f9e46487e6a2770e541f051398c22185c36d51378696297a893c18d224d21ee473887aa26b16c42d98b42a26716bc258511da23a1fa2898c76f0f1544be46a885ca25b197c10447cf8f9e21fa895c8db103944660c69118a25316f4893c39303494496431889b101d448e1c890fca24315ac88fc85d223b235444440bb8b7a02ea88cc5bf22311e7e3b8879ea237217446a88a6a2330e840d251178cde1a6288ac8e50dad444e41a88d111b9444632a86b2a21f0854144510d8bf217fc359510b8bda17bc35946d98d4e1e4436c88e591ca239c4585109a1e21a0c46f86d7116b1f3c45a50f1871243c2883d0c911ad1e463b486a70f2144161c883daa2070d148625101864e0dac14850ff83a2074c1bb50fd842a094a87dc76f073e1a543c650e38ece438a872c3a721c91fce46d87f2a1f343ac1e750f787020df4609483391b620ca87ac3f10cae01bc21950f38d0608d2878c5ab0d061dfa877c2b121db08541cb8376a1d7433442a50e98732044c86150e7834a06841cc812aa1cb0aac18150e38b561df2870c11b0315437e317841890af201c35dc8d310251ae635c85f70d751f4e3e98856905b1f4c41650dd8ed21e5244fc7bf113e17aa86dd0d70f29436645b88eca1af23b4414c8b7105143563418c14904b239c41250d381c600ba868c4f70a4d433e36b877f1166433646d88d88ff7239c3fd50cb91de200644e8800a193239c47250c786b60c7a3eac8e511da1f543e788d710fe1dfc2b884cea18b0e3c1ed47f791ca239c42940bb831a02ec1ce81a48fa31f443fb41a3831a04540d150c3831a068a860c47b095d) (ReplayFast.packedGroup 6 0x4b940a84ab380b6000c22e8ab31f6605cc95c926925a2401a559c00308ba4b945598fc100da0c448c252e580b6000c31e83e908ba05640bf92b91f824b8e29c8428a0873d1c7fe80030cc211bc22e8ff102fa2ecc29c85371f82401c8218fb3006a491490ec60f2439410e7a3800308ba25d44bb829301c6036c06e8067008a410a970c65f0cae3fac8019255838e495296fc00300e201ac7f592d71f494b6e02c92db039e3faa96ec071086d4b6e02c80571fd63f0496cc31122594b5e31f88cca5ab01ac8a352d38c1e487a93fc65d24fd4b4632e92cf80061b3436390012012400c8fdc66f23f54afe3388594a57b19bc3c18696a40b48143f052b9800611247ffd2b910cd000e7a38fff257a1944001843908a64afa966c0df02be04f2965d1e100e9178e2a285e2a5931944963c43922c94b161f8806f0a9210d2961c5b50a4d1066290841891130164324888888670fc40388432a583193433452bfa56e3fe295ecffd0006111c7a352b78c4a19a2941c2fd107e01fa423c02501911fb610d82868c8f239c423835687fb1fb445787dc80073ffc1fe80530c8e01c40378feb1f823d1c94187510eae401c80281690602192429d86df0e52232c46788af10a21f743f78002a50701c47f581c71e8e01bc7e080531fe2059c17d92b725054aee40992b991a61f5c00052b780d6030c7d2528f838e096c941c00123c207d2080c51100820402323cfff07fa4a0c323527582e6144c2b5526b8cee1ada466c1c724e9191e7f88ffd00a63d1c947817d0c8e3fac4668fc11ffa192c7a383e900a600043f087df10a2226c4378817085249e429782f702a1233629c88cc8c8f3fc40368fc11ffa3d1c323926aa56b188403e528f9fe23ff40c4806d251d4a162ff86b6919b0fa4942464785fe191a450c2fb24f121761f3817510b90ff61fe8f46911b073c896488980fe1b7c39488a1103114b639d83228a5314a42bd852c90bb1444020856b1112223446a889b10ba23341ff85df0e51497e032925ea51f3fac935864b00ca14dc17e926910da226c46687290dbe4a3a942c64b05f64a12959c39104994ac617d864b00c60fa429c9285a50a10a2957c73b0aa14ab61f78418a55716e40d052a98bde1ada953c58b0b0a152a952c2fb03f547761f7804923b9497e934925f00ff071c03f528785fa0bec9439006a54709d442152a18bf617f4017529d87d20c049239285a4f2497e92f886ca4cf0fc4310804908c2477625684168bc715042ca43fd9ffe0ff42f185dd24ce401c8ee8feb250a016417e81fb1026234c3eb926d82ee00028eed26724da47747f8526da4da4a747fe529f828e062294ec6530c1619a423090091ff21d4c30d9004a537127c2ca52998cde4a5e35992958e561822949c05b24d1495e2308668a3bb1d5c8029007039e194c104919905ee3f043238ffd07e247740b480572525191e0b4864724ad228642888ce90c7235445085ea8f97073c10446f78072143c2a986f70f96218a462c8d311894a4e01c92918aa64a367c98076a4af016c1f485390852219c43588d3115e1f5c3f6800287fb3ffc1fe9257251a4a12947d0050ea64022946c17d00021f6446a885d0ca2188433484611ff200e480483e707fe143c3a99004a3ef071c02c807f8c9247da03ec66f0d35000603e800100fd49fe1898208a4af0ff47ff8ffd00b649fc7f581c70c96495c32787511fe205f403e87df1136205c0fc825925161aac801528b8cde1ada944c17f230949fe7fe8fff039e194c93f8ff123321d447e08209200e15440b4853f24e149fe7fe926d80b649b2937c3cd06690ff67ff926f07fa3fac94280590ca20fc40be807d0fb21f7c46a889b10ba205c94482fb05fa3f04803854924fd4a260e381fb0c9249aa943c5491f810ff61fe92859fe24a0e3ac900887fb073c80083fd22594a0610e837687fb073c32883f105ee4a047e0831706320ff48eecff908c210ca1fec17d00720ff403f8f93a3ba21721fec17d1c3e38741f3803907fe0ff4288807f0a06123c7d987df1f26038c44d8045108a00bc1998087057e0ddc0cdc19b02594a0617b817d00ae01f43ec87e10fbe2354428889b10ba223c42283352502401c29d81b90ad94a0632883f10e7649fe3a48435200a11847fc927d8072154a937d26f1ffd49ee80184c91f4949e60e3864b03f549de3299198a3c7071c0b382fb23c601f293ac25b03f149be937875124ad49ce12c80c8a4af3ff402d900724d2219c46987d724ad49c61a18a58a4df3ff402d8ff124db05f403e87e110a221bc934926ba4ce401a934c3e90c8e14dc21452678e9a4022932c2771085498e0d48fa4a4c322ac331525f9136205a92ec585095d496e3068662a4b3471c452525782f201f292ac25d03f1154e1f3861b0a1e0ffa2a8c5510b06154a8abc07122ad494e27b854ea4a31b943178608a49f14441ff47eb88ba1faa86fc3ef21bd1fae46287eb0c7614ec39485df0cc622ac44d87df02c2493602b8003827a000c03d524b860248da924c03700663e4a559c1690a722aca923c6470a7e10a2922d21f00b6490e455807b064b226c3ef432386460d8c19251b9838a46e291bc1c7246d49064668817038e177c39381f90f1e48fe12c86b8a47b005c009814ca477004c0a75239838e07e48f0807aa46f18fc03081fa885f)) (q (ReplayFast.packedGroup 6 0x7ea128c25106ba095a801c553223e15ba426c57706ae213444b441988a21062800c65b22c910c61f8852f08613ff602084189ff3195c8b24ff18c761f7c9254fef8cde1a5a409c63d1026461c90f4feb8c5647727e0c3c121dd213644e884c9f6719643594fa5857e04aa40cc8511031219e2bd854a9027071c1f4881310ce07ec21482f71e8f14bc0a94e1f860e0dda393c5df0e4d38762e291a4956719bc3044845808246dc88d84188fdf01fc3efd1db0cc50c6e0e7831b22a91f1e43388d30fae01da21bc1cf062619741024209839e0824103830704e50ff60e7927e80073d1c001845d04173d1c4228feb00b2000c4228feb0c7e0ff41f887c71e8e2acc7d9820b1f82150c2a384371ff21fbc455889b0fbe22b60bc8000886f000c0bc919284173d1c10588451fd6000c31f84371fde05a48c98ff91c3a198c92d860f200240148049249115a01ea70ecf4702d24842559cf470f8e082c29791d50fc221444479275208522b63ef889b102e492c3a59006908b0ff410587c70a5e21147a3441987ce184492743fd8f8e14bc7a380030cc23ff423783e90c7a016c214886d10ce226c46988ab0fae4b4c8ea90051f66487c8db860b1ff20fbc026841884171f1c29784371fde3d1c0018ff102fa22b41fe805300b2015c02a8feb1f823e940e7865f0a9209d4803820b05ee1efc3f5c8510fc200021fecff1115a0fc47a3817d00061f1c1fe87eb0a8615242a390070c76464c7fc92110fdf01340018e1f1c3a198c92d860b0c1e40048028521083645e494d47eb9fe222b400187c71e8e3f043f790070fd610b40388feb250e1cec5c947eb8f8e000c7f888ad1e8e3f043f790071566196c21b8fef24061fac31c863f20063fac13b820b0e861ae2901cf4702fa4842559cff1039e3fac943873b12d90ff67f888ad1e8e000c3e3852f1f6647543f087df10a2226c40b83fd0a92401c03f87bf1fd60bdc44643fd8f8e14bc7a38ff100063ecc8ea87df1136205c45684371fde3f043f7924107fa401c7f582f7039e01c4901827524c522b67a3817d00061f1c29786611ffa11bc1f4863d00b610a48c9886d10ce3fe444d88d311561f5c331925b00f6182c80091dd24911f1e7a380030f8e487490290070c762acc0bf80e3248601bc96c92891fd60bdc0e3805903f6206442888ad25bd490e0019205200e19847fe846f225b14dc5d94ab3a40a401c90e87c71e8e3ecc9218ffd25b23fac02c8f47240a401c7d980030c761f1c8ea87e110a22aca804d12d0f064022921c05b24d2475c8ea5205a43a1f1c18a92051f6605fc0a852058f8e48747a3800324863ff432d806f0e9646648028feb0c1e18fc02c8663240a4752921c173006a000c922860f248548767e08f4702d21f1c90e8feb0002000c31f87e10fbe214444d88ad102e198c925860f200e490e3a59004a43b3d1c0b487c7000619849388ffd08de14e45d9521787d24b8a3e3cf4700063fc40be87c71fd618fc90e9217200d48767a3805902fa4aec03f52178fd64846455889b0fbe00028c9c039248646da896c24524211fbe29d87ee8f8f1f1c443c0712289147e28f92168fd7000c90e86628f8f3d1c7f8817d000619847fe846f00b6464c7e087c7200e1fac7f5912d00011f1e02d80030c7a05f4934853710da219c4fa889b11a622ac3eb88870cc646dc03d856b0c163fe401887c68fd73ff421b87eb1fdd464e7a38ffd02fa14e48c947ef85fe059c3df88510fdd1efe31d87bea4f714541ffc3e707fd49360e381faa483071c31f92a4a327000c31e83e91e8e016c7ff8428a25b071c001863d0fc21f7c428889b115a205c0fc825924b640043559003119f195494547eb8fd601b40e7831b24051fae13a827724f510de7a38179086d1efe45688cf232510de7a384370f7e44b47e0800308ba14bc3f58ffd25b621147f58549200e0004001863f0fc21f7c428889b115a198c3639241200544b6001852f0fd63ff44228feb25b611740b48001000618fc3ef889b102e4b8492592cf200d2116001845d039e44b496c82f7108a3f0442881690fdf1f843f7924c956722b4331860f2085211646788ad00060bdc18990070c76464a3dfcf47086e14bc3f58ffd000611747f8817d108a3f042a490070f7e22347f5928715651efe001852f0fd63ff47f888451f821524803863b02fa117417b87be956718ec3dfc7bf24dd2116001845d00ae21149688fea908b05f429787eb1ffa000c22e81cf225a000417b817d0fbe226c422926e87fb015c8ea83fd25991fae001845d07d218f402d842902f24ae221bc0031e8e117455987eb25b64b747e092d91fd618fc21b88191026214446988ad0fae47547d9817f01c64b7e8db86631ff2183c80282e323114b660e792d8a5bb4b6c001845d02d249c47f592bb086f000c31f83f125be4b8421b5271839e44b418990070a7649c28eac035230b05cc03d5043a00a1d5480447eb95663d1c7f887eb20863f023f5c17d0006117496e8feb039e44b48c282f7200e00048ea87eaa5bb015c001845d25a318fc8f151858cb60fc496e504380de0fc400186c72006195c21b4ab380063d1c22e86611ffa11bc31e805b20862acc7f581c7176614dc80391851f6600d40b9807b0fbe226c40b81f904ba400c32a92cea30b000c22e8bb30a6e401c29c8fc1062a) (q (ReplayFast.packedGroup 6 0x4ddc03c87d709921aec7d69143203e1aac0fc5355a6aa42149a98f8726123e7c0199377091201e43ec912f2392186c9c3d0bf0ea642ea9aac627216e4d549c190a90cd24e1623084bf21394e0e2328668a6ab42dc3289354a703033c854537f88f619e29bec2b106414dee43287e100f14de632891dc9083210419953779f0e016402a901f22863eb29bac46321394d469a8845326d14c260689308a6e705e47c35371864a01d29b7c17d1f0d4c2685490b701964c229b6c2fb17254dae1ec90bea6d31894842536781963eb29b2c64500b24d8e132936180f24d7e8f081f8a6bb114c7c3535b88c647729acc1731f0d4d5e0be9066a6ab427425f84c92152033c7d6527ba4f642ea9a9c62726a310e47c38447269f42749a6c6510cd14d2e036931284e70b7c0b98fbc846f3e1c0b3815b20ce0b7c7de4209a69608242f681eb03d20b5411b827306ee0c2c101534b847e0b740f2534988c619a29a3c461082d4d163ac90bea687197c1035341887219a299fc1611f0d4cf684e84c91f594c7698e824103d248942f685ef05aa0824139801d040a08841858376a63b0b7498e533b89122eba99cc03b044e470299bc0410592077299ac06105f64932999c63103d54cc62bc854ea65f0e5c87e532d828203b2995c3cd17414ca631381e8a64f160c2e953258086187c99082c9264721943e681dca64314441ff531f8e2e14a298ec24703c94be697c8fe6a6371b1c85853198d8e413a98bc539088210a298ac61f238244941ff53138ca6189c3e5820703d63f040f453118c6607aa987c39107b64c361b28252a61723ac3cb530989863eb2983c63303d14c1636290a8a60709040f45301912a14e4445c88b10d54bfe97d909ca5fb088c120889b20214bee26090a8a5f306a47d652f78982427297ac11307324bce2de90c2a42f184c3314fa580860ffc0ee85031f4920ee3ec87d722e21aec0ee91c103f249341c182c5041e0ebc3e2883b060512e602c91d4896712cc2be84b887f701041fd519d8506467244ac063242d218638186088e531b7c2a98729112a2182978c33f07b508f611e92ef8ce6021a976c3bb07b9087610e8608a5d7148420d52e98bee1a5a973c677010f021c11052e58e2e148a971c64d2515217e30b8081007a08ac04d885f23914b862c1852487f714441fd52df87860dda2b6d2690a6e15b296ec5b10f094b6e1718522a5af195c8a352d38b5a1492968c6110cc54b3e2d784aea59b45a42b748af8cde22ba962d12f114e46da95dc60f0cc5498e01e9262a573186c1ff52ab8c4a105a952c393218515b643591690ad94a8e2de81a0a53b17748e4529b8b0a174a949d1692513172c2b650df8a42437a943c47d01194a0e70c8e1b0b2944061e09100a4ff12248e452798c4219a293bcbb509c62eba93ac05d25ad49c631f81f8a18f431c1ee5263891246ea928c7650dca1d8a927c62b082d492632686690f5a442a923d10b2581491604e802ea4871ee41f152418b660e640d252398f5a1762919c2f70e8947962d981a0a367160c29351af84ee467632c8206a2132aac0d88a42a1e71d4c1f144358cbe10d2878c6510869030606087c08fab1d9c3ea50e780ae479237bc4530ded439602c9238a087112492246ff838a1bfa7fec767235d239e0c690e691b71d9c88447ef8c7e1fba46ac05925051e5626f879491a70e2c87948d187de410a465c44525a5232602a92d691130bf444448b780b22332457c3ef24a1228e032929c91430fa4923489d80ca228244dc1c5233922663b391b28f171e2c8d647818ece1e020efc1c503bd07660e281d883bb07140ee43fb87ce0fea200c3e70801225e19590e483eb071c0fa442987d210a20fcc1c703f107de0e381f68f2f1da43cb47938ed21e4a440c76721e11df63b3877c8eff1d9c3bf485988a23ff2401c85910051fe642c87f8909722744254877913a2202428c89d10ed1f8642887e08f93226c3e4486d913621b243ac8b710e920d646888349093236c42447c591b61f12439c8db10e5224647388909073239c41c4895915e232a402c8c910091f9646a87e48f7b234c3de45eb914617aa2bbc8990aed224e44a8576912322442bb484b912e15da424c8930aed0d5e42583568f8b21241ab40118f8a00423dec7bd00211f263e48010a43b17fc34c5219831a4aaa908c657085d48160329278a407111c94951dd87e248ca8d5c1cd2431076e30c81daa3530fcc8d543e58ede0f923e1c3ef0f85468e1de91a885cf0734173517987de45e28ccc3ef2345464e0369198a30f194c8d051358b5e44d2076c18f01d91bbe3b986ee84430744110479d8ee21e723d0c7710f411e8e3b887a2840f073c1034205839e0812240c3f30901067e0c6819e834306340d041a7831a069a0f6c1cd03d907ae0e681ea83cf07340f341e9839a07a2101c1cf040510561f7841488370fbc20d46798eea19e23c4c76f0f111e1e3b787868f0b1dbc3c2443587e210d215ec1d3057914061fa850083cb07340f2478d8ede1e32871c38d21c5105e1f7841688270fbc209431b80da0c6a8bac65b258945560369276a28701a4951471987861c6288fc071228543ee1f79174a1df16ec87d5043894e105a804c36b06ca0c7a803c02f0bf6081a802c2bf2445211622888448fbf1b943a242578c2207ee31f81c70fbe) (ReplayFast.packedGroup 6 0xf9c30883ff01fe03d44b487c08503182c319863124f64212123cf87047e082432c8f0f1e160b947de918920224be40369193040e1f2c833828104fe0c5c0b88377209e034c1e68047048e29441c781e4a3130f547c38fad00aa0b947de803500f21f648b886132372077483382cf21761d5485f42e587aa3e1c11f904f1f5a082432c80551e1e3c2c97c806d01c6081c3e5828104fe0c4418b837720ce0b9480880370c264bec03c87d9225e45c47d2935503ba421485d82bf23110b9602582e503ca0e7491143d5841219641ea8f86a5f73e1c022804d1f3e421438c8455101e0c942185265809618c417481eaa16f012420a45478a8e451a38cc61326711316319804f083510ce1dd9102860f02248d4423f841209dc32c8fad1f0e08fc8589265002601c40368205213a3f9c21983070fba460c26286b70d7219dc1e1871920ce0d0c2a8853902d2296238cc2f71fce3e1c194816706420cd41ad82b1079207ac153825501a24bea262d2a9041110ce7c38439087e4da4334423f841219647d68f87047e0c1c1eac439089210cc84e43079f0e01542188f9f060e404401b8078860f082413b86591f0e3c3c7858241008e081c0f4931d00da18cc8338fe7210a059c01c807a847f082413b86591e1e3c2c1839011040e081400986b90d6e0f0c2f7867703d207ac11f91ea860f082432c861307aa427403892c7041209dc7c386590c2600dc3ec917103ba0afc183906726aa42ec1ea909d223e01c43ee916904123e1c8a386b70d7214bc2ff85ef0e3205f42b585030f4e1c7a1eac32511563e1c224921e860f1f648b88f87006e226c111820904ee19647878f0b040a0c2c18386b7054e19dc1ea8376841308249b38f8711560c9498d4209a16e4d9c26290b10412404430993058c72198a930d261086300cc02a807884133e1c85b8209203e01649cf87d70d76131485886ab24e108269cf93051fce131485890b71f0e3c3c785806d0d8e1b1482790a9275e4214027820920ce05f49c0843126794e0626290b1216e1b1c3629381209d4e7e9b393739f0e4c6e9b98000a60b4d9c7c393191f3e00cc02b93a7216e131485893050fae471c35d939f20223e1c02b9367216e13148588639112a05a484e931b08634ebc842845f08614ebe19288ab216e13148588639236d10c63ee91690c66013c21892aca75b0b840f544318a064d9c218856aa757013c95653a98fae471c44a53a782c201ea9d2c057006622ac1928078a73f131485886131f0e015c9b393191f3e00cc85b863902d24e9a9b3cf87098a1174858531b898a42c485b807100d6407c9d28faca63313148588f8708ba131485890b726323e1c98d805526cd4c6e9b984c521624c6c8088613273e42dc31c8f87274f498403d535d89064722930c32524c14c6e85b84c521624c6c7d680cd26094c6e98d935d209d4c6e85b84c526354d767c38055273e01e4023832511564d729d2c26524e14e7e85b84c521624e7c84e8f870072421401b90110c664c149d1c45f11a14e7e85b84c9097e3eb406690a8a6bb42dc26290b10c7209040f4860b0cc54c2630f93208fc7189423288d0898b3e1c9ae909d088e42dc9ae909d0c863e1c02d9309209e131484286250fc6407c12e84bf03f242a440b8465064a234403c80331f3d1f8e2629085216e4d7484e87e326123c3c785806927424e7c25f90a8a743013c989539f8c4a11944688f9f209e4044128822716c54e5e02690de91a3012446844c5a16e4d7484e86431f0e016c3f19309209e3c3401c8079098a12fc3ec87d70fba44bc8b886bb238e460c92a8429203e4e5c808861f26724e761ff91c90b424e6e2789399892e21d44495397a72e22547f353978ca601a43e582f71e1e3c2c989804b1f7a3e1c8aa906702e249ba9c8c61d267145ee8bd9084a71f11647c35363a4fe42129a3c625268d49563229254a6bb4c2482790b70fc64d3c36490a88fc74c2482790b71f0e3eb43f186bb2716407c26184c921524274038916c8fc74d8c83393911f0e4c2482780550fae1f8c03c807526ba3e7c040938f272b4d647de538fa6ba3e7c21c8f87271e4e4e2299084a71f4e44312804d271a105c8088483044e026a9aec4391f0e4d647de804526ba421422c8625271d4e467c38031006e00d48088fbd271b189c9bac2df03d54d8e7c39309209e42dc9ba8f9f26c600c401b803920224214313817d271a1f5c000843908b24e3e46890a8a71b3e1c35d938b0992407c84e807122f54d8e9b190b6a717191445b535585964d529bacf87216e00cc9b1c4c309924d8c9ba90a8a7133e1c9bbc17d00e94d8e7c39309209e015485b84c926c642747f3916b02ce01c403a901f0fae191435d88b6a6c7132484e935b80de45aa9a9c48326a3187c8e4534f8ca24d6a99dc64500664d8a984d30926a242a49a9933b0c4a42dc25f934ea6ab18740ee533ba1523e7c7c390850966113c99d53519f0e4d449aa90850c4a4e249c153559f0e4c247cf803326ee4dec9aa538582f201ea9aad3531f0e4c247cf80330aa642ec31193890cd14d4e9a99011270a4d54854538588723e1c9848f9f00664ddc85b80790fb244bc93f9385210949fe30f927ea6ab10e49c55353a6a64d549c4c65127114d56313866926aa42a49a9938b88c64e2684e90b70c863e1c9848f9f0066)))) (q (q (ReplayFast.packedGroup 6 0x58411b42e78c66421401c9042846f3e1c04c806b213a08dc858844904120b3480f864b00ce3f9c02c82e7102e481400087d7238e121609d842887ab44bc02c81c7007218443e083ff239211e42d084cf066b1f3c44942e790da225216cc20901320b3480f8fe72562419a11bc20901320b3480f806b213a019c7f380130c4e07ac15f823705b2419c44e82fb107d0b6600986270132019c7f381eb046e0264033806b069249ba166c0692339065e41882d081e718fc331409981e6407c04c9085032e3e1c7d68055007201e419288ab04c642c43ec912f0aa64e1a131c63f236d065e7c380992725040e30980370c7e01543ec87d722e21aec44d81dd119249c492682ab0706098413180c18c8e206c11a409981823e7c08190b10fc642a49c7809882073e1c22e8099a6e603cc80f8f871f5a01543eb83250d7622ac04c90b10c7e1174081924d1f4a065c83340998fba45a40608f9f013201347d682091f0e193431287e321524e3c260909d08c24ab4281916b085e01bc2978fe702d215aa081c325115603cc80f8f870c7e117433140c181320134079901f1f5a3e1c06090b10c7e040c86f90bb0c1e1174930410381e6407c7c380c1216218fc7d6843908621f5c35d8055249a0c9445581970206419a0f6c5f92509065e079901f0c7e026402682fb1fce198c071860b0c26183c80890bb05d214840f684c5017604b2081c0f3203e3e1c7d680c1216218fc218832511564622060cfad24d618949608208813303cc80f8f871f5a01547de8035066a419c0b880750fb203048978fe701321774325863f213a42c4037917b01c300d4229932081333eb47c3805501e6407c7de8035066a419c0b880750fae1aec3ec87e9225e23340fc924d209e098413182f9032e42c404c908507ce040c854844f264a4c841fd90110c1612240708f9f0463011c0f441039f0e05c401a80d11f3e06549c38515059a040a04cc0f3203e3e1c19a90671f7a00d47d6805502e201d43eb86bb119a413c0cb90b1249a1f648b8809912d2404204cc6250412193404c866907aa42a20cbc0f3203e0cd48338f871f5a01547de803502e201d43eb86bb249a0be40fc826304c22334827832511561f748c187d922e246e4808848b210a013c31980992152116c0cb83370cc60afc2f080e103d9065e7c38fad1f7a0cd483380f3203e015401a817100ea1f5c35d924d119a413c3ec9171237240442459085013242a422d8633009e0be40fc826304c2096419288ab04121a8c7878f0b1e1a198c2f0860f217e038485d81ed05ce0b640cb808f25ce0ddc1e5879b06ae191c3e2882111ae23a4118877b0f2e1c4461841979f5a3ef419a906701e6407c7c38055006a05c403a87d70d764934466904f0fb245c48dc90110916421406a80998c66013c7c3803500aa05c403a87dd23061f643f487e501a23e7c0ca8081012e02641118483032e106c195848489173e1c19a90671f7a00d47d6805502e201d419288ab091503063eb86bb0fb2071c99a82fb01be179c06081f4891711549684197809e065c8d544858a06040a0cbc2bf066d03867c38fbd006a03cc80f833520ce3eb402a817100ea1f643f281c71e1a088c1208f9f0102026c04b87c1090a122c0cb80e11099076616481d8a4af189492b43359f7a4d148588335209e42fc1ec927b01e6407c7c38fad00aa3ef49a290b108ba12e43eb86bb24e209643ec9171066a413c01a80d525fa0a9a93dcf871f7a00d49a290b1066a413c079901f08ba12e43ec8fad00aa1f5c35d927104b21f9493d80d11f3e02040ca809704460a9a93dd34521620cd49b5904ea313198c7d2c60b0c26183c80890bb009e4eb247cc63327550cd6079901f1f0e00d47d6805524ea205c192817300e909fe30e82cf00ea20240ee424780964e32079c247216203cc833915525f103ce7c3817d01e508fe30f8fa481e703cc8088fad048e462485840f39f0e08fc827827f048e42c47d682090cb201547878f0b230e49ec84283e700724e243ec87dd0fca460c97b806d26961f2c023804b05ee3e7c7de808102e223e419a83330f820a6c0798096a5ef091c85891871f0e08fc13f8f0f1e163f9c0b3926f00e2118c989804701ad49be84e8fe70aa249ba93dc6271e1e3c2c9d0804f08c201b40f5909d0aa23f9c11b926f8a72296213fc24721623eb413f90850c4a082432c866924d7118423292fe84ff05647c38fad00aa00e413f90bb00ea1f6489784530aa509fe13f824721621d5c0c4427f84121964036827f0f951b9e37382bca3133e1c01b805500ea1f648b88969a6aa4e1a1eac46125ed09fe7c3824721624554833806d02b23eb402a8f0f1e160bdc13f896920224c4c01883d492d33e1c02a803707ab01d43ee9183066509fe18b8319041219647878f0b07aa0ddc13f926a87ab04fc17b8f87047e413c12390b102b23eb402a83d5210a00e403a87dd23064554833815924dd0f561ae82bf048e42c48aa906700da073c7878f0b07de18949d0901105960b2485d8fbd009a14840cd802f250e106a123cf871f5a08fc82782090cb20f54123815900021f748c189690f960bdc0d48fe7232649bc833419b808a066a4b4c3d51f0e091c0ac80010fae471c038806d213a3f9c172c63d112903d68978f8700660a043f281e703d6088c0278097210a) (q (ReplayFast.packedGroup 6 0x168c675538fa70e294a3eac7d521b94e1e0ac81b5035e06dc9c09387271e02ec56e538fa7262ccc9c78ceea7274e4c9cf83b92752434c56e53a9854a165c2d985b116721a0435390dd11d243343bf838725f22c4a9cfcb3721a602bc2cb85b90b7e067c67b8cff01de1a049cf83b9054a0f6c8d183bb18a232c4354813521ba23bc40093a1818606b29cfc32906820d1c6588c8905560e1c37a91130efd4e1e8df93870b66331a9c9c2a5272634049cac3bf0f5e0f829c9c2a525fa2cec9c7c0af203d445688a90dca71b4574267538987760d041ed5387a702434c8df538187220e748dfd1bf036206bc5515373836606c4663536f8d0233029b5c6831102488411953698ed21c94155930aa6cf0eec1a083dea6c70e5494953598cb610ba29ec0c30ed21ab4267887d11061f3c424880311da06b429e8796a6af21fc265534b88ea4d128cfd19f099d444e88982d0a68b437443f84cea67f0bcc99ec36b049d4c7627b8522a6370d94127531387ee4c4c33d8490a6270fdc87d8493011e094297fc08f03314bf61df87b107c14be63dc92f8a5f7048486152f9868e0f8a97bc85111dd4b9e3888788a573212c4775185812a4612958c70f0f114a4e1519291877a0f82944c3bd05194a163928792a4f71ee48d5526f8b06148a935c2ab0c8d49862e085d4a30b0fe48eb91850929475e1c185a1012a03fc0cc51ab8b5a17528cfd15d035946763298204a31320b4441518590ea1fd28bdc85111c144862408594a1bf237c43a8496a1a702bc0d250c5849a42fe10c8696a177149c29190b1809a493a854c5ff0d2d42761dd83392189421602581e4a0cf0d04921504f8c4e079a80fc5b3224d40462d981a49fcf01bc8b34fbd869606227d6c3bb067e0f7a7d2c059088e192c7cfc07b23ae10a27c3c61f26713c3e0ba8511008244841ff4841a6aa0b2c4204f0d80aa01d24b4c171266e21364048000833b0114096818d033a1652423c06721a520fe073802e8f37192c0fc4677a3be4ce2245c0e50579106609d9204861b096411bc067108e055a04cc613006e1f643eb91710d76226c0ee92710706083c04c422d806e477c38c42098506032204cc63f00b249c4245924c801b026405f82090d463e1c78682cd203e01640069011006e08dc03c87d90fae45c435d8419209e032c7cf830d216218fc309889b24e249340ee822d044a122e15583af06af09ac4148356861b082404c830d0832413c0658f9f046e3e1c166901f00b20034808803700f21f6489780f508c611849b190a8883308dc7c3820901320b3480f8059001a404401b80790fb245c418680f508323e7c99c87190c3e42c42309084883308dc7c3820901320b3480f8059001a404401b80790fba45a4186806b0cae451c29780cd215205e4944430da13a0c341048099059a407c32582371f0e0034808803700b202fc3518f0d00f21f643eb91710d7647040ee920503f20f561c182ab075e083c3e28827052e09aa186c00d2022184c858861d270d0b9e2e187a0846f02641048f87087203d4223909c81eb01ac7fc400d84123e1c11b800d08723fe484e8449216219348d0400d81ea3ef493290bb1f0e082404c82cd203e0164006909d046e3fe417390b10c1e18fc0258663114e44bc93e90850c6607ac16f876085cf012c7c38461271a421483382d9807205f494840f5846e003484e82090cae02648a3852f1f0e0b3480f8059006a03d4842935900f614448cf4281806a47547c9841881eb08dc006909d0412195c04c91470a5e3fe47c382cd203e016422f90a902e6475494987dc801b08dc1048099059a407c7c38f0f1e160034858862701ea3ef401a828105b20b9c7f3848b05aa0b8416e90bb07aa07a433b8273210a0fbc8fc8377061a0d240a646779f0e00d402c88650bc31f848c243d59f0e00d402c804f07aa4212245c2811f0e03d47de8035001a42c4313820901320b3480f805903d6013c842875721760f569bd827285cf3e1c07a8fbd006a082404c82cd203e192c02c82e685b30a047c380f51f7a00d400690b10c4e08243268099059a407c3258237039a01647878f0b002e07ac16a82e105ba0b647f382e782b64ea403d42d9805a009407586ef0c1219dc1bb828501910a067c380f51f7a00d41048099059a407c325823720ce05c48728259108e082404c82cd203e192c7c3805901ea3ef401a906702e201ec3eb91c7085214bc35d920505ee0b6411b818b02a509ce28a92b881eb00348588209046e3e1c04c82cd203e0164025938d20ce0b6407180f50fae4dbc245807a81eb038c1048099059a407c3258f8700b21aec8e3920508520bdc2978156801b3e1c13985e1001a3ef4025926505be42ec0f5860f05cd00362f0827304120264166901f0c960fa47c38059006a01ec3ec87d7238e10a400682e12176183c821400d9f0e00d4897828104120264166901f00b202fc3518f0d03d6013c02390851f3e18441ff926301ea13c400683d48bc309cc1048099059a407c32582371f0e016416c85e11f7a00d403d90e50fae096435d91c7240a10a417b852f22be032404c45e1846e02647c3926501c642ec3079043091700e401990851f3e02148c042739f0e4d5c7c3827302b24cfc7f39395046e3e1c1048099059a407c02c804b01c607ac3058812846f3e1c04c80671fce) (ReplayFast.packedGroup 6 0x4a4c5c98b75076204d41078297282f030c3559416a84b0e4c9b38bf518220ec409a901f252602c45ea94251815509e1da942581861aac23a84db233d508e1a383dea84319ec3418685226202c4678541f89c613b48555417a82e09aaa0ec62d03cd506e39a87a0a833294c0d78adca82f06b4a0ac8011055504e2d69260a823220446b90c9281f0ecc9e0540d87260f7aa05c0b1225150261ca87b52525501e1519102a803083c14b8234a7ff1a1c2d38780a7f31ecc9edc3a122614f3e34193869067170c3d685d4903f169c44c43538742068a1a7c37d06a621541e78351069e08d41688835103d0d4e895883306a54f2623a8496a77f17042eb4353846a0d4c16852e78f664b9a9dec62900f94e1e1d693e2a5e31dfc921d3f911ad484e0fe921293971f242f5477987764bc22b9c34b24850b4e1c386f50ef9065e9c38779032e4f6c5518573073a02ec8a68cc119864f2466393cf277e332463a93bd21a602bc2be819f0222041437a85a103120b4c2ab8cc485a70e1c4e789cb026205140a3802f23f2328c04683b1055602fc0d687fd10664334169878103aa19ec12a53c9a71e15ca9b9c8d726274324a014573964a4dcc98993ff19921d9c1c685ab0efa235c43d90c92806500466587ad0ae6170c8d593c88ae713bca018ccb0b8215cc399841d0a9550160378188a8034324a018891199611d42e18cc127ef13a42d785d2987f02ac9fb4573a806332c2b984d509b6174c2d78cc08ae715cc26684cb017e030c3518c3f042a0a841e2828ca7ff16c49f893d51982332c2d484750ed2500c47488490b624f743d9870f24c24f2666184f119894c4e9898cc9071a16ac9b7867b0d024ffc660536f8ece1dfc46b88df219221d4a018ccb0b864dbc2d785ad1982330c26d847511221424248536f8efe237c43a88d70ece4dbc2e994012791500e1dc93c0a8031bc426d8475112212441fb9400a6271bc41cf85b127e24f543c68cc1199619ec2d484db08ea1da41dc86a7222a437414988e910e62124248931309de5006284852319854ffe27493fd8b5e02cc9d853fb879e214c9fcd0c927814fde04f802ea7eb06c456e53f38e1e4f729f8c4e901661a549d853db83624f6c56e53ef896a4fb625893eb8c564ab29f4c84b11c14f6e9c793bb83722ed29c0c1310645065e3bc938706524e040cb81b103724f6c9b993bb156a0e748a681a52232067c67b859719fe03bc0898c8927b30aac9ec53e78d024f961e790eb0efd4f6e0cb81b127b54f8e3539114a7c31a043bd53dba71e2b720cbd38106521de49c38aa3069231d415593db032e1bc49ee8cc90dea330c8a693b916494f761cf87b30b621e229dcc3850de20aac37a85ab198616b49b7852307ee4ee426a84e919821a0423a93d38efe4f368bd8490a77316b41d885d32462170c6628ccb107b04ec181c72506061e4e41e8792a6df1d9c2c193cd0ba6235c274936f0efd065e194834918ea0aac9ed819706f20e7c1ce8cc9164a1d9c2d5911301de03fc66185ad0efa235c46f8875279a4f4a0cbc329069231d415593db27ba33243d985b10bb21e2493085d509d21c3c66285c32772330466184f119962c942d48475277a1da41c28891032d4f76194834918ea0aac9ed8767070e4f74661914d0b5a2c942d5877d2226237c077887527a64f3446b53d38b5a149c292875507ee4f4c2ec53df88ea12429eec2ab277a168c88953db98ea4dcc9e7914d1992330c2d193bd27b31bd488953d78236149a472c8e50da54efe1cb93bf26e54f562e187a90ba94f4e26a84e9198211d49e8c68109214f3e1cf93730b7e434a9dec0ef01fe2c941ce93bca2270e1c889877ca78718bc20b53b780d20a329c7c39d27714e063bc93b727024f0c9c753cd89de160c44885d308ea4f262748cc0a7870e749e153b78ef24e1c9db93b9237e4f249c753cb8b86174a076c4f901d94f269dc93c383620d0c58f53c18d4e43729dcc5b321a54ede9db8aa303722ad29b9d373164a06e459b53b7a76e0d0c65853b783724e3e1a18ca28ef30e449c782a50ef20efc1a583da987302bc0cf93cd04a51de63bc938f18724edc6804c399872340c15283910366167459d81a3015e33e40cf80ef0226322c1c386f50efa237441a93b907b60d941dd824d1966075415582d2a7730ca419f82d1055632ca627ccef049930e61528c391a0206cc9e28b3a98731edc9cf4c35877e170c1ef874b0f411de69c793b927920a948d1839107c60f6c3da836507761de461c8c5118a606cc2ce8b03034602ec0578c4f189a067c126868101de044c0ea8c3505560e1c37a93c30efd1de61f187b507721aa486e88e9219a1de40d98add278219ec057930ea7830e441f187b50ef20f6c1b293cb27824f3a9e5c39107b60d941b191cb0de24f2c9e7c0af033e4c3c9e6c24d022233be31681ea8ef30e441ed836319fe1de467780bb01662cdc987838d0b5619ec3bf47798b4e1a043bf8779071a0e1c3788b3719124f2e08982eea7930d2c9c7529187220a7c94853c799fe06cc59c53c5815e44629e1c8dd106a0b4a9e0ccff03662ce49dfc113277b02bc0cf53bb815e2cda9dcd38f276f1ee41a582a507c54ed62d89260a76711d426753b1a53612d29d7c11b05dd4eae034802ea7531aa488a50a98be242a29cfc34b07c54e4e3bd877d0d02))) (q (ReplayFast.packedGroup 6 0x19c4240489999960ee466485a72486226286ac78b093233ec55a87ad0f16126467d8ab50b8646fc678c5b30ba9330e1d0878899074c4c4384c758f1612648df8c75073233ec55a85b3202202c466086f1032e2ff43888cc90716320c9ff4c758de21e2c24c8aa3032e2ff48df8cfb156a16cc63a838319e213a466090f71986156c662926110661ecc86a50f78de21c3c41990d59992332c9b993fe99e31e2c24c8aa3237e33ec55a85b3245e33146788cc90e1e156c6614cf18f16126467d8ab5237e16cc0cb8bfd18ea1bc43418cf12379432e1dc90ca99f706dc0dc8aa2956b331c0da8ab489331e2c24c8cfaa18716fc9ed48398b7e20e267dd3bb1741305608982f0964b16fc5924c13878a0a3e39985c50f410a2e1478365051520c608a92188fa31714399854e8a170e6460a44998f16065c41881b117fa304c2cb85af198216c466485ad19861a1c3b380950712220446b88df11c221d43e8819908ea22442858498982706c45fe8cfb0b52025423a868509b6125c609887099f706c466084e919f620f4664505d811e035267dc1b109d22ff44408cf191ae4324643c5d30b86500c66548318f1620c45d04c8391ae304e86494031066332a56ec4f1112120c656e88310b6620cc5dc4b63a7d21dfa418c831032e2d8a607c1150a492d8e5b185b30ba6161460983ab2782441c6074c138b6602c486191e4981f17643d985b30ba6160c645869d181e302c6418cf10d0646f437886f5245a33aa607c6a721ee136c6078c131ffa1a041e6905c96c72d8c3b483ab09d2062c08a8c87181a302c27893c10b4211d495c4c8789d21354607c5b305364f3c9c3867b0d0a4fe46784b638b66321c88c87b3016217649308b6309aa4fd46074c878b660eac64590d5190e303c67d868305364f049e788e909aa43342e991bd0b061bc437a922d19e9435687b85b30756322c91784d509d2062c08a90d517ca303460986f524864e4a86ad3fb21aa33c2282c50511214fee34193f585364e1a9f7c1450311435614d8685270d430e088811527dd340e14d8cf98d0a33ce26d938699db170c3d68ca3878a1e8a418c3491061322e2d990e8964b044c41c48318f16065c4188b2496c7303c3428cec912f02c488c4831906220f63d985d890730e84861483189aa20f40d885b10f6620c45f28b130742446414d883328424e1c645483189aa0eac0d885b106520d0c419926109d220c41d08af316762ccc5b186a70d0a4452418d1310f1219ec3788cf3172604ec41880ef2186328c59d483185560dec16888311072225c3928bb899e733f4651cb63270d20f62d8832918ea0d0c41987b31946332c93083b1055620f4662426b8d5a09aa592c3430f16065c5928ba1244e16cc194883319e60eac5b193fb21aa340a679d227075633cc6818b6327f533ce2d98b63079e214c42a90c9219a4f043bf85a30b4e33e46798115277302c40d04b6385362d8a592c32927ea505c5fe8c751992328c59283890d060ec42d588332772332c9218780a82f06c41d5922715e60a6c1e78853219220cca018b3aa7eb16bc2d693f517fa31d46648b25198250f46614c89877e1ec4644540d8b6250d29e3c3bd051149de32e8204a1bb1bd416850db8696403e3da83de986b1ec41ca85b1186a1e227d6c3950f6e3eb2680c34b281933fe1ca913099ef0ee486d4cb387721c94a124cad8b661ec45fa4c89871e0d141ef4c55852e083c34280950469314e10780c304d531463548c4d877243725fac5c30ba92f5627485d8976b0efc3d583de966f0b24807478ba832065c3c58bf50f6a1ebc5da8bd5191232b467f940311d243349e386830efe22042ce8b368fab1a9c3ea4bd586960e4ca058c1118a231546298c4d0b3a2f549b9889898230ef415183da976b2fd43d787b5176a0e4c0d1940b16c62ee414b83b5182232cc2ce85a319ed33fe1c5838916712fd61a58bf5077e0f7c1c98bb497eb0d2c1f182a317ea2dd260ac113033d2fd65fa859706960f8c1498bb5281616fc34e8c11182a3404a0f8cf298230ed43548cff1822304c6058681233f138c88a4cff8d5232cc341838b24ee433a659ccff19e21fd634287f4996318b40f44bf586960f8c151829316ea2fd45da4cad982206cc5794c89967606cc6804bb5976a06cc56e4bf5876a0e4ca0581a521863eb40898c89196232cc5fa8cad28421fd2644c1a516c6023c1da820f284232241c182ab01821da45dc4c89876a32246458c830feb138c9d4478ba832065ca1d87f50f6e17643fa85b1072a1edc89887890c523eb4274869b0bfe180430185f70f1619a41a592610e8a1d8a3fac34b0ae61ee4a1c82930546176426a8fbd09d2033c098869d031603bc3fa8c0b17aa2c0e1da86ab08ea030c8cf47f5a82e1fd45819189876a083c355847501863e361359189099d1fd634280950fea3e340618c528feb0e242d5868303321fd4410940116e9505e62683b5041e505aa03c3bd280d50f61c491d70dea1fe447193fea877407ca1cc5730f7250de06885d8a86b1edc898543385260f82a18c5a70efd50be10780c0982b3054a05868519e54ea614b93a8a85b1bac245542582761e5c865d0cb03595066a0c87b92849191e323881b046550ae1c5859d28531a0c978c3b925e1509652981b717695066a0c819714a606dca12839326ce) (q (ReplayFast.packedGroup 6 0x16041fb843b096e302a211c0971a5a03742c9858110be0fdc24784b70845217e6a684650c331b346ac4423812e0d7c1b882531a5a0374115818d15ea13ac9b744219ff235440cb80d3277609641418423084235040fc885703b5025e04b899b012e18646c2916d2625186604b81bf088e00c402d80790fb244bc8b88ccb1af2186442f4ccb831e06448c0804b1b0635cc30b80e090bf33148e08d78891b192c8df4097933206fc018835f06e2094c24680dd1996016c04b86cd1b6e4eec12c82831c86192c0fc91bf102a10fc8b88ea703b6013c710409780b60fa4115803101021b3442f8ea7009e01347108ddf038a076c403880b101e1ef43f38325012e03c403a485f887e217a665c03119961b347614ccb8456164c0c685810322195c8b2843908be12dc6658ee701920a0c27592b7091e2bd49b7c1b318354ade7538dad1c6d3b9e3668db69997217c6654dad80b218fc8df448d845626640df803106be0dc41298593031a16041b692b703aa071430c9339100e203c1928dad283212d424683e900b619dc03a843f08863a8c773804d05e6376c1678aed17ce024407887bc891b36b4018848d0872035c07a93f4891b186499c880f064a202c3f3822b0cee10c4003809b091a4dbc6da8ebf08c203d2a0cd2b70c324ce44078325133206fc018819122da506433b843100b601646d982091c7550666d6844727eb0d7c115837104a63b3c0ea835f0b020db42c784531d3e01341798dd70a4e0b3c2898be89b5b186499c880f064a202c3f3822b00624fd404d8007010219dc03a84390eae111c0be8e8301ea36b29fcc44708b23afa9fac61900620d7c1b88253091a4fd402693f908721194230867700b63afa9fcc22b1bdf120c8cc835f0ea61d5c38b91b127f23a641648deea82f1d4c75d53f98d022fba95bc22b13320d7c1b8825327f24adc3a98e2ca56f19342c9835f0b021e345b686cf0d02000c5b284b709ce4ada9fcc22b037e0d7c1b882530b26063c2c081912302012c313904f096e4fe4a0b8cc10f1a2d943408b6ca82f08ac67d8e7ea7f308ac1af836d06520bbc5b293f58ea6123c75d53db832208229c9ce2d0ea638aa42fc48f10bd4c7e6a6804f1a794ae6188923c9993063c0ac817102b6384c6f98311029926660df835f06e2094c4cc86c31991401e9dd80d2999333146ca8593031a16045698cc91bce013425b8eaf19f7123c5b24cc9832a36524ccc1bf06be0dc41298593031e06342c081912302012c25b86c31d5e36546f3848f0456065457a41bf86be0dc41298933037e0d7c1b88253031e0d9c0c892b9199233149c989990512073c0178cfb200e1b0c6ca5007891e4f6a67dcd9119f638924ccccc5031e06444cc931f1e06097472381cf200d4c7e4cc81910192063c0c893cf039e00bc1f7931ea7b70fbc3618eae998b4f6c6628d9099934ae40df835f06e2094c2c9818f06ce16040c884b707de00bc0e7828927764f3c4cc93db199236429edc227045638929e7d3cf04be096c72553cf8b2616242c0858f1b5209746df53bb8322032295cc1bf06be0dc41298593031e0d9c2c081911cde35f47398e11277608bc25b83ef005e073c1448e31133209946b8c0c91b5506fe1af837104a6164c0c78581032206fc7378d7d1ae2384411793bb257212da9ddce11045e063c0c89393091e4ae472f4d7186be0dc41298932999335ec6b88d7904b608a44cc4933831e064449941bf99920d7c1b88253031e06440df8229045624cc6bc53138d9e36228dfc191019209649b04937a3c201e2499c1e9039a17cc01741bf86be0dc41298cc9262616042c984b72726063c1af818d0b020644499802f0bf6180449b86b30d0226bc89887ab0f52268c0df89aa92670d7c0c685810bfa180c49986b30d0226b489887ab0f5246fc4cf5393831e06444d289a7005d4dbe9b7848d090e360a9b7cd89091e3a8a98fc9a7018636c42478d70a6270d7c1b88253031e064495cc3ef12ba00ba921c7330a9546fe0df89a899930d7c1b88253031e06446c88cc9005e0734712822712b943563a987a099930d7c1b882531992391c6c8819107de0fc47558ec7007a192c03291bf1c4a089c30f91c121aa201a8dfc5f303d1435635d88cd217b07e49398dba9993063c0c881cf005e17cc6648d9119f607a47124cfb844e257a664c5810b260fbc25b8cc90452269c85e899b0b02164c1f784b70452269c85e835f0d0233ec6cf50bd84520fbc1af8581091e1b3475386811d7633ee4d787530f1933262f983ef199208ac4d3848f03d23852665c6cd1d4d33260f48d7893371b346c64999831e06444cd8999005d33161148d78911714dc445926899830b840f34c878c5618a42914c7583a2073c143412382464c7a5fed119008a20e25b1c4f70a490fce1f783f3095d1c6e2cd93c88e171c2c38d8608956b11c42348651228d2a8e3179397255a02dc0d348998b1616142a744998b7222620cbc499032e06d452948998f661c3c661478b8ece2d8a0cbc78b093233ec55a8197198213a42ec878b09322a8c67d8ab5237e16cc0cb8cc109d248bc662813701621eb466583b9190e23bc40081ad017e03520cbc78b032e126467d8ab5237e16cc63a889919862ff466486870b4e0e2c241869d26de42f244cc78b21aa12640cb8bfd19f62ad43d98898a1ef) (ReplayFast.packedGroup 6 0x154c7c385031aca34f4171804b02591526308818f031a15243318845114e22ac8979171064a49b46968d35007a3e1c1ff85531a7a140c6b2804b0f7f0ba409645498c6e18e431d87e90fb2152493687be8fd344bc0af4549a4da35820afc63f0c7a18ec31c86370c22057c2a48d610f7f35a48fd8d6c8a9300e493e91c9090615247898f1f23f63c8a2a4c6290a923c5c95e8f268a9318a437287471e36395c0fbc66f23cd057e1f88d511da63b5c93e87471d9d04060048d7d020239ac0af8e5b1a8a00cc22e817d00021f64192912f22e222ac0fb83ef07e2397c73182638c7a46da0fbc1f71cbe18442a98263236e27ec73b8e310c6e18e473d86290dca073c5598e7283ef063c0c891810fd238440178613039e198c31f8e3082bf00240808e6b03ee3b9c0cb8d7d02be1efc73d85491bee063c0c88d4500ae20ec01781011cd6073c718863f039a38446be803b1a8a46fc069454982b2063c18a8d4502ae00cc29785491cc618f402d8f9e8f7f063c0c685890b1e064439087bf02fe37340ca834302ae152c1f8892f005d1efe3908e6b031e16242c781911bee153c29d87bf107600bc0e681cf1c2238c43098ff090770fbc1f8846c8f7f063c0c889f113ea00ba0fbc15f020239ac2c4858f03ee38c41fe8e7b0f7e37dc2a7883b0872111421a8e629077303467d89fa8f7f063c2c4858f0622055c96c854a83ef303401881590652349431f8d711bee05fc6a28dcd08ba01640008281064a397c455804f13f620ec708415f820239ac004818f02be053c0a682f706220c5471881f71b5a30340fd80591a8907de2c785890a960fc473d863f0a5e063c0c88ee7005e0734708861303f61efc02e88191b5649cc0fb415f9bee332c786818f0b02163c0c88e5f217a3734292851102be247448c802ea17b063c0c685810b1e049c96d81249e1b37dc665818f03220fbc01788fb02d23512773c43908a2115c6f7ce5f1cce10ae315842a999737dc0808e6b199638c46b8cd711b5b11746a24d718c7e30343318cfb91560c946a28ceb82d20002665cccb1cc6197c2c4858f07fa153c8a34ccb806237dc735863d088a2254031886f0fc24e9c6a247c78f8e2282662c5f70d35303630886131cbe013c70849fb8c76198a4ccc1e104991fa6027804d1c2246e46e6442b894a105a080cd7d0322063c080842b0fd200ba4bdc05b10bd1fa61f88e631a8a016c1f78e5f087600f43f4897b10be396a4bdc3f11cc60fbc72f85890b02163c3ab87511cee148c73d854b0a1e14dc509485f82fa01ea2f0c1b113c110ae6a28d7d039a384401d81cf1c620d7c1b8824d0202108c004818d00b225744979279012a10e44bd84e701ae4714230848d1cc5108e0c7819125410406004862106e20d7c01881011cbe3514229842b0846217c2fb86530ca2193c34d8e311cc639ec12680592406012c43785e11b99217e6a28e5f08a618843348463109b398c02d93850fd3114c3ec87d7225e471c93e92031cee1d2473d44238c42108c37bc4e70cd11b7639590d50ddd10ae0808e5f1a8a114c0188019003600243108d7d1cce4714244842b0fd219bc30486970dba1ddc3818e770c361bda3f4ce5f07ce18842c0836d0b1e39cc73e87530e9a39dc29186ef1cf6186c28785530dbe182432089fb10b619ac44f442b8ca21fa42158e628fd30dc41b381910c9a194c14480c88c33398c25f8e66820300241b8835f009e0934080442b9cce13046d5442386e20d9c0c8864d0ca6194473982891cc613246b843fb85fa2e0a080c3fb0201108629b8fa487f71884203846508c2399c73184bf00fa39ca080cd45009a16042c78101094a46640dfc69d0e1e149a080ce67012f11640cb4009837e00247378d7d0202397c6a283fb0872111c22e809687f735140268dcd02e6013c70881d9909a076a080c0091afa39bc0df80310b2616042c783f70c2e123c25b8101045e38440258d451b9a1494229817301c2144455b886519d61f8403b805b00b2015c7318e311bee451421581470f95025e04b8e6a820316042c983f7096e00246be8e6f06be0dc41298cfa812f45ac7314009812e357404b835f06e2094c0df81d91d56364401884231c4a012c0048eef08aa04041fd86c71e050fee9dd82831b5a391a080c09706be0dc412981bf03b23aac0188d910846389402580091dde11546f18dbb00aa0a02004ceab001210e421f916b1d8d002675584231c4a189c6f184210fb21f5c3ee912f0fd21aec8c182731e0e00240808ec707f6391c32981e719821f2c15f8e8d05ee05c419943fb8322192c45b90bc8203378c755818d0b02163c29283fb0a22122476f8463181a025459a40098c4e002402d805900ae3b1c7238e030ca2464c0f38e8d057e05c408044239f0e203c19286191dde108c763805b087e01e230ccf87101e0c9422a843100f21b1c6dd80591e064eec1418e4688473e1c4079173064a4b24218927f1b764d3c76f41d98062013c0268cc51c4a35746f181d9084305cc0008f0d088e116422e8dbb1d8e3b7c9a78eee83b336443ec917123821c640ec861d1dde3a343ab8f06812f0d7c1b88253037e025c696822b08461084247931f1a9a013430c84830b02163c8cc8def0a4d108604b8999037e0d7c1b882531a5a108c7fc8d510456217c210931e9337020404d485f8b26))))) (q (q (q (ReplayFast.packedGroup 6 0x40437b837100be0d9c1468191031e0d7c028824d230206fc2c985890b02163c5f286370ca6194432793cf1a4a1e944998b810d4e36fa5f2cbe502021bdc1b8805f06ce0a340c8818f06be01441269181037e07340048621031a16042c79349040e4f3c6bc802f03c2012c2928d2500b22b545b8807916f21f5c07f86bb1bce4e2c6d14d79a79e259a692ce4b1c7633062648da897cb06440c7835f06e2014412691810012188421c934d0e311bde1af837100a2093402f83670dee10e48c3899b85124eea37bd34f0322063c1af837100a209348c081bf00be0d9c9dd82890ca61bdc4cd805b00ae3a7c7678dfb24fa464c4328e830fc249b24cdc0790fae471c4cd8eaf1d3e190c93488951d6e0c6c6fc499b80f21f5c8e387d9225e49f4767927d24d23c4c78f86430636225470346f78ca61f2c0c7858906ce0db42c787570e924994190854b0316053a0dfc0330072360a028c05f001206fc37b805109ce0dc41b3900713360a32405cc0503662bc2028c00906be160434e8d250f121d64692880b001216041af8d250322063c310869b0c02180c0178031037e1bdc080818d06da163c02882ed17ca148c09481590872330470a8e2b00023e4c93e4cc188c6330493687d922e24d547598f871b3134960c8818f0012188434d86010c0600bc018869d037e1bdc02f810106e20d9c3c18be50872118c06993bb05121cf43ab8cc1087249b47168d9f0fb245c47c38eba998336047418e7f1c26016c30f867697cb00240df86f701a6266e9a78719032d24ce02a88b7102e0c948b6871900f106fe31085810b1e129423290b1037e104a37fc4c922da354237bc10100be00243108d2d0dfe1a7434c85f70ded215e14682068dff35346b0862106e20d9c2c0858f0dfe1cf46a0828904ba215c66082471aca34d4295851516f1215e6b6878310170d7c1b6904f1266012c177473d86be0db4329904f12661f2c388804b067a0bba37fcd611016188469e88570e7a120c34d866b0c3e089c0e28777007a0f9c1af836d1f0e201c6928d491ada1e0c4cd8d6505da227c16586430dfe35441fc846317c934962c4858f07fa464c6b48d390a9e14ec5b4499b8f06359436f874d1ad1202e69e82271ac20dc40c683671a820a2412e8f8715d6202c41781b10539215e69e86370ca619446a08d5104ba01947c3885703f11cf630f93390c3e089c01e880b101e1f9c8b9899b239234c49a7843b1aa1017e004866f00be349439e4d71806e00cc6bc4d258c421a64326835f0b120d9c2c086b30f4e1e243a487a08e7b002402f8727000e04046c68d591d4e00cc39e8e211f0e187c40783251a4a19dc21880591b6e4f6c7214d25887210fc7fc8ec28e7b3494316807d09ce065a0afc6bb116e36da02fc009000e0dc41af824d00be057c6c6866f0c5a34940c8818f230200cc0e68d710e7a370623681968e7b19541f891470c121cf43594d718c5a0734337858906ce0db42c78efb168e3b0c1f886571ff2182435986ef0f421e0c2738696968f016c8ec92028fd31934359415f8c9a0024337858906ce1fa40af864d001219bc359864d00120d7c1b8824d0c5a19bc3d386f70d2d1fa632680090cde0d7c1b8824d0c5a06440c791810b020db42c787510e92148c5a381eb05de1fa435981890e661cd40ab4b478c9a073400d929680bf001c004866f06be0dc4126862d1a4a06440c79181039a16042c78d4d1ab219348b68d511ae200bc304804b03c234d4292851100be35040328dad1aa206342c4858f1ad2152c5a3405f9aa206342c4858f0f960b343978d311ad2152c02f8b478a6e222c64980f9168d35c68b68d711b5b1d346b64d719aa216242c78d690a9614dc4c24d258322063c8c084391ff21c646a8843b1a991c6622984471d3d001e0048371031e0d7c0c880070e3234946b89181049a1c9a6b8c4391ff211746a8843d1a9934960038d2508ae3552692c45d000d1c66003845d0e3133ee3638eae95670dc41b38191019245848ee49f5899236c2462c6c71d951c9e31589f48e333584363810084131b1c6b0415f8f421aca003c101031e06440af80071a5a35348c08d3d0e321b1c8b88d61114e06440c791811a7a184c90f86d11aa208246aa4007820200240038d8315661b1c7578ebb0cde22b43eb91c7118a33ec74f8657228e47ec359852f1d6e1e3c31d872713f533ee90188cb1d6e1d1c7594ab3806622ac192800100f205f40b4805b00b239fc6fc8e9f25b238da003c10100120dc40c7835f031a06448c0824d000e35e430980371566229c4559171064a077400082bf02b205a40b98d771ae6332e0269222956706440c791811af2184c363921f0da236546c28d890413117c7fc40078c562acc1048006956706440c791810c561b1c3688e29000627d6252807c8413184c38c917713f5001e01982270e3208b4363880b101e001c02d80590fce0c9404d84830d3608243378eca82bf04040af8008923b247432c86551ca5247678b865d1c95082610486570cb63c5a2a4c05b0851057e2a487d9064a44bc455815f236d152645685488413064448e8e531e2e367410484311b8124768d3891d23f633ac702491d99d6382a3f4c18f031a012c09345498a9234b46a487e90c7618fc6b483fd1a811fa601e8611031e06343318845114e34d4897917107fe) (ReplayFast.packedGroup 6 0x644032864b237e01e400987d7017a1aec8e39263095d07d60c685810322006c1f980bc8133017c6c8818f0322073402380991c8e4a840fa9181005e3aac1f88ec700ca192c2428d5d007246fa242c05f1b220644023818f03ea073401783f1242d07d62428ec703ea227470141f5890a3b1c0fa805f1b221ef4675c0cb1cdd1ef66ae92a119d6065c04c8e4725421ef402987d70d76471c931d26324471b4477747bda4461ef47015223890a3b1c44ec06703e91ef602f8d91008e1354755848500a64a8404c81311aba22740cb846b0c4e1ef40f5448580de380c0358dbb1aba014c95080991c8e017c6c884d506e20d9c24282411cde0a1c12d8b75085a2dec0b4813b251d026604c806900e2485e90b8dba8f7b00e412382e11bc63c1c0ad928d04e512160238593031a16040c880bd260e12ba04cc05f1b22011c0e6818f032200bc1f88ec7013207d62608dba8133017c6c88191008e063c0e6802f07e23b1c16684bf1e05017e04781f51b764a8402f92231c8d017e02f81cd1aba07d46dd84d50b26160404784b5031e06340c8809923023aac244897d15be00bc02587bc813300cc02c80790fae471c35d806b00ce3b1c701864b090a481202fcd5d006607d46948e2500be3bbc22d927f1c8e01643628079045a026293fc1f51b76023c911c069001209d4911405f83ea36ec047805f1c8e450c034800680bf389402f8eab24fe4a8622c8d5ca4ff357402c803303ea36ec03c87d70d76471c0cb926388c23b1c3259205262e10a40fc82f71c0614bc186405f9aba00cc0fa8dbb089e017c93f8e6f10ca450c3f08e47246f016403c41f583ea35723dec1951bc507d604781f50f7a001c03892168f7b07d491b87bca49b01b41888202a46f09dc793921789823b1a3dec4c31e0507d622c843123c2020402a8e4709863c0c0fa8e03006613542c98581011e12d41b3836d08621f643eb8325225e04e445584c11d8e195c3de924d246e1924777800d0ea20c7492b8b9509123aaa3dec4d50b26160404784b505f607cc1808e8d001a1d4477792631d561ef490b8e248f7b16042c7804f0c6613142f3d3ad03d60b7c29341f59c8e030c02a84c31e061304763806f234e195c8b2800d087219249af84308273071c35d81f903ea179c09c87bca52f01ac9dd527380260322936c1b115bd488e0c880690191478e0c691d9975247160d88ae4a2ef399c77192551c7d45be7658f1f9c0a3c7c72551618b560e343bf50079cd611247314ff19b5a30ea793c071268536b62618d2d89823b2a61dc5930b1216042c78db51b7e12fc6d9489d9c8e380c7638e8d1dbe192c22191e283b7001c0098f271a6201a47f8835f06e230ec1298d5d1a5a01ac6a88d4100ce34e49948d3d03b6201c35d889d240a352418087511ad130ee7f880071e4e34c403580691a82019c6a2837106ce401c6b0828904ba36b461d50079fe2001c79390071a6143568fd812ea00f19bc32680c70d6d3fc60038f271a6201a46a08d45200e09746b082591ab2019c69c806b1fe21b346ae4ff19aa23fc433788a30d6e19546b450079a6201a46a08d5900d6354432580671a72014c0fc881710da22547f8c4451aa130ee69c8d411aa216241b3836d0b1e35a419385550a7e0c0461d4fa59aa201bc7914f9f8cae4a2a793c0bf01a53c8e0d48d389e3f05a429c8fa49e3738a42648da69e2f11440cb4f138f6a0f82786c6c71b2937e66c682271c41360e6fc8d829dff194c93c4ee786863b5e0a38ecf8e760c8275dc1b313c5381e0c68e069d2336dc12d8e429ca7383c12d8da69c5b383c93a8e209c1713046d34e0791f606bc497499b86e20d9c4cd4df9844e38526ccc4c11b61249649281af12a935e621e8196891b3a7c02d84bf09823abc6d8866f0c9a1adc141848d1c6d2f966b687831ac92de67148e91048e379a499c7030f11017e227805f1f0d217638186ee85e7073c179472988a6116475146f782fa373a211c17105922a2a179c62106da163c33786090eae1d443774007800e0372080c07923c24952078c05925964952048c1730001017e892927e80a3194492b4007800e040402f80511b1a3bcc6ac8033012203c437b8e4300b2495440a881722e20c9403c8439156636dc1798423009a012c7538f871c411bde1f8818f0322073c32f802f009a012c7538e211f0e203c19282f31b6e2acc21c88ac85e74b1c21840f18122001c0288d5900be03c455980d281e3377c2c0858f08be149421c845f1d4e14440b980010fba45a421c8ef3020203c49dd8db704be2de2078c37106ce0a2432f916f228d024600380511ab204046c6803300be00241b8818f06be0d9c0c88ec301e20a240e782f307de4604252802f049a01340488447168e3bec3a38efe85e73b0c6ac8ea7087e3702078c00700a2017c7798191099203246db40919bbe388411381c500b60fa4019835f031a0db477b82f30c3a0b3c13f933917ce2bb4078880701221ef2028c05f020200241b8835f0c42014412686f71a5a24cc9a48d511ac2190c0c8818f2302353401e837106ce132469893bb05121f2c17b87291b5a35a2394c669087214dc3948d650eae49946a4885d1a6924ce6b08191031e46041b883670ca6194432784231a820a24025825d1a6a35a46a88d4d0b1216042c7854b0a4a144429b8c5c8def)) (q (ReplayFast.packedGroup 6 0x4ba6dec58906ce0db42c786ef0f061e8222dc45b1d7e10e422a8e251d3d36b630891c8915f19bc3cc86b48f7b382c1054727915e3bda218d1e9200e111c761845b08aa3afc74f8727118908b6003806b01ae001c038843106ce01ac1b8828700a6004c0048f9f1b061ef47218e0f1c6235ec1168e369b07117c21547bd800e014c3de8e731de638a46ca8eaf045b115411647bd9ae247a400380530c8a205c19280791b5a09945ad87bd1b0611546fc47bd9cd6115472f46458c8a49540fc82651b5510c61b3800700d60dc4038828700de014c00487bd1f3e39bc2188e731cbe38c46d58e6b1afa115499d44319c8e10c46de86c71b6d10c621887d70d763a34464938b1de53a3672186c71c9539be22f8e249c8f002421c8e2508ba37f62298ea69b5b36dc22a8db08f7b001c72387bd08ba116476d47bd80d601bc03880531b5a36346ff8db71c863a443de4dad80a601c4037806b0da204e66da8dfd1b1238fc21880330102096c09c4431800210c46d64e4786ce001c035837100e20a1c03780091c6236ac7358d7d1bee399c019845b26ca10c473987d70cde195c35d924b1cf61ad43cc8e7c9c4b129487d4e038cae1ada6f9c37106ce01a414682049a53011c6944de38eb239f21fec37106ce10dc9db83fc80bf013c02f486b8c560fbc22e81cf0b26063c2c485810b1e064402680c1005e4a0c036863d1be605a429c889510d645a48be93eb083612942374dbb898234c26d6c1611aed364632c928a9abb193c94c4d298c5a092c0f44955987636b42648ee29287250c0d881b912a9250e75d894299d737342888e5e996311140cb489d8c424d323dfc35f0b021a7434d86290f1106ae0c781910c02180c01740f78caa1ada041c43b032d017e1218cb0801335740d58eab01ee10e404187d9225e1f5c8e380091d8e017c236408380123b1c02d81ab1d561efc712804301ee10e49c2405fa4fa480c041400983563aac3df8e25008603dc21c8009270a22746f187bf1c4a017c76f80f708c63bbc0d58eab0c3e010c21c818d0fb20c948979171115649f41ff81dd13f63c1c28182bf1e1604a48d3874b0311002644e8de307e2017c76f805300b201547238dbb018201140678008913b1efc71280f703563aac30f804308721fae0b993210fd621923dfc1ab1d5603dc21c805f1dbe1efc0098031008e012c0048d5d1bc6227476384631dde05cc42c88650fc212e403b8e4700aa4d0c13a8dba913b1efc6ae805b0096378c01880f7087205cc03b87bf01ee10740d5846d1d56012c6f185111aba05cc02d803108721f64897827319d63c1a3dfc89d24ca03dc21c87bf1dde017c76f84631d8e357402d889d1bc605cc0d58eab0a2233ae3a4888b0019227602f8edf01ee1efc7778d5d08c63b1c0d58eab0c4e10e41af836d1e0e49f442d91c724063c2c44e81eb0ea20bba44ec0f700be3b7c2318ec71aba10e40d58eab1e0e49f443287e100b600e4123885f1d191efe6ae81ab1d5618440e680f70872063c0c681910072227476383f1005e014c03782811c06378c0b4807b0fb244bc1ff927d0a061efc783489d8356198407b841d08d9129e12c889c835703dc21c805f1dbe0dc40c7835f031a0644232845f1dde3b1c6ae863d035636442538049017a03340688dbb1cde093c0bc918100021f5c35d91c724ea2254723806d1c0506ae02f8edf01ee35746758de302e606ac7128633009e06440c791810066117c763805b08ca3bbc31e843900f61f5c19286bb238e22ac2a48895119614bc7018f0700da391c90282f7275a062c0a84ceb83563894027805f1dbe03dc6ae803308be3b1c02d84651dde10e40c7818d19d601ec19288ab11963c1c29087be99d7013c6ae818f031a05640be812505be3a320d5cd5d006606ac6f1804d00be3b7c07b8d5d006606ac6f184651dde184c22f8ec7087206346758f071196229c9d2904322e2380c0ac900503b933ae0d58de300be3b7c07b8d5d08ca3bbc309845f1d8e063c0c68521024e056482141ab80be3b7c07b8d5d08ca3bbc309845f1d8e05cc82140f78356065c6758dbb00d603da675c197035606a4701806f01ef03dc763489d8d7607e23dec0330862020409cc1390fad113e32490e6835706ac7778d5d058b11740cb41f588aa065a0d5c05f1dbe45b4763819701ef111c6ae4099887e065a041cf070e923c2a02fcd5d08b2020c1f7805f1b22012407b80c11c8e35740fa8dbb00aa026471280371a5201e49b281031e063bbc32b925681ef07d490b40c1831e06440e78071005d020e04c8e251d56187c02183e709aa16042c984af03ea36ec0e2805f1b2234a40c681911aba113c02a8079090a1f64111912f22e202f41ff81dd008a0e0c6f182c501ee1f0404180db052606ac06044858c3e010c8ef91c083eb017c6c88ceb0132017c6c884d50b260dc41af818d0b020644149824f1aba07d424280bd095e11640cb84612445121604c8e2500be36446ae8049008a3aac6f1844f0c3e05b41f9c0010fb244bc07041f58132389402f8d9109aa0dc41af8293049e357401b81f5031e06447638443032e0fcc02d80791c8e1f5c0e78069238e00bc02480451d5611ac6f1861f12d23a348aa8e03059a0ff4450931887e7017c6c884d506e202641af8293049e357422181971c4a00dc2c9818d0b02) (q (ReplayFast.packedGroup 6 0x40400484391fd637f2048c101012239ac0818ea700720fcc721845b1d860b94325805900f208b40af87d685cb02441f98e4300b20404735800905ca34a4710445b81220fcc7218059020239ac0818ea7007200240c6819108b6004c03582e51b6e01e471087d90fae092c89786bb017a2334235c4832539116e1f880910202063c0c8845b1c420734023802e88b704041f980911c8639ac02c81031d4e00e403c87d9225e187c17280452642377a1f9c091020239ac0818ea708d60fc40608045008e377c710861f12d2116c74480571bfe4ae40ac83f288b702440808e6b02063a9c23583f10182011c710861f008a116c6ef446b820600240c681911d861484710824b008e02f4254846a8a43016c0818ea705ca01146ef861f00b6116e01c80790fb244bc99042e582063a9c140c61f007206340c88079090a1f64111912f26ba02f2081c009031e06340c883ef009212b47f580bd0446092c71080370206390c0e780c1005e3b0c029806900da01e46db8dff0fb21f5c8b891c723821324450861d1de63bec48e8726820700dc02c80790fb21f5c8b886bb2382177445b81f91b6e0964066929708dd02460808009031a06441728521012200c401c80371c12116c05e876d0496082a048c52105ca0404004809102060a0437b8103001238241f880c127b6012402280471b62374c70a805500f205cc3ec827f22e21dac759428182020b9404883f1050203040248cfb1cbd0a0608082e50a42024400482810eda3b8c3638e668503397c71b870900b20a0403c476d8c564e8a140ce5f279e1db2081c0091c12023c0c681910026014c038806b017a20241258d831c2a01e46938e37020636c2048c52105ca04040048371031a0d9c0c880910502004c029806b050e20242548f9f017a088c1258079090a3844729876c9013399c4048e3e8503024429082e50202002414086f790d638fc02c86f690d70dc41b38f9f019a0a1a37bc63f0ded20266da893711911bde004837106ce3e7c8df82868503024429082e507e2040437b8e311cce01643df8045050237323dfc0090952063c0c68191005e02f40e68223090a384237bc709279e1bdc02a80790edb1f5c35d92711d191c2605f86f78d8e1c22048c10105ca0fc40608047008a197c03886110a42002437b80911b9a371c6ed86c70952379c33793db1b4601544fd84851bd6088c8fd87be812302443ec912f10b11dae44d8629044601f2384c5930b1216042c78dbf019a3b8a37bc013114e22ac8979171064a0ffc03c800100ae05643848dc525721bda384ccc901fa0772290c5210202012426a861988e2065a290c1010a42186417283f101821dac38480788ed700243ec912f0da234aa384c0591af5186617283f10a4204040c7818d032202f411186191136203c19280790002014c0ac8e07005d18660048191031a02f412586d11c21148608080090da2129a22dcd291c290b96080800905ca23143848031007200dc01a845b0a42135430c84ad08d518660c68191017a092c70a846f1fd51486004818d0322382430c80bd049638546e3862b083614844358e2b1c5a476c46547098da21db40478009031a0644404805b00f21f648979171181a02f438482230496226c3b58618981b120c6d68e088e13016c03c87d70d761f648b8912f001219bc047818d0b02163c0c880bd0446092c44d876b1c5a38540e7865907de18ac20d869710d61c242934809801206340c88ebf0952033405e8db30446092c02a8e1900f2202444d446b88d6065a3b6c0090cde02ac0568047008a0124047876d0fb201e4000805b00b2015c0ac8e9f1bae386471d8dfb0c2225a495c8e828edb00248b8876d1ba6385430981dd0d360b3c3148eb28edb44bc3b588591bad1dae30883e700b618f403c87d7238e10a4705876b0eda348c0e2889e918b00240c681911cc6016c25380790fb20c9489791711156231469580bd181a487a695c483095212b473391bb1cbd231600482230496226c70844a7831a064425342e582020b946c688c5011e00240c6819100b618f403c87d90fae44bc8b891c708521b1c6958e471c163abc6bb84ad11363a4611180bc9c1718443688e0b2391391e695808f0092011c7578e290c224d443688e0b88ea4e7230cce09031a064430c80bd019a092c0014e09895212b47514d8d801200c401c80370d8e35da22dc593031a16242c0858f03224a0c22d8e9e9aef06340c88eaf08b638a230cc18d032236c422d8da685cb0b9408044a78062129a172ce631ce613241728daa894f00e401b8e5f1c22116e2568431849602f2172c0cd0c3108b602c8013006246fa080c00701a601a417281011d1a38c2080c00701a601a41728009045a10c4080845b00663c346be445b800e014c03c87d70d7649c4355800700d2019c8b74101800e014c7358d8d1c863bcc019810085cb08b400482e5086310c4223845b1d850b9606980090cde001c0338069045a014c25382e51b0a38ec6fd803300f21f5c35d92712496096407b8ed285cb001c029822d01a601a403380090cde129c1728d770caa367e8fd8d9e85cb0024337803300f21f5c35d91c705ca37d4938825901ee2d1c70444a79d8636347218dff0066192c45180791df61f5c25380f69af71b447184d779b1a35dc6bd8d9d0892228a6fccdbd115e) (ReplayFast.packedGroup 6 0x121213fc0d70122002493383f101720304070837106ce014c0358287041634a40df420b8ca24a2a0dfc1bf0d923a8c8bb8039126d06fe0c681911c523abc01b848500f2088c3ec80bd225e4d4a09cce0f1c6e00dc9bd935081af02e407080df000e035c02980231d7e0304037806b0271035e00381bf00d6035a0dfc00700a6037c070809100123614221803300f21f5c35d80531d96495471d80691fe1037e05c80910012016c06f8033006a03c40df8d711ae636241238d8102fa00043eb91c724d2367432784bf1b3e36520dfc009012202e406f80f1006e00e431081bf00063854256841b0a0605e42e58001259a1f720dfc009012202e406f80f1083a06340c8824b017a12b41f940f1806e00e40c68191085606fc70a84a90861037e02d80b9012200240c6819101be082c078842b0952033405e822304963c6c242827e81e3082c20e80e1017203c44aa80690322063c0e7802f07de10741f940f180b6129c078899b00ce01e43eb86bb238e45dc21484bf1c96106470240f1883a30ec7f880f11c7d082e06f800901221884337864d053a1a5c34c84a90446092c1058009095a12a4326866f00b61adc12c848d050612146cc8ea2891b0024256805b00f212143eb8e370d761e6a105c05b041601e43eb86bb09821adc6d3825905061e6c707429d81221934004866f01be016c20e80b90c420dc40c683670322057c22d80790fb21f5c89791710d761adc12c879b0a420a1c8f3829d017a1cf424184a9091a4d443de448d87de0024310866f0c9a116c20e848c853b016c03c87db105e0384111829d0792036c0c6819709d6250a246c48d1d45148600480b9019a0a0c29082230496383c8e08e570c3a1e0c7274521832e06340c880bd095a11a222dc02323e5057e326866f0c0a181c0af41018cde0d7c2c0810081bf002404880b901be0db600380210c421934011866f0c120db42c7845b0dde1c1c38181eb23d21a6222dc0210c421934011929881bf016c03c87dd23061f5c35d87d9000e0fa407080b900120244310859306e216241b385810b1e1484146845b0ca601b436e85dd0bd2190c6ca8dbf1c0a19dc0408f1b0f8207ac06f8205057e2de417b816706651b7602d80790fae471c21486dd0a72381236ec4c90a723692290c05b00f21f5c8e386bb000e01a403384a70852148492a85391be91486003806900ce3c7a253c6430c96392a22dc41d1a4a4f3c3cd44438042008c310866f0c9a1824359858906ce0db42c786dc81c30024070844287fb472489291c081c3116c73380090172038473183fd0122188423483ef094e001c6be8021006612fc5a38e731aba39ea253c0090172038473183fd00b602440c68191094e12b405e82230496384403c8b470fb239ec8b891c10c3a1d2473b445b801202e40708e6307fa02442158e5f00722132221c0b901c2398c1fe81968857119421543fd887210fc2218dee81c302e400480e108b2114c7338d831cbd0386070806b1b560d9c1f880b901820dc41438e3100b20244328800908b635f499d83fc88b703840378df702d20d9c1f880b901820dc403582871c62016404886510012129c03d87d70d7619141fed28b1ce503861f880b9018238c402c80910012063c0c68191000e00bc2539267039a397c708861f08a61efc0708df702d201ec3ec912f22e24d448e0822d89063a42070ce6706be16241b3858101c20f6c2e985cb23c5038673385890b02163c070817f0a4a33ac2e985cb142903860c78581029e42f45b18dcd19d605cc48c40b98026001c02480b91cbe114c0098007008a02e46e680471c22012472f80911bc64c9472d40b9802602441b88367045a194c05c80e110ad09fe4fa8eae81c3004c003804901c209fc06683f388d2065a179c1b3147109fe009800700921c6205cc091045a194c009800700360024310866f0172479a116c27f01c2004c0038019003600240488621045a004c71d8e4b1336330213fc0e10026001c0248091001207bc02c871904fe266c9e782f30fae1aec92a81f90c963b2a179c03100f109fe00980070032006c310822d8cde193430480b9817219bc00c801b02bf0d7c2c086b3020343546de40f180b207bc03c87d70d764954696917681c3004c00380910012040408180590ca2011c022804900620064009801b0012188439480f101c2371c03c84850fb21f5c111912f0d764d4492a8483256a379a070c0490e52016401880790fb21f5c89786bb24aa038402380090bba187c0fc8e2904b2006400d862106be160433786090d6a37e405cc69701721a62078c72900b200246e98e1502e64754078827f0fae3abc75986bb0cde18243728eb70c9222dc8df8db082030244009916d0122004c00380470202057c0248031045a0b940b980010fb244bc8b882f31cfe4c2470942f38026001c024804700620bcc70a827327250bce1799355282e3aca179c61f266d0b962c780130ca2006c004858905c908b60488013000e04040af8009008a194400d85890b1e08b46e782e5a2aa0bcc1fe854f228908b60098007008e01146e380491ba6187c6ed8031012200240be80010fb244bc8b893512382120c11192b50026001c02286c91bcd057e0808013000e011c0228049006238dc6e48e0f0c3e1faa081c65108c649e2080c01325920246048845d0122)))) (q (q (ReplayFast.packedGroup 6 0x16d44624c758732482261dc5ed255130361b5835d06e208725f2c13b158d2ed61b5835d05d92de654e813719712d8e15a86ee968f0bb41778ab3809607a24d5c9a913561822551c683183528562d385ab168127d63998e1c93370acc01744058d26078c3338715080925ee1cb90ed21fe0ad4304496985122474146496184360a424aac04908e1087687f821d06ed24de0239328919f0ea4467491d80d21f2a467c3a71879233615a83769193012420d48c5880612ba16ac2d506ed22de2d186830efd048609081a6915f0e0443548a38d621822450c21926fd227602393028b270e642c9486b8d0250c242fc11b0a511016202863490af100c294484d8c1220bc0ff831e85af0b5c12a482f8e5e1ce43044809892e1fae42888228f830edc9d447bf871a4daa105c43d04151ef60678ab28f37016442f476d888e25ea3b5c447168d1cf62d893f084af114412b446b8c5e11aa394c60f13f5040e30e81028e4f0e5486d471b89ee303a38cc4d90e3512e622e84b88e1318949c146ff80824c8202ec05d11991bde1d9928485030e6c14046e580864d4236ec0650f350b4e2d182d28cef0e545da464588a649f22a3c6570a8d17a61c593fe8bbb0e7486945938b724bea2bbc5b127a9148687c91bc85b70e4c0d141db85b6076a0afc62f02bd130e027930689570e54a0644a78b7e330a21ac0710869127e26f93e2891b43ec7f5824c890b170c1e187a088d7104c2de8aa288871c5c2934431815e142a215c0b11061106639a832087fb0e640d143f3854a0f821b6c3ad0d520a6488a42e588ea16842bb429d8e2e4f5a140c7110f0d09fe144828d010a4eaa139c397267a0bb212fc5bd0349096e34a83e4847f1cc494a422d893e12ac2ca420b80721844821863d0c22487c01c88a7114a44bc8e383ff0ab61522104c0370c26410a0edc0e50dcd06fe02c9270835744bc8b8823e82bf013497541398cde04ce32b86b282070b3c0ee410185f607ea078c4a50d2d030603380c8812306c4668403180120dc41b3809101e234c40188d550202040c6a8865101820a1c261928b1ac1030604880311aaa04040ed8009020635449338d4d08960fc40608d29008a34f469a932505ca3522081c091006235540788dba820302440188d551ab21b446a2403181e202440ed800906e20d9c0808103050e0a340998d59027235441f880c10eda3fe40188d4c827302440998d5901e20d9c0818c750202076c20e8445027201246e04139831e0644017883b032d04ce00480f106e20d9c081828d0cde040404881db09520dd42c9818f0b12163c3108d290fc645b495a86971a7a35346a88223008610ec98a85030a1e14446b28d350e220672081c10101e2024400481030266194c9458d310dfe3582099c0911a8a356410481031b220022081c09101e234c46a280091a82096c02e81031aa21e6c40b886d0266356422284c924d235844678d688267024400480f11a62040c6a884c925c63582081c1db1a8a21ac6b086c702063562080c09103b6002425480f11a8a0dc40c683670322008c0098053017a088c1258d3d020210e47f58d4d0876114405c8d511ab2201c06086bb1a820a1c92a820b1ac1040604880f11a623e9404880f11a620dc41b38101050e01b47914101801202446a280f11a6204040298f2300da3504264879b1ac2205c337886d01ee49a46b4410184b2097c12d8d611b223502078c09103b6033404880f100d635440338d3900d2350432580530012355422084bf262e228c6b0886f1ad2206432a879b04b222bc6b640f18122076c2c48581019a35542e985cb01e23534225819708e20d7c1b391e307b61d641f040f1831e06441f7804901c3262401740d78c3e035a06fc0b30d2d035e02183fc806302440ed8611001212a421c8031008a011c0558d351a7a1a745f28273059e4c8a05cc0430c3e4702048c0090172035c06f80910e3210ac9fc40df81ae10e4004889d0121035e04880d701be118c0cb40df8012024405c80d701e210ac06f80e10c423a7c09c80070046008402980790fb21f5c89786bb026601a471d92551d9619bc32686b30c121adc08082590d2e11ac0fc41338b12037c2c085930b1e002404880b901ae10ac74f81391b0a0384078800700a601e43ec91711f0e4a0c3ee91830fae1aec1f3862106e20d9c6d9836d01023b2c146864504be38ec32981eb00da37cc4b082bf1bf60bdc19e87c11d0604cc1994139801206340c884a9019a02f46d9824b00aa0a0470c40d781be038409c8ebf01ae1b2476540d78272037c004809101ae06ac32981cf0c4219bc0df8e9f07de12b4304815f0d2d06fe1fb83f28357035c0048d290272037c71d805901c2035c05c80090122188470c803700f21f5c35d92551d9619bc32682811d3e12b434b83ef02be182475f80b9001202443108589095a106c35081be8273035c05c80910012063c2c4858103220fc4060926704fe00bc0d5829d027208b4751413987e203040c8818f005e073409c818d007201e43ec912f237e17748e48483017a088c24284db000504e609c8e36853b16242c080591c7e08b62e981bf8b9626220d5c3f1017203040d5805900aa36a20d5c36707e202e40608371050e03840c8818f04fe00bc0e681ab01ae024400492670ca21adc0df4139831a06447078139045a) (q (ReplayFast.packedGroup 6 0x45f61ca87b707c133fe3da8cfea00f1c44803517785360f3a8b7c32b079d38b63da8e2ca2db0f143cf4f958ca210ba759c66508cd23ae3b4820f11d63142034c0691085394e1dc81ac9a930cf46a44c0f8b72303a3dec0f50f791db601b876c86ff0dfc7ca4a15873e394a27fc3b11d65040e2ce8a14807f00fc08142bb857613fa2a3c06f0a8d37061b880310cf60d7c1294da7806e000a409c065102509fe6d3827e8f170e043c54c3987664da229ec3b90a7923de1ce8c38907f06cc0db88f682471c5c6e0812325ca20fc2945153836606dc5174ec383723b0a8a4c147255d45162e389429f2b0e247ca4efb83723bea698c3491a61444e00e801301790ace08382b2a1cf18bc20d50dd8cbe182286dcc610aae319286accdb21a7155c67050c78092105a464c4ad119142f618d854a843f087c33c5043a0862ec42ab8bb2a087158c2ae8bc4a01f162c2be8526a00f0e6c3c6500586c60d641764ff18226062a7c3c1cd1f0d3fb62df878c9f4b16742cd8bc09f3f0e3c8fa4f95871a301a090c39902413e1e0e8824e9e4718b434f42b389fa0aca78fd0fb08261f0c31782f09e37188c31382ec9ad318949564793873635a2182c3b30f260c12786cf0b154e157c66b4f0b8aca155c5544d159e162b0c2af8d149e1715942ab8ac88e170e6c385878c9e0f0d240c540ad815a00ba781c3b516e50ace159932c9dc706e47714efb836624fa77bc59d0b3e16645a54ef386b21e92777c1b903662c9a771c1b315b53b7e1cb933e85e706e40db82f2981718ac20948c98c56232257ec48f18150b761bf837d07022bf216ac2dd05a93b6e3b882b125bd3b4e0c182df0311355603380691aa93b2e1be838113593b1e2ce859b19a5266e87f899b06ed097e058825e9d8706dc4854ebf8b3a166c2cc8d089d7716e42ee4eb7803e004c0964eb3827606b26e3c7051b8d379ea00881d903a31422dbc5b71bcd0fce1df839107e536966d288ec9d5f129c9de90c29d5718a434d4ea7854a4502677c253009633ba751d14b03153a7e0d78a6e9d233144746d10710d53a2656781af16ad3a0e883877e9cff0aac7094e7b828607f41914e77a44a42140cf4be58c4218a43ae4b7997ca2de225cc621222d06fe0df91e109711c6e2dc871a9ce716e40d24e6780da454a5f2c13517c9398e5cd8b8f06562ea272fc5b90a4902d605a8e5b8222067a72bc2bd06ed394e348870d0f0d1bae37582bc9c9f0f1c1bb4e4b8b6e148a723c8e909e22122721c6290e3d02de2de8111016d38fe38b93ae9c7723a46284e37841e376a718c13b0605213e1c89366844b0e0c11282cb0582213a1eec3bb07b937de1ca83bb1bed38b61ca8df4816f02dc0d04e2b986e0cac61e4e2990a638868648dbe9c3b0e043bf4e199ea611147a846e98cb61ba270ac3b1077232fa709c20f07061f123c0c3870f01384641c8bfd0255383e866877b058f44ac3e282c704652a8e5518d0f0d0a30b2551c6811545096e1cf825a92670e7c4994e0b849a19bc704c62d0d2d381e3999252827b48d409e4e058e6a1e92376c6ed09fa0af227fc4ff0ddd1f7e3b187df0ec937fe29285270e26105a6fec5fd0c061aca6fdc6f50b4603f48894df9870e21aa6fbc7b507bb0d041ee4df58b6e4ac26f9c6a70d5631aa430c2b706411d0e223864b21c91a3e387875e8d130f0c3a143e58b760f943c486890d1e21826f7c6510c11133e35584ce9bd70d6c1904de78e1e1e126f1d0c918a1377e1dd87af0e6a431a6edc3af0d524da2133c1ef04cd0c0e1d98302909f213c471877a9baf07f41434351856e0dda137c62703d509b6137900884d309b41a882689ba71cec0a3852d1e4e15426e7c62704a1373607f90dc923b194c48e4dc9809e4c426e3c7130c1137162c284b09b830fd41f785229adb011c02282ea8e030e6c6b683de8df70e6c1a3900e8bbf1c042ef86fa9b7f0eb49e048a38d5e228a6dec013024d36ee0f9878684630e6408982310a1536de24a917b103d34f669e8ba89b6b17ec32a8961005d36ce2608fa69b63086c05292869b57100c8a44da98c521a626d3c1d1039e0a226d2c8b50da9368e910877a9b3f40947f6822f1f2936763168698909b0ac438a8707109936663ba92809b2b13dc6c8c5b50806148a6c6c5f70d3136266c2806d050d23363b988cc9b0b0a3414386590f9536062da917e9adb35b42534d7d8e221e9c2534d7789fa1652118cd7704620baa6bdc3c3283535de175863105dd35ce1c5823524421e024e5c2ed06ee0754106823283e70bb43168b4683e307cc0f889ca84d70edc1354d718b1a15fc2924d6d85c620e26b4c5bf10720b8c3c64d658286484a6b0c5fb0c021aca6aec6590d692d8e27d872d0e0e2d8a6aac2b10639353646b90c90ded0be617c8d4c9aa30dac1264d4d875e0bf4130930a9a930ac439a831e9a8310e4331497b878a25ea090c5b90241080e93b911f040601b42a84d35856233ac7e087731a6934f652d832f173534e68f686fc8e871d0c3d24d3585623f041e08775109934c638b811b05e134b632a87449a571ac48d2497b8d621abc4bd4d2780921492692c145085a1542691c1d3133533ee3ba821906ed33ae1cb81e30e2a0bb2664c683041e08ca661c4f7245933060c782b321d932e633387150ec1047603682068217042c08e802e918b) (ReplayFast.packedGroup 6 0x356c2238ec4896b003c22e84451aa5026e0b990fa801f22fc845906d07e210e43ba859106ea161c2bf81cd08ba3aa43198dc921f640643748e451dfa092c02f81731de2003c30a809b1df1092e836824b098505ce2c8857f00be219425a400f88ba41b48458ea90b76195c77a858707e207342bf87750b220dd431986e91dfa406472286370986088c21c88f921f6372473788d11de2363c336809b001e3be204dc2bf24ca0b846f08e8b02e62352007c033038e140c24182bf0dbe1bf445c88bd113e1f9c007809a917f422c6a785bb0cae358c21c906d1ab61b146ab85bb0cae358c261863320da356c1b983611cde234445f8252a117114483684531ab541b60e686271bdd417e3ba87710d7e1acc73a50558d9a3b8280dc6d11cc940663ba877307e243727ffcce30d5a31127fdcefd0e8e3c027fbc7750ede496c7d38ff70d8e3b940788f049fef1dd43b78e7101e239a27d3c6d10d8a39d27cdc7750ede1b443668d5701e2357a7c5c4571aad19ae88d80f2849716ec73686571dea3e2c6c7824b0cd53e2e2dd86571dea39b41b98361011e094c73786c91db93d262648db900ce038c8c08153010a05646c780330d561d0a74dcd6b0e9a35ba6f7c7750ee60fc46f7481380ce204a6cec8bf1ac5364e2dd863307de1dd42c883750b0e15fc0e686e90cae364c78c86bf0019364e2dd86571b263c14726860d00b211743f74d938c660fdc35f86c51b3a3b848fb93a3102e364c192803308ba1e6a6d7c0590ee2229435d81f904b21ae474984c9019e36ba6b0c7711ac1398635f8e929b67123c8e44d9d9c8238e471e8e6f1c91360e02c87ee91631dd43b788b092f71dd43b88132917f1dd43b786bf1abe22c61218d9c915b114c754480d8892065a3f2cebd087e35ba3eec7dd1a9e111c75047dd8876114c6a9470985e644240da81af165915ae2b58e608df31b1c77246f38e6e152a35ec44508a23a82335c6c31de1186e72080651d81177e32a86bc8b771dd43b981cd07de18cc304450d87e21dd43b981cd0a1a182431b865725a215ae3638eb08a8b1b1c782450d8c5a18c4286863f0d9a3922286c6cd25763c22260c63d0c7e38f225dcec51d5210fc6ad44a18c22183c75a4463872a46ea18dc01d09010c368d48594859f0e4c0cf42cd8a1e186c37e427d8ee225ea070c39b0b624b9a040c08101c23de2116c439030f02e437c40e188a641e2040c43b088e3db202ec0b90c9e4d043a687511ec21d343a8805d1fba05a402b81871f3600cc03b874d0ea201747ee808120b614e40b484630e9241b405c87d70fba471c8b485e5112a15ac80c864301c241ac232905f059a36ca0c3c74d0ea2020482d84630fc6417c6d9874d0ea2118c3f1905f00ba3f74040905b0a7205a40c3901922860b3481486c920d5061e7ff85e481031d343a884630e9201747ee816908c2061c9a3848300ae02e4327822d20be4e8c6c1934f1f3641a47d38033010201dc3ec87e5013608bc8d08ff6845b1d3432787490ea202e4231805d08c23f740b48187268e135413e92ad1d323a7411684a1061a147a116c463017211843a687490ea201747ee8169030e4ab4327934704fa146c2da8e991d3a0b3c116830d8a8a10ba167c0b90c9e12d49ac916b08f61cb422d427d9fba05a40c392ad0b6a43442174187a0da013402782f1030e3edc7fb82cf151503862818513255a01347db405d88c61d443a6805d20b611848ba405d88c60fbc3a887490e9a41b405c86610636406402e85030a263edc026841b255a1194070905f1f361434283864b038e016c1f48e9b0bb205e42e585df097e1f6483584c109763e9c44888b1061a40a436a827d0cf6185407b866b0cea218c25a86f30b762f42186c29301b9038682f80e30bb2172c2608fa700ce0214070405d80ba223c3f088ac80bb1d343a8831b2032118c3a8874d101a1f5c35d91c70bca14bc32587510e9a1c24814805d240a1b747d382f706191c26231874d0ea2193c384905f09823e9c0bc856f0b96033c82f480d80b62032432c241098520360bc856f0b96417c3f18f9b0bbf00cc03b44638e9a1d4482a874920da3d8432288650fc200e42ef84631fba05a402b8076900f090449b446388c602e437c91a708d11be6327866888c702e432786690e9a1d4482a874920da177c231905b1ec2016c32288650fc200e403c45e58c9647ba2efc7510e9a47b482a440184b21b7205cd1df0c4a188431386670c161d443a4874d017210042f28f8b1e923d84021850f0596177c9aa45e58e9a1d243a8860b0cce189c31291df0c4202e47b68401888e114c7fd908b20aa05f401b82cb03ba2104403880d05ee1aec45f86f90bca41e48ba888d20364cd47ef40b981723e242299086817302e4223845320aa05f483c908b1ff645d401b8fdf10820bdc17d888d203502e634186811e923e2c7b6850f0172010c2004f3982ca3ce20efc04303bd47d61588cea8db3135436c51f38b5e20ca8f6c4531ec147a67a7843b1ea1478e1c98e72a3c3162c2be85228ba3160c2e851df8cce065a8edc5b50a451cee21a873b1119400e28790029b7b007c6de51258ac6065a200d125080146fe2d691be96db1a145b645dfa3da177a8dfc5230b061752290c37b05361a0c29051bd8f66129a8ddc7b70f1146962d690d0a2ff321c34b8775257d))) (q (ReplayFast.packedGroup 6 0x3c741318bc90c7e1a0c72687bb16ce0a7c79344678cbe196c7268d831e31110e19981e9007a110c31b86cd20bd110e01e800f088644bc453925a888700f436683f10eea1dcc0e68e750cae191430486311cf10cce0f486bf007909de3b9876f1cdd00f602082771d423b246a98d291b0e00f41998ec51162399400787750ee21b1c76688bf1f66120c71e8dad1f2648da199c8b11cca18b400784431aa60ccc71e84e7230d0cce3ba877100b248dc3eb86bb24aa0b7e3f48ecc84ef003c3ba8773039a0fc483681331d523bc4694862d1162363c80c86091cda00f472286370cae3bd412e8d5b048301649b041338eea1dc4099824111623ab478286391abe00e4756800f04c63c2493288451bc9098e9628552848315ac00781cd0482098c2a2862d20321432131c611001e4c1473a4241801e229c89782411ce234a46bf803d1b5a120c45f4241914e44bc00786c71e0a34a46cb803d10b2154c50f41e98eea1dbc257833300823b048368edd04c60104760906d1dba07a47528611001e1dd43b886570d9a1ad4734824104ee362c720866b172907a675284af0ede07a46c582df1dc2123c5e0868316c90b7e3ba876f1e4507a602381e90c6234a477084af1dd23a942bf876f0b1a148c2878bbb16ce1a1c5e442638d7e3b92105c7750ede18b4121869e82473a943688ea88083048c02084af0eea1dbc1058e091d59082e09180411d4a082c3658ea88417189c09180411d4a1dd43b981cd0d823ac43268d610c11010609184af001e1dd43b981cd041601043138263090e21945d742638082189c10582df01de048c257800f039a098c6b887730ede1c7c3a48757057e3bac74385111181098e07787750ee615fc3b7858d0a563ba46ba851510ca1a045e4404184160b7c0778123095e15fc3b7858d008218c429582630d963ba428a8d5c84c73b7477c84870a2a2eea020c20b0c2e0b7c0208123095e0fa400787750ee61dbc3b881cd04c63b742438bc112fa25e45e191c90cfa182442d86c10c6e1aec77a889f23ce19547228efd0e464812131c20b0d96082c30b8123001e119c44e8d8b04c62e52233c20b02461b34734420b824612bc3ba876f04160cce7048ee084170b7c0778123083a003c3ba8773039a35c419986310a222ec44c1820a86670b7c0778d710246107400783330cc2119c2888bb086670b7c0778d71024612bc20e800f0666366c28a8bb108ce22fc4c2433381de0d842bf808f0912069c5dd8adf0a2a03fc07d8ef9171229541a484a084c744bc453826285bf15fc2c682df24ca148c1994d9b9e1234a46cd486592fa21926bac50f17610cce19982df024612bc45f8ee124ca3ba43b7850f1abb2f243408bba972b00f46d948bf8eea1dbc704433385be499409184af0eea1dbc1998487117e189c34b89858c4e1dd43b981cd1e122614304864d143312fc78249858a1e260a4bbc4bf1b2d22fe45f8123083a119a250ce9512fa1dd43b9836906de073431386090ca6193c18f8e511e420bf45ca4333824612bc4be800f175e10743ba8773039a119c313886485bf048c257841d001e377416f8469175d0b7e24384891bca34a46ba420b9d661822091c00f0ee61dbc6ae863d041618c49328d710e3e0b840918611108a374416f8ded0e8e37c216fc41d0eea1dcc2c387710b1a1c8429b8a190a9626145e78dcb23ce1a9c6f44123841618c493281cd001e048c6ea841d08da353c02d91d50fae471c4bb92031d71082e6ae863d0246107400787730afe1dbc3b8858d039a148c250820b1d6a198c45288a9238e460c74d85131baa11b46a78a2d2406152415f82df1d7214bc2ad8e8112ee0ccc2f692329d3716342bf85231d35082e6ae820b1e1e143c6b34f0f8b1a15fc2918123083a3a6e0078e9a9abb048c20e800f0afe16347548d5d0a463be42878e9b88da2ec26aec123001e1dcc3b7863124ca35c438f82bf05c23572737c63124ca0b846b8871e9abb3aa46f08e8b0a223fec460c1750a6e23044454cf582d64c0254dc17714a525de35d87750ee61dc44bb8bb90c12197432a8e391d621ab436e4a2d976e2ec437a8b86944b0c7c8e14a1980ca1fba507c7750ee209dc6ae49ff80964dd225ac6a7132d048e31384b5117e139c2218665039a1dcc3ba86270c1200a422d857f003609bc09187710d66289451689ff0d4e283a4ffc76f1d623c1428789ff0d022862516ca2d0e9a1d247924a2d9e421d4c7944a25883a161c3b8858d0e4214dc2a58a2d0d4e2892516c00f1d623c1478c80390c2e480c434912f0aa61bfc50fcf1524ca37a2507c76f0ee2283c5168a1f0d023ab4288850f1bca49947844a1397721aa45ba48bf801e065a25ac627096a110c45884e71a8e189c007837306d24b048c38d631a860a2412e8b74896b357c6a78617096a3a6c6b38d4f0c4e107400787750ee6161c2bf858d039a1c84291854b0a1e14dc67a8a1310cb199430444b59a9e003c9328d370eae1d246a58d6b0a6e3c3a221c7750ede1a5a007c4b510ca16ec32786531b920afc21c88f9001e161c1b4836f0b1a110c123811b063e152c45e88bf088e35aa45fc4471a96350c29b817b05fa2a6a45ecd531daa38f474288b982f22352432c00f0fb9201e2c8857f1162201c25b44af8b2215fc2588d29095d110e2bf858d088512d625a800f0fcf) (q (ReplayFast.packedGroup 6 0x16441ba85870afe390404d86e91aae22e4775409b9c823b0492f86c71dd61954772405f826600cc01e81e91d0e16ec007906d0c9e194c7608eeb24be390201ac133006607a4743803d0b76003c01a8edd20da193c3298ec11dd6186c445817d1aad00d6099803303d23a1c01e85bb001e00d49328ddd02ea017c77286570cb21954760861b11163baa02fc033026607a4743803524ca37740ba803d0b7618dc6e482bf0c66003c3b787710d46017c7fb88a9230645a419b856f0792171c3dd8eec80bf00cc099803d00be1afc7704035826600cc01e85bb0c6e003c77492bb006604cc007803d0b76372415f8ee90c1e00d47728661114e22ec37e86df1dd6196c3638e6908de026a0f4c033026600f46e482bf0b7618cc007857f0b1a0b844ff8ee90a4e3774262851302e639a40f48edd0c1e1be401ac6570cb21954760861b006a3baa0f4c03d1b920b8431989ff0afe163429388f90cca16ea099c241007a3724099871703d10906099803d1b921c5c47c4133807a04cc31989ff0afe16342938240826700f4099824191f207a627384c4826700f42dd86371b920afc00785030266119422f81e91a963a2c74a8e850c1e016c01a8e970caa19747498e3511961b1c6d78e5c83d300f4099840308be11941b08dc906de0bbc087811b18ea140c2dd8637001e07a432a865d0482092c6b38d531ac6350c3078cf5099234ec4098d3284971dbc3b8817d14aa297c5178a5d0e721cdc1c68a4f14b23a3437b4241807a16ec32e865506c237241b782ef0c6e003c6ad8ec51dea391467a8e010e721cdc7a441e9807a04cc2328332826700f46e4836106de0bbc08d85bb001e38940f481330482463c0078a9b007a16ec32a84c31c4a0dcc1b0863311a23674129424182663a3c8c786551cc107a601e8dc906c20dbc177811b098638941b9863311a2094c2dd8637057e003c836864d0c9e194c0f48d4b1d0a3a3c7498e971c6a0fa43369203038e21a474a86150dbe218a0f4c36f06d2193c329831f0ee207a416f8b9314a6284c197829f174107a62c3858d0a96350c6b58d5305fa14dc657413386c20dbc177811b1d162a6c6ad40798ba61eea02acecd0a6e3c62020c725001900d636f926923fa1bf2019c1e9007a18cc019805513fe04cc03c803520da092c02f8ef0806b00f42dd8637001e3b247628dd900be193432980351cca3b340208e3c80f300f401981e900f23b2402f901a80f3015426a803d00f205cc16c84c4826700f401981e90b76357c6a9805f20da195c7d38d5a80ab0154019803d0b7604cc1258ec51cca19343648ecc82670154019901b00f300f42dd86571f4d015601981e9007a18cc0e6805f1d92357c747906d2032364c778403383d2135401e85bb083a00cc04d805f1432193423740338eea00f41f787730c6600cc8f385bb0ca63e9c0994033807a16ec31980331a8e3e6c3648d5b0c9a358a019c1e9007a16ec02a86d10d9201e477a8f050c9e34a44bb8f1900661daa03cc03d0b7618dc00787710c9a3bc47228d291b1e00cc120405580b607a401e85bb001e1dc47388e331a5235fc01980551cda3e9c03c87d70d76100435c40558c9a0152120d23f048107a613b844303d1119e26180b321f5110e01e82770b7641b43268d53097e358a199d18f1b9109de01e85bb0d9609dc36786c11cda193473a427789aa00f46e482bf0b76026c0b984c505b21b0416f846f0cae09da16fc64d0c9e194c78c8e931172393216cc03d0c66013c2bf858d0bcd09de36586c11de9082e7628133897e3bd202ac4bf1ce9010612e8240807b010402a906d0266399401e84d5095e1b3c45f8ec882670154020906d007a135425787750ee2082c76486c105bd015601e804100aa3b1416c86cb1d91015602a813304ed0b6601e84d5095e22fa13bc05507e200f426a84af0eea0dcc3b98369039a3bc47548d290c5a082c6c790190c1239b42448e450cae3bd4144825d16ed01561f8803d09aa12bc3ba87730afe16340e6805504ee3aa477a84870cae18243188ef90a46143c26a85870afe174c2e58d0684ef1b2c01e41e98d96356a02ac6c1007b0104199803d1ab641b46a9403d866607a402080551d8a00f43ac8ed8807b010413b86650082189c01e87750ee61dc40e6860905b2399436186b31d990b6631380411d42201c44e897d091e361a13bc00f234209d6742836906de193c3298ed5144a38f202ac443066641b475481e9007a003c02a82771df23aa42bf876f0ee21634291850f17622f2478083d90f761a042728bba80ab00e430b906d001e3a2c02a8e4500b21e6c16c87d91df244bc3189265172a1bfc44e8f8e80ab41b4745800f039a3c9c80c82750c6236e477c805505b1110e836833312f63bd40f4803d0d8639b2199c0410666110c750897b1d61110e199844308ce01046a9446792f6358a221c33303d201042218ecd007200f43068041001e1dd43b886cd1cca283c71e84c100b2119c74287ef1daa195435a825902ee4392233c041001e09dc1318ed0888700e419981e9007a003c3b78771088609dc4bd8f150d9a3c7473a83d90f7605e42e3900288870fc419981e9007a183400787750ee615fc2c681cd088625ec74984670c1218c4291800f1d2605f401c81cd0ee61dd41f8860d08ce18243188f152006171c287876f0ee2) (ReplayFast.packedGroup 6 0x114c6f893971d7908b600d8e9d001e38bc3ba877306c20dbc32780b90e9208b43048f2505da0b2c4dd42578bf6095c29f8ed9086a0da41b78ecf22ea1d8a2fdc257039e14fc76c90191d3a003c7178d6f006e188c3128f251d7a4d5440791730c8914fe00d8257039e1dd43b985fb1e02194c29f86088bf7003c7178d6f1d3a177e0bb820884af0bdc74e800f1c5e35bc1b4836f1cb20c7c18e91750bbd080674e800f1c5e35bc1b4836f04ae0bdc1008e59063a01bc2efced9240a180440b420184ae35bc3ba877300e2080476c845b0a7e2034780453f9d3a003c717836106de188c3128f1b1e4a1f941658b8684af3a746b785870b1a095c038806d1db238340b385df1e52155417f853f1731177e0388ed91ade003c71787750ee6197422d80b904123c0212bc01b00a6008474e87750b220dd42c3857f1cb217ec79485df1db201bc3748e0d01721d9431782fb1e02095c75e45df8bf63ca472c8e9d0eea1dc4325860d102e1b7499a82591c1a019c6e182650bbe3c72306ce9d001e38bc6b78601864a1db22fdce5900a63a7403f881710da180403785fb1db1180674e800f1c5e35bc01b8e5900a601fc40b83251c1a059c03a45fba40635ba2f9c6550ee61dc43a2852f085211141168f008a330da41b78721144912de75e8f11001e38bc1b9859106c215fc6d08255096e08bc57e446380360f0410a82b11f8233040c88dc11ada00bc6aa8dd6809f013c261932f26210b6616c880b03622bea056c01b014202b221dc01b015249121faca51036228ba1f8c3f107ea2f1c2af8bc487eb15942ad8bca87e3295c52d855714b10c8e786832287df006c31681f68673005c91d432399b2337c2ad8aaa81233bbc0488b4085bf1a1457d42d9836606e4578424b836606dc518401b88c6006c0dc898c80370c8c00d8463131a0b6412589ee85b3006c1dc878f05b2118c1f883ef08d211b416f84d509ce19849e089d511da22d44a183390da50b6600d82d9139d0f7e10a82a105190ce600d86810d0a27a49e289a2866f170c3ce43238036118c191898c85bf006c35389ee8037118c4c6801b05be186a00dc463131a20fc00d82a50c0217cc057940b278a0b3c34b930f13fe094216fc2df00350bbe3da939e85bf0a9430085f3015e502c9e2869706964c3a140c7b504b5008e1dd802284430ef414f910e805b02bc126401b80360b7c23182ee80531ed4140402386724df200dc6010be6006c2df940b0a31006e1ef822107ea0b7c21d802d0046006c01480cd059e04ac1a38f9f019108861c9938908c62634110843b09aa18342fd80230f960a2c19b43f5887616e489380d128160fbc1fa86f90a4620ec3ab90f286670edc47542df86660b7a1efc2a3087613541ef833792be264c4cb89670d061f0216fc43b0dfa034437f80cf08c6263416f861b0c0217cc34c860d07e2502c19b8faf2172132484f42df8696446416f818a8dff118c4c6850b0c351bf6199939e896b0efc3cf43338f6a10ec19984e7066e20ec21d84d508c62634330822112be12d445990cd0136264a25ac4b50da51be621d846309d91af685390a30d8e410235ac6850f8118561b986148d3f02cc258444388861a5a33ec5bf0e1e04ac0d344bf871e12fa21ecf6d087a3de2335c38b0c673a0c62646318f5644ea21ec43d1f050cde19b89af0d0a282230dc1b31261185e152839125f91856007824e89771af425d46118a122122306c6010bf60f7c3594605872630443ac929286170a7c185450d8f6a4d9a243c39307b50f7e231898d0443092c1108323836e06e448742218f5e092c1df828f005a008c0a783230ee218040168605005220fc0c6839322824a4c1ef82a5068e088472b4323877e1cd41a0832106b61ebc30085fb0e6a46541a083dd23e20c8a125c487049606e4286424b849618042fd802d00460d2c1f182a303121adc306450d849645144ef850d0aae2762243c7af0372121a307c3bf0f5e3402306d19502ad179e20f84ca8b770f0c1a087351bd60f722b5c4db08ea437a2a9c71710bd144612f93c50a21143608a850c8a8b4f1434d452b811e147626d93c88a331a6c67f42df805a006c16f4515a2c2441c6264513841e0a5c3df45118d36430a286c3ef07ea397a260c3a1034d12fe19c92ec895f16f49dc449590d61a0446f88750929106615883c3083112861c390f905a5123e1e18d4889130d247f8448788c6278c1f783f50496277c2ab855f13b2243c607914488cb0a7c891446388760b642758196888702ec34c443b87e20fbc234833288031a049c343ff8e3e1d9219bc6810d06269a199c2d9032d0c2e1de91d285bf0b7c09642ef907e249216cc4390bf617cc1f883ef05b219a4172c44708ba114c83842e1887611147b342df8e1e0fbc1fa8e4a85b317cc2fd843907e20b6421d84510cd23dc216cc3ef07e210e42fd85f31ec611143348f668497171412541cb88a23dc20e4c1c903961f1213bc5ab279a4582125c3f107ea490a120c38f07c107a63fc82e482eb0c2c70f41738bda3312099c0570f8d026e1c586830b3a1dfa02fcee323b100f625286290826147428c878322fe1734276403580860ffa019c5b108c5003e0e687730eea003c01e83ef0c6637242dd82bf006604cc0f48e87006a140c26281731cd2017c76e809b23ce1be204dc3ef0eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c01a8065001e00dc0cb8453088e385c0288e1a806f1d4c0c3803700b2189402892c10cd2194c02a8075088e3a1203ac4471da20b2c45e405586de0da4329831f0b1a161c2a58771177209d45d98b930e4a015474b8e5503f605f43a140598b1a1d4c2bf8523001e0dbc1b082ed030e016403a8eb500f3114c0cb4075806e0da43b7836f05964d545168b8b101e1f748b9817d0c8a15645268eb9171a222476b888d1c7101662c6857f0a461dbc74a8a2d1d02114c6a5405780ca00d402b805880b70c7c1fd405980b23a2c736836106d21f9c1ed932a80b3356c1b4836f00b2455c03a831e80b3356c44680751c8a3bf46ad8059001e388c745807f102e0c9401b937680af006c0078e2300ca3a2c01a87750ee60da43b8836f1ab600dc02b8e4500b2016c3f380751dfa0c7c17e807f12da2e7c40a917126aa3be403c86090cae1a9c77a40798ede2e740078e23006e182c31491c10d063bc203ace45001e388c01b8e8b22ea38040b382fb0e8e210477c405b806a019402b8e451d160da41b785191dfa016c8ba8e01063a4db202dc0651d1600d402b8e450a323bf43b88bb905261b643ba87712222048a02bc1971ab6016c3f388ad039e40647458e0102ce015c0078e23006e18bc77c935526e2203a02dc1cf1ab6016c8ba9019032e114c754862f0ec1016e0078e231ab600dc7458ec500b61f9c03a815900f61f643eb9171238e4d5477c874724d23bf203ac7e71ab601d40078e231d160d841b78079272e0bb477c82cb02ee2a2a03cc00f1c463a2c1b0836f05d6108c6f040758976065a032c03500ca01e406b8d5b001e388c3b78771006e071473683d90f761d3c2e38efd02f208b4762897b1dea19040d58e4500b201d43eb86bb03f209940678db88357161c2c681aa845b016c223856c838b07143a78efd22ae3b140078e23006e1daa0e2ce450eaa1d3c77c8efd0dbe1924116800f1c4618747228059052607141b9836905123bd412e925516ea259440a845322e2218c75493910cda363c7f58ef0845b25ec762820b888e065a078c24b1d3e2bea06bc079032e11743ba876f088a11446a98d4f12f6358c35f8d5f0c5603c203cc197006a019406b820b00f239b2105c03501ae01e422b8e68841311747c540798b0e15fc3b7877100f106ae96c81aa80f30f6403c42018eaa149a0d5c54f0869048e1058edc81af019406b812303563b743678ef08357048c368905482470a4c08087750ede18ac34c4101801e0dcc1b0824d1fd6185206bc06501ae3aa476e80f38896065a06bc0f3006a1b44752800f00061dd43b78d5708aa035c111869d1b52120c77486e5225e229c394874f1dd5035e22a800f0006010c3ba876f01ae226c241880f0d2e45cc31486451dd103ce032812300ca00d407986cd0d9e3b72079cee11de211343aa801b1de2003c3ba87730c6a3c2407986370c7e18240e78e4881e7003c713804304c501963ac803480c700dc227403f8d561a9c633403583563b6401a84471add00d601f8f0103563b6408080350ea214dc7944035807e3c040d58ed902022ecc01a8f1d0c86018c437881901e6396403281f903f71dc43568bb881e7161c2c691550a99018e2f284291cb2018c8aa8e0c806b006c5d9803f1e0206ac76c8101001e38bc3ba87730b0e1dbc2c6864d12ea2edc3ab86091e4a182c3128ebd006a21a42f28e5922aa02e42aa4035808644bc8b880350dea077201fc1ab1db2161c3b8858d088a03cc78e803f1e52152c29b86a719f900fe0798f1d03563b6408084450c7a003c71786130e96198c79288a7114a45c48e3803f112a13246f88e0d1b8605fc071831500ce054c29785491add03ce0d58ed9088a18f408087730ee203cc72c865903f60c4c3a587451ade3c94297854924b2232a0fdc1ab1db211142c3858d1e52152c89640f3888a003c717861300ca03cc79489fb24b249a2079c065001e38bc222863d0c2603cc0fd88a505ee471c2f941df8dbe187416688c30f9a1a0c0ef41ab84023ca42c3836906de16341048ebd035638342a7853b086a39641938301195e114c6b741ab8412080479481ab26b63c020d5c00f1c5e3af430f804302021dcc3b7863b08a2098c42291b71e4a37c445382e301c605fc89781ab006a01142818e43096d082610486511e0208b410082090cbe194472c84211add08261008f29001e38bc2c3858d04123c04309825713f6229435d845b1c1a153c92584351cb1116e100820904ae04046b7842123263962210c00f1c5e3ca4780861313f600dc4558325246d095e1048f01045b11746b742098eea1dcc312845b22c908060cb82011e02196c80087750ee6116c6b7862508a63af2100cd6f22ea38340b4800f1c5e00dc22e805700f60c94455861301e6455c72c4101801e38bc74e8d6f045a3c04309820104123b648ba8e0d08ba015c080873b1cb1082600785df1c5d08060078e2f045a3c04309825704023a746b78f290c7610848ab8ed90892082490f815902ce05c44528e0d1be2471c0718f470a9110861168f290eba3c0474e800f1c5e35bc72c91f70a32205422a91711d7a46e49cb8df0845b08b43af801b045a3ca46b78e9d02fa003c71780370eea1dcc311853f0c1237bc3298ed90842396229fc22d1e5235bc74e817d04ae003c71781cf1cb20bf446a89c50592) (ReplayFast.packedGroup 6 0xbf6010802b029a15cc08986d885f71cec17d82fd1f890bee18082fb20291cee81382fb1f9915164ae84b7077e265425b83bd12c61c2c2a2896a8e1712dc1dd896c8a8b151438584b68a8b12dc1df8995096e0ef439d89b505de0ef448181b70a8a26ca39dce3b0ed21cea3a1c6ad018632ca39dc4b707760e9416587430e764e7c3da89ad1cfe272239dc7491cfe1cea3a1c2cb138226fc3da87428e771cec4d44749938e06dc4834743a73e06dc482473b836e23fa39cc2ab06651ca610791d08e170aac3b383a51c2638ea25bc4b706961c2c1658989036e23ea25bc4b706c20f6a391c6fd135a1a044d2470b896e0d8437fc34707b51b7e27586a0896f07440e986df072a0ddc2c084b700611b6636c892e8dfb1a0c3428a048dbf1b7c4c7868312b91b7e01890ff07260e3c36f46f99fe640941138f968dbf24bc16586d983662622325ca270d0626a22f0cefb0bc2254a0dec64b038206f449f464b92a606ec4f042cb859623ec2a282cb0db217d430386df0e3e0064015812b0dba4ab436e87b9079217f42fa86690eb61b948ba864a8dd305bc0bc817b1e5d1b960b7817902ca3cb236fc0210db21ee4a0985fd228e17642fa80190dba13a40cb841701011b76275920081bf3e1c06f824c8db31b640da89708db30b2c48586dd0f5a24ac36c83ad0596151449389050c0617d400c802b0c0e07342d9938f11fe1a6431b829b0dbe1c7c09589190dea128459b8fba8dbf4fec26a84dd09b6174c48889150b0a231236ec2cb0a8a249c36e938f11fe33c42e1892b0bb213549fd46dd85961b660d888f28cdb02040cb46638b5e4ec2165c2cb0cc648044b84663803213ac2fa84e9082e17f401091650596192e4b889750f720202165c2cb0a8a263a165c663036219b41e685fd004224bc2d9938f0596270c325899d11da1a0c35393fb116a135426e86d5245e26ec330914708dd0b2e0d8866d05962652347c6ab0ad90b2e0d8866d125e37f430185f50a8a4e3c34c8381039a25746df86a70d0623a480690cd05961dea336c7ad0842121449d832b1279198e0d883ab070219b41e78855219a21ac33187ad0b8612141b489488cc70e041e78855219a214c864864b094236fc331466d8526074414d892f11ee2572331c959143610ac4358a0a8c9736fc4e146138b824fda2e8c5ad106515163d985b10ba20e8486185d9034a12a43d990c30c0617d42a245d1803200ac30981250ba2192c33181af1231198e3d985b10cc6159c2ad92610bb213ac4f846638f6616c493085d9123e13ac2ac89108c9700ac00c8613024a17443d985b111e6198c4a645d18f6616c438785270c961742331c5670ab625144a884eb277d192e3d986630f66192a331c5b70e1e1294294464b8c0617d46fa85b7073e1a6a309c5b10f66192c30983431f5a198c01092610bfa451c2ec866d20b5198e3d985b124c21a3a309c5b110661ecc93086630696184c347c9510362276a336c4eb0cab107c0cb46138f66176427484eb032e184c2ac897e8c97192c32a46638bfa0064010802b0c0e055c3a281850d1e04b232ac72712e2193e0d8892e8c970ca43d9801900560d646fa812d031519260a3852c8c8b11d49cc464391de4f02320c7b3276918fe2e28e068c7b13942ec46378d06249a30fc4db2765186e32892d482670a3409982868c2b0b847b146138b5a1c3c3d98785062a42c48df460da4f61c7a304c7670b462122300c41f09a117ee20e84ef0a9517ce14a91ce8bcb1eb424245df8b82175e3d985d4806f00dc169456d81863eaa2aac2c70f010fbe10a83ee8a9308541ef82a107df0a1c87e83ef049914fe2e187b1077e1e8228cc5271996148a264c3f9092112ee2df90c3094e10a475544b78cf633fa211c5c30b621e8421187a2890b16cc5fa445b89d61762124c23b04920dda17fc5c30d710bee17f82fb202d0bf67e682fd1f85113e26d8ffc889b0214022801a87370e6c3888dba88530e7c4998a1522621a2c03244238caa44c4337807488431cd424243fb8c9a49e21f2c06b22cd0f66337865700c90dbe39a919686d316bc27485d6863b0e547894315a36646aa17bc13f028602b2171c0491192106c166c62f0f190b2633880890901006e00d884684ff006c385427d8036348a13ac01b1d45098e00d899a8217006c085425d8036371a12bc01b07c908fe00d884c843b006c4514209803609f20fdc01b043907de00d8c0c83bf006c69a41c5803609fa0d5c01b047d04ce00d81f6825f006c41741238036452a08fc01b023d035e00d8c3e80ff006c8fc407b8036479a03ac01b025d019600d8608805f006c017405ba2ca17dc2404039807210fc09940518b8a1ccc3ce403d867a462a01bcde311ad00d60cb8037006a117422291571aa500d601b8065006a003c1b9837506c20dbc0cb820900b601d4028845d1a7e359c2288d4f0c5e4e5c01e88d105d634dc6af8d2f04aa0b241178b5c80eb11746a5405b88ba350a028c00f06de0d8437882ed06d2117469f82cb088a01446a99175063a34ec17d8b8280b312948584057a20e1e4202ac0550d061a045f3405599221a145f7403780ae00d4032800f06c215fc3b7836f0b1a00dc6a58d3f030e1d4c6b582ed1ace0b2c02886531dfe19a46af86250a46353c28781df192d01466b58d4b06d20dbc02d8d42806f)) (q (ReplayFast.packedGroup 6 0x116a269c6810f1501de2d7914e800b06c43d6899107da0fac002895b271e26c4341878b0b4e168c3274005836226441f683eb000a192c47a85850b9a4e3c6df890111d21a0c14d860919e6246c48b800b816246d2002c1b1075626441c087670872171c1f3800b000a0fb41f483eb0d4e36fc47488ed11e2433430486030f9e1f4c435856f0b2e134c44784eb017e1f842e980db01aa01dc2c28293079e0ca40c586d90c7a252c20188c5016611c425c8f6a8db302c408a89fc8c9f24b44ad8a0d0c9e287231ec3ed07d6253c2d186090f1623a43408dbf1296256c3d6863c8daf16ac2d3894a8d331a048b0464b8362192c47a467d8772190e42586428cbb19744a582db13a51976272922b080648042c18c0f1281193e08a922b0b0636aa325c5b309d6174a31bc0c307d20fac43e84cd08ab13542ec4449871e47aa21fc449210610fc84c444988aa112483c460795f62d5440f8b408c070fac1f688488bfb01ac87845f58b621e322f0c10504e912962528c0a8a230df48bb44bb8a7614dc7e844b784360232051c02f024a04ac0518e7284df012c137449f878a0a848874463a78a225c0b990c2889b1eb419b443b8cc2136c6df86a711c903f635390b881f73f4429b8fda81f303ec07c8a3b01fe2ac207cc0f901fa2cd207dcb13151603ec64241dd9a720772214c6290ce2019200cc01910150d4600c8350884700643de43d98032113217bc01905ed0f5e00c83d887a7006421442eb803212ea165c019084509fe00c846284eb006421d40ad803202b200dc0190035097600c827e84af006413a410b8032042a11fc01904b9087600c8256840b006432e41df803208fa0e9c0190439074600c81de835700640d5412f803204ba091c0190245047e00c811e81af006406b4075803201d2032c01900c900be00c802e839f0f141e18204839b16bc2e98585085602c49f684c0837b02c406fc4e701b900ae2d9922e803300ac00c8971036a20fc47d40198032073c3c080de8057006440b86d9039e02bc00c81d1039a4acc0e740278732097a00cc0270c0617f400c82a30d6e0a942fa895d12c61aac28886991026263a013c6030bfa006415186b7054a17d41eb83d30a221a644c7895d12c61a0c35580091e0a43fa00cc01912e1008634180208033006441f88168043137c2ce90ce803306d40de81d30ee2180c2fe801903a2008401580270c9e06342d982cb0b260e6413188e704be0f1406880cb122a1adc385890283a73b0c49141bd852620bc0e981bd075a0bac33e84b711fe1784303849f0d0a18dc44b89148bc319f447f82930e760b2c31b839904be1d7225bc1bd105e36fc47887d31bfa1a9c175867d075a0a4c30185f50382181c39d82cb0d323b2c1cc83cf04be05dc3918f8485d7193c0dec1d3105e0a4c48586a7280623a447690cd116a12dc4f084df0dae06f433d880f133e1a0c34289e513a20e842df87e501620baa25bc73b0596279425b85e1127d12de0e881cd071a4584440886b0cf6267c25b89d08bc319f41cc899f04be207c4e841d3905e1784a0188e90c96074c4f0464b905e17841dc82931df6127c33e899f0d061a144f2889713a1074e39d82cb131e0d24645893f071a074a2f0c64b107e1782325c83f0372181e33e882f1bfa0a4c30185fd0bea181c4d586a70c96225c67c8a028c97180c2fa86990f76192c85c482f93d620ec41f882e8cfb19f4407483f8596322c327483b93d606d4495482f837228a2135c0c3041e09aa1cdc349073520661b385890f45205e4b881b91311203e0e881cd015e203a40ac2ab0f89204e34190b8901f0e7412a480b84ba16e408f90d0900f223485e427d8f664b720f0c1e104f90c6618c831706ed1fbe3d3869c8fd317fc34d47e78d0e36da3f2c3a11fd91f5e31186210f091ef60c780d71b8115ae07781988a93169c340856b0efd0fd61fa81af036a2b6a1a8c3c1042a0a1c0fe876f073e152406b818f06a115261cf876f078208546e091910a911a362e287330f4e0f143d0423f867a08fa324c43111ed092600782488b771ebc2dd42e1888e0b82251c2970fad10861a1864888330cf420c41f786ca07da17cc06b0f790b263d68420858f128c16442658d1a2282117c383058d0896117822483e3099417c41c7838e07c232ec65d1b691f761c18e36847f0f0411f47d9871a37323ebc38b1991077e19e81de85ab003c16a47cd869238fa3e3c3411bbd07de1b981f68ddf0ae437747bf8f4e37d2147c3bf0f5e0a3a3d4c59d1f4a167c573940b0f3b06e45d545539a62130c2a9479b87563c0a211c7a90845037e1c880de8f230f141bb402d873a00b206fc6030bea07440e680de8f0314443c089708f070aac718478183721e02288c7b5072a144449781b30f031cec4c445118c0617d4288476d8e2243ba175d00705d51d764958cf312291d2628091208e770384165470b81861aac26d8fa88dfb0d0c6e9467d8c0617d49e280bb0d2d15166d28c4c85e3083c35592151101074e2d581d3039a1fcc866877d22c21bc433d82f105da03bc1cb8199011e130437e886b134913062748662896f02cc1cb825486031a842d6926e85fb0aac6fd42fb8b7e1302175c019005619f20e7c1cf096e0ef44ae829712c5073e25b83bb0a8a0d640e981cd068e0bb417582fd0e16073c17d874707c5) (q (ReplayFast.packedGroup 6 0x6e44a081c18f564d8a005c1c10ed2002c22a83d7142e1664301887d07ce281ca05863687cf1364353880a87af002c1eb88fd0aca26021ebc00b07ae20e488c83e9107e17843da834b280a0f9a1f4c3d7223220e42f0814503120d2c4b943d787ae0706005845503820fa450e85650ac6155c49689f9144610b41f381b90cf910b621685699072178488c43e988aa002c0e0856907d208763d380512186195c10e43e983720fa441f421d87421e9c028821d0cde0baa2b4c7a707cd0fa6321884087cf430c1f383e92232232483c41c19456285c2ab81b91025002e22a800b038228ac2b4892905b618da2b4c55f036a204a0e0c3a10f7e38b44f683530381002e28184550ade38b42b483d7001515a62af8569074246c43878e2d0b72446441d882f1b2a1b6241dcfeb263a27ca40bc40309ce478425846d98db20f5c4e9456f902e0b6c1eb89e688ab15bc41d8454908321042b2855f143a0a3c5084841925a246c14785571241117e19584a088ab11541c983e707d2172c0db892d051e1ebc49093670aba065c484815102763f7c7f0845f1fc511560db8454907715bc2ce876707da0fac9f488410b3a20ec16d81a3022a0de43be86f1198606e44e989dd10ae15744e6483b908206e441d4517910a145a41dc643107616743b383ed07d60a3c4eb89d301764bd44d089b911220e2c37a88d70ef920ee3218a0d13da16f405b9129254a0294082834b0f034fbc0174643907e183c5118557143915be41d8847109a214c2ab855f0b3a172c2b783d70c8515be2b787808c87275c4e9914d0c862682429c55f0b3a245c2e5856e909b211c2ab855f281602c40dc89d710622432423c8411402502c0dc89dc9083172c420483f93ba155c4eb483b907616743b383ed07d620fc0d18cc306f21bc49f4877c907f20ec41f859d0b96211c42682b382260acc2858183028a09d2426c59d0ece0fb41f5889111ae0b4c0dc89b8908f1d9c1f683eb2816211444883e707d621c446b82d327a226f2422c3451fe120fe2ce876707ce0fb41f585cb0372275c448887128164f444fe483b836e20ea321c6870c8520ee41f883b122e21062ce856f8ece0f9c1f5856f07da0fac448483f9076136448b483ba8161152417c3d713b9205e0db8928800b00144c5481394420a3c4f3480b87d20fac265467d8f6a1e9c4f641c1838224b232ec3e907d6137c26544cd87d20fac266463d827e050c13a46378372279a22ac1b912190f5e26f865c85f70e842df82e305f601340af841b0c561f92002c0050c7a0f5c33e8a23186a28848d686a308aa18dc1f683e907d6182443e84ca800b18dc002864b8ab2065a22ac3d70f7211521ebc6370c7a0f5c4ee80050ab2273231bc63707ae19f44f685d113ad18de33e880b0c96204c4ad8817125a1ee4716857314561d9c2d586030c6e0a8c4db4817800a27e431e85611445204e2e1927a8c9719f450e8c35142e1d9c3d885c3240213542ea85af0c9627f2405c67d1016204c6568a1c90271ee416d8005090a24b42b089f8901719f431e8cad144519f633e83d7000a202c4e6467d8f72176426a83e907d619f2405c3e907d6137433e478193fa0b6c48b463d8b8218f42d985d50f72170431e85b30ba613542ea861307ae274c9c789a10d0a190c3d989e68c870f9c1f585a7279a207a31ec5c10c26190c1eb800507ce0fb41f58781101627344e989ed09c215dc4f387670c79202e2e086130f020a3c506895b1016203c515480b800a202c4fc47818b82184c3c0480f8b621edc2ea47818c8600143c046438b2e190c2ea47818d4e1da41f483eb0c0621f426586d789ba065a321c3d70c861edc4a085a913a5190e36b89570b52281a207c123005e103c29243d787ae001440b86430b6620cc3c081971026073605b81cc8c87190c3d6880f0bb1204e4098a0c8c871e042ec87b3000a20ec3218813128d190e1d6882f0b56190a41dc1b112b5205e0da8816901f13a4407482f902627da40bc3d7122e13a42d7800512264f2c26e865d1259204e26e865c8f030f5c26a84e90cba2832385c0350b2919761f483eb0e1511ae21791670bda004c20b43d78756197426d878107ae28ac2f2881287af204c1d08817000a0f9c1f487b3093246f438190c308d618a483c83d7105e0cdc0289358905f16cc50e855924c2288a40bc005032d1e061f383eb0f01204e241880e8cbb0fa41f584db0cba4f02321c76907da0fac321480b8d02202a407c80f102606c44ab86d90aee256a409c1b112950b2e1e282ca901f1b5c1c0800507ce0fac0d88947129621ac34084e12799202e1f383eb09c209da3f0c86b1c42235a3dec2990702136c3558ffc8f030e042d3868127a51d7626d93448e7713ac91c435185420d42391c7b708b5001622d87b300091c2e32e8dbe8db30fa41f584db0cfb500c32ec6a726ad002e48689d706a62502002c45b000a002c3dc81b513cd002e3dc80050f5a06d40d7894113da16cc275938f0ba626842c2865d07da0fac8668609103e275c00589d28cbb23a4a0144e58b66174a002c991000a19f427292011322001433e80770b86120c3b383ed07d624344f683b9278223a4304860313ae16ac32e467d8ece0fb41f584eb24721b744e989ed0b4e19f2327c60910f9192e1f383ed07d6169c31ec8910adf21c49e84005800a) (ReplayFast.packedGroup 6 0x3c203dc0310722180c9c48a3500f60e1c47a483790a220da48cc39d015e0a8487e8697122f0e7410a80af0a59092610a802c81470f040c6839d042a02bc15081d1005a09240cf800f0096031c24d80a2922b0314063802e84930f040c6839d042a02bc150824907bd09fe19e827e92270a8c10a890292230e4c8f191ff04e90a7e057829e91eb02fc3ea47bf8f7e0a3c47a48f78d5623da487c20f0d520a5c485c0c319ed23d60db8a5511ea242c0db8a84921723d40db81b31466242c88c93c5011e2984486c6850e33500c97b8718921723d40db8a83121650ac530490b836e23d454181b314663aec53e86118d02138c3b4859b08ea500c4748873219a184247ac1b70c6e138c8a988f5278a29cc484c297231123d60db863709c62b4448488f514e524260db863715a2454c75d8ac50d02138c2cd80c3117e21f443990cd27be143c8e548f58d5623d235ac4e30d69241e0d98a46920b0d94481c393015e00b467782ce9203083c93548ff872223f6152938891f7023c8f146598cb2047247cd11301a5230e340868514e12306340868517f507ce1b181f2917f466c30f43f38f560fca40bc37d07023072408c8c3118112362da8816880f005c203426b852e09aa101c48d04051cbe367881083571e9c0d542d7872e0b5a224c3bb089113361bd88be85ab1cbc26642b9871e0ae214fd1a3042a0ef414f8dc107220b52178c29705e108963b3822483e31da40f843158b5a0c5213fc39704fd1efe26f87be89b313645524611a7be18448e54121815e0482304c21704321202284ca330d322a0a248d1cb0922142430447bf83721efa2f9c37d0be523d61c582971ff91efe3df82f3036e23d247bc297004123d67638a79155a030c55284750d021aac30f887d10e64334248881f2396299c2878ebb154d22c61c68e8c8f7f1efc0db88f48f7f1dbc3d385c500a20bcc2df911910722ff418388b10f7d23d65528a790c6e2aba479c6811861087e23f821e85bb0b7445f922891d71d3c2a848a78e9e153a246cf27086e0c442a8424da1f61234127415b82b63f7203fc07f04990b5616a824c8f0f18846e7473f8af2497235bd28b0d6d1a262e286888ddf085c04646b7914e1ada27dc4fb0ddd1bce129852d0d2d1bbe39f86ee8ddb195c37946eb86ee1bb4375854e887f1e1c21f875e91cf4d6c2a548e18bda4ba246ac5f90cd1232e0b58f36918f40fc40890a30d8e429a408c6c30d9a429224dc18f10210ffe8628250861716742cd8aba857b49441ff407b877a0e4424d830b057a44348858d9900f50af61de82151b0a126c00f82bc918b11bc23480b9083519963a6846c8c5b1994237452d84a618b4126414b83fa052c29646ed8b1a1bb41bb48c39e4e194c08e92ae9183447c3a686531cce154245fc387070a2cba228c45d08a23d92445c67904b91c7638e888a917b13dc2a5806f24a522ee2cf8599165122e62a7854b028a3fe245bc8f904a122c60c78d76915b01340c148a9809a04b21f3c39f0e1a0f9a453c21904a51e463b882150f21228e38f876091431a0470e489f8bda106a44ec6670835019e03391508ceb19d444dc08b090122562f787a101ef03dc3d14421a292455c210488f8af64cc216bc36b05ad1cb63968aa106562a5a332c6650cce0192396c32f066231ca345cdc92666148a21fc72d0d1510f621f843c911710348ed4889a2ae03d4887485f828a217a442ccd3199a0b4c63b486f8e96129a436c3450df61c4401482ef0486401214ec4f70b6a0a72434c7670d020b4c432c8d711be21d4282c4750a0a1242431c02f1a4a1d3c3c0485f828200ba31bc3b5018618da42ec141020a061210ec733043a15423f4c24d04a2188485f42fd865a0bf20edc1db09161f942f887e890b7007c009812a82b7056c7db48599596159468b48578d4e4d12429c39f1be906ae50a81aa909b06ac8b647318f4e28541e9893303a61cc48b6472b8e56074a3dfc3a11afa1efc095484b8d56486a345c6910d160192423c6ab0c3d0af688682bc908317c490e47658ebe061c3b2483f82be11c241dc5a30b4e341205ac39d016920be1a591a29027488446947c9a20e0b4a2f5c7c90bd5202e340868318311fae2d18e1c838f1a8c6764005800a071a008c005002117ae00285ea8f9300143e4478d800a231a39bc38b116d1b6685b87c323c908be8668767045e4732010c38b00410fbe1c9939485730efc3d79422849343f412683ef05720922343c88121d6144233ec3ad038118c61df86308cdf1ebc9cf45218dea148232ec687103e45ec38c4643877a0c7231bc6ad09b24d2a18bc7b92521054e18b80e900da054a301c29f0b930d1c7cf456f87020a647fe440784ea396a005c4071569001600581b30009133615c885c88ab1cdc3af442d8e6e1cb403243ed85460e449c443eb8806139c23843e98fd650021f3c6910f190f5e35583b518a5069e1ce80af034d002e0058004838338a4288400b8b92002c26f83d70cba21f41f3895b038224e41f481b912810fa600583bf07da0fac1da80c310921d9c1aa89571f1a1eac1ca94328383002c1eb865d10fa0f9c4ad83ed07d606e44a088490ece07044ab43e78ed2180a1ebc00b0d461a9c355895b127206e44a083d712ae1d9c26f800b07da0fac424884b10fa2384266809b017e126c49a43d78016)))) (q (q (ReplayFast.packedGroup 6 0x4a4428440fd8b82141c46180fd077a0a8c3dc86dd24f609049308309032e152429f859725e103f6283869d0f1e1ae43dc80fc887b0e341c58a30862f06540728a5b087a4e3c30b8a47157a141c568866b10fa0c5c54280c3117d19ae86686988a0f1704407443d887a0a3c55e443d8b82141c21e83bd05461ee493d828f04820c24494443d851e10f2283c921186a10f62838a72832b039452d8195087a0a949c783910f721b7447f92910cd6065a284c50914a919ae3dc83e1074a176435384d514b219ac53d8743153119ae23a84d70f9e23b43cb892b125a16a429e45098d4e0ee462688e9219a24d4284464f8d52239229fc387071a28d221ec19501ca10f452d40fd918603f221ec6dd032e29543dc843d0d3a230c29f929306f229742b5c5a725e114fe461878f0d7203f221ec7b90dba12ac716817324f2302c217843c832b039452d81950c2e297a0cac0e514b61b740cb819515722af4534841f186a170c29f8cad05721a7455d927b26b228f454681290d062adc07f8fb8832b297c36e8197186a46b42e1853f195a0ae434e86a324f64d6409485490ece169c90084d5118615ac0ca872d0cd6193c536472d957e147490784d68cd7169c3b3943d1522193e2788644832b02540ca8a6d083e3ee22b5ca41147e135c27884750c9d15265228a7115862a5426d88c32309141e26d8909150907a66a6881e81cb296c0f480e486a311d4353875c869f0e042a441e9a71e07a41a78aa51472169c340838d06a24bc4557435183d24e3c1a78a39071a2a9434085a70ece170c3d691ab154e11d426d923909d6065c1fc93df10e221d444888df0a0e4f821a7c1e9271e19ac1c0938f10d6235c864834f036236fc523434fa71e170c3d691ab0d02169c0d88a3f08ea1ef41a7878b182613c452041e983d22a945568577155e0ee42d8938f147211d426d86a7268a02fc0d480c314f20d443d980e124c2214c544812902a22a9c07f8fb083d34e3c0f4856b0cd706c451e456b8aee16c49c787b324c2214c0d88a47148228fc3b484751b7e1684723434f836228ca0f4c1b1148903960728a54838f1aa431940e594b603942d387771186071c53381e9126628e20f4ca670b66207c46b90c9280620cc55741c781ca296c0f4834f0b4e228446b90c9070206c45198a310536136c6df8ffd038e291a1a7c0e50b4e228446b90c914b636fc2d98777118607a41a7883314e50d3e2d388a111be21d41c0829b069e13542758ffd032e1a8c2b58ced14bd15ae54285c30f5a4f7c8d5891a869f16cc9e58a5e83d307a42d3877711861aa41a7866b14cd0d3e1c08e9083d3169c3bb88c30f7a299c557838b1276208c51c40e594b624f40f48aa514d229ec55d829b0ede06c451e818d0742446441c808f01de1ecc0708499237a430c2318a8d1c221bc438687030cf603941a781fb06560f0454c41e994b61cb40f48aad14e2230c165c29b19e507a652d85b10e5a1da449e894314ce29e4342847509b61ecc07082cb24c22a2451c8aa9070616a404a81e92732125c55384ef10f21c3c3fc856b0a4d250e2d8872d0ed206c44a18a310742446404787b3093249848988a6b14da19ec2d084f108ea136c9cc49439a061cb649e872d0d3a2b4454188c30f5a0b246098151153e2b2409d8fe88e5b1cb42bb8aae8e5b1cb42bb8a728e5b06c43968577148d1cb6342829b0ede06341d091191072023c0778577150a1ecc0708499237a118c54b8e110de21c3438180e5069e07ec1e0872c927b250c49e8a691576083c2bb890b157924f64a0893c92870a6414b8a6692830edc354893588ea136c49a493f841e242e356890a927b24f44978a72927b15dc5568a710362291449dc5b32796135448444d788ea135c2f3493982a23f3a0f4d1d709e207a249ac0c3268924ce04a89318a3a21d446f916090a31ebc1844823812a500441188510a3924be26d8908847b1eac11e492d94ee1c9453f492b946e1c94520492994e62b4454b8a47287a2b12493c5ad0a4d249606b82508fc31f842174923854243f2490c7b726c5246e1fc8a7c85971ecc2d883a109320b2c553911924c22abc2d0808f155211d426d87692735244e262825491fb41ec2298f7a91631a442fa4815a3ba036a3f0c3e50f7d10b621685508c2b0b9430a47bf8cae455c145465188e219442344719870e2052380c18d073a1e42346c7ad18251846399844c8bf70e043f045eb9162500a213cb430d062bd2212c425084e17aa25acc51188108f61df870104790c261c9929283e746542478659083100a60f98028847b0e4c1df818d0ee21eac861883922324d8c33b8463251608f425a8377061250b226cc39127290f761c882a50f5e0f72265c39327110c761ca850c853f0a7c489427f872623f20e8c1d106ea09fa179c07b036e295203dc7bf00f61a343df807b0b8a06e40db859b063a0bcc26c8aad0ece11d44fa87330d461abc48c8a670136235c43d88910bf6132a18ec28f00f706e40db807b063a0bcc55793c52232299c342808f0e310c763df83bd00f60a8c18e407b837206dc03d82f3155e2ab448d8aad1d761844553491ba856299a03dc7bf077a06dc151807b090e0d1c489891b14ba44dc48fd373103d246e5398a7114c6241e1c388f5a6e621aa03dc2a30366171c4838a450772138c340807b2856) (q (ReplayFast.packedGroup 6 0x17c3b68bc68f1b0d0c190835b04bd1d7605d805e8c8f0a4c1d58e630942055402f8609978e10ac3048a5a85871d9c32382c30eb91db62158a5a8ebb368c119469587063a42117c22f10a9114600b801302ad05560aa82a505462dac5df892f16f9112e225845111f9112e225845708b23d9a222cf7b088a3dba321c04d082d058e0b18ba882ab0554304c1b51751141e037814e83db07b461d871e86df05e47bf4317802a49ca0ecc5ed085d032606481d90502141a135c26b175107660648507054a190c0648507278a0a940ec8df702b218c4744875d035e2c8c5a086a9026a030c30f915d1ca50496009812484cf302c489425b8c12165212ac143027e035a0ecc0c90f1a02cc34a90ef04b61d5452d81d90f2e09420ecc36f0f1a296c064839f01661a54491878f0d7243bc12d87530f6a1d543b682551cc61e5c35390631f3241847fa8f5f08ba076212ac29301924f14877825b0e8e1ed43aa839f01661a54491879704aa0c5c3538266862f0c5c6234267876e314486b82668f2f49940c5478d8192039437d81548edf17b4885896887e701b40c4436f87e60dbc0648acf19ce1bee15282ee87e70dbc0648777227a096c1f981548cef0a943bc436f8cee064c1e480c90df6096c3d3836e8df70f240aa46778792032433b8b570f4e096c0aa4677a78a03221b7c36f19cd0e6e889839a8c7b1efc8b2439b817a048c69340ed856e04240764357836a31f214ac29516f9058e1988b8e8193141c064863d0192141c1cd80c90a0e0d2c064850705de141c33b80c9072a058c2868727074a2dac5be8df30ed20a4c1078b8f02ee030c1c1835682ef2e3c1558b9a82c7141c33b8bd2819303242838029868e0e5437d8711005105860b0817702c63d0a0b0cf5f02c23f62064c5070192502c10ec21d14b51d760d78b0a8193141ca0480c8843b06bc57240c996d6296c0d7821d15ca37cc3b78a5b0a0e20e488c8bfd013a38b43da920b10b63abc3ae80c9026a3e8c3c5c0c316f91dbe18e85068ebb30f44978cb4843b296c283823d035e2c2c10e8b408e5b083c14b8cf7017e1f043968de68e632ad403784688e5b135482e46e786864a7a371c34303110e261c48c548d4b0a5ca1745078a0e2ea2335cbb505210e6e3da86fb06c60e6a31ec2a305dd18e61e482d88c2f139c06a460189ba1802283c5070c0f0f2402f454981861aac27f9415243514462fb86b11099141e0da83a10792097c0aa44c989c2132222ac87f09ad0dae1b1813386d60ad409942cb854208543244231867608c20aacbbf02aa0b2c22a8ce501ca23d41c3838d071631f45968431180911560aa82cb01ca144422a8aa30a0e33ca288c15505962f441c08e9116f9142634092f085970b2c5d444a7813e217c0c443c38d4e1512165c15501ca0b2c9e291c485970b2c28383ad164a129c73183c28a0f0a6c5b543c39c5214441e183ce894f4464175c34305d5125e155832b1c610b2e0d882ca87d302fc1a843c386f62fb2175c63d03110b7e1cf82ea85970b7c1658afa84131aa414c905283c7211c8ac8df882ab05545d441c5873e085412790fd078a1dc466081e3038a1ac435782090b0209720c2c831022a18f40c242d58f4e0b520aac0e502aa0fa41e1868117a1099e106826720110f0e1e1849705420854324836e892f34843de8c6a87870f0c22ac2150542192402f43c3875609ac5e883810b4e4f940d883c31cc610c457243c386520e0413584550e6a21ac46f88b50bba0e740578579033e0f0c3518ffd0daa13542708661032e20fc3b043c38786381222ac7bd16150fa61f48bd2887f41441e6906887d32dac1d580e502aa2a8c1be83e9087e06c422a88550a22398c5e885a71c3a237c43a851d011e142c572445590e643344358607193a142c874847509b6023c2cb8496887f0df415f8e630a222154866886b17a10fa614d837d01ca0554551869d0e6a00340d88bd10b4e387446b88df10ea22d41f44231856208c21f4c5a70ece2b944c3847509b64f7c28e88911ffa1b6c89c808f0dc618e4352878d10622b745e3421d925e2bea0aac21d02aa4f141b7c1b116ad0bae22a843e83570d24870415582aa0f143d381aa82ab4f14072815505d60c5e0d88b0a85d70a6446787a710a606c45a48b230b4211d426d86ab0186211c7c688830f9e0d544018893035a13fc27781310fa22d3a0aac7a7073e1cd48ca815522624b8c1b742d18186211a10ec0e5043a2f4c3d382d5078a017c0c685bf107243a41d08463094e0bac0828506843b136c23a821d18d630bc1be868505a22d5c2d4809507d2125a168c68522320d4c0478d1b28021684404421d8362136c23a82d115f62f741a983ab0d560a640618c21108e3e342d088830f9e0d544018893035a13c4098821d184d0b461be86850f4e24bc58585bf223220e48748353062e129c04780ef186e317c61e8e2b0de2168415582d1106e1472283c6e71b31041e0838117005d0c5e23190c3251646520d5c7310af2328c3d086af03550b566bd8735232a0d0c2c185790d621abc16a80650e1a2f943c2426b85322df20cacc05012a2cb207ec13b0d3a3fa2072c317032a039452d80fd0a0e09ac534938f0a1109ae2838abb280623b441488e9219a09ac4408a7b147a1ee418440fd862e296c0ca80e501fa4e3c28385098f72) (ReplayFast.packedGroup 6 0x6444234871a8062d4a1ebc29707ad21b69e08b1c909b0d0c73d83c106ae00ba423c5b50b2a11f40b14713822a16e491685250e26431a332d1a70cc9211647b8c008b3f167c63146b58f76481a32ecd0b18ca1ad4614459f984a23dc68e402198560a5c0104171853205c2014c3e90b3e16642cd8029108a009c01485c70e120afc1b6838f0cb921160db8a3d0b262ada014c1b90aa60fa42cb90e91dee00a445d483f81363382404c4512226457c05e47e5822e062a3c6d2d922aa11b232ec34718210b9617289ca87d306cc0db81b9108a0fa451c80270b2620221f4c489037206cc422855316520d2432e8563032e0fa43f2884687d306e40d98845107e0afc3c683e8908b0ae432ec1b9108a213401385930cba20261798f0c8cbb21342c98845004e20fc0dc886d04620acc32e8c01199a336c65381e919ad1976426883f108a0acc285808f004e06e486988090aae1974667486d8b2606e466e82b310b3155c671484d837206cc42285c705b220fc597838b28522cc2422c2bf071e0d1c42c8845109921862ae8196909b0e3c15f8347109a2166608836c909b20fc0d982bf280e154c1f4884d15ee2d340e38b4a909b0afca03855700f5211e2ab8b2a8a930a5c2a4483f837206dc014883f004e2c942c982f31e162a9a41fc0291dc50ece1d98350906f202c614482391e6307a409cc011013155c60147e596c61ccc4fa8cb903a51e4602493c282671dc41e28cc1072e0a8405981331b821e42099c397042a0a84059821b07e2094c2968133005d1e562af88588e3b0ee41d88aa08437086c062847d01420232388c4e70c2b036c06e80c7015912a627391b48267031c099442da1821aca172c00f05d90b86340851c8397185417282e1039505768b192d482b7056c0ae441d9e362d1a0fbc88703ee0a2a202c0db0952034a0fbc287221a442c32b81f687e30a8410a839713310db603d81b3036e28bc29785c70b260fc2085c10b033d0b7e2f885ed0e89044e0db81b3148101ee03d836d0aca06dc0d9811314b210c45714113836e06cc0898029108a060657c88f716a1044e5368a41281624bc55c407b86da1594089848300f60d14147848300f602a40d9863715d1044e1b68565080a06cc147811315be0d14054411383660d1497a829d02260a943f281970ac62b82089d2f503660d140898aff18a223bc400840f02620622089d2f505be06cc48788f716b102a6089850b013a02a442f8180880b0db42b281b305e6502c0db8405147e13dc1478a4718a223bc40088ed10520ed435c80c302ce103c3ca824b02621074132871d08591016179940b051e06dc0d98a4718a223bc40088ed10520bcc1da86b90186059c20787950ac6092c098841d032e1014132842c85bf0d143da871105be00a23f2c18b09ce037c06d87cd87b20622287c20f052e204c04d43fd836e2ae21b6c8090aca20dc1b683fd0372208a1fec1b9199e1f346708ec709c610c428583fd0d02300c0478cd7041e0a5c1c584950a1e35ca1b6c1b910461c445928d7d0fca06dc3e68acb0cf60db455c4837901206e4013882383662caa404c80905e60acc7714809804e3b8a0e3c6830716071a3e8c0b304a11f360db8aa88acb2dc41f4c5650fa20e3c0d9880908620a9488183630f9a2c1c1f4855716110fa6404843103661f4415c8b0f0772208c58282b908622c3c15283490316045c25383e901a5208e404843103661f441c782a522060d8c3e68b070166037c89248098fa20ae40d988090b3a12245758b0f071650a2404c8090fa206cc58682db0566436a404c7d110da00a23e8c1b903662c041fe82b31886155c62247bf961a38b458347a1820e062a2b2c565036e29d22b2c7a1036e1efc17981b31466164c2b247bf836e06cca058a328f4306dc0dc8a7882e30a6c5754167852e212a0adc15b02e2059c7d8415d9e8a3d840ae8f348f1b2cbc47b8af0804330ac0108d1e8f17469c3b1455f8abe1db62ab8ac48acb1db42af856518b91db653e855714fd0db6271836c8d4b085c94340218d560082343c04501a508961c183b50449191e2e289f50e661ac445e80188c1304ec3928304881f0ed49d042f183ee0a220b1c5b5081d0556304816305460554a0582a501922b945e88b6b0f160ed4178460982c60a8c5be45bda51617b488b42c38586209a0b1c163175115561c387671c1d0d5e09f886085870e1c3b390cd0aa90b0620182c12369058e2de815502c606c405d8b1882c718242de80c9193a0e040aa8bed0d0606c458c82c3193e058c549842b192a168c97842c38b7a06c458c86090652055416183c51cc6058c39a8a930f1a39ec05b813f0f410b0e0aa85bd019232745f681b116321a0c1d58381052630dc1ab84af1526045464a85a30efe236416146098b7a05543048bed017616f40d88b188c130a4c2de83ab019232741c081550d061a1c9f28b190b4632542158357152516f606485bd17a10b0e061884a858311ec2598da90919089610786830ece0b0c16082250d4916f632385bd06f618243b68b6b17a6168ca14460980be0eac304476d8eda05522dec6470b791e5e35580c304d206b40f793808c8f1d740aa45bd8756191c39a82a702aa1e5c194816300be296c05885bd034202dc73d81050f4300bc0628db08f2f017c304c15505261284304476d82c6))) (q (ReplayFast.packedGroup 6 0x25045ac450980420ff4152866f0b3601ec28484df161a0e84587449180420ff426f807b06960a94337849115ce16741c38ae90d5218cc33d930f01662b7a130c6a90556376c30482611965124601083fd054a0d2c337807b0a12137c5868b0f160a16741c380b3261e089633d92f080f701ec01083fd0a120a94337856512822ba203dc50900420ff411282a50cde124405980df15ae218403d4509804220bc1fe44df80421bec1fe44918aca2c545908b450e8601ea1fec3fd09be06e401093c508620b2c8a685dd0b2e12442bc857b0a121434010914d0a0a25041688ce91106200c207813121aa1ccc447450d89c631244348c428a1322146208ccd11ae155c3fd90c9199e314466a87330a9e04c4207449198ee31fc63c85650d02138c23a82d110fa21cc86684908a0b37e446b887b05a1137e0dc8ada86d70e049f341c58ee20a841e282bf1982071448a867b0d220dac01890ec899318040cb44958ee2171427b863f028205140b1c84702c50ff62e3875d00410fc62d084c884cf42dc133421da2a608721d2c5a327b1028e16580a286db0a94481430b86f6212a17dc2f307f90bbe1d5887e846310c411842bf81560fc2124c393182108961c8867683db0a8448b41dd854209220e6c30b01c906062b28c3682130afc1b6407b857e01ea053c0a70d4902b630e81dc813b13a40e6402982623ef2010c1b30052027401082db15a500de234861b08e100a60d9809d06960084716803705b600a40c58189021202b434e818103da19bc3d7829305461a0c8348ad7044a2b520c0c021013a38b416d8ae6815b139c20182c108d201bc056403783660bbc01b8197013a19bc151828f00420b6c17d855d03010bee2ae8b0885df06cc0f6c037013a008416d802915ae0e0c57487a928522b9a0edc18900da210a0d1c1cb032d00de04e8e2d0043008401b802917d202740ed8c23070e068ca058c1707260d2c3078c11184a3a445ec41db804200dc0d981ed15ed00de01081a305de076c04e834b072630440f6940b006e166417d83a1870e142217dc63717bd00de60e803717ad0bbe01081a303da0274a0581db0c1e16646188c1f10461d9c29882d283db02741a583931822502c30787b521861c9c177867b074a0a4c5b78b5b16ca1aa48cf41db805202743078bf107260d2ca058c1117ce18dc2b241a3804206cc569409b870650a201fc7cd0315008604e81a30c1e00841a5940b03b63afc1c98c1103da0e0c17d859e8043155c0d1809d0696502c0ed8ebf0726304430783a1070600841dc803f0dce50a41c18b7f06661fd41558cb6807f068c0ed809d28163afc2ab860f07260d2c60883a100420e0c32e880b007e18ca010c383013a0d2ca0583931822183c24a87670136235c01086e7173e2e041d88900804302741c9834b1822183c0108c66892b344c4978c6c874300a402a85650742172c3e043a18aca23dc65042fb877250a468487f518c107b60148055191a32642b284e30f81076e04e834b28160bbc41c911905f617840688189028a01bc23490428347068c0ed809d051e07b40d98ae928562b9a0f6c09d0dce0a3c1a58395182206cc1c18ae915b21ce456a41a383b6027401483a1092a06cc1a584df0136235c0d190c9280607b45a644df8696155c16988d70346432443881ed8f5e1cd49cf91950ebe0a8c0f6449583662d2c2ab8b50874302741ca80290a1a068a0edc02903662b5a0dfc6a90e59068e1a5818b1d6e06240718156813b06e40d18ee309be06fc16a8c0117fe0274603802917c60b4c46f887511ae1d9c2cd868109c614120dfc1a30372027460384df17fe166c0148be31dc61a046fc88df10ea204c08a852b243102760d181b91dc60d4c41c8bfd22323004082809d0bc2158c0cb85111025068e77181a305aa06e42df81bf174a1a1440f88df10ea235c3b384e30b3614120dfc1db0f39068e0ed84df0d3a3b8c2df81b9074204540d1921906f22e9c342808f09c615740cb818b03062eac24a850f07ee14a43c687550eae40847c48fbf037e42ca1d0c1b90b7e076c342859b0742335c670883f0ece14c62718864874306e42df81db0d0a137c34e859b0aae336c3b3881f09c6235c46f855d10ea065c23a93df11220fdc29a85330a620e847f4800d234e427a1d0c475112214cc006874f0cca06220edcee3223220e45fe8353037202742f081db10be06241d088ba83b73b8c88c808f09be0d4c01485bf0372243438181db0f0224bc6224781925e155c621470390b233722dfc4df03722e8a288c781074320e40828bfd1a4a218c43742d5822a1c6c90c8049013a217c0c141db8b7e1e9c1d087890e1a1c0c3b8818d05aa0f1428881fb03b620e2425c3a722dd21163418d12830b0d0c0c244df9dc602dc2578105016210ac0dc84df1802225c603889301aa245442244df917e3b8c44b842b0372097c1ac835b0052230c05f84df108b3b8c21581b9108a158c450819689bf31fc624829709be0ed410786ab109643547c688271dce15d470982ab1955230e45f81b91dc6225c058842b0c2e065c4618563108b211462148c38ac6336a45fc1b91dc612bc08280b7016210ac48a86171177065c2b18ba491433b8c05b84af020a245405882a701bd224e273912490ff0ee41da8c4a90f3062409fc0e3025903b609f80ec908f) (q (ReplayFast.packedGroup 6 0x346a369c021184d1a960108cde8d3f0084555469380423392348c02119a119de0108bec8ccb0084647465d80422a4a31fc021192918de0108c7c8c63008464e461d8042327a0e1c0210385186e0108ac68c2b008454e460f80422b3a304c021148518060108acc8bcf00845fc45cb804230b22e3c021183516fe0108c048b3f0084610459d8042296a2cdc021179516660108b8e8ae300845be456580422daa2b1c02117a1157e0108b2c8abb00845ab455780422d022a5c021163115260108b488a7f00845e9453580422f1a299c021177d14c60108c568a57008458545298042311a290c02119cd145e0108d108a230084690450f804231aa286c021185d142601081af01c9141696a846e89c706d45d544df842a382c87e441f883e137484844d78e8234aa03bc5c100ed134e3108fee8967333c670890718f5125e3b9877500c90ff63d683fd09190e862d883a0891b0f1417343fd8e5633b2115c359261908a614986f9045208ac7c8433588ea0cd430f437d80421a7407080c8858700840e08c7d165a311c1be83fd0042301410783b5019233942d580c3052e1a0c161816687fb00846238cdf02aa030c2468ca909fe1ffc3e786ab05a2180466883fd198d12360108c4701860ed40648ce502aa31f439a83430d56078c66880b301be331c3008883100620b4135879688f713847fe437d804207046238cdf165a032467285ab18fa0e1467386a918a23a440e388e911da334460290cd0f9e02cc87182d30de233642468cc70186180214fc02115c9070630381b3836205c43d688330b5a176427585af0366070459f41b382e215dc41985ad0f5a1764275859715c22b8c23a84f109a6156459c417181da06cc2d887b30bb2175427484eb0b0605c40d8837d16a60a7c59d437d86fa340c59f437d9a0607065998559167906ce07681b115d211ec2748ae71b7e23a486683ad03820ca4353829b06fa1a0c9fd85450ef6137433086f1032e1d840d9818888f7340c56f44559fce459c75b818281db06c407643e78b564bc21bdc5ab01fe13c423d41718e1e42ec2db40ed95c603b43d985d909d213ac1bd817115fe2cec429829f8ab22d320b8c7b30bb213ac2748497053e2bd457981711b7d0a7e3d985d909d613a426a85b1073e0e841f391310bee19ec6df86a711da1f3c45a86d30cc20a7c59084d7163d0dee58e8b151626500c0b8c6a708a903b626f84e315ce05c4574849715a613a42d785d30b0a02cc25982a10982185406f801727d603b456c41718d722ba427485d90b5e174c2c183ab092e0dec575817115de1aa40618c51068623a447688ef219a20a43e7880105a618043cb8af7032e1d1c6c8437b816609942608ad90cf60deca0186a711d243343bd86f10d2619ec1a1812f0ec219842a2829915a9138e1d58aed163a2c6c43680b307021a9c47488ed098243343e7867b1c3a1dec2b885a30de22c5c2468b1309ba179a26fcae715be22bc46b90c91b7e2ba225ac06b25ad12ce2d7869e8953245406d44a180422fb461682d31841029608a8cc310621c6c3c880b703064a8c052885e892300845f68c2d0942308223ec021175111ee37a851688cb0e9c29043e983962e821e9c02117362f4c0f48bbe87431ecc1e942fb9a9a1df2179c021173506e6341868117fd06de2458e4e823f02cc2324109873a248a020cd8108f6380c95340218372008200cc7330b8a06343b884f71b02152c23d847d117a006408f86571de64bca010c041036e008452840418082502c08442c189ce0b0214fc343025e1d8a130d225210a0682125c25f0e1108f61d88548839b114409f41b3a34e11ba0d4d167022701ac06940fd8e2620c2020c02105e606dc52c8041096603f442881098042454a07ec1b3096601041df811300420bcc0db810903522a3454a8a350d020e4c3d793671d4e054407e8a86835306dc0108a55096600840898041039a0e4c1df82f3036e1ebc9b38ea72282054434e8a5d09c61a048558fe9019e06a47d741cd836606dc5198a450a0a28f2020c02105e606dc52c8113096606dc010823d07260734151830904924e243a78347053e1a741258a97150e0154020424b89660ca40db8021226e06dc3c18a4e839b08f401081b7021207345468a970aca0ee43fa8a631d76155c54741cd804206dc08981cd0966092c53d8abd15760e1c0e3826114d223fc54c424b847a044c25981b70042092c17d8ad1150a29cc2af88fb0a1d0bee01081b702260ee417d83871d2206dc52542fb95061fd4538424b847a044c0db80211d7612a43b6423d836600840db8113039a12cc5228a47147a08f41d08a350c060fa211ec109146614fc74841138966044c3d5823d004206dc0d993630c6228f451982a5125e092a089c4b3281212cc01082f3036e12d40898e2d05f6124426f871d0f2a1fd452444df8aae29f217dc021278a454a089c021036e12d438e82f314fe0bec0898acb278a1fd453644b5863a12ce01081b703722942254c2f31a2a0e1c0db84a90aae3a4453e44a9836e12462ab8ab6804306cc0104429816610a215ec2bd11aa1c7a214c4e70806123425484b30ca21c1421443fd8166037a1b6c799117101ee25a8cd480a31ccc45c805080430ff4010807b054a10c41a5848706ca0db203dc49100f6142428284df00420ff4152866f0a12) (ReplayFast.packedGroup 6 0x1ee0d582a500f62eaa0d5c213072e03dc00284eb116e03b415085b10aee1cf491786b903560b8c11c82450ca2222a0d5c73d09d6035401b83170836439c458407b842603dc00284eb271e03b415082a524720d243f2818900f648bc44981ab0562095467580370836198c33d8adb0a2a2eb203dc0f704260d240c48131031603bc00284eb24724e3c15082a50526165c2d78adb1126099c04780d5017e084403d90cb19a9099e56d838d03321fc43fc90c911c621ac03d42658d0224c2111c4eb01aa00dc18b85db0bda1894282421381ee001427585d9271e0a84152829324721ecc10985c10dfa48bc9fb812f044615bc1858dbf0a4d088e111826511da1f3c0d882d122690996628842884470c2c62888468427001407b84eb24724e3c15082a50382224c00282a501ee13ac9c781c124720a840978213000a0a9407b84eb0bb21ecc9c781c1175648e445b80ed0166198c89f867b07ee088c6408cdd16620dec16942238a2a2ca458885a3099a18ca109c005054a03dc27585d90f664e3c0e08bab24720a845958ce31ffe0e342d58633096619ec9fe4211871a113a100c529027b06c429540f7854a03da002c2a5000a03de0aa843100bd024e8b5935b003e004c0c48183069204b2008c62f0be9001615080ed032e4e3c14980050022138404980f7027a06c41d58b0d169611d416880c30b423e3443e83ad06aa21245ac84ef09e2170c3d6805115c504f62d880e10bbe070207bc38108f5024e35586a3000a0a849c780930d4e149a049c2a101da088c0cb85c30f5a113430880f7030e4d6410081ca80c31a9c3558c5a8023001415080ed04464e3c9364005854203b41118197271e0564152829309ba1e6c5d18ba515b625bc5b986ab08ea0b4458183f90b4a030c43e88831f1a21cc41683550426084424983f104d20cd4049867f00c213d427984f10022001409e422389d202cc33182e701aa0c5c9f5420184ce104c1ac8894834f0eac1da852881db03b40d3811b02aa045415082a527ee13a405982e70b820bfc06a840303822e9c1f28ba116e61aac20f40ed834e046c0aa85ad022a0a8415280ed03822e9c5d18adb16e611d426d85a90a7a20cc5d640ed834e03b40bf811b02aa504c2e084f7114d04be4618ba281db069c08d8155031204c42d6811505420a941498833025e135427480d1019e03b49f98bab175a1a9c100840f186631042668ffc81db088c15081a7023604540aa85ad026220cc08c829301da177c42f86ef08e60c3c20086a904c91006200856f83622c32200c1b108022c12187c30f0a4f06c4587430f88521aac187442983622d62187c56f03622d12132c0c3271a103a097c1a7023605542d682a110661ae40c48131022a0a9414992310ba617640e085830f662eac0d5825501aa02fc18784290cc60b9c132867b190e4e5c09787610cc20bbc3fe87ff219a22d48b086d50a4b1a9c598430f84020bbe17781ac84031ff440090cd11de01ec6fc8699162106ae15082a5046e035405988ce834f062c0d385ad069205520d3c1a7061e03440c581ab0dbe17642c18200861f069c15081ab09d6062c0c1923101aa0d0c11b41ab8356055201bc03701a9069e29281a7002e004c187818b03060d0c0ab91a50eaa504a12dc37104b514962d6830e834f069c187cf0702a9069e0c581a70b06149c292862f082e13a418741a7a7ee37fc783818301d61a8406880cf0b161bbc017814309ee17549fb81a705420a940e087ad119f2284461cbad12822dca45fcbad0e4a2e4245dd3f301910c2e47488f1219a1f4c457830b03622c52185c30b03622b6245bc57d2535228666a8c41199e1d0c6524893975a1aa45b946f3911e48ba173c5af1b8a4fda046c217013e023423f86f281ef170c1b28215043203dc173487f885e4d6432b844c90e3322c01380e490df1ecc6fa486d89ee13f4095486390c616fc434c2990ee521963b682970ee91bfe1c786fe8413414c43187730a1a08242df4863852e0a6c2944861a81e1c9a42cd09b0d9a425242bc2970ac9214e01086b904d6414a229d1e908a6111c81548519c32111c22e9034909747cc07248478f7a2f0a422cc0b116d210e3d691aa8c27184c07243ad875a215a3d0c3490f4120fe06485ca87e70fcc3e547378b46152231fc6310e6e18fa41cc7af0a7d20be15185708c5318a4176482385720552409c0210c65200e2f68d8c8feb1a0c3408bd6885b456c21647cd90461f063428844876714fc29983b305e505b67da816d1ea906063b1874105fa06023dac2fd0a690f4e2cd83d30ac91eae1e28215017602bc1ce84df12d11ea60e0834c84c711f414d856483c30e5c1bb826303c202ac3cc47a78d261e760d887468e5f238493c46d18e5e231c36486d1215d1e661ad8d508f2f0e049f245db8b86176c2e94021804237ca0bbc02102ed09ae010826a852b008414a415580420552064c0210191039601080e4832b00840ca422d804208b23cac02116f11e460108e628f1b008470a478980422a8a3c0c0211a791dd60108a6e8ee700845ee476d80422a023b1c02118d11d7e0108d0e8e8f00845aa4741804230f239cc02116451cb60108c708e57008465a4727804232a238fc02119791c760108cbe8e370084683471380422b02382c02119b11c0e0108c5e8df7008468c46f98042))))) (q (q (q (ReplayFast.packedGroup 6 0xa2a025c1cb01920f9c274938f073e0b3402580e110f20fb2166c18b0dd203920e5c0c903964f72073c0e701d612ea0e5c0c9073e21bc0e5404b800a012c249868683970d5406483e709d60e7c27482cd271e132c2e0819701c21d5c0e591671fce1154222cdbd088913363d980c8899703241aa85d68977060c22243278b1e162c2f18543064d0b1e16384810116034a06bc17902ca3d0a03fc0d700fd05f60be88ca82d705f40b544b381921edc1f14493800a02ac88e8316807f00fc06e447b8e460322225c44b0c310f9e41e80c882d705ac79e4011a49e004420b4051831601445698115287617942d9815910e230245f18c010102176493084eb0c96300a040c7b328061f245d54051831204c40c580ef00a213a490085d9247230243d9832f28060dfc5d580bf11d216ac06a87f325fd014602885770f6619042ec84eb032e016422683e680a3064c0c4818b01c602042e182c90f5a1cec4198843032e15ec02881571d6e32241f3cc010ab2300a040c189031611ec0cb83e70f721d940af808126b61e2a23dc6dd07cf2eac1bf81b907ce3022239c057232a1f1c32c85ba86630cc42ce446f8c2a0cac32e41ab88de06aa1fcc3f9032d08be341822e88bb13dc8bf40fd813a03f222cc5c30f620da2226c7b30ae60d2c25580331f5a00140b9870d0cd21f7a15fc41318160afa223d167003a007c3a444458dca0392216c5850ba90cc623e83310b310eb60d78b2a80b31ecc38785b7062a46fc02c85d8857f1c3413e41ab8356065a132c76708ea4fa42f441e18b5614ac2d185a70e0610ac298402986960a841df8391182215c429f80c300520cba0e2cc4f045504ce27583ac82071dc415f83c502660714660891507be1abc48c81e115ce04cc0e283c5057e1dc4660891507be1abc48c81e115be1d9c09981c5078a0afc3b88cc1122a0f7c3578919000a0e5c08181f703c2170c26f808f060e169c1a7868109b600c432284ef0b2a16b459484f10d1a2caa0f0c103057e1dc41e28cc1122a08540028287038a04cc1cb808d03c201b403883df035e036c07284eb032e093476981cb07f6093a081c2bf0ee20f146608915000a0714099839707be137c04786af123210b430187a702060994048442d857e1dc41e28cc1122a00140e28133072e0f7c26f808f0d5e24642ab87470b4e1a0428e887511be22bc301855e83c3108c0f04195832a1a42161c7270dfa0b0a214c381071616fa213c90522810bc61e281d305e10fb61f680e483ef1ee4213415d82ba07da114c17b0451109e151939f01e9107e0d78ad281eb107c02b86dd01ea176427480e5048248f43724241882e1054317831481eb0a8c1de83e106ba4a448be805701ea16bc27483690e7e4f2c401842d12d103d6151841f077a0f841ae805701ca03d43b7828f01f3054437240f587fa4a4415183bd048245f434e80e50dba107c1f0835d2282015c21386e502a236242e092610af6201c1449247221a03d40e5860d01f228b41878fba884f16b497091aa883f0ef415183e106ba09041f1914100ae04a42d694130dba1f8441985d909d21dbc32191bf08031d5c0d143f18d0a109a1f6c1290dd1015e151906700ad07ee24b81fa875b09a401f80da861719dc40f866480af0a8c26583ed075a0ea41858721053e159402b853e875b1cd4185405780ae22021d4c0c90ac50e560d7860086f74114360904686ab16c40644335a806297a185c34105460c2c608835d251202fc1e0835b064204c419782a307c61ee415183c1090e0874337853e865f432ca01430b85460c2c1f142298452367a185c2a30782121c608835b063e0c84141830b0f72087417b80d286171ee4185430f861e2db45e0430f8d061a045b2430b87820a8c6088391072a121c2b18565053e0a9429942cd8826302c16642ff90ce1752177c2ef1fa205a47ac42ef82d605f479d42e3865e0cc439642d78c6e1a4c38282fd0e4d06063b681810e050b463b487670a2108be1d4820f045e17ca104c7bb00421ae410442a58b56025413242a1800a4412134c4eb01b9099e7e981691eb506ae0d5845908ae11047b84245836a14a20d5c44508ba111c8464005835605541cb8005054a092c0728243836a11f211cc1af0d5606d458042378a12136c0da8b2684471a0445042138af64c9a108c1af15b506ae9c78005054a0fd207bc4bb20b103b6270819680f706d40d78b2680c306d407240378f4a1d3c3d14005806e084c1cb80f7000a13ac45b82a1054a48e41a486b9078e062c0c480e3044608442c080610472091406b88cd0cf201bc31640618542001407b803704260d240c482230422165c2c0857f0fca062c15284eb24720f1c03d81ab07020e5c076829301aa006c10b837705ae19ec8bc877f08e2237c33088b50daa1b6c26d8060844713ac2d780b30c2e48bc11b4037835601ec109839701ee001427582a1054a0cec1588189026209540a380d5044602fc01b86630cf6090c17686f1239a235c3fd82ee835701ec0d580f7271e06c4573403784260d2415080f7000a13ac06a831701da1bf4158803719d6106a108c213000a03dc27580ed054248bc1a487e50312084406a8037046e47d420d421181ee084c00284eb054a0d240c4818b01c60a842e982ff0b124f2c1cb88b70472091412a80d70cf20f1c03788cd0c59) (q (ReplayFast.packedGroup 6 0x124c21e868308b228cc54285ab0d4e1b5c86741df80c21b740cb40fba402018207bc0fb0a7203da0cac5c10b5a17548d287550599058e26192cf1a5244ca0aac82b10ee134209ec89d156901860aa813d00c208c4303816280c3058c154806082c700142b282a90192058c3af8bab125e20ba0b1c005055203243c48155027a058c2d1838b0efe237c41081df04620b9412c9401032a071c188851707121572172c155027a077c1188005055203243c481630b460e2c3bf88df10ea20bc348819503c5077e00282a901921e240b185a307161dfc46f88210d3a00240aa813d05620a4c176882f0a521c241e083991b320cf40ef82e485db001415480c90f120bb40b1413d861611f41858005055203240b181550ac6140c064813d0f02122402f43219036208486488df18a2207c288430b800a15944178163000a0324154878906160bb62d1838b05d90c2e41785cb125e1d7a154c155000a0a4c1548321105e03242e5820f0572242c28842a9800a0aa4341856485530aa41998005061607540b185a30efe235c86483730b7e3144411850c86e70ccc185800503aa058c2d182ed85da1dfa173cc510a7d0aa6185800505521a0c19983c9000a0c2c0ea81630b461dfc46b82e705b10cce41783218616017a18fc4c7097a236a185c02702a90bb646b82e7904a0f5a154c1b115a507561c6838b15a5058e0aa800502c6154c29a416382c60b9c0aa85930e11058e0aa82b9105e05541a3838f019200141da81630b261c5c2a9830b03aa0bb4154831f0a22143429d855c863f0c7c1ca8746863f03c41c5833282c7032437d859f0df20e2c74881c70e36502c0b143118f5e07ca185c30b15a61d1c2ae881d09450c2e1ca851301e10b9e38981b50e0900f61e0803c85c7223c93042e18b5a37fa16bc2df0e9609f40b9869b0bfe1d12161c32901ff03fc5c28b91074a2e9215bc57d08590a5648a84b6851f40b40419034850732c481541c586ca0d640e2407f800a01fa000c4390001065e2b0819684eb11040cb425d88ae065a12dc7af08e5092e0028426845f0dcc12d422989d20b9a100c04b123103d63dc80f483c7169c17041e1a16e21120d3c01910fd042e1cc810a834b0014324416d800a1f42084c0af0211052e0098406805b0014016414986aa0972098c0050845038607080c8824b02ac253400b8026002a054c5f70bda1cbc025869a812318943214065803e0492020c19708a6466442840198a0a0a3c02f83a9003227d435780c901520554147804100ca024416581310f2211f409ec4290756159c47187d304c60f3a098c0b1016e12bc082891501a502460648091026202ec48c4131836a028c32e87750e26119430a40a385c611ba048c2d70d3d01964fa86af0b8a1ccc16a9253117a436432340418e6602a40aa80190dce27d435785c509ae0f1460980c9051e028c020875509f6019404884af0f121a74072826302d9024604888bd10b5024684287550eb203240aa809111d6229c8b284fd10da1c44205869d0c6902460a48311012200bc48a87ec8123032402686350d3a1c447fc81a28083006405186e713ea0f1406480a902aa1ccc0a58041029209d40488283063e0d6c12f8e770d3a03941148564812309d40694041878a0c841ad82b704ea223c0d2401981920a3c00c86930f3a032400c80a90ec6069c0aa8733015e03242ee80bb111e03743af813109aa2c0a00cc1a7015205542e2873300821e9400c839d015e177435b857b0dd9006605481e103c600641d5813d053206c42a5845f0a91010605481a70082078437e8019051e02420b1c5a30b561522048c36507020eac0aa879104d619241e7816310aa433404880b3045619ec70e91610e6d078e0d380410dfa00643a087bd03621cac05d873883c3010400c828f05aa058c020849505aa0a3c04841638f7a0802020c28f034e006438481b50176039200cc1a7015205542e2828f0e661dc4294863702c61a7c00c86890d46010438282d311ae21ec0d7855f073a14a4061861f04961a42020c529117a108c02080c303c61a4200cc28f0d3e0324054828f05ae18dc06181af03c6157c00c869082c718dc29481550186078c348816301661c1416988dd106a02ec06f855f058610843c882ab0fb1069e06480a9051e14ac37e8791034e14f414a9227045e1d8c0f087730d064f92117c0a9019214f49138295051e14ac37e81a70f2217143998771079e21548668491045e18c418581630c7d08be14786fd01521e44064822f0ac51246064849105aa18e2295c28f0487090c2ce440fa82a103a14ac29510d102a605483490a0a0a3c2ab852b0ab1159e45787890fd61c6a2acc28f0a0a02a41a487088153155c28280a9051e14ac38445578a0a14f6147847c8a770e343b38729110102a6282828f0152017a295c39904960182133c16b04cd149e92984f711cd0a9e00282a68a3b0a6c14c8b5a8a0b18443d6873324c20bfc39d90f5111d13d63408ba289e7159c0cb416389ee22f4929814102c513be2758213005648b4088841b0e610f0e1e18bc289c314e429b8fcc89bb3f1c29d903a85ff170417f44cb8d4e14fa249d01f01620392132c4f104c90dee36888c706f6231c36286cb209501c632f80710b82451a1cfc3d90dd103fe5d28adb01fe2e12025c39f019221bc02541cb922a) (ReplayFast.packedGroup 6 0x9dc0af81de845b060c228824083bf17443ad831505be190a048c7590eae024418a91988133001434e809506921ea41ca827b0eb23e5404c40a9854a0184054805980b20afa054c061000a039400182a507d215dc2d887b305ae02a40ef822d19620b14118422d87fa08b40418f6687fb41c403c8f7081531d5c3eb866901521e120efc1df212e3ddc0fa907687d30d2402c845487af3dfc105909281f7459c1f280fa83b301842ec83d50eb2112c0d581d9082d0a9600180e5012a018427585d9000a0d243d987a917562b6c5d182a516c10f5622888ad0eb2112a1e1c5ed228e4b5407d4099800a1a741b68f89213e02648434295918232dc3418bf684f709ec7b48f171efd09ee03c82c520f909de3e18205840a3dcc0418f68840b01e4105907281db00141b6400381ca000c07680610c8200640308095000a09ec0288bab15b60a945d141cd861e06cc0e6926d1745073613b8ffd0d4e2ba20d9c27b175503b603085c1012a0a9c678802b10ba13ac06880cf03120b34808814502220d641ae802f052a162c23f8807040a0a42001c0e500c200140e681b301a2176491c8189059a20242d9887104c204542f0806f03561d343a980030cce13ba001c0d1000a42dc18781ab0cc2001434e8293001a0f0c0768f7d211e000c3b542bd820a47920d9c0e5039a025403082a7000a0624166845101c6055c48a806f00da035427582bd0f5a0f5c1fe83e90122492499483d50366401433543e98ec20b7c20b83e887fb0b343a9815f07d30fa413dd26d036209ea1ebc871022a40441ac835d0522491c885910d1a5a228a15ec06101ca06242288095054e0b34071891501aa13ac0ab806d039a1d941eb8871022a404424282bd06b20fc61ae910b05210f5e0028061059a1d940af818901c6055c03781cd012a0a9c1eb871507fa0f541f88407036249b46818ad2880f1a743e68655213d0fc60d88ae287ab001434e809507a90f5e0028061059a057c0c480e302ae01bc0e6869d012a3adc0e085d107ab0fa41ca8187001a22fc5d341cd80c21ecc07085d908b6034402c8189059a44640e64043861641f2001c0031b4e010c7b2436d878a0e5213dcad31a062ba2102c27b06da22e410286b2878b06c41d243b783120b3422580e311510ebe2f7840d09010e961f88ad2872b025400281b983722eaa1c4c1af036a2ca21b9d0b701b90da604a843286671e2434e886320a10cb634e878920a10c7616086d68623096441785c886173c5c041909285db502c05787e8855b06bc14f42818bfe122c67d40f5855a0a0424980e508b2297c3538c4d11d223b4866882907ae0a8c07a8a3311022a0a156c28101ca13a404a82ed055a29b2176c28101ca116452f809503ee0bb4530874320ce2992176c4e9055b02cc06e4281855a1854064860105021dd4072940b0c12504415742ad855e0a043ba80c90c020ab447490cd01ca502c4408608855b314402b876c8503039415682810c010ab61c8861b055a025417693890c290bb6072940b0c120e3405980950c1e0e4437b88e9219a458433d811f04a608ac3b6820d0d5a30e4172c6ff0cb90ad62d581c6855f297c156c84b0b390aa610580831e9d0a3e14782839e2e0a0a151c0c90f662f5407240a381461c9c1968636847b0ad4383841c84673e0c78b8f6c84633d8c78b8f7082cf02240b341df9962020c84041d78d4e2eb20e4c7ad0919059e24e848082ab05ec07240ad87ca036a01dc20f0d52313447490cd22560edc3b4838b038e155425188d30f8a1dec2d1803b0dc202b2094c40f07ad03ee88980d481f31b5c853409580c21ee45ea80f9012a0a8c002812903921ae407d80cf02cd04a603091ad0d460b2415c801902aa03e436e8095000a0a4c1878128839303e4002869d00c21b7404a82a30f9a072435c86d7214e033c2b641c98d5602520aac0f900c21ee404a82a3000a05542e0801924020da4067869d0d72059c3e6868e82cf1aa434e830f0ad9055604a80610dba1b5c1d780f9000a05543a1823d0c962d9c2e88b6e82ab0254061800500c22f345b4838b0d061f544978bcf08b22ef207cc005012a018436e8c350c820384255867b00b20c7407c829302aa072435586d70186192c0b384cf0aea0f545b4416781860ebc441882d02ce2da20e4c1c917e21d0c5f541c9847a2e320aac6ab025304a46378be101861b5c32a815507ad04a636b8b5f01860ed4107838307ae3e34413882b0aea11dc23c912b03921f1443b940104660abc15684d100762e640eb842481f300140308c35012a2e5c09480f90e86324a094cd17047a309207ccb670fba2f1204ac1df00c20a8c04a8c3516fd025607c82a3012a2e0207cc0610f720e4ca1b9010812b03e40ef80610dba0a8c04a87bf161a19043258b0881f3077c03086dd054600145ef80590c822f643258bda812b077c1518061012a03e490084e918b103e636e8641240213a42268508812b01843dc84830d0a0254a1b80610dba0014118869d00b20384320831d089a04a407c80e484630a8c35386b91f39077e03087b9054600143bb81df0b8200641b4869d0fea1ae485c86a703be00641518b8083bf0a8c5bd877700c21b743dc82a3000a077c900834b09d21d940c581890d3a1fd40af8fe70caa3dcc03c907283bf018436e82a3000a0a4c0ef8a6101ca))) (q (ReplayFast.packedGroup 6 0x1d34866852710d62212005c0610b82174c02693f7003200f426a800500060254149800b1755014603d8685083d00ae03085c1005633c403085d90006025403084eb09e60e22026c64100c100aea098060801701ec00581d51ff9002e00181b500a10026001802b036a04dc297804d00c6024400480610a5e000c00584eb032d002e0ac85d902f605bc0bc8f5d1e663d043ac810d00150246030867b072a02c4260400980c2001434e880309d202c4160800880e302c41604063812a2e942ad800280a3000c04a81af0a4901360018159012a0fd2015c03d0056000c04a8210807b06d4001402b80c21ecca1b911880231b5c9c3400b8a0e06aa004d279085e06aa001c00900c2000c00591f314be004427480b10cc6001443888970cf60a4c6df938711d21b5c86682c1149a29741698a56802301840058003012a13a444b85d90162198c004867b23e6297c438800505262a241dc86a70102445418e8aa68017002400180610022002404a800b147200f45d585ab000a299c015809b151100f600482a2801706c4005402b8056002404a8005009a299c070803c809b002401581b1000a2b4c34180e1148900ae0048a2f01c206c404a80091756458446b90c9066a01848f98002802347cc52f400b945e0026030800309d2001414991f30bb222dc00488710016023c06580a103b2058c1a480e10312062c077810700de01b40d586610ea62ed480282910d4600ac62688e911da1fcc45a80110daa0014569868315cd00ae04a802a807b1a0c5d5402b975a06c45744011812a00141bf81b1033216ac5d5400b812a0a9c03084e901aa086c06387a08013018400185af09d248bc04a800900160a9c00884af0162041448a86168023002403084e90bb216bc917802b0806018400493f70b0e16242d784e9245e002c04a82a7000a17643d983a30022185c0e08bab007a0bdc0268759027e062a026c1c1012a01842ec87b3175606ac037815701c60b0c0c5403d83120ca41a180fe805711a455a847100de1d640c4401184e209e448a8377093603a40c140098022018427488b70bb216bc04a82a7030e086c3ac81890316002417b884d009a12c2004c01100c213a42ec87590312062c07185af245e02740e080950f662eac00280510ea647cc92382a702ae031c75b80d5060212b43418008802301842d784e9245e02740e085d923e60254002844b0356455c7f383e50312035419484ad00220a9c04887b317561a0c6018bf317c61e0c604401183564844004c1d701f1000e04a806101ca000c01e802b0012018c27580cf054e1b9c0e08071002203ec8ab809081f7068c92780a8802302541538061072a15dc008843500b2068a008c3c10122068c20b83f1002102469ac92111fce4402038c01322ce068c02683430599018e004802b012a0d0c15383c100c6035406280c704ae0eda031c061000a032c88983b70356062416681230d42151c0388960801300ac0308095000a0a4c33080910bb20a9c1e0806301960b241a1874d0f661b9c1368189059a0d5c1d1869d0382011409683950d4200242c3831905221a8c2a28bac80c7025404882a700560f0403085d906861d3473d835701aa1b9c1668063122a013455a4063800a01842ec87b30d3a0d0c1e0874d06ae035437382cd0bfa24540e0811900c502460158061012a001427580cf030e0a9c1e082c90dce0d0c0b89247031209b414881ff1dfe19a4311827d07460e5401a8009063100ae0308095000a061401582eb223240448f282bd06b604441a182a70d3a359448a86e701aa13ac8c681b2805701840c2809109d6112c0d582eb005603548f292d50222227a048c0610b66063404a86d90896068c06880cf22ae4044153835b06b20d741b082911ff2484400e85c1064e0c3201ec0e500060cec030887103120b348708147028600f40488887235e041c08b800503560df4329821f029203b409e827681230b34002806109d63f9c1be80e101da09da01ec33b00c206240a390e1012a02442758f1f1fce068c0c3803d054d024619d82cd022e438404a809103560a9c1e0918b118a061a048c33b0312050c1668117028e43840028091156a0f0c20d4091800a03ea031c39504ed014e83a820b1ed5000e001806101ca024402984eb01a2033c03141cd8d0a20da031c06123ca40441ae837906b2001488c869d10621f0c2d98329012a0a9c2f280630eb249847ca81b3861e09da031c0050d3a0a4c13d81a3052a0e543e69157074e0a4435183cf0fee3132029c0e500c2000c04888710b660254002922f0bb2084c2e9826107aa1ecc3ac87550e9e0a9c34e844b035648b412c8415083601c430585ed228e014c037830f001a018c31d8d41114a22ac35d832503f200047a540639efe407480580631fc90246001806101ca02440e684eb0bb21eb403084eb245e16c42cb85c10dbe0ca404a8005052603b41a481df07561e5c0d941df81fe2eaa0ecc095054d073603080910c820244001806101ca06540e681870eb2024c17f41cd80c207340cac5c1032a504c27b817f114d0736002869d039a0db413d41cd800a1a7420a8413002617b48b280ed01530f5c04cccb1058a3dca048c00301ca0a94054806103b2026423583f7000a1a7426a809505260d243d482dd072a02440ef87ad039a11d45d141df845a) (q (ReplayFast.packedGroup 6 0x58c02f80e904c5058e184834b0439013e0648563021205b419486610a7e132c62688e9219a1d64027864d010215148b0829f0612058a040c0c90ac61a040e585330c4e0684334404f82121d6429f83b9099605b4001828b017e0d4429990b920a61b3c0e590ad03424d3c3a8804f010105b619486610006032433d86210ac605b429f84cb0a8a313447490cd22c20a7c074844302c612e433993c682db18843a88003019205b424f83fb1fde074c3ab82bb0e2105b600180c9100621041784109821219ec3308003036634a406e84d5037a05b48d182a10ae20efc173864f0a7d06f60de823b00be069412141bd8192507434e8027804e017a0d9c1090c42000c06481b3037e1a74401805f037a19a20dfc05f005b03242218219005906ce064800302da0e4401482ed043905b600183e3021219ec0d94109800604240e581cd07c605b40d9c565037e20e20b6c16d036506fe0648563071606fc2b8824900ae0a7ca0882f2839b04240e5847d039a1d4c23e81cb0192158c001805f048630540c58599022a14d437a9065079a41320e6c003087d072e06485630d021a0c299816d0ac9042608481cb000602cc987875c83970424827802700be000c1f1838f07b60d8c3a9841c821304243138ab30599042633080c90ac614cc34081b308fa22bc46f8109116a017c36d84d5030d0426135810900bd06ce0018029261e039405782ac809f000c26184671b92013c11583470f3e057a0d8c2a900f23d420d0c00309ce037405989368333000c06d4187800602bc06e411982be03243dd83a90232090c0c38003019206c414f82cb03321a0c828869d100602dc12f84af22b60d641ae8105122a0a320ccc1990a19061e08c82430536061c08c829b04860ea40ccc3810192500c47490cd10d606c414f82cb0332142c41884a083330b2c05885c6830f14340d882cb053d057e06487bb0006214a08cc3a900061c9c290815f053e0464352813b282217ac19782d90d2202fc05980d28233057c29082430752061c38283a902be0a7c2d5838d0a421c9c00180c90f76046435394110bd623a431985bf0d22433433d80b305a618dc9978852830f0a7c2d5838d0e4e13dc0c385b5053a0464353941111d218cc2df90cd0cf605b43be86f11b92148a0c3c29f0bd61a420b8cdc904de112a0afc24302e2057c16a870482bf05c4121852107520acc31b82d302be235a0b8c2430a421c9c1d486a50e8614a416584290b7e05c438285a303d20bec34886f5004e18da0b8c2430e4e14843a18529059616fc1d4842b03d21a420b1c00301921eec131839d015e02ec07484df20d5057e86481188293000c3ca8938828f169c1b541439ad203be00180ee827f0b1481a413d817e0e1415583030e4a1bdc18288e903de07c486682870ec622043b941199b7e218208bc2cf23c6482a086c4c504a218ac7f741078d7200f207fc7bb04c60cb207ec2c500f2420a07cc09704ea03cc7b140ef80920372076d03d1af240ca074c0af073a07740f689ff033d038610a8889050d036600181ca81ab0374464844a81a3138426e40cf8b3214cc29a85630aca166c2d086f504c9032e22385f9085d02865b0829716e502765b283f916cd026e0bd81791e9902663268669248e492405c800a812b05ec812409180060372021c30b008632c48394081a142020c8444071a066020c81e406386b24c6a026c04d1eca082c837404d80f2020c7b7403d8042414a019c5c10a82004467888f88023173c385400b866e123461d4009800616cc2ee85e500160024893808f006600f497c8010807b30ac60c8c291906078a019c5b3254a000c3db80330966118c0af847b085e1002008c03d001600440fb8008807b002400585e51a1a24bc0fb8c6680570e2c7484011977a2e345e6869516f500260048ba680170024a0580b100062f5427480d9017e16cc2ee8c03112e2eac341802718f6097c1bc85e519c60ee404087d519ae01c436b40098b66177400484d509d613a4005802b18320a6c9fd80111a1619ec3d990c28057002c00484e909aa16cc2ee802b093200f2015c00b001213a426a85b30bba00ac01ec03d039a4e1a01ec29b185220dc1c0856a8057002427584e90db2002c3d98463218610bc33d843b0345002e00484e909d617942d985dd000630ac686829b0d0a002c36c8d1707f240bc0b9842f0081002e2f2800909d2343424c8d1f069e06d40478831055d00262f285b30bba000c0048499007a01c4005802b1a19002e00580030b6617740048499007a01c40da867d01ca0ca4099400b8b6617740048499007a01c42f28c2b0016306201ec5b30bba1794004859309321a8401e858301fa06d4026403d9a3e30a464d867d065600f40c28cba8013000c004806181620372026c2af14da1b5c9fd403d836a2b22004c5e50b66177400185d90f660024005802b8d3a30ac3e0829b09b64102005c5d90f6616cc2ee85fb1a0630a2004cd0d1a16205c353883b101618ca001c03d001202540018ba6800b06d41d640038006056404a800500c200ac026800b0b5e16cc2e7869d01da08dc0bc8f7c8017000c0da80610b82174c068800b20220de40d09241031a13ac01a84d5000a01349fb869d0056000c04a829301222eac0318661013209ec36c86430a3e17b41d7801d22c9018e36d836f1166) (ReplayFast.packedGroup 6 0x24442dc91e309ee031c047852307ee036c26a85650fce14ca00dc01b08f900ae14f8029835e0002010c021003600040148529021200643528137025100a600082ad0042000ca05802900560fbc287402b8a62032448f87628053000c064940b0d3a1e24010829720a21ebc014875f0076145a014c0030192502c3c4869d00420a5c82887af07264e24014871f00561c72014c0030192502c3c4869d00420a5c82887af07264e240008159064204d47e4923d00520a5c107800102b2032408b808f046a234c1c186308053000c064940b0f121a7400083470129008600d800102b2000c2df877301e2502c1c985c72712179c09a9426803706d4000c0030192000400d869f004200a43ba829b055e1e3c35a40298036039405d802c8043006c072802d0176032400d860100021a7c3ba829b0d060abc3c7800301921eec885911720a1006e000802d0006032400d842b25ea02dc05880bb095e037c082802901a624542de8c3b255a098c0f281cb004100a6016801b095e041400180b101be02ec05b800104c6000c06480d3122a082400c81a90b3619542b886ab2071006e014801b0002098c01c40298006032400d869d0f1200b4000826301fe409400c84890f220614067401b805200b40008003059610c41ce80af0bba02d40cf80d30af200dc0c4801b042e069201bc003038a00dc0af4029805a008c00180c900520b2c1ce80af1d761adc0c384ed021a195c236402981921a743c486a30002000c0148039204a0004064847d0a66158c1e5844e80730324194847d0a66158c1d581468053098c000c02d0192502c1c980e502960b6c01487890d3a000401c40218046000c8228f5503ea40ba000c02d281603941c9834b1822000c33780c900521a743c483c903261ae40108f85038620143ed80008073008c20a827a805b00b401c805f053e000c373866f0a7e00a402b80c9007a20fc0b6893f0ec500f62d580030ef20de41b480290cde015c01e87730d06204a01ec0230192071c3548c511d221b4c47488ed0b8e43343e784a107d6030c2644039805a0a7c0648601055e16ac38483bb00ae0d043b681c705421dd2016c02d00720abc07a878f023100e614f8003019200e401e804f0cde00a41de940718220d742cd82f30ac614fc00180c90dee23a447790cd100222040be8677027a13fa027c039053e041c3b385ab034201a42a982630c0e1c1439386a50b7e13c41d8813b1102235c3fd8891063e06b201ec34b0692068201cc0390052017a01cc29f0006017c337803c805b00e4016403d8192158c2b28571056a14fa01cc29f007200640b1403987521a0c00c811900521592016c01902320324168829f0006180407282af0c2a0e342d5878d00721dd41c880b3005a00f43198c4d0cf623a4129822b041a1c64172403d8d461aa4110876c80730324a088600805b032430085ab071a0abc11280e50166006408c83910006047c115911f07c20a8492688ea804700e40278653000600b402e83bb00ae096c1a08207023a121c01180650102213c0ad86b910ca00f2040c653023a204437280f4804712fc3a6802280bb00b4027919d0c0a00e410e402d810200e40688331005a013c329800301920174074902904c61c241ce80af01ee02ec26f81cf0f3d03de068808100720cc4001802d2052098c38481dd04de0e7410a8e9d1d32013c08c831902b61672074c03901a20cc402e8081005a013c06487bb0032221c07482630b3603dc0a9870100bd03a6027803901a20cc402e80c90f760064443878f055e00b40019027204614dc0da86a481a3013c32980d1233a047420c815e81a300e4064806904c603443a987bb00321674074802d0562017c1cc841c81a301a4131802d0072013c32980030e1239f481483990f0208f415883c11e3607ea034c00303a2040c08c402d8072013c3298759232601a4016833d0ea2223408c85510206098c0a44069809e194c8c987590072000c1a68313022201a4793826b04063d5c0688fcf02d2186a088c039009e194c8c987590006098c7e7859d02d23d5a034c0690072013c8c381dd0e1101a601c834d009e07f409882150ca6199c24b8175073a1c2201cc039068606cc0348057018a062c0c4801b0222017a034c04f00d206ca0d8c1b1055240aa0d9c04f00720d0c0ed803900ae000c06982eb00bd00e6027865300720d2c1f9417d8bce04ec369403982fa04640278653123a22343e5826300da00e400c81b28073056400180c901b6034c05887e30f121a7481790371eaa3f2482880390e9a00320d9c2630006032408386070b7e1c9c352868302763f24202869c8343070423e417d8232013c3298003019246740bbc7ab00bd058e06485630a7e132c28a410980060324104410781921e9a074c1510f2a000c0a4875902fa3f12027c109009e03a42b8816300061d641a3914104960efc42b810682c703a40278109053e058c01481af0b3905b6064883f052e1d8a0b1c0c90ac60a7c2b8821d0aca0ed41a2833f02ee14ea074c04f01030424016c00301921d64016833310c6017c0018f5701620374069934f09ce082c81e402d821203a402f8621073a02bc040802c81d3000c02f839d015e0944040c247033d013e08480c90ac6013c040849f0aca1a0c0744081821205b4326808101d31d640b6800320a2)))) (q (q (ReplayFast.packedGroup 6 0x1172027c75901190086084808501b5007e0098415016a05140c18055003e455c75b80c701ee008406c809f0fde04e2010c0b50116007c0a2818300aa013c0cd80211d6e03dc0638067031a004c20a81890842029437592ef013d02961e88029078d027e13d8105061d011e02a808b008e45940638569014a015c07f830f04f5022e001809e808f011c02a80b50842000c8b285f700ae032c0a0854301c2033c05980d1018a022c069839b02ce0644008408b85f203040458010818b000c31e80c505f2016c008404780aa000c02340e182820154037800301ea011e8ab91650bda015c0f581e7008e034c11580e1062d03d605a91650bda015c209827b019e040413d80f5061d0406082815a819f000c49240cb81960154001818301921f0c13d91650cb604f405480450d0e09440678121062d033e266815a819705140c180c91d6d021e0648055030606240678349085e17dc2fc91670026007c00181a90fc204b40cd818d00ce031c01080cb010e02bc04c81b6819301540c18189020209ec00181150236051c8b387e103520704889804b019204641118baa82031f0c0a3846a819f015400180db01ba112c035808502460dca054c455025a02d4073854e813f02ec1b9844a80e711440ab841501ce04ea02cc0a90d9a1b0c84a820b1f01015602a80590039015602a801d21f601cc16687c321624384054830f0006094403181250542070427a8baa80e7015400e90fb0356000c0af81e100e601a404c809f01f602a4456841100923fbc47091930d2e034c1ff867306b20a2418b409f80060784059810121f619ec12880cd11a2012404f862f075e033c0c1851b0a3e08bc1af824c819f000c33d806304a2027c0bf825510be3b7c0e081171756442c34083df114101ce0af8073000600740f080d101f6005c00988ad0686055a039c003003a057c0f080cf015e160c87d81ab0cf6094403180cd11a2012404f862f221604ec0ac83df02fe01cc21b875a82bf000c064869d015201540adc3c50371015600e80c7091203fc41880a5022a06141a98feb0012062c054832900aa0a5408b87830f990566091813a82a70a645c08b7715aa17ac5bf414d80861b3484c814b8106420a050c51d0141026600180c880030264000403380660002008c0110001002e005800082934b740004009801200020a3c1950001016602c8000827b0b8c000413b85c2000209bd2d3000104d60e4800080ef01dc0004133924e0002094c2b7000104860fb8000823f04cc000411d8de6000208cc1a70001045e2e8800082274efc000411189ca0002086c2290001042e1098000821309a400041078e760002082c6410001040e1d0800081ff1b6400040f799e2000207ac80f000103c6260800081d31b7400040dfa45e0002068d4130001033e8d58000819315cc00040c7a71e0002061d249000102ee9188000816f480400040b58b820002059c5ad000102be2e18000814f1ec400040a389d6000204ac4e90001023e3d68000811b176400040818baa000203fc5d3000101b62e7800080d3173400040678b660002030c5af0001017e02b927880bb0b1478b8f4e80af05cc02588e0807b19c41634039896a036a01bc03d006e00e201ec00101ca13a4001806080770004274800301ba036c0d593f7089601ac2e084ad25ae0dea01cc0f507e900de3098000805b1ee4000402b800216b4345402990660002010c0010b0e15fc2ea859106ea16342758010803b11b40d1401b82f6003e0bc8f3880030084007801b072200041de805700560634057940b005a0b3a000c0c9001e006c00e8021000205640d788ff053e3aec0c0401d803a03240148511006e25043af4029805200de01b801a8053006c00e8021000200a414f827f1d7600e41c3803b1d221c7417e86f88077000439582fd0e3500e600e800f0cca250430e402d8502080200ec0210002056400e83dd00be006475d803a804f195c011c04f22c90076010800309b200040ac801902a21e5400780210046000c06480a3003a0d347ea8fc50d8e3f643588176803b00640008159001e028c0a88795000609ac1a68fc4801f00040ac8003005a009c00e826b0072003c3c0803d00321e547e2400f8072003c20c806d091d00e6013802d02bd003e0108039015e003c085403d804e00040ac81190032054200ec03d067a009c016826b003a046201ec02100720484013800102b203243dd8019007706d4191403980be009e1a3800301920ae437f8363213a00f4013800f00420e5c000802319d600ec01c822b11c21a5c2ff81af053e042c0cf85dd05d215ec2bc804f0a9a1d143b0404f8006044a01ec347000600ec013909d000205640698067059900ee01080af005500e60138021072e000c06482510f3218a41ff4027806e009a00ec019005a00040ac81f30291003e007801d006f502c015401d804e003e0108217072e000c04f852d04a60644012801d005a00040ac80c91fde003c135815f1db609140a680190f2a1aac7e5400f800600841cb834707b600740128021072e005403f800f0322085c2248037017e0efc1d940378042000c06480a7011900b61888069004300ac06485630042006c02b940b005a0c243d783d2805b006c0018021077a015c37f802d00020bcc3da8598805b008400d8309077a000c24387552816) (q (ReplayFast.packedGroup 6 0x4046400b817e001e0008198800b0004001807f016a02b2000c005012a028c00180d30002001c00581b10cda0094014400b8016001404a80a30006007c0d482f90bee226c00d40078002028c00180070bda1894315801f0021001e0008003001602540518643082e0054009800700b643dc094900f0ea6004602c802c800f001400180a3012a105c00980070c86002c00d82cd097600441a180728023025405186430016001400184170026001c00b801b029e12ea000c0050006034c00580950146009c33a800100ba00dc008801d0c86105c009800700360ce4372401d812a19d400580b3014610448858c3b122a02bc0c780228023009c05180010039002e05180110002002a00cc1b903760e92005c0110146025402f80110032028c04a800b082600a405180950016104c00181b080330014001934f01a5004605180950016104c0018035002200ac00c80a3012a002c209802704f61b0c83f80791f01004601580a3012a002c20980050006010c02a828f006e05340088033008a012c88c80508067029c09086b88057025402b801f014602540058413004a00aa00cc0a3012a002c20980030032009402b8033003e03b43638040806702547f7804b00f90066051801904f61b340518003004e0a0a00cc0a30006006435f86cd1e2e40c200cc0a304f5002e001800b22160064019803d0bda028c02390b3094a007c01540478006002c8858019006600f42f680a3008e1b1c82884a5003e03b2023c0030016442c00c8033007a17b405190b9094a007c020d0891af2428201ec03d0d7e1b34829403da16a1b0c82440338032001400186210c461e1c0a480330c4200640518003000a1e1c3138625012a404c8438fa120a2089c04e40198016442c2f68005012a028c0018025003e00640088787099a0814019c095061d0046021828f0d861b3404f808320fd002e2f785ed015e0044047800b0f460d64019835500e900ce008808f001620640028003015e1e8c1b283590a5a00cc05180b9012a1a7401e40338bde17b404a80a3000647749ac9165063600ca01ec019029a01c200cd19900b20102008c027002230ec09a80b9003900460578005012a028c00191990f86105400a80132352001c7fc80190022002c02e82f5097500660518095082a005c2f880190a01009e00280a3004d00b6016820b027d00b67a88cb11ea5008e27c8048803f00140518022803702d405984f7009100160518005003602d4034801f1f2a19b200fc01b00d2007a00dc01b00da02cc0338005012a028c016866d22d64d6c0498444805b01b400fc005014603f4119401b803e006a015c02d213241e40fa8f78803f02541838003007a0014051801f036200a610286c300a5007e09481670bee02541838003007a022400280a300b610bc03788990e9a09ec01a8029008e039421080c9003d00a60518005000600d40c480370d86058200dc0a3005202043ac802b26b6062400d8036805700ac0148081000a028c00181b1040a1b0c05180050186014e052808300a5011604a80318182031c03d868109c500a60188037005600a400280a3000609ec01a801d008a3f9c90880478d86035a022c0a3000a007404a80e704f600dc27b854309760114093812b018e006c3c9830e806300ac0148005012a028c00e803109ee150c0c4801f8692007c0234031800a007404a80a31fce1b8c043402d829635e44068f6c805702540518025010100a60518003009200c433d80a300920dc40c68367000a033404a8003010200a40168085003a455c14386b90056444c032402b800603341b383710146455c143802d06be063404a81310156093c03780c503123b4c453802b08a9021604080a3009200b401484cd06ea0dc40c7818d06ce064400280cd012a000c3ac8753059a148c022819d024e024c05e82730362461c1438153025d019601a801d0c7a0282024c011010100163f180a3012a42dc001808b11a217bc0b385ed0092021407d86cd014602543f18003011642dc46885ef02ce017401b81791ee235646ad819702de05947988f3f0a3e038c05a806902a2053c0048005097e0192045c8d10bde059c2f68feb21f642dc8b2846b016a034427b8011031a0d7c1b8824f22250216059808b1cda39ac7a9820b010a40d2045c0b3058a351c6a28cb11ea202168b2846b00de02d42f1925280bb02540518054800b1954002403580ba40b403c8f52804b133433d8035011601b405480cb010a00943ac8055067203ea012c4cd2152022c33d8003006201a401e8011019600940428501006a01b405482cd0a36033a042c08b0cf6000c0188035099a01b405480851816033e397801c804b01a401280eb21ee0042065c035099a022c03680a900d219ec00180310d3a031c854803d0022039c06585010976033c28d86210039033e25d8643005a00743ac818901ca065c00240cb806a1334045806d015219ec0018031010a1544605874d003902a633d800300621a7406388e1085e459401e8085002601bc2f184450312060c1a480a8818b039411c80d68117133400188e1102a032c062808a819703bc92740c5899a1cba026c0f9009903060da81b8814b014c03c8f74813f216436386c32125022e04f825d0115027e04f827501e641c204fd07b01064232045ccb11e2e41ba042c0b50166) (ReplayFast.packedGroup 4 0x3406d808d0042004422581ab12aa01ac0178013000e0d241a1874f002a1ea40a0811c802b0264000808d099a2eac00683430692000c06d8005021200440d5844b12aa004c00382c28027001400180010022008406d81ab00d6042c046800d02461d54099400d8006047c002400b800202da004c01101ca002c95a800501d20004009808d0e9a1d6400a80670222037c0608009001a05ec0b285371fae151c82b4015800202343ac801101ca0014074801502f200647ae401580220552009c00107cd004600280010006013c08f400b800a041c35c800b018e19340028667092e0004001808d0122036c3ac80ab050a245408f8cc107d9002e00280010c9a040c269800b002611a420480e9020e000c00887530eb204cc08f8015021e000400184a90d71005607280b3018e000428c823704cd004e0598005020e0004001864d08c24b94291813702e208fc3a980630432044c0ae86b88017000408540078002019c05880df113e4b52002c0010006036c003800101de0244005800503564aac0a1810b011a000c3ac8753007e4b0c01b83d905de09d4133400b8166018485b40078002023400987590002023400a80370016001c048839f04cd005600980010006001c3ac803e8017004c005800101e6025c02693791e55004e000844a8023))) (q (ReplayFast.packedGroup 2 0x3a002c00b0006000406e8005000e00dc00680b500ee037c05d81110896255411b801122f21af2006c0030002036c0d592d50bda17dc1bd803b001a005a00cc001000600e200bc0010006035200ac0010006036c1cf80dc8027001c1fa401180a2012c018400d8d2e22ec34d40078132000c00080050212) (q (ReplayFast.packedGroup 1 0x240d540078006001406380b1112e03c4906810c800b002c0094003800e00040018005006e02343ac809b002a035c00686c902d500360038037002a) (ReplayFast.packedGroup 0 0x380030002001403380df0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38353 : (runProg 6 (evenMask 217) (s38353,get4 s38353 0) p38353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z7541,(R u1 Z3 1)⟩,⟨Z982,Z4599,Z982,Z982⟩,⟨Z1737,Z5457,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z6272,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3686,Z7757,(R u1 Z195 1)⟩,⟨Z1192,Z4974,Z1192,Z1192⟩,⟨(R Z1920 u103 103),Z5607,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2748 56),Z6496,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z483,Z4063,Z483,Z483⟩,⟨Z1380,Z5104,Z1380,Z1380⟩,⟨Z2133,Z5782,Z2133,Z2133⟩,⟨(R Z2972 u60 60),(R Z6672 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4287 u20 20) u84 84),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5339 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6058,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3183,(R Z6870 u68 68),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,(R Z7626 u64 64),(R u65 Z26 65)⟩,⟨Z1091,Z4687,Z1091,Z1091⟩,⟨(R u39 Z1771 39),Z5489,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2549 113),Z6378,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3767,(R Z7793 u64 64),(R u72 Z277 72)⟩,⟨(R u72 Z1230 72),Z5001,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1957,Z5652,Z1957,Z1957⟩,⟨(R Z2786 u120 120),Z6536,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,⟨Z1409,Z5129,Z1409,Z1409⟩,⟨Z2182,Z5868,Z2182,Z2182⟩,⟨Z2999,Z6704,Z2999,Z2999⟩⟩,⟨⟨(R Z719 u80 80),Z4327,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),(R Z6100 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3260,(R Z7030 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,Z7662,(R u1 Z44 1)⟩,⟨Z1133,Z4915,Z1133,Z1133⟩,⟨(R u44 Z1823 44),Z5533,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2586 49),Z6420,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3848,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1309,Z5037,Z1309,Z1309⟩,⟨(R u39 Z1984 39),Z5708,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2843 56),Z6572,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,⟨(R u124 Z1446 124),Z5160,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2229,(R Z5978 u68 68),Z2229,Z2229⟩,⟨Z3042,(R Z6774 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z796 16),Z4462,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1590 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6162,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,Z7312,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z7719,(R u1 Z102 1)⟩,⟨Z1160,Z4952,Z1160,Z1160⟩,⟨Z1847,Z5570,Z1847,Z1847⟩,⟨Z2628,Z6456,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1348,(R (R Z5081 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u56 Z2042 56),Z5741,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2902 49),Z6612,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4257 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1488 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2251 44),(R Z6014 u68 68),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z6838 u64 64) u68 68),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z926,Z4534,Z926,Z926⟩,⟨(R Z1656 u80 80),Z5431,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2493 49),Z6212,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3359,(R Z7369 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R Z7545 u64 64),(R u1 Z9 1)⟩,⟨(R Z986 u84 84),Z4616,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1753,Z5463,Z1753,Z1753⟩,⟨(R u113 Z2521 113),Z6286,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R Z7765 u64 64),(R u65 Z227 65)⟩,⟨Z1196,Z4980,Z1196,Z1196⟩,⟨Z1937,Z5612,Z1937,Z1937⟩,⟨Z2768,Z6510,Z2768,Z2768⟩⟩,⟨⟨Z489,Z4075,Z489,Z489⟩,⟨Z1390,Z5109,Z1390,Z1390⟩,⟨Z2144,Z5800,Z2144,Z2144⟩,⟨Z2978,Z6680,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4294 u20 20) u84 84),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1508 29),(R (R Z5343 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),Z6070,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,(R (R Z6877 u64 64) u68 68),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R Z7642 u64 64),(R u65 Z30 65)⟩,⟨Z1108,Z4706,Z1108,Z1108⟩,⟨Z1789,Z5497,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6386,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3797,Z7810,(R u72 Z284 72)⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨Z1966,Z5658,Z1966,Z1966⟩,⟨(R u56 Z2796 56),Z6548,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z508,Z4115,Z508,Z508⟩,⟨Z1413,Z5141,Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z5935,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),(R Z6712 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4350,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1555 29),(R (R Z5368 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),Z6118,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3293,Z7148,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R Z7677 u64 64),(R u65 Z68 65)⟩,⟨Z1139,(R (R Z4937 u20 20) u84 84),Z1139,Z1139⟩,⟨Z1828,Z5540,Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6432,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3854,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1321,Z5045,Z1321,Z1321⟩,⟨(R u39 Z1996 39),Z5715,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2850 56),Z6584,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z554,Z4154,Z554,Z554⟩,⟨(R u124 Z1455 124),Z5173,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2235,(R Z5986 u68 68),Z2235,Z2235⟩,⟨(R u124 Z3080 124),(R (R Z6805 u64 64) u68 68),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4506,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R Z5401 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6182,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3325,Z7338,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R Z7726 u64 64),(R u65 Z126 65)⟩,⟨Z1171,Z4957,Z1171,Z1171⟩,⟨(R (R Z1866 u68 68) u108 108),Z5579,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6464,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z5087 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u72 Z2071 72),Z5752,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2933 113),Z6620,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4261 u20 20) u84 84),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1492 93),(R (R Z5321 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2260 44),(R Z6022 u68 68),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6843 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z932 u84 84),Z4548,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),Z6220,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3413,(R Z7391 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7559,(R u1 Z18 1)⟩,⟨(R u29 Z1056 29),Z4651,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1758,Z5468,Z1758,Z1758⟩,⟨(R u49 Z2525 49),Z6354,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z3733,Z7772,Z256⟩,⟨Z1200,Z4985,Z1200,Z1200⟩,⟨Z1945,Z5623,Z1945,Z1945⟩,⟨Z2778,Z6518,Z2778,Z2778⟩⟩,⟨⟨Z496,Z4082,Z496,Z496⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨(R u44 Z2151 44),Z5810,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2985 124),(R Z6688 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4307 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z6082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6948,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7648,Z35⟩,⟨Z1116,Z4906,Z1116,Z1116⟩,⟨(R Z1813 u103 103),Z5508,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z6402,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3826,Z7835,(R u72 Z288 72)⟩,⟨(R u93 Z1281 93),Z5014,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z5667,Z1972,Z1972⟩,⟨Z2831,Z6556,Z2831,Z2831⟩⟩,⟨⟨Z512,(R (R Z4128 u20 20) u84 84),Z512,Z512⟩,⟨Z1425,Z5147,Z1425,Z1425⟩,⟨(R u44 Z2191 44),(R Z5958 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3030 124),(R Z6758 u68 68),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4367,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5375 u20 20) u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2358 109),Z6130,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3300,(R Z7187 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3613,(R Z7681 u64 64),(R Z87 u68 68)⟩,⟨Z1144,(R (R Z4941 u20 20) u84 84),Z1144,Z1144⟩,⟨(R u44 Z1832 44),Z5546,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3861,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1330,Z5056,Z1330,Z1330⟩,⟨(R (R u39 Z2002 39) u47 47),Z5720,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u56 Z2859 56),Z6592,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z561 u79 79),Z4166,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1474 29),Z5181,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2239 u108 108),(R Z5994 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3087 124),(R Z6820 u68 68),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4518,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,(R (R Z5410 u20 20) u84 84),Z1639,Z1639⟩,⟨(R Z2482 u108 108),Z6192,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3337,Z7344,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,Z7735,(R u65 Z130 65)⟩,⟨Z1177,Z4964,Z1177,Z1177⟩,⟨(R (R Z1870 u68 68) u108 108),Z5593,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2713 113),Z6476,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,⟨Z1357,Z5091,Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z5759,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩,⟨⟨Z579,(R (R Z4270 u20 20) u84 84),Z579,Z579⟩,⟨(R u93 Z1496 93),(R (R Z5327 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6030,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6850 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z953,Z4566,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5442,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6232 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,Z7514,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R Z7587 u64 64),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z4668,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z5475,Z1762,Z1762⟩,⟨(R u49 Z2529 49),Z6366,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3741,(R Z7786 u64 64),(R Z269 u8 8)⟩,⟨(R u56 Z1210 56),Z4993,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1949,Z5637,Z1949,Z1949⟩,⟨(R Z2782 u120 120),(R Z6530 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z500,Z4094,Z500,Z500⟩,⟨Z1403,Z5122,Z1403,Z1403⟩,⟨Z2170,Z5845,Z2170,Z2170⟩,⟨Z2989,Z6696,Z2989,Z2989⟩⟩,⟨⟨(R Z696 u13 13),Z4314,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1532 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6090,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3242,Z6988,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7656,(R u1 Z39 1)⟩,⟨Z1124,Z4910,Z1124,Z1124⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z3842,(R Z7845 u64 64),Z292⟩,⟨(R u93 Z1293 93),Z5023,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z5693,Z1976,Z1976⟩,⟨(R (R Z2837 u103 103) u120 120),Z6564,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z524 15),Z4135,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1440,Z5155,Z1440,Z1440⟩,⟨(R u44 Z2198 44),(R Z5966 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3034 124),(R Z6768 u68 68),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4427,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5381 u20 20) u84 84),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2362 109),Z6148,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3309 124),Z7260,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7703,(R u1 Z91 1)⟩,⟨Z1148,(R (R Z4946 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u44 Z1836 44),Z5557,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2614 113),(R Z6448 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3874,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1342,(R (R Z5076 u20 20) u84 84),Z1342,Z1342⟩,⟨(R u39 Z2032 39),Z5733,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6600 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z565,Z4186,Z565,Z565⟩,⟨(R u93 Z1484 93),Z5192,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2244 44),(R Z6006 u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3096 124),(R Z6830 u68 68),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4528,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1650,Z5424,Z1650,Z1650⟩,⟨(R (R Z2486 u80 80) u108 108),Z6200,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3352,Z7349,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3679,(R Z7740 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨Z1182,Z4968,Z1182,Z1182⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5601,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2731,Z6484,Z2731,Z2731⟩⟩,⟨⟨Z471,(R (R Z4057 u20 20) u84 84),Z471,Z471⟩,⟨Z1362,Z5096,Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z5773,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2968 u60 60),Z6664,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4277 u20 20) u84 84),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1500,(R (R Z5333 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6046,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3179 u64 64),(R (R Z6855 u64 64) u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4587,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z6254,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,Z7523,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z7542,(R u1 Z5 1)⟩,⟨(R Z983 u84 84),Z4602,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1749,Z5458,Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z6274,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R Z7758 u64 64),(R u1 Z206 1)⟩,⟨Z1193,Z4977,Z1193,Z1193⟩,⟨Z1924,Z5608,Z1924,Z1924⟩,⟨(R u56 Z2749 56),Z6498,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z485,Z4066,Z485,Z485⟩,⟨Z1383,Z5105,Z1383,Z1383⟩,⟨Z2136,Z5788,Z2136,Z2136⟩,⟨(R u124 Z2973 124),Z6674,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4288 u20 20) u84 84),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z5340 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6062,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,(R (R Z6873 u64 64) u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3533,Z7634,(R u65 Z27 65)⟩,⟨Z1095,Z4691,Z1095,Z1095⟩,⟨(R u39 Z1772 39),Z5492,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2550 113),Z6380,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3773,Z7803,Z281⟩,⟨(R u72 Z1235 72),Z5002,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1960,Z5653,Z1960,Z1960⟩,⟨Z2787,Z6538,Z2787,Z2787⟩⟩,⟨⟨Z505,Z4102,Z505,Z505⟩,⟨Z1410,Z5133,Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z5899,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3012,(R Z6706 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R Z720 u80 80),Z4328,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1552,(R (R Z5364 u20 20) u84 84),Z1552,Z1552⟩,⟨(R u45 Z2335 45),Z6102,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3261,Z7064,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,Z7663,(R u1 Z45 1)⟩,⟨Z1134,Z4916,Z1134,Z1134⟩,⟨Z1825,Z5535,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z6426,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3849,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1311,Z5040,Z1311,Z1311⟩,⟨(R u39 Z1987 39),Z5710,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2844 56),Z6578,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,⟨(R u124 Z1449 124),Z5163,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2230,(R Z5980 u68 68),Z2230,Z2230⟩,⟨Z3044,(R Z6775 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4466,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1592 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),(R Z6168 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,Z7320,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z7723,(R u1 Z103 1)⟩,⟨Z1165,Z4953,Z1165,Z1165⟩,⟨Z1850,Z5571,Z1850,Z1850⟩,⟨(R (R Z2652 u20 20) u60 60),Z6458,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R Z5082 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u56 Z2044 56),Z5742,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2907 49),Z6614,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4258 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1489 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2253 44),(R Z6016 u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6839 u68 68),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z927,Z4536,Z927,Z927⟩,⟨(R Z1657 u80 80),Z5432,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2494 49),Z6214,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3372,(R Z7376 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,Z7552,(R u1 Z11 1)⟩,⟨Z988,Z4618,Z988,Z988⟩,⟨Z1754,Z5464,Z1754,Z1754⟩,⟨Z2522,(R Z6290 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3729,(R Z7767 u64 64),(R u65 Z233 65)⟩,⟨Z1197,Z4981,Z1197,Z1197⟩,⟨Z1939,Z5616,Z1939,Z1939⟩,⟨Z2769,Z6512,Z2769,Z2769⟩⟩,⟨⟨Z491,Z4078,Z491,Z491⟩,⟨Z1391,Z5110,Z1391,Z1391⟩,⟨Z2145,Z5805,Z2145,Z2145⟩,⟨Z2979,Z6682,Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z4295 u20 20) u84 84),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1509 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z6072,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R (R Z6882 u64 64) u68 68),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,Z7643,(R u65 Z31 65)⟩,⟨Z1111,Z4731,Z1111,Z1111⟩,⟨Z1799,Z5498,Z1799,Z1799⟩,⟨(R u113 Z2554 113),Z6390,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3799,(R Z7811 u64 64),(R u72 Z285 72)⟩,⟨(R u29 Z1255 29),Z5007,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z5661,Z1967,Z1967⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6550,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z509,Z4118,Z509,Z509⟩,⟨Z1414,Z5142,Z1414,Z1414⟩,⟨Z2187,Z5939,Z2187,Z2187⟩,⟨(R u124 Z3026 124),(R Z6738 u68 68),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 (R u15 Z732 15) 16),Z4352,(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5371 u20 20) u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2339 45),Z6122,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3294,Z7163,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z7678,(R u65 Z69 65)⟩,⟨Z1140,(R (R Z4938 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u44 Z1829 44),Z5541,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3855,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1322,Z5046,Z1322,Z1322⟩,⟨(R (R u39 Z1998 39) u47 47),Z5716,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u56 Z2852 56),Z6586,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z558,Z4155,Z558,Z558⟩,⟨(R u124 Z1458 124),Z5176,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2236 u108 108),(R Z5988 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3082 124),(R Z6813 u68 68),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4514,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1618 16),(R (R Z5403 u20 20) u84 84),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6184,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3326,Z7339,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R Z7729 u64 64),(R u65 Z127 65)⟩,⟨Z1172,Z4959,Z1172,Z1172⟩,⟨(R Z1867 u68 68),Z5580,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2681,Z6470,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5088,Z1354,Z1354⟩,⟨(R u72 Z2074 72),Z5754,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2934 113),Z6624,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4262 u20 20) u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1493 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6024 u68 68),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6844 u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z933 u84 84),Z4550,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5437,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6226,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3422,Z7493,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7560 u64 64),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),Z4652,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1759,Z5471,Z1759,Z1759⟩,⟨(R u49 Z2526 49),Z6358,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z265,Z3735,Z7782,Z265⟩,⟨Z1201,Z4986,Z1201,Z1201⟩,⟨Z1946,Z5632,Z1946,Z1946⟩,⟨Z2779,Z6520,Z2779,Z2779⟩⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,⟨Z1395,Z5117,Z1395,Z1395⟩,⟨(R u44 Z2152 44),Z5816,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2986 124),Z6690,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z671,(R (R Z4308 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6951,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R Z7651 u64 64),(R u1 Z36 1)⟩,⟨Z1117,Z4907,Z1117,Z1117⟩,⟨(R Z1814 u103 103),Z5510,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z6404,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3827,(R Z7836 u64 64),(R u72 Z289 72)⟩,⟨(R u93 Z1286 93),Z5015,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z5671,Z1973,Z1973⟩,⟨(R (R Z2834 u103 103) u120 120),Z6558,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z513 15),Z4130,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5148,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2192 44),(R Z5960 u68 68),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3031 124),(R Z6759 u68 68),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4402,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1566 29),(R (R Z5376 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2359 109),Z6134,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3302 124),Z7207,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7684 u64 64),Z88⟩,⟨Z1145,(R (R Z4942 u20 20) u84 84),Z1145,Z1145⟩,⟨(R u44 Z1833 44),Z5549,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2605 113),Z6442,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3866,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1332,(R (R Z5073 u20 20) u84 84),Z1332,Z1332⟩,⟨(R (R u39 Z2003 39) u47 47),Z5723,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6594,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z562,Z4170,Z562,Z562⟩,⟨(R u29 Z1477 29),Z5182,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2240 u108 108),(R Z5996 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3089 124),(R Z6823 u68 68),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4519,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1641,(R (R Z5411 u20 20) u84 84),Z1641,Z1641⟩,⟨(R (R Z2483 u80 80) u108 108),Z6194,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3339,Z7345,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3672,Z7736,(R Z139 u68 68)⟩,⟨Z1179,Z4965,Z1179,Z1179⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6478,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,Z4050,Z465,Z465⟩,⟨Z1358,Z5092,Z1358,Z1358⟩,⟨(R u45 Z2089 45),Z5760,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2952,Z6658,Z2952,Z2952⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4271 u20 20) u84 84),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1497 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z6034,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6851 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z954,Z4567,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6238,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,Z7517,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R Z7596 u64 64),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z4670,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,Z5476,Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z6368,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3756,Z7787,(R Z270 u8 8)⟩,⟨(R u56 Z1216 56),Z4996,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1950,Z5641,Z1950,Z1950⟩,⟨(R Z2783 u120 120),(R Z6531 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z501,Z4095,Z501,Z501⟩,⟨Z1406,Z5125,Z1406,Z1406⟩,⟨Z2171,Z5846,Z2171,Z2171⟩,⟨Z2990,(R Z6698 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z714,Z4316,Z714,Z714⟩,⟨(R u93 Z1533 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6092,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3246,(R Z6991 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,Z7658,(R u1 Z41 1)⟩,⟨Z1128,Z4911,Z1128,Z1128⟩,⟨(R u44 Z1820 44),Z5526,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2577 49),Z6414,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,Z3843,Z7846,Z293⟩,⟨(R u93 Z1299 93),Z5027,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1978 39),Z5696,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6566 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z4138,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1442,Z5156,Z1442,Z1442⟩,⟨(R u44 Z2199 44),(R Z5968 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3035 124),(R Z6770 u68 68),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4430,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1580 93),(R (R Z5383 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6150,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3314 u120 120),Z7284,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z7704 u64 64),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z4947 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1837,Z5558,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6450,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3875,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1343,(R (R Z5077 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5736,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6606,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z567,Z4187,Z567,Z567⟩,⟨(R u93 Z1485 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2246 44),(R Z6008 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6831 u68 68),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4530,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1653 u80 80),Z5425,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6202,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3353,Z7351,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3680,Z7742,(R Z165 u20 20)⟩,⟨Z1183,Z4970,Z1183,Z1183⟩,⟨(R u109 Z1905 109),Z5602,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6486,Z2734,Z2734⟩⟩,⟨⟨Z472,(R (R Z4058 u20 20) u84 84),Z472,Z472⟩,⟨Z1368,Z5097,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z5777,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2969 u60 60),Z6666,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4278 u20 20) u84 84),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1501 29),(R (R Z5334 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6050,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3180 u64 64),(R Z6857 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4593,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1734,Z5452,Z1734,Z1734⟩,⟨(R u113 Z2513 113),Z6258,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7530 u64 64),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,Z7543,(R u1 Z7 1)⟩,⟨(R Z984 u84 84),Z4614,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1750,Z5459,Z1750,Z1750⟩,⟨(R u113 Z2518 113),Z6278,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,Z7761,(R u65 Z221 65)⟩,⟨Z1194,Z4978,Z1194,Z1194⟩,⟨Z1928,Z5610,Z1928,Z1928⟩,⟨(R u56 Z2750 56),Z6500,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z486,Z4070,Z486,Z486⟩,⟨Z1386,Z5106,Z1386,Z1386⟩,⟨(R u44 Z2138 44),Z5796,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z2975 124),Z6676,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4292 u20 20) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z6066,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R Z6874 u68 68),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,Z7638,(R u65 Z28 65)⟩,⟨Z1101,Z4692,Z1101,Z1101⟩,⟨(R u39 Z1782 39),Z5493,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2551 113),Z6382,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3793,Z7804,Z282⟩,⟨(R u72 Z1241 72),Z5003,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1962,Z5654,Z1962,Z1962⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6540,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z506,Z4104,Z506,Z506⟩,⟨Z1411,Z5138,Z1411,Z1411⟩,⟨(R Z2184 u108 108),Z5907,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,(R Z6708 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z721 u80 80),Z4334,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R (R Z5366 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z6106,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3263,Z7087,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3586,Z7673,(R u65 Z66 65)⟩,⟨Z1137,Z4919,Z1137,Z1137⟩,⟨(R u44 Z1826 44),Z5536,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2588 49),Z6428,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3850,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1315,Z5041,Z1315,Z1315⟩,⟨(R u39 Z1989 39),Z5711,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2846 56),Z6580,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z547,Z4150,Z547,Z547⟩,⟨Z1451,Z5164,Z1451,Z1451⟩,⟨Z2232,(R Z5982 u68 68),Z2232,Z2232⟩,⟨Z3051,(R (R Z6778 u64 64) u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4474,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5397 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z6170,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3323,Z7332,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7724,(R u1 Z104 1)⟩,⟨Z1167,Z4954,Z1167,Z1167⟩,⟨Z1856,Z5575,Z1856,Z1856⟩,⟨(R u124 Z2662 124),Z6460,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z5083 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2067,Z5745,Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z6616,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4259 u20 20) u84 84),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1490 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2255 44),(R Z6018 u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6840 u68 68),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4546,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1658 u80 80),Z5433,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2496 49),Z6216,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3373,Z7383,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z7557,(R u1 Z12 1)⟩,⟨Z1042,Z4619,Z1042,Z1042⟩,⟨Z1755,Z5466,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z6292 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3730,Z7770,Z244⟩,⟨Z1198,Z4982,Z1198,Z1198⟩,⟨Z1940,Z5618,Z1940,Z1940⟩,⟨Z2770,Z6514,Z2770,Z2770⟩⟩,⟨⟨Z492,Z4079,Z492,Z492⟩,⟨Z1392,Z5113,Z1392,Z1392⟩,⟨(R u44 Z2148 44),Z5806,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u124 Z2983 124),Z6683,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4296 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5346 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),Z6078,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z6896,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,Z7646,(R u65 Z32 65)⟩,⟨Z1112,Z4732,Z1112,Z1112⟩,⟨Z1800,Z5501,Z1800,Z1800⟩,⟨(R u113 Z2555 113),(R Z6398 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3800,(R Z7814 u64 64),(R u72 Z286 72)⟩,⟨(R u29 Z1260 29),Z5010,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,Z5663,Z1969,Z1969⟩,⟨(R u39 Z2807 39),Z6552,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z510,Z4119,Z510,Z510⟩,⟨Z1416,Z5143,Z1416,Z1416⟩,⟨(R Z2188 u108 108),(R Z5954 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3028 124),(R Z6748 u68 68),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4362,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1557 29),(R (R Z5372 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),Z6126,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3296 124),Z7165,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7679,(R u65 Z70 65)⟩,⟨Z1142,(R (R Z4939 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1830,Z5542,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3856,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1323,Z5049,Z1323,Z1323⟩,⟨(R (R u39 Z1999 39) u47 47),Z5718,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u56 Z2853 56),Z6588,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z559 u79 79),Z4162,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1460 u84 84),Z5177,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2237 u108 108),(R Z5990 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3083 124),(R Z6818 u68 68),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4515,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1623 16),(R (R Z5406 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2469,Z6186,Z2469,Z2469⟩,⟨Z3328,Z7341,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R Z7731 u64 64),(R u65 Z128 65)⟩,⟨Z1173,Z4960,Z1173,Z1173⟩,⟨(R (R Z1868 u68 68) u108 108),Z5586,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),Z6472,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1355,Z5089,Z1355,Z1355⟩,⟨(R (R Z2077 u103 103) u120 120),Z5755,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2939 113),(R Z6628 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4266 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1494 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z6026 u64 64) u68 68),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6847 u64 64) u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z934,Z4551,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6228,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,Z7501,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7567,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z4654,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z5472,Z1760,Z1760⟩,⟨(R u49 Z2527 49),Z6362,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3738,Z7783,Z267⟩,⟨Z1203,Z4989,Z1203,Z1203⟩,⟨Z1947,Z5633,Z1947,Z1947⟩,⟨Z2780,Z6524,Z2780,Z2780⟩⟩,⟨⟨Z498,Z4086,Z498,Z498⟩,⟨Z1396,Z5118,Z1396,Z1396⟩,⟨Z2156,Z5841,Z2156,Z2156⟩,⟨(R u124 Z2987 124),Z6692,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4310 u20 20) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1530 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2328 109),Z6086,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6971,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,Z7654,(R u1 Z37 1)⟩,⟨Z1119,Z4908,Z1119,Z1119⟩,⟨Z1815,Z5511,Z1815,Z1815⟩,⟨Z2574,Z6408,Z2574,Z2574⟩⟩,⟨⟨Z290,Z3829,(R Z7839 u64 64),Z290⟩,⟨(R u93 Z1287 93),Z5016,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z5675,Z1974,Z1974⟩,⟨(R Z2835 u120 120),Z6560,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u15 Z518 15),Z4131,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5150,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2193 44),(R Z5962 u68 68),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z3032 124),(R (R Z6763 u64 64) u68 68),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4414,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5377 u20 20) u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2360 109),Z6138,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3303 124),Z7233,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7696 u64 64),(R u1 Z89 1)⟩,⟨Z1146,(R (R Z4943 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1834,Z5550,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3868,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1335,(R (R Z5074 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2030,Z5724,Z2030,Z2030⟩,⟨(R (R u56 Z2862 56) u64 64),Z6596,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z563 u79 79),Z4172,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1481 29),Z5185,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2241,(R Z5998 u68 68),Z2241,Z2241⟩,⟨(R u124 Z3091 124),(R Z6824 u68 68),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨Z1643,Z5421,Z1643,Z1643⟩,⟨(R (R Z2484 u80 80) u108 108),Z6196,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3341,Z7347,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3675,Z7737,(R (R Z162 u8 8) u20 20)⟩,⟨Z1180,Z4966,Z1180,Z1180⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5598,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),Z6480,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,Z4051,Z466,Z466⟩,⟨Z1359,Z5093,Z1359,Z1359⟩,⟨(R u45 Z2090 45),Z5768,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4274 u20 20) u84 84),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1498 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2309 45),Z6036,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6852 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z957 u20 20),Z4568,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5444,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6242,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,Z7518,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,Z7618,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z4671,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z5479,Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6370,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3763,Z7789,(R u72 Z275 72)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4997,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1954,Z5645,Z1954,Z1954⟩,⟨(R Z2784 u120 120),(R Z6532 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z502,Z4096,Z502,Z502⟩,⟨Z1407,Z5126,Z1407,Z1407⟩,⟨Z2179,Z5852,Z2179,Z2179⟩,⟨Z2992,(R Z6700 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z715,Z4318,Z715,Z715⟩,⟨(R u93 Z1534 93),(R (R Z5361 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z6094,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3258,Z7027,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7659 u64 64),(R u1 Z42 1)⟩,⟨Z1131,Z4912,Z1131,Z1131⟩,⟨Z1821,Z5527,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6416,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,Z3845,(R Z7847 u64 64),Z298⟩,⟨Z1304,Z5028,Z1304,Z1304⟩,⟨(R u39 Z1981 39),Z5700,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2839 u103 103),(R Z6568 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z536,Z4142,Z536,Z536⟩,⟨(R u124 Z1443 124),Z5158,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2205,(R Z5974 u68 68),Z2205,Z2205⟩,⟨Z3037,(R Z6771 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R u16 Z790 16),Z4435,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1581 93),(R (R Z5384 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6154,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3317,Z7285,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z7707,(R u1 Z100 1)⟩,⟨Z1155,(R (R Z4950 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u44 Z1838 44),Z5566,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2616 113),Z6452,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3876,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1344,(R (R Z5078 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5737,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2893,Z6608,Z2893,Z2893⟩⟩,⟨⟨Z568,(R (R Z4254 u20 20) u84 84),Z568,Z568⟩,⟨(R u93 Z1486 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2247 44),(R Z6010 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3100 124),(R Z6834 u68 68),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4531,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1654,Z5426,Z1654,Z1654⟩,⟨(R u49 Z2490 49),Z6204,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3355,(R Z7352 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3682,Z7754,(R (R Z166 u8 8) u20 20)⟩,⟨Z1184,Z4972,Z1184,Z1184⟩,⟨(R u109 Z1906 109),Z5603,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2736 56),(R Z6490 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z475,(R (R Z4059 u20 20) u84 84),Z475,Z475⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z5778,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u60 60),Z6668,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4280 u20 20) u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1502 29),(R (R Z5335 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6054,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3181 u64 64),(R Z6858 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z979,Z4595,Z979,Z979⟩,⟨Z1735,Z5454,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6262,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z7531,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7544,(R u1 Z8 1)⟩,⟨(R Z985 u84 84),Z4615,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1751,Z5462,Z1751,Z1751⟩,⟨(R u113 Z2519 113),Z6282,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,(R Z7762 u64 64),(R u65 Z226 65)⟩,⟨Z1195,Z4979,Z1195,Z1195⟩,⟨Z1936,Z5611,Z1936,Z1936⟩,⟨Z2754,Z6504,Z2754,Z2754⟩⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,⟨Z1388,Z5108,Z1388,Z1388⟩,⟨(R u44 Z2139 44),Z5797,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z2976 124),Z6678,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4293 u20 20) u84 84),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1507 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),Z6068,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R Z6876 u68 68),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,Z7641,(R u65 Z29 65)⟩,⟨Z1107,Z4702,Z1107,Z1107⟩,⟨(R u39 Z1783 39),Z5494,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2552 113),Z6384,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3794,Z7808,Z283⟩,⟨(R (R Z1249 u84 84) u120 120),Z5005,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1963,Z5656,Z1963,Z1963⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6546,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z507,Z4114,Z507,Z507⟩,⟨Z1412,Z5139,Z1412,Z1412⟩,⟨(R Z2185 u108 108),Z5915,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3020 u60 60),(R Z6710 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z722,Z4336,Z722,Z722⟩,⟨(R u29 Z1554 29),(R (R Z5367 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2337 45),Z6114,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3291 124),(R Z7127 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7674,(R u65 Z67 65)⟩,⟨Z1138,Z4920,Z1138,Z1138⟩,⟨(R u44 Z1827 44),Z5537,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2589 49),Z6430,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3852,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1316,Z5042,Z1316,Z1316⟩,⟨(R u39 Z1993 39),Z5712,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u56 Z2847 56),Z6582,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,⟨(R u124 Z1452 124),Z5172,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2233,(R Z5984 u68 68),Z2233,Z2233⟩,⟨(R u124 Z3079 124),(R Z6798 u68 68),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4494,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u79 79),(R (R Z5398 u20 20) u84 84),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2435,Z6178,Z2435,Z2435⟩,⟨Z3324,Z7334,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,Z7725,(R u65 Z125 65)⟩,⟨Z1170,Z4955,Z1170,Z1170⟩,⟨(R Z1865 u108 108),Z5576,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2668 124),Z6462,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,(R (R Z5086 u20 20) u84 84),Z1351,Z1351⟩,⟨(R u72 Z2069 72),Z5746,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2928 113),Z6618,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z573,(R (R Z4260 u20 20) u84 84),Z573,Z573⟩,⟨(R u93 Z1491 93),(R (R Z5320 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2257 44),(R Z6020 u68 68),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6842 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z931 u84 84),Z4547,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5434,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6218,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3375,Z7390,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z7558,(R u1 Z14 1)⟩,⟨(R u29 Z1044 29),Z4620,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z5467,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6350,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3732,Z7771,Z247⟩,⟨Z1199,Z4984,Z1199,Z1199⟩,⟨Z1943,Z5620,Z1943,Z1943⟩,⟨Z2777,Z6516,Z2777,Z2777⟩⟩,⟨⟨Z495,Z4080,Z495,Z495⟩,⟨Z1393,Z5114,Z1393,Z1393⟩,⟨(R u44 Z2150 44),Z5809,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2984 124),Z6684,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4306 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z6911,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,Z7647,(R u65 Z34 65)⟩,⟨Z1114,(R (R Z4905 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z1812 u103 103),Z5502,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6400 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3823,Z7833,(R u72 Z287 72)⟩,⟨(R u29 Z1261 29),Z5011,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1971,Z5666,Z1971,Z1971⟩,⟨Z2828,Z6554,Z2828,Z2828⟩⟩,⟨⟨Z511,(R (R Z4126 u20 20) u84 84),Z511,Z511⟩,⟨Z1419,Z5146,Z1419,Z1419⟩,⟨Z2189,(R Z5956 u68 68),Z2189,Z2189⟩,⟨(R u124 Z3029 124),(R Z6753 u68 68),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4364,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5373 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6128,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3297 124),(R Z7166 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7680,(R u65 Z71 65)⟩,⟨Z1143,(R (R Z4940 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1831,Z5544,Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6438,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3857,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1327,Z5050,Z1327,Z1327⟩,⟨(R (R u39 Z2001 39) u47 47),Z5719,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u56 Z2856 56),Z6590,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4163,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1473 29),Z5178,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2238 u108 108),(R Z5992 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3085 124),(R Z6819 u68 68),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),(R (R Z5407 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2475,Z6190,Z2475,Z2475⟩,⟨Z3335,(R Z7342 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z7733,(R u65 Z129 65)⟩,⟨Z1175,Z4961,Z1175,Z1175⟩,⟨(R (R Z1869 u68 68) u108 108),Z5592,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),Z6474,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1356,Z5090,Z1356,Z1356⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,⟨Z2942,Z6654,Z2942,Z2942⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4269 u20 20) u84 84),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1495 93),(R (R Z5326 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6028 u64 64) u68 68),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6848 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,Z4552,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6230 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3430,Z7504,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7576,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4667,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z5474,Z1761,Z1761⟩,⟨(R u49 Z2528 49),Z6364,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3739,Z7785,(R Z268 u8 8)⟩,⟨(R u56 Z1205 56),Z4990,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1948,Z5636,Z1948,Z1948⟩,⟨(R Z2781 u120 120),Z6528,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z499,Z4087,Z499,Z499⟩,⟨Z1400,Z5120,Z1400,Z1400⟩,⟨Z2161,Z5842,Z2161,Z2161⟩,⟨(R u124 Z2988 124),Z6694,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z688,(R (R Z4312 u20 20) u84 84),Z688,Z688⟩,⟨(R u93 Z1531 93),(R (R Z5356 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6088,Z2329,Z2329⟩,⟨(R Z3237 u47 47),Z6987,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,Z7655,(R u1 Z38 1)⟩,⟨Z1122,Z4909,Z1122,Z1122⟩,⟨(R Z1817 u103 103),Z5516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6410,Z2575,Z2575⟩⟩,⟨⟨Z291,Z3830,Z7844,Z291⟩,⟨(R u93 Z1292 93),Z5022,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z5678,Z1975,Z1975⟩,⟨(R (R Z2836 u103 103) u120 120),Z6562,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z519 15),Z4132,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5152,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2197 44),(R Z5964 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3033 124),(R Z6767 u68 68),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4419,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1568 29),(R (R Z5380 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2361 109),Z6146,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3306,(R Z7247 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,Z7700,(R u1 Z90 1)⟩,⟨Z1147,(R (R Z4945 u20 20) u84 84),Z1147,Z1147⟩,⟨(R u44 Z1835 44),Z5554,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2613 113),(R Z6446 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3873,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1341,(R (R Z5075 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u39 Z2031 39),Z5732,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6598 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4183,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5186,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u44 Z2243 44),(R Z6000 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3093 124),(R (R Z6828 u64 64) u68 68),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z901,Z4527,Z901,Z901⟩,⟨Z1647,Z5422,Z1647,Z1647⟩,⟨(R Z2485 u80 80),Z6198,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3351,Z7348,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3677,Z7739,(R Z163 u8 8)⟩,⟨Z1181,Z4967,Z1181,Z1181⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5599,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2720 113),Z6482,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z469,Z4052,Z469,Z469⟩,⟨Z1360,Z5095,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z5769,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2967 u60 60),Z6662,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4276 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1499 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6038,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3158,(R Z6854 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R Z958 u20 20),Z4583,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6246,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z7521 u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,Z7625,(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),Z4672,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1770 39),Z5480,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2532 49),Z6372,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3765,(R Z7790 u64 64),(R u72 Z276 72)⟩,⟨Z1229,Z5000,Z1229,Z1229⟩,⟨Z1956,Z5646,Z1956,Z1956⟩,⟨Z2785,Z6534,Z2785,Z2785⟩⟩,⟨⟨Z503,Z4098,Z503,Z503⟩,⟨Z1408,Z5128,Z1408,Z1408⟩,⟨Z2180,Z5862,Z2180,Z2180⟩,⟨Z2997,Z6702,Z2997,Z2997⟩⟩,⟨⟨(R Z718 u80 80),Z4326,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5362 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),(R Z6098 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3259,Z7029,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,Z7661,(R u1 Z43 1)⟩,⟨Z1132,Z4914,Z1132,Z1132⟩,⟨Z1822,Z5532,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6418,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3847,(R Z7848 u64 64),Z300⟩,⟨Z1307,Z5036,Z1307,Z1307⟩,⟨(R u39 Z1983 39),Z5701,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2841 56),Z6570,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,⟨Z1445,Z5159,Z1445,Z1445⟩,⟨Z2209,(R Z5976 u68 68),Z2209,Z2209⟩,⟨Z3041,(R Z6773 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z793 16),Z4450,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1583 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2365 109),Z6156,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,(R Z7286 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R Z7711 u64 64),(R u1 Z101 1)⟩,⟨Z1158,(R (R Z4951 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1845,Z5567,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z6454,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R (R Z5079 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5738,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u49 Z2895 49),Z6610,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4256 u20 20) u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1487 93),(R (R Z5315 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2249 44),(R Z6012 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6835 u68 68),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z908,Z4532,Z908,Z908⟩,⟨(R Z1655 u80 80),Z5429,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),Z6210,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3357,(R Z7361 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3684,Z7755,(R (R Z167 u8 8) u20 20)⟩,⟨Z1187,Z4973,Z1187,Z1187⟩,⟨(R u109 Z1917 109),Z5606,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2746 56),Z6494,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z478,Z4062,Z478,Z478⟩,⟨Z1370,Z5101,Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z5781,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2971,(R Z6670 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z594,(R (R Z4286 u20 20) u84 84),Z594,Z594⟩,⟨(R u29 Z1503 29),(R (R Z5338 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),Z6056,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3182 u64 64),(R Z6869 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z980,Z4596,Z980,Z980⟩,⟨Z1736,Z5455,Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z6270,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7540,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38353 ok38353)
