import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s21673 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822320292945868685340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416605737) (lf 9372081006510169096264) (lf 35737416605737) (lf 35737416605737)) (lf 925777) (lf 140204444672183)) (node (node (lf 1425546) (lf 1144024264971190312) (lf 1425546) (lf 1425546)) (node (lf 135802102669491) (lf 8560117987306438590472) (lf 135802102669491) (lf 135802102669491)) (lf 1810525) (lf 3490073)) (node (node (lf 19193643030) (lf 9372080991117006307372) (lf 19193643030) (lf 19193643030)) (node (lf 8389107757) (lf 130852890460196) (lf 8389107757) (lf 8389107757)) (lf 15503777959) (lf 3440987)) (node (node (lf 89464347826477860678565896) (lf 8855301946572114755638) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007083520135) (lf 111225344864161882050265136) (lf 1008906378532118582))) (node (node (node (lf 10000343173) (lf 783720896249823272) (lf 10000343173) (lf 10000343173)) (node (lf 131954281685166) (lf 9371954913417183887446) (lf 131954281685166) (lf 131954281685166)) (lf 1744981) (lf 2039929)) (node (node (lf 1220629) (lf 1144046255204073512) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 129751499767816) (lf 3825655861) (lf 3825655861)) (lf 15101321431) (lf 3162407)) (node (node (lf 1400995) (lf 8855401021365870575662) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 108863462883376) (lf 8523358271) (lf 8523358271)) (lf 1117020816129425608) (lf 3457393)) (node (node (lf 59926672416781) (lf 9150548930943806783542) (lf 59926672416781) (lf 59926672416781)) (lf 57729796874249) (lf 16577896691) (lf 1135017065582231619))) (node (node (node (lf 1368199) (lf 1144009971319816232) (lf 1368199) (lf 1368199)) (node (lf 93089501971846011145191444) (lf 76974940848136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1098995421161226388) (lf 14020088509751603462204)) (node (node (lf 954862087049461892) (lf 9297978762848117375020) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120639529) (lf 101165002326036) (lf 8120639529) (lf 8120639529)) (lf 1925349) (lf 3424567)) (node (node (lf 30239724216359) (lf 9150449850652492824628) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 114361557975096) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 139104396091621) (lf 3408255)) (node (node (lf 6936768500368374268044) (lf 9150485886046581620800) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1044949476249731208) (lf 136905641320661) (lf 1135043453861691459))) (node (node (node (lf 1400971) (lf 1135007169977434152) (lf 1400971) (lf 1400971)) (node (lf 134702322458773) (lf 6494001586253917896712) (lf 134702322458773) (lf 134702322458773)) (lf 1108007568553951430) (lf 3187075)) (node (node (lf 3825393673) (lf 8265096202707324796972) (lf 3825393673) (lf 3825393673)) (node (lf 1564861) (lf 114359276273686) (lf 1564861) (lf 1564861)) (lf 15906676901) (lf 3440975)) (node (node (lf 26940786663433) (lf 9150548929844295155764) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 134153707094086) (lf 1663171) (lf 1663171)) (lf 7584210991) (lf 138546787147816)) (node (node (lf 12819243183) (lf 7896161336625625464904) (lf 12819243183) (lf 12819243183)) (lf 1062963874826322060) (lf 9298276040563618513076) (lf 9150359765465805717532)))) (node (node (node (node (lf 1138823) (lf 9150485866255372320796) (lf 1138823) (lf 1138823)) (node (lf 62126769446957) (lf 8855446078252865290324) (lf 62126769446957) (lf 62126769446957)) (lf 15101206729) (lf 140204310421719)) (node (node (lf 5436219405) (lf 1144030862041055272) (lf 5436219405) (lf 5436219405)) (node (lf 135802102669463) (lf 107761266884616) (lf 135802102669463) (lf 135802102669463)) (lf 6241820701) (lf 3440925)) (node (node (lf 19193643030) (lf 7896026214343152943150) (lf 19193643030) (lf 19193643030)) (node (lf 12953559197) (lf 96768163708966) (lf 12953559197) (lf 12953559197)) (lf 66527500509225) (lf 3375457)) (node (node (lf 7181017131) (lf 7896107283534492270646) (lf 7181017131) (lf 7181017131)) (lf 8486466154191170060422) (lf 132507192107241) (lf 900825483422728227))) (node (node (node (lf 11074117765) (lf 900814488306286632) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 9298276023513268551766) (lf 12282405043) (lf 12282405043)) (lf 12544308434414017740820) (lf 136905775554745)) (node (node (lf 3556941829) (lf 7084333445201925619756) (lf 3556941829) (lf 3556941829)) (node (lf 66524816023607) (lf 96766418878476) (lf 66524816023607) (lf 66524816023607)) (lf 1843297) (lf 3391789)) (node (node (lf 88255274378863047984037892) (lf 8855446057362144362542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516143) (lf 127555160834096) (lf 516143) (lf 516143)) (lf 15906726059) (lf 3449251)) (node (node (lf 90673421184014633310388236) (lf 9150593966940080570422) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 110514274869385) (lf 16577880243) (lf 1144030862041055299))) (node (node (node (lf 13356032135) (lf 1008905279020367912) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 6789077433839769534472) (lf 101716973740197) (lf 101716973740197)) (lf 65426780905495) (lf 139104060407996)) (node (node (lf 450583) (lf 8265006130714777223212) (lf 450583) (lf 450583)) (node (lf 136902151184565) (lf 134150351650836) (lf 136902151184565) (lf 136902151184565)) (lf 1990891) (lf 3375425)) (node (node (lf 88859811120682653817520134) (lf 8265042163909842763828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 129754720993336) (lf 12953575609) (lf 12953575609)) (lf 16175177901) (lf 3539327)) (node (node (lf 8707709974640019669132) (lf 8265096213702441074752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14027415749) (lf 134706483601589) (lf 900805692213231644))) (node (node (node (lf 3020136461) (lf 963875879145439272) (lf 3020136461) (lf 3020136461)) (node (lf 9002839869819446395028) (lf 8560036922513145774088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108007568553853078) (lf 3449251)) (node (node (lf 153935386165268) (lf 8855401020266358947884) (lf 153935386165268) (lf 153935386165268)) (node (lf 1564843) (lf 6494001601647080685604) (lf 1564843) (lf 1564843)) (lf 7449927719) (lf 3391829)) (node (node (lf 57727112241161) (lf 9150593965840568942644) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565910645915652) (lf 1704016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140203907735783) (lf 1008900880973979692)) (node (node (lf 16040452267) (lf 8855401035659521736776) (lf 16040452267) (lf 16040452267)) (lf 7449747527) (lf 9298276040562678857908) (lf 7895990175650529263644)))) (node (node (node (node (lf 1204363) (lf 8855401011470265925660) (lf 1204363) (lf 1204363)) (node (lf 7583703081) (lf 9150666041026793046100) (lf 7583703081) (lf 7583703081)) (lf 131956429430984) (lf 140204310192311)) (node (node (lf 149538950479884) (lf 1135024762163740712) (lf 149538950479884) (lf 149538950479884)) (node (lf 9076653869361651925158) (lf 8560226073697495678984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16980386013) (lf 3359007)) (node (node (lf 1835200) (lf 7896071250339426730030) (lf 1835200) (lf 1835200)) (node (lf 16980091061) (lf 114360350015526) (lf 16980091061) (lf 16980091061)) (lf 136904835915977) (lf 3490145)) (node (node (lf 11745452171) (lf 9298059833138968330294) (lf 11745452171) (lf 11745452171)) (lf 57729259987013) (lf 132507057856689) (lf 1008911876090257472))) (node (node (node (lf 1543577607) (lf 1080958476085461032) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 9298240000213807661152) (lf 16308953267) (lf 16308953267)) (lf 117112149942421) (lf 1121531563521933496)) (node (node (lf 117108525670547) (lf 7896017206044386557996) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 108861046964236) (lf 4362543157) (lf 4362543157)) (lf 23623114832) (lf 3457327)) (node (node (lf 125906229502117) (lf 7896026217641687826484) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 134152230699056) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 3391869)) (node (node (lf 130304007577771) (lf 9298239977124063477814) (lf 130304007577771) (lf 130304007577771)) (lf 128107132035269) (lf 68727329415221) (lf 1135024762163740739))) (node (node (node (lf 598025) (lf 1144013269854748712) (lf 598025) (lf 598025)) (node (lf 134702322573461) (lf 82472499068936) (lf 134702322573461) (lf 134702322573461)) (lf 1540295949585793046) (lf 210015244697662)) (node (node (lf 118209782145171) (lf 9371810775139363586092) (lf 118209782145171) (lf 118209782145171)) (node (lf 136352328261812) (lf 6493992586751244533782) (lf 136352328261812) (lf 136352328261812)) (lf 7852564517) (lf 3547567)) (node (node (lf 1035927981531652258) (lf 9371846808334429126708) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953526449) (lf 108864805060676) (lf 12953526449) (lf 12953526449)) (lf 16980484269) (lf 1008892084880957468)) (node (node (lf 11142328850567662002218) (lf 9371909865326282195008) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 13624713357) (lf 136905641205973) (lf 6641602571436743295004))) (node (node (node (lf 95118293049477) (lf 1135012667535654952) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772796967) (lf 7305703361494888349704) (lf 31339772796967) (lf 31339772796967)) (lf 190221686292554) (lf 3383707)) (node (node (lf 1279055281468375052) (lf 8855446056262632734764) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362575925) (lf 6789194542823244169252) (lf 4362575925) (lf 4362575925)) (lf 16577798375) (lf 3359063)) (node (node (lf 31338833158153) (lf 9298239976024551850036) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369674949) (lf 1949806) (lf 15369674949) (lf 15369674949)) (lf 140203773452463) (lf 1008901980485607470)) (node (node (lf 35737416622125) (lf 8855446071655795523656) (lf 35737416622125) (lf 35737416622125)) (lf 183625824469066) (lf 66528440148023) (lf 9371756723147742019612)))) (node (node (node (node (lf 2483101701) (lf 8855446047466539712540) (lf 2483101701) (lf 2483101701)) (node (lf 132504104607919) (lf 9372081013107238862932) (lf 132504104607919) (lf 132504104607919)) (lf 14295916691) (lf 9372063017957968232630)) (node (node (lf 12013707411) (lf 1135030259721961512) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 135249057988616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832803997) (lf 3490079)) (node (node (lf 352291) (lf 9150485876150976970798) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 7674674293757002055728) (lf 1564735) (lf 1564735)) (lf 136905372803273) (lf 3342691)) (node (node (lf 26941055131661) (lf 9298113876334496874550) (lf 26941055131661) (lf 26941055131661)) (lf 57729259986953) (lf 8892402629997261095088) (lf 1144019866924638272))) (node (node (node (lf 10134560903) (lf 864786790262095912) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412501) (lf 9372081019704308629600) (lf 64324987412501) (lf 64324987412501)) (lf 134704470204565) (lf 2072701)) (node (node (lf 117110136348821) (lf 9371756731943835041836) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 7674521155976508391444) (lf 8120639541) (lf 8120639541)) (lf 827459) (lf 3424565)) (node (node (lf 1026915284114751620) (lf 7379562419573154644020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325167) (lf 108863999754296) (lf 17114325167) (lf 17114325167)) (lf 16175177963) (lf 3506557)) (node (node (lf 97318390243469) (lf 9372080996614564446262) (lf 97318390243469) (lf 97318390243469)) (lf 936859236700815496) (lf 66528305913909) (lf 1135030259721961539))) (node (node (node (lf 109960357789828) (lf 963870381587218472) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 90169080578056) (lf 101716973625493) (lf 101716973625493)) (lf 135804116164759) (lf 140204243271870)) (node (node (lf 117659959222418) (lf 8855337969871575646252) (lf 117659959222418) (lf 117659959222418)) (node (lf 516147) (lf 96767089967126) (lf 516147) (lf 516147)) (lf 15638241477) (lf 3293511)) (node (node (lf 31338833174565) (lf 9298113875234985246772) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 1605700) (lf 614467) (lf 614467)) (lf 69826572574823) (lf 1144000075715338268)) (node (node (lf 131403519221931) (lf 9371954901322555981888) (lf 131403519221931) (lf 131403519221931)) (lf 15906611397) (lf 139104664461493) (lf 7822194192156302082076))) (node (node (node (lf 774704907278172292) (lf 1008916274136809512) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93694038668630720082395158) (lf 8781442887394336833544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827027) (lf 3522833)) (node (node (lf 10478164998020038557708) (lf 9298239971626505338924) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074925) (lf 101166076067876) (lf 4094074925) (lf 4094074925)) (lf 16040911047) (lf 3490135)) (node (node (lf 57728186064937) (lf 9372080995515052818484) (lf 57728186064937) (lf 57728186064937)) (lf 5839069255) (lf 1974385) (lf 1008913530995081268)) (node (node (lf 3288719401) (lf 9298239987019668127816) (lf 3288719401) (lf 3288719401)) (lf 7583965257) (lf 136905775538391) (lf 9150404801462079504412))))) (node (node (node (node (node (lf 1106053) (lf 7896107269240841109532) (lf 1106053) (lf 1106053)) (node (lf 3288703017) (lf 8855401042256591503444) (lf 3288703017) (lf 3288703017)) (lf 6510223433) (lf 136905775440087)) (node (node (lf 1425542) (lf 1008922871206674472) (lf 1425542) (lf 1425542)) (node (lf 135802505339063) (lf 8707691939896383438856) (lf 135802505339063) (lf 135802505339063)) (lf 6510321749) (lf 3522841)) (node (node (lf 2342934) (lf 7896017207143898185774) (lf 2342934) (lf 2342934)) (node (lf 8389107741) (lf 6789194543922755797030) (lf 8389107741) (lf 8389107741)) (lf 1908841) (lf 3473755)) (node (node (lf 1400875) (lf 9150449851752004452406) (lf 1400875) (lf 1400875)) (lf 1035945575462789314) (lf 13577312605488510795824) (lf 1080963977066709046))) (node (node (node (lf 11074084997) (lf 810742494416699432) (lf 11074084997) (lf 11074084997)) (node (lf 131954281685164) (lf 9150666042126304673878) (lf 131954281685164) (lf 131954281685164)) (lf 12544308438262509879364) (lf 1693419988264583224)) (node (node (lf 3556941843) (lf 1135043453861691432) (lf 3556941843) (lf 3556941843)) (node (lf 66524279136309) (lf 7674521151578461880332) (lf 66524279136309) (lf 66524279136309)) (lf 17114603743) (lf 3309863)) (node (node (lf 1466531) (lf 9150548926545760272430) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 114361021104176) (lf 4228309039) (lf 4228309039)) (lf 1117024664621465800) (lf 3482023)) (node (node (lf 59926403915789) (lf 9298122883533751631926) (lf 59926403915789) (lf 59926403915789)) (lf 12101532530700077023300) (lf 16443662547) (lf 1144024264971190339))) (node (node (node (lf 1630343) (lf 864790088797028392) (lf 1630343) (lf 1630343)) (node (lf 93091568025198314593337380) (lf 76974940848136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9003002017000365523092) (lf 139104597410012)) (node (node (lf 954862087519248516) (lf 9371765739143089799212) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115288719541) (lf 114359142055956) (lf 106115288719541) (lf 106115288719541)) (lf 1990885) (lf 3359035)) (node (node (lf 30239321546759) (lf 9371810779537410097204) (lf 30239321546759) (lf 30239321546759)) (node (lf 1441187619047702576) (lf 135252279214136) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16175177957) (lf 3441023)) (node (node (lf 8707709976289488486564) (lf 9298059838636526469184) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 136905641320629) (lf 1144052852273938499))) (node (node (node (lf 1663115) (lf 1144014369366392872) (lf 1663115) (lf 1663115)) (node (lf 6936804533563976614036) (lf 6789149491433807593480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 999917328870719638) (lf 3293443)) (node (node (lf 3825377289) (lf 8855392013067104190508) (lf 3825377289) (lf 3825377289)) (node (lf 1548467) (lf 114359276273686) (lf 1548467) (lf 1548467)) (lf 16443547845) (lf 3457359)) (node (node (lf 57727649128487) (lf 9298122882434240004148) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728707) (lf 1622086) (lf 1728707) (lf 1728707)) (lf 8523735087) (lf 139646432772131)) (node (node (lf 16040468655) (lf 8855392028460266979400) (lf 16040468655) (lf 16040468655)) (lf 1062970472298791052) (lf 9298276040563618382004) (lf 9297933718055750565916)))) (node (node (node (node (lf 1204359) (lf 9298059818845317169180) (lf 1204359) (lf 1204359)) (node (lf 7583703085) (lf 9150593983432754987092) (lf 7583703085) (lf 7583703085)) (lf 16174948553) (lf 140204310421687)) (node (node (lf 5436219401) (lf 1008923970718318632) (lf 5436219401) (lf 5436219401)) (node (lf 135801968418967) (lf 108860778528776) (lf 135801968418967) (lf 135801968418967)) (lf 8389369885) (lf 3473693)) (node (node (lf 15101075613) (lf 8264961095818015064110) (lf 15101075613) (lf 15101075613)) (node (lf 16980123837) (lf 7674674288259443916838) (lf 16980123837) (lf 16980123837)) (lf 108807456308923179341512744) (lf 3408225)) (node (node (lf 11745468587) (lf 8265042165009354391606) (lf 11745468587) (lf 11745468587)) (lf 1035945575395639430) (lf 132507192107185) (lf 900825483422752832))) (node (node (node (lf 11074183301) (lf 954857684640038952) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 9372062999808240975958) (lf 12148170899) (lf 12148170899)) (lf 102762974726246480931749908) (lf 136905775456441)) (node (node (lf 5704687637) (lf 8855220876281263800364) (lf 5704687637) (lf 5704687637)) (node (lf 3825655849) (lf 96766418878476) (lf 3825655849) (lf 3825655849)) (lf 193520556802128) (lf 3457325)) (node (node (lf 88255274414891845003001860) (lf 9298167915131978907694) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 1441840) (lf 8523341871) (lf 8523341871)) (lf 16040943819) (lf 3187075)) (node (node (lf 90673421238059478307651596) (lf 9298167919530025418806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 128107132035271) (lf 1108019665060905138) (lf 1008923970718318659))) (node (node (node (lf 1122313) (lf 1080962874132037672) (lf 1122313) (lf 1122313)) (node (lf 101716973740181) (lf 7674521149379438624776) (lf 101716973740181) (lf 101716973740181)) (lf 1540295949585891398) (lf 1139544861982818492)) (node (node (lf 712727) (lf 8855301941074556616748) (lf 712727) (lf 712727)) (node (lf 105565532897460) (lf 1212436) (lf 105565532897460) (lf 105565532897460)) (lf 8929278100447367282850) (lf 3408193)) (node (node (lf 100617059360903) (lf 8855337974269622157364) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575601) (lf 130854232637496) (lf 12953575601) (lf 12953575601)) (lf 16980484325) (lf 864776894858919964)) (node (node (lf 8707709976289488437388) (lf 8855401031261475225664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15906513099) (lf 139104933028069) (lf 963856087935942684))) (node (node (node (lf 95118293049483) (lf 1008911876090232872) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857884217955877012) (lf 8781397851398063046664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 761939) (lf 3482023)) (node (node (lf 153935386165256) (lf 9150548925446248644652) (lf 153935386165256) (lf 153935386165256)) (node (lf 1466539) (lf 6789149506826970382372) (lf 1466539) (lf 1466539)) (lf 7986798631) (lf 3424597)) (node (node (lf 31339370061861) (lf 9298167918430513791028) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295834821) (lf 127557308317776) (lf 14295834821) (lf 14295834821)) (lf 132507192058031) (lf 1008913530458210348)) (node (node (lf 16040452263) (lf 9150548940839411433544) (lf 16040452263) (lf 16040452263)) (lf 7449698375) (lf 2023543) (lf 7379508363183486566428)))) (node (node (node (node (lf 1335435) (lf 9150548916650155622428) (lf 1335435) (lf 1335435)) (node (lf 7583834161) (lf 9298239993616737894484) (lf 7583834161) (lf 7583834161)) (lf 5839167571) (lf 135805189939383)) (node (node (lf 149538950479880) (lf 1144031961552699432) (lf 149538950479880) (lf 149538950479880)) (node (lf 9076653869361651925142) (lf 114358336749576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101304989) (lf 3408159)) (node (node (lf 15033958556) (lf 8855301942174068244526) (lf 15033958556) (lf 15033958556)) (node (lf 12684992669) (lf 127554489745446) (lf 12684992669) (lf 12684992669)) (lf 136905372803301) (lf 3514795)) (node (node (lf 15772016811) (lf 9371846809433940754486) (lf 15772016811) (lf 15772016811)) (lf 40136939708425) (lf 132506789224625) (lf 1080969471201927232))) (node (node (node (lf 2617319431) (lf 1116987273641295912) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 9372026976508780085344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 134704470319253) (lf 136905708437688)) (node (node (lf 117110136283283) (lf 8264952087519248678956) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023605) (lf 114358605185036) (lf 66524816023605) (lf 66524816023605)) (lf 15101321425) (lf 3506479)) (node (node (lf 125906229436549) (lf 8264961099116549947444) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 135251742343216) (lf 17114341567) (lf 17114341567)) (lf 68727060930667) (lf 3416479)) (node (node (lf 95119232770189) (lf 9372026953419035902006) (lf 95119232770189) (lf 95119232770189)) (lf 128106595131529) (lf 68727597867093) (lf 1144031961552699459))) (node (node (node (lf 4899282953) (lf 864791188308672552) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447589) (lf 6125057697579801018376) (lf 103916265447589) (lf 103916265447589)) (lf 12618104419007622332438) (lf 210015244632126)) (node (node (lf 118209782145159) (lf 7822320301741961707564) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 6494001593950499291158) (lf 516157) (lf 516157)) (lf 6778560549) (lf 3178821)) (node (node (lf 1035923583015338118) (lf 7896161325630509187124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 869299194305118384) (lf 108864805060676) (lf 869299194305118384) (lf 869299194305118384)) (lf 9298240007368016167084) (lf 1080949679992627228)) (node (node (lf 11142328850567662002214) (lf 8855446067257749012544) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 15906513093) (lf 136905641205941) (lf 6715389547731715719196))) (node (node (node (lf 10537246853) (lf 1144019866924613672) (lf 10537246853) (lf 10537246853)) (node (lf 31339772698647) (lf 7674638242969750470664) (lf 31339772698647) (lf 31339772698647)) (lf 1827037) (lf 3375377)) (node (node (lf 1279072873654419468) (lf 9150593961442522431532) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362575917) (lf 96768029491236) (lf 4362575917) (lf 4362575917)) (lf 15638257863) (lf 3408215)) (node (node (lf 57728185999397) (lf 9372026952319524274228) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295801989) (lf 1998964) (lf 14295801989) (lf 14295801989)) (lf 1144046262788374758) (lf 1135002771931029550)) (node (node (lf 3288719405) (lf 9150593976835685220424) (lf 3288719405) (lf 3288719405)) (lf 183625824469062) (lf 69826975162423) (lf 7379517370382741323804)))) (node (node (node (node (lf 4630618117) (lf 9298167905236374257692) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607917) (lf 8855446079352376918102) (lf 132504104607917) (lf 132504104607917)) (lf 16309215443) (lf 9150697582724241866934)) (node (node (lf 14161191059) (lf 1144037459110920232) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1114120) (lf 1515577) (lf 1515577)) (lf 2072797) (lf 3522847)) (node (node (lf 417827) (lf 9298059828740921819182) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 101166881374256) (lf 4362592311) (lf 4362592311)) (lf 9150666052579048063176) (lf 3211625)) (node (node (lf 24741897609229) (lf 9371900852629469298742) (lf 24741897609229) (lf 24741897609229)) (lf 57729796874309) (lf 1085498367919390896) (lf 963880277192015939))) (node (node (node (lf 11208302727) (lf 900815587817930792) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 9372063014101892137072) (lf 64325255864357) (lf 64325255864357)) (lf 1098999269653364932) (lf 1711436585663037500)) (node (node (lf 810733704834072708) (lf 7379517379178834346028) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543145) (lf 82473304375316) (lf 4362543145) (lf 4362543145)) (lf 843843) (lf 3506485)) (node (node (lf 1026919682161262724) (lf 7896071253637961613364) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581121) (lf 108863999754296) (lf 1581121) (lf 1581121)) (lf 16980484331) (lf 3539325)) (node (node (lf 130304007577765) (lf 7896107289032050409536) (lf 130304007577765) (lf 130304007577765)) (lf 8560226109437932765320) (lf 68727329300533) (lf 1144037459110920259))) (node (node (node (lf 13422895238) (lf 1008906378532012072) (lf 13422895238) (lf 13422895238)) (node (lf 134702591025317) (lf 8560027915313891016712) (lf 134702591025317) (lf 134702591025317)) (lf 135804653068487) (lf 140204243140798)) (node (node (lf 117659959222406) (lf 9150485875051465343020) (lf 117659959222406) (lf 117659959222406)) (node (lf 516139) (lf 101165136543766) (lf 516139) (lf 516139)) (lf 15638241445) (lf 3457353)) (node (node (lf 22542605918217) (lf 9371900851529957670964) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 114362497499206) (lf 680003) (lf 680003)) (lf 7584211047) (lf 116553870237736)) (node (node (lf 105015240155303) (lf 9150666030031676768320) (lf 105015240155303) (lf 105015240155303)) (lf 15906414733) (lf 139104664330421) (lf 7895981168451274506268))) (node (node (node (lf 11678072966) (lf 1080973869248479272) (lf 11678072966) (lf 11678072966)) (node (lf 93696104730989123407855638) (lf 96766150443016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827019) (lf 3375385)) (node (node (lf 10537312397) (lf 9372026947921477763116) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 114360215797796) (lf 4094074909) (lf 4094074909)) (lf 16040911015) (lf 3539287)) (node (node (lf 57727649128457) (lf 7379562420672666271798) (lf 57727649128457) (lf 57727649128457)) (lf 98531217821732469624815622) (lf 62129856913489) (lf 1144013269854871604)) (node (node (lf 4362477615) (lf 9372026963314640552008) (lf 4362477615) (lf 4362477615)) (lf 663625) (lf 136905775538359) (lf 9297978754052024352796))))) (node (node (node (node (node (lf 1138821) (lf 8265042150715703230492) (lf 1138821) (lf 1138821)) (node (lf 62125695672361) (lf 9298122900026426048596) (lf 62125695672361) (lf 62125695672361)) (lf 7583965257) (lf 136905775440055)) (node (node (lf 3288440841) (lf 1080980466318344232) (lf 3288440841) (lf 3288440841)) (node (lf 101717107859607) (lf 101164197019656) (lf 101717107859607) (lf 101717107859607)) (lf 8389402717) (lf 3375389)) (node (node (lf 19193643030) (lf 8855247898978539700270) (lf 19193643030) (lf 19193643030)) (node (lf 12953559221) (lf 7674638259462424887334) (lf 12953559221) (lf 12953559221)) (lf 66528037642313) (lf 3539291)) (node (node (lf 3154485291) (lf 9371810780636921724982) (lf 3154485291) (lf 3154485291)) (lf 963880284776317062) (lf 13577312605488242360368) (lf 1135007169977434147))) (node (node (node (lf 13221568645) (lf 819749693805658152) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 9298239994716249522262) (lf 1466419) (lf 1466419)) (lf 12544200348022960848916) (lf 1693419988130267192)) (node (node (lf 3557007381) (lf 1144050653250650152) (lf 3557007381) (lf 3557007381)) (node (lf 35737953558569) (lf 82472767504396) (lf 35737953558569) (lf 35737953558569)) (lf 17114587351) (lf 3457321)) (node (node (lf 1351717) (lf 9298122879135705120814) (lf 1351717) (lf 1351717)) (node (lf 516151) (lf 8560226095687728234544) (lf 516151) (lf 516151)) (lf 1117024664621449416) (lf 3539313)) (node (node (lf 90671650296583557193433100) (lf 9371909859828724056118) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12101424440460528091144) (lf 16443662515) (lf 963886874261880899))) (node (node (node (lf 11208417415) (lf 900818886352863272) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 6493920521460625080328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1098999269653250196) (lf 139104597409980)) (node (node (lf 1237015) (lf 7379562415175108132908) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 8781587009179482718228) (lf 136901614297269) (lf 136901614297269)) (lf 1925351) (lf 3391803)) (node (node (lf 56628540153895) (lf 7822320306140008218676) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441187619047669808) (lf 1507384) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16980517101) (lf 3473791)) (node (node (lf 8707655931444491223180) (lf 9371846814931498893376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1925323) (lf 139104664576213) (lf 774704900767809564))) (node (node (node (lf 1155085) (lf 900825483422728232) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 7674593206973476683784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108007568553951382) (lf 3326211)) (node (node (lf 1261038683465875464) (lf 9371900847131911159852) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1548459) (lf 1228822) (lf 1548459) (lf 1548459)) (lf 16443547813) (lf 3539279)) (node (node (lf 31338833174537) (lf 9371909858729212428340) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 127557308317776) (lf 1613893) (lf 1613893)) (lf 140203907735787) (lf 963864884029186092)) (node (node (lf 11745452199) (lf 9298113886230101524552) (lf 11745452199) (lf 11745452199)) (lf 1062970471896088716) (lf 9150688575524852891828) (lf 9371720694350722990108)))) (node (node (node (node (lf 1335431) (lf 9371846795140289593372) (lf 1335431) (lf 1335431)) (node (lf 4362477609) (lf 9298167936022699835476) (lf 4362477609) (lf 4362477609)) (lf 16175079633) (lf 140204310323415)) (node (node (lf 149536802701320) (lf 1080981565829988392) (lf 149536802701320) (lf 149536802701320)) (node (lf 135801968320663) (lf 108860778528776) (lf 135801968320663) (lf 135801968320663)) (lf 15101305045) (lf 3490077)) (node (node (lf 1573020) (lf 8855256906177794457646) (lf 1573020) (lf 1573020)) (node (lf 12685058221) (lf 8560118003799113007142) (lf 12685058221) (lf 12685058221)) (lf 136905372803303) (lf 3440993)) (node (node (lf 11611234443) (lf 8855337975369133785142) (lf 11611234443) (lf 11611234443)) (lf 1646665) (lf 132507192074449) (lf 954868679756505152))) (node (node (node (lf 13221666949) (lf 963864884028997672) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 9372081014206750490710) (lf 16308936883) (lf 16308936883)) (lf 12544308438262509764628) (lf 136905641238713)) (node (node (lf 46732801187861) (lf 7084360466799689891884) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 9076626823570268815372) (lf 8120639543) (lf 8120639543)) (lf 23623114844) (lf 3522861)) (node (node (lf 88255274414894044026257412) (lf 9371954891426951331886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1040447) (lf 127555160834096) (lf 1040447) (lf 1040447)) (lf 16040943787) (lf 3219847)) (node (node (lf 90673421238059478307602444) (lf 9371954895824997842998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 114912455614601) (lf 2007157) (lf 1080981565829988419))) (node (node (node (lf 73733) (lf 1116991671687872552) (lf 73733) (lf 73733)) (node (lf 134702591025331) (lf 82472499068936) (lf 134702591025331) (lf 134702591025331)) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 5838921751) (lf 9150449846254446313516) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475188) (lf 130851816718356) (lf 136351858475188) (lf 136351858475188)) (lf 1876069) (lf 3506497)) (node (node (lf 127005875364007) (lf 9150485879449511854132) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559225) (lf 134152767569976) (lf 12953559225) (lf 12953559225)) (lf 139104127590573) (lf 954848888547205148)) (node (node (lf 1433647) (lf 9150548936441364922432) (lf 1433647) (lf 1433647)) (lf 14027415693) (lf 139104933028053) (lf 1144000075715117084))) (node (node (node (lf 10537246859) (lf 1080969471201902632) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424645268) (lf 91268592222216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 761931) (lf 3514795)) (node (node (lf 153935386148872) (lf 9298122878036193493036) (lf 153935386148872) (lf 153935386148872)) (node (lf 104466222563498) (lf 91270471270436) (lf 104466222563498) (lf 104466222563498)) (lf 6912794663) (lf 3490133)) (node (node (lf 26940786647049) (lf 9371954894725486215220) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369576645) (lf 1900648) (lf 15369576645) (lf 15369576645)) (lf 140203907735727) (lf 864786790463569966)) (node (node (lf 8781505959783715651750) (lf 9298122893429356281928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1504262754050588742) (lf 69827109511255) (lf 7896017197248293535772)))) (node (node (node (node (lf 1597579) (lf 9298122869240100470812) (lf 1597579) (lf 1597579)) (node (lf 106114751783085) (lf 9372026969911710318676) (lf 106114751783085) (lf 106114751783085)) (lf 14430150867) (lf 9372063017957968363734)) (node (node (lf 1225023082331209736) (lf 1080987063388209192) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 9076626847213796245654) (lf 127552476479496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810645) (lf 3440927)) (node (node (lf 303139) (lf 7822320302841473335342) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 1359910) (lf 16980091053) (lf 16980091053)) (lf 132506789388489) (lf 3539297)) (node (node (lf 8633859947400709554314) (lf 8265096208204882935862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 57729796874311) (lf 1085498367919587536) (lf 1116998268757762112))) (node (node (node (lf 4765048839) (lf 1135001672419213352) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 9298276029010826690656) (lf 1482805) (lf 1482805)) (lf 134705007206597) (lf 136905708339384)) (node (node (lf 99516339626117) (lf 8855247897879028072492) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639465) (lf 135249326424076) (lf 3825639465) (lf 3825639465)) (lf 15101305041) (lf 3375413)) (node (node (lf 810742502000967812) (lf 8855256909476329340980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819292335) (lf 107764488110136) (lf 12819292335) (lf 12819292335)) (lf 68727060930605) (lf 3441021)) (node (node (lf 130303739125925) (lf 9298276005921082507318) (lf 130303739125925) (lf 130303739125925)) (lf 128107132035209) (lf 68727597867061) (lf 1080987063388209219))) (node (node (node (lf 9195012228) (lf 900819985864507432) (lf 9195012228) (lf 9195012228)) (node (lf 103916265447573) (lf 6493992579054663139336) (lf 103916265447573) (lf 103916265447573)) (lf 135804116164807) (lf 1720444884563640382)) (node (node (lf 100065692762246) (lf 7896107278036934131756) (lf 100065692762246) (lf 100065692762246)) (node (lf 499763) (lf 91269531746326) (lf 499763) (lf 499763)) (lf 15906709733) (lf 3195205)) (node (node (lf 1035927981061849222) (lf 8265096207105371308084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 114362363281476) (lf 565315) (lf 565315)) (lf 1957999) (lf 1116978477548462108)) (node (node (lf 97318524510375) (lf 9150593972437638709312) (lf 97318524510375) (lf 97318524510375)) (lf 14027366541) (lf 136905641074869) (lf 7084324429206577840156))) (node (node (node (lf 11610988677) (lf 954873077803057192) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508519) (lf 96766150443016) (lf 65424767508519) (lf 65424767508519)) (lf 1810643) (lf 3408145)) (node (node (lf 1279072875734867988) (lf 9298167914032467279916) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4362575901) (lf 8560081973902582349860) (lf 4362575901) (lf 4362575901)) (lf 15638257831) (lf 3424599)) (node (node (lf 57727112224777) (lf 9298276004821570879540) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 2015350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1080995317913796782) (lf 963869282075697204)) (node (node (lf 62125695688749) (lf 9371954905720602493000) (lf 62125695688749) (lf 62125695688749)) (lf 183625824419910) (lf 69826975031351) (lf 7896026204447548293148)))) (node (node (node (node (lf 4630814725) (lf 9372026939125384740892) (lf 4630814725) (lf 4630814725)) (node (lf 105564995961004) (lf 9150593984532266614870) (lf 105564995961004) (lf 105564995961004)) (lf 14430134419) (lf 9372063017957162926262)) (node (node (lf 12013723795) (lf 1117024657037197352) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 8781695088973470040072) (lf 35737953558581) (lf 35737953558581)) (lf 1810589) (lf 3178789)) (node (node (lf 1351843) (lf 9371846805035894243374) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 8560118009296671146032) (lf 4362592303) (lf 4362592303)) (lf 1117024664621465828) (lf 3375473)) (node (node (lf 59926403964941) (lf 8265105215404137693238) (lf 59926403964941) (lf 59926403964941)) (lf 44535120437257) (lf 1085498367650955440) (lf 1008916274136809539))) (node (node (node (lf 13355786375) (lf 963865983540641832) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864341) (lf 9372081028500401651824) (lf 64325255864341) (lf 64325255864341)) (lf 990909030104334484) (lf 1711436585662906428)) (node (node (lf 954848892909928580) (lf 7896026213243641315372) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023593) (lf 90169885884436) (lf 66524816023593) (lf 66524816023593)) (lf 106994141370981130044981282) (lf 3522869)) (node (node (lf 8412526040113556504708) (lf 8265006135112823734324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 114361557975096) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104127639725) (lf 3359103)) (node (node (lf 130304812884133) (lf 8265042170506912530496) (lf 130304812884133) (lf 130304812884133)) (lf 1044945627757707400) (lf 68727329169461) (lf 1135039055815114819))) (node (node (node (lf 13422895236) (lf 1080963973643681832) (lf 13422895236) (lf 13422895236)) (node (lf 134702591025301) (lf 8781388844198808289288) (lf 134702591025301) (lf 134702591025301)) (lf 135804653068439) (lf 140203706269886)) (node (node (lf 1543675913) (lf 9298059827641410191404) (lf 1543675913) (lf 1543675913)) (node (lf 417835) (lf 101165136543766) (lf 417835) (lf 417835)) (lf 16443613413) (lf 3359055)) (node (node (lf 57727112241189) (lf 8265105214304626065460) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 114362497499206) (lf 1614019) (lf 1614019)) (lf 8523751535) (lf 123151745310760)) (node (node (lf 11879702695) (lf 9372062987713613070400) (lf 11879702695) (lf 11879702695)) (lf 1062970472298791108) (lf 134705544077493) (lf 8264916049926136627228))) (node (node (node (lf 1130630) (lf 1117002666804314152) (lf 1130630) (lf 1130630)) (node (lf 93696104730988573316399126) (lf 7674674271766769500168) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1728715) (lf 3408153)) (node (node (lf 12684861581) (lf 9298276000423524368428) (lf 12684861581) (lf 12684861581)) (node (lf 8389107765) (lf 127554355527716) (lf 8389107765) (lf 8389107765)) (lf 16577781959) (lf 3359067)) (node (node (lf 57728185999369) (lf 7896071254737473241142) (lf 57728185999369) (lf 57728185999369)) (lf 127008023060679) (lf 62129856913457) (lf 864791188510081078)) (node (node (lf 62126769446959) (lf 9298276015816687157320) (lf 62126769446959) (lf 62126769446959)) (lf 7584096337) (lf 140204444672231) (lf 9371765730346996776988))))) (node (node (node (node (node (lf 1204357) (lf 8855337961075482624028) (lf 1204357) (lf 1204357)) (node (lf 4362477613) (lf 9371909876321398472788) (lf 4362477613) (lf 4362477613)) (lf 7584096337) (lf 136905775308983)) (node (node (lf 5435924489) (lf 1135023662652096552) (lf 5435924489) (lf 5435924489)) (node (lf 135802102669479) (lf 107761266884616) (lf 135802102669479) (lf 135802102669479)) (lf 8389369941) (lf 3391773)) (node (node (lf 2342974) (lf 7379517380278345973806) (lf 2342974) (lf 2342974)) (node (lf 12953559213) (lf 8560081975002093977638) (lf 12953559213) (lf 12953559213)) (lf 66528037642281) (lf 3318163)) (node (node (lf 3020251147) (lf 7822320307239519846454) (lf 3020251147) (lf 3020251147)) (lf 1035937878814244998) (lf 13577312604388730732592) (lf 1144014369366392867))) (node (node (node (lf 10000375941) (lf 864785690750451752) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 9372026971011221946454) (lf 3691421747) (lf 3691421747)) (lf 12544308438262509879316) (lf 136905775554793)) (node (node (lf 5704491029) (lf 1144052852273938472) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 90169349013516) (lf 4362543159) (lf 4362543159)) (lf 139653010940118) (lf 3375405)) (node (node (lf 29140078370853) (lf 9371909855430677545006) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 114361021104176) (lf 8523341879) (lf 8523341879)) (lf 16040960235) (lf 3424633)) (node (node (lf 90673421238059478307651620) (lf 8855446061760190873654) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595147973) (lf 16577880275) (lf 1008922871206674499))) (node (node (node (lf 13355901063) (lf 963869282075574312) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593222676) (lf 6789068426640514777096) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1761367) (lf 139104597278908)) (node (node (lf 188435) (lf 7896071249239915102252) (lf 188435) (lf 188435)) (node (lf 136902151184567) (lf 114359142055956) (lf 136902151184567) (lf 136902151184567)) (lf 1990887) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 7896107282434980642868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187618913452080) (lf 127555697705016) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 139104396091565) (lf 3506559)) (node (node (lf 8707709976289488486540) (lf 7896161332227578953792) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1663115) (lf 139104664576181) (lf 864776894657396764))) (node (node (node (lf 3020005387) (lf 954868679756480552) (lf 3020005387) (lf 3020005387)) (node (lf 9002857885867424759956) (lf 91268592222216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108003719927611542) (lf 3416479)) (node (node (lf 153933104447496) (lf 8265105209906579554348) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564851) (lf 135249997512726) (lf 1564851) (lf 1564851)) (lf 15369543845) (lf 3375445)) (node (node (lf 57728185999399) (lf 8855446060660679245876) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940559313576148996) (lf 135253889826896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507192090799) (lf 1008900885470511148)) (node (node (lf 131403384971431) (lf 9371900862525073948744) (lf 131403384971431) (lf 131403384971431)) (lf 1062970472298741900) (lf 9298262528114529304756) (lf 7379481341585722294300)))) (node (node (node (node (lf 1597575) (lf 7896161312436369653788) (lf 1597575) (lf 1597575)) (node (lf 62126769446953) (lf 9371954912317672259668) (lf 62126769446953) (lf 62126769446953)) (lf 132506252353737) (lf 140204310323383)) (node (node (lf 149538950184968) (lf 1117010363385823272) (lf 149538950184968) (lf 149538950184968)) (node (lf 7010591510958326464662) (lf 114358336749576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843421) (lf 3522845)) (node (node (lf 1835164) (lf 7379562416274619760686) (lf 1835164) (lf 1835164)) (node (lf 12685058205) (lf 101166210285606) (lf 12685058205) (lf 12685058205)) (lf 132506789404873) (lf 3473761)) (node (node (lf 15772000427) (lf 9150485880549023481910) (lf 15772000427) (lf 15772000427)) (lf 44535120453701) (lf 132507192074417) (lf 963875879145463872))) (node (node (node (lf 13221798021) (lf 1008900880973791272) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 9150666047623862812768) (lf 12282388627) (lf 12282388627)) (lf 134704470319301) (lf 136905708437736)) (node (node (lf 99516339626131) (lf 7379508371979579588652) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 101164465455116) (lf 35737953542185) (lf 35737953542185)) (lf 193520556802128) (lf 3359023)) (node (node (lf 99517413499013) (lf 7379517383576880857140) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 129754184122416) (lf 12953575607) (lf 12953575607)) (lf 1071986469458493610) (lf 3375485)) (node (node (lf 97318390292645) (lf 9150666024534118629430) (lf 97318390292645) (lf 97318390292645)) (lf 128106595147913) (lf 66528306159669) (lf 1117010363385823299))) (node (node (node (lf 335881) (lf 1135006070465789992) (lf 335881) (lf 335881)) (node (lf 99517816152213) (lf 9076473698983914684424) (lf 99517816152213) (lf 99517816152213)) (lf 1540295949585891350) (lf 210015244697710)) (node (node (lf 5838921751) (lf 9298023798844391161900) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 134150351650836) (lf 136352328261814) (lf 136352328261814)) (lf 7047258181) (lf 3522881)) (node (node (lf 819750800901554310) (lf 9298059832039456702516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559217) (lf 135252279214136) (lf 12953559217) (lf 12953559217)) (lf 15906676909) (lf 963856087936163868)) (node (node (lf 11142112670088899674150) (lf 9298122889031309770816) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 15906463941) (lf 139104933028021) (lf 6420241642551826022428))) (node (node (node (lf 11610988683) (lf 1116998268757737512) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 6789194527430081380360) (lf 1499191) (lf 1499191)) (lf 680011) (lf 3547567)) (node (node (lf 1286173) (lf 9371909854331165917228) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 91270471270436) (lf 1548349) (lf 1548349)) (lf 16040927463) (lf 3539285)) (node (node (lf 57727649128485) (lf 9150666023434607001652) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490495621) (lf 1933420) (lf 13490495621) (lf 13490495621)) (lf 140203773485231) (lf 963865983540813870)) (node (node (lf 1450033) (lf 9371909869724328706120) (lf 1450033) (lf 1450033)) (lf 183623811153990) (lf 69827109511223) (lf 8855247889082935050268)))) (node (node (node (node (lf 7158066364012550996100) (lf 9371909845535072895004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849709) (lf 9372062998708729348180) (lf 132503030849709) (lf 132503030849709)) (lf 16309199059) (lf 9372063017957968363702)) (node (node (lf 10134659219) (lf 1117015860944044072) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 134149546344456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16980353237) (lf 3473695)) (node (node (lf 319523) (lf 8855337970971087274030) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 127554489745446) (lf 16980091037) (lf 16980091037)) (lf 136904835899593) (lf 3162467)) (node (node (lf 26941055131685) (lf 8855392018564662329398) (lf 26941055131685) (lf 26941055131685)) (lf 44535120453641) (lf 1085498367919587504) (lf 1135012667535679552))) (node (node (node (lf 1122439) (lf 1144008871808172072) (lf 1122439) (lf 1122439)) (node (lf 64324987412517) (lf 9372063005305799114848) (lf 64324987412517) (lf 64324987412517)) (lf 121510330671253) (lf 136905574121656)) (node (node (lf 117108525670533) (lf 9297969755648862617644) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279119913) (lf 1146892) (lf 66524279119913) (lf 66524279119913)) (lf 123709958095056) (lf 3391797)) (node (node (lf 1026919682631049378) (lf 9371765743541136310324) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325175) (lf 107764488110136) (lf 17114325175) (lf 17114325175)) (lf 139104396091627) (lf 3473789)) (node (node (lf 103915728511141) (lf 9372062982216054931510) (lf 103915728511141) (lf 103915728511141)) (lf 1044949476249747652) (lf 66528306044981) (lf 1117015860944044099))) (node (node (node (lf 109960357789828) (lf 954863182198259752) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702859493557) (lf 6789140484234552836104) (lf 134702859493557) (lf 134702859493557)) (lf 118211661586583) (lf 140204243271902)) (node (node (lf 117657878806662) (lf 8265042159511796252716) (lf 117657878806662) (lf 117657878806662)) (node (lf 499755) (lf 7674638250666331865110) (lf 499755) (lf 499755)) (lf 16443580645) (lf 3293509)) (node (node (lf 26940786663461) (lf 8855392017465150701620) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 127556503011396) (lf 581699) (lf 581699)) (lf 7584211051) (lf 1134992876326379548)) (node (node (lf 11879702699) (lf 9298167925027583557696) (lf 11879702699) (lf 11879702699)) (lf 15906513037) (lf 139104664461525) (lf 7379472334386467536924))) (node (node (node (lf 11611119757) (lf 963880277192015912) (lf 11611119757) (lf 11611119757)) (node (lf 65424633159703) (lf 8560081958509419560968) (lf 65424633159703) (lf 65424633159703)) (lf 1810635) (lf 3457297)) (node (node (lf 1279072875734867980) (lf 9371954890327439704108) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8389140541) (lf 96768029491236) (lf 8389140541) (lf 8389140541)) (lf 16577847527) (lf 3473751)) (node (node (lf 31339370061833) (lf 9372062981116543303732) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 134156391448686) (lf 1630279) (lf 1630279)) (lf 1144045712696983726) (lf 1008905279020490804)) (node (node (lf 35737416622121) (lf 9150666034429723279432) (lf 35737416622121) (lf 35737416622121)) (lf 1712209) (lf 140204444672243) (lf 8855256896282189807644)))) (node (node (node (node (lf 9463472261) (lf 9372062967922403770396) (lf 9463472261) (lf 9463472261)) (node (lf 131953275027628) (lf 9298167937122211463254) (lf 131953275027628) (lf 131953275027628)) (lf 8929188018558074372242) (lf 9372058511608756486326)) (node (node (lf 945853788350218387) (lf 1135039055815114792) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772813353) (lf 127552476479496) (lf 31339772813353) (lf 31339772813353)) (lf 16980353181) (lf 3309861)) (node (node (lf 1368227) (lf 8265105211006091182126) (lf 1368227) (lf 1368227)) (node (lf 532543) (lf 108863462883376) (lf 532543) (lf 532543)) (lf 1080992019110461640) (lf 3408241)) (node (node (lf 59926672416805) (lf 8855401025763917086774) (lf 59926672416805) (lf 59926672416805)) (lf 57729259970569) (lf 1085497268139327664) (lf 1080973869248479299))) (node (node (node (lf 1237127) (lf 1008901980485435432) (lf 1237127) (lf 1237127)) (node (lf 64324987297813) (lf 9372081032898448162936) (lf 64324987297813) (lf 64324987297813)) (lf 1098999269653364884) (lf 1711436585126035516)) (node (node (lf 954862087519248530) (lf 8264961094718503436332) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120705081) (lf 96766955749396) (lf 8120705081) (lf 8120705081)) (lf 1892581) (lf 3359031)) (node (node (lf 1368103) (lf 8855301945472603127860) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 9076734934150581715000) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906726061) (lf 3383707)) (node (node (lf 130303739076749) (lf 8855337980866691924032) (lf 130303739076749) (lf 130303739076749)) (lf 1044949476249747592) (lf 139104933028083) (lf 1144046255204073539))) (node (node (node (lf 1155211) (lf 1116992771199516712) (lf 1155211) (lf 1155211)) (node (lf 103915996881045) (lf 90169080578056) (lf 103915996881045) (lf 103915996881045)) (lf 135804116066455) (lf 1148553160883421374)) (node (node (lf 3825393685) (lf 9371846803936382615596) (lf 3825393685) (lf 3825393685)) (node (lf 1414164371881738282) (lf 108861718052886) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15906676933) (lf 3408207)) (node (node (lf 31339370061863) (lf 8855401024664405458996) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630403) (lf 127556637229126) (lf 1630403) (lf 1630403)) (lf 69826572574767) (lf 123158389325864)) (node (node (lf 131403519221927) (lf 9372081002112122585152) (lf 131403519221927) (lf 131403519221927)) (lf 990906280788394124) (lf 9298276040563618513108) (lf 8855211860285916020764))) (node (node (node (lf 11678072966) (lf 1135017065582231592) (lf 11678072966) (lf 11678072966)) (node (lf 101717107957927) (lf 101164197019656) (lf 101717107957927) (lf 101717107957927)) (lf 122060556353738) (lf 3424537)) (node (node (lf 990895282651824268) (lf 9372062976718496792620) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4094009373) (lf 1343524) (lf 4094009373) (lf 4094009373)) (lf 16577781927) (lf 3391835)) (node (node (lf 89464347826477860678582280) (lf 8265006136212335362102) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118210990497927) (lf 62129856716849) (lf 963870381587324982)) (node (node (lf 7583703087) (lf 9372062992111659581512) (lf 7583703087) (lf 7583703087)) (lf 794705) (lf 140204444672215) (lf 7379562406379015110684))))))
set_option maxRecDepth 524288 in
private def p21673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f422f4285808a0a12030c12100c130fe19b8c3e978b126c5e24c9985d60ba41484c97882a118230fc5a10c3d072e01d811f03ba054a0e2c1c505ca072a64ac0fb017702ec03cc01100f1324e01d8054970708845c1822297fb00e402a4ba9866a2ea25f5c03b0dd12f0e1e383e280ff0154002807e851b047c1468bfc97772f0c02a46e9823e2faa294c7330dd110de5dd833c886310dc2184149822e0522030c52900c132060218bee98eb31d43744beb89fe320222dc04917d506c622d81b088bf0d7c023845f07113246643851e991f0cec08646c38e7e1b0c16f4c8d86a2088a22ac4f308a9322e0ec82ec97cb168430a44c9899215d21c3c35f09e60ebc1c34445823e2f92220c60705290dd6220847508890d761ae83749913008402a4c87898215d2641c4f10a39095600f80548497095412582ec98e303ec08646d998e21b6222ac4d9190506c622a847e80c3075c0d88061032932162fb84ca82ab047c0aa4c83874e146a640c28702a931fe293857498fb16246004c7b8d0e1a4a63cc19305d931de08b84ed02910a1627a828498eb1ccc38584aa98e7186430d84f7186131c638386a298df11ec1ee44698c2e15bc265446788ce11e42344bf980922fe214bc41508c9020e1ae8082852b0a54173829698db177c11685e298d7001c00180d498d3000c06b46298b4218a430d438386be0e0a633c043070d09b62ff860101b109a613682e304d131963288c63971204125f2c04917c9318623980db866e196a06cc0db0016036262fc601086930d608e80290269250618f8c348bd30b0415d89408bc717a426185e298bb102424783e68d571c8c35546ad8da21ab262dc18503a13166273813c886310c423f4bd98802199e105866680bf017c03c45e18b421782141c28305020bb204bc09701ad137e26f8bd88c3b2f3417685a90465186630c84c70c39315e13d87430d831ca43604c55882e16aa629c05f00f93146090818d002d313e00684ca86f70d5c01a837a989b08a4176407b806e01ea375c7290dd5312e277851c98930ab415f897a825b04545f0812c8e4f1cd431186698cd21c9a1b3c35506cd04a608a8128988f0bf431d4c4586aa133c1cd83669887168c23f407b8316018403d45db8bb6191a05ec097017930d661a84ac988312541b583de987f1294308865a987b0c94064810498770ca40834c398a32102c2cf4c37866617dc32d4c0d863a30322ebc5d70b8a132a327c5ed0c9d30d61a187110e261b32619c3330946196c27b830b0922192429380c29863128c617c3330cb930b606581031857113c614c6f50d29309e24d86488187191c32485a109ba132a05fc2190b2d017605f80070185016e02e800300b53096008800b00f90e2e023838a984717dc32d84790b5530863298c1f970e1c2233fc7290cfd0e2e1af845f09fa0e2a60ec3390cbd0a1608f828502a910d619b8658885f10bc21a847e983701a441b41e580c2079403d4c198612043a60bc4d70a39305608884930219304e11882ec982308a41484c0f805a0302606c2f70685302e20a847e8daf1c1c36b4c0981aa004403d4c0789e6301a0edc1db03aa0bb2031c06300f90e161af8384980f0d7c1c34bff89f214040f64bf986be2ffa348cbf90d2130161f78c038cd61a5a338c6710d212e9603e801101a91b8e5d286e29803149c2b94bff8a020e1a5fec4ff02a92fee07781128dbb1b745fcc73f0e112fde05b80b1002d2fd617685a90c352fce26485e097e3125421e4bef86be0e2a5f6cbe3095d2fae1af850107152fa6247840907bd2f9e39f86dc8d7b123c1ef466f8cde1af25f2c50102a91bc639f86f08cd719ac37146a98e661aa2338c6710e1212ba5f1cba10e151be638986f88deb19a437a4be18dae1c1c34f472d860e2f2238dc6b90e521a2236ac6d50e5a1c6a5efc5b505fa18f25eec04f14a92f6e283812715e92f6629385528e3b1c742c14bd78d721ca439a4525831607b2291c523097e14925eac4c7099215ca5e9c4bf098215ca5e8c1c105da04941128242979f19b439c473d80ca14c45e4471d8e7a1cfc38e47218cd61c825d6c2ff17592efe17d8bbe979b048409182ec979711b433c83f10cde1b925e4c18b038d2e062ae8b80978f084c10388d8978b0c542a8864a9787001403e4bc1807e01f25dfc48b0b6a18f2350c6a106812ef6335867701212eee36586878e661a1a5dcc2f705e6237235bc7330d6d0d861b0836308fd2ede2098426976b104c2274bb384922e0a5d8c21306852ebe1af84f9008e0e1a5d6c48b175714d431f4ba984522e0a5d3c2f705ea202a5c1c18b061a0bb2398c48b01e91cae05080e88d432e843654667860214d42c1871d0e3e19c433386dd0e622e0a34ec48b0c79020e271837481031a7439586a08013020400480828e2f1b2419f46cf8cde1b3a330c6610e2e12f25d2c7230e891ac639186b08d5f1cfc3574ba3882a10fa5d0c7330e612e7e01b807c973b084c5cdc31f17330d0c5cbc107172b1b245c9c73f0d212e462ae8b8f865a2e363298b8b820e2e263a386998e261a625c3c73f0e792e1639e87450ce219ac39786e3170718fc23683f097030c8432983430d1b1cf439f86c88cdb19b43464b7f80d203dc0488b7d8d0e1ccc33a434787fa12ba1a2c34705a60d125bdc3c507b92de6153831b0689) (ReplayFast.packedGroup 6 0x74e1998339121e30ec34a86c10d2e1ac42518337063221946c281d3039e155432b833305ba17ac19b897b0632032413e4d8f812219cc6c6cb93020d362e1998b7e9b1315446134d87867215b432c4c858bfa3212138c2dd06360cf413881ce9b0b243c0a0897a879f0f3c1ec847e9b0730140814cc78132331a269c52709f215ca094c4d3003a04a26c0c04318a5313e0208c5286cf003c627412986ce2f840944bed97da18fa0dfc029037d35fe0178cc4837706ec66a458b8b1613ec0ef8c7e9afb164427a8d76837f13840df8138990718ac6414cb98b22135465c4d2f89ee15d2662c1bb1a5d15ee2728cc48103020409444e983c6002200dc4e90af60e6c0ae801a9af7122c181863e9af330ec670cb95068132ce0248cb2971333845c48c3c9aef135428f4d758b7e16aa6b9c5bf0c8d2fce5f985529ae30b141334d6f8b9a191a096c12d06cd35b618f83409953032c08145db892e0c442ed425b8a020124654413784b604da6b5c5390a86132a6b4c317093e353432485bf1ac914ae295847e9acf105421e4d658a8214dc2654d638b8e17642654d618406013c04a4d5f898e12fc2f24d5d87820ee42798bee9ab70ffc0838d598d2212c238ac6790e2900b6271802d06ba355e03980fe9aab11f423d84649aa7041c0d6c691095906a60d682d70351354617f806901ed353e24c85cd1a9b0c5c3234d1f893e347a6a5c3391a9317fc252865a9a8f15b46a14d458946350e19c865c9a4b16d418085350c761cd439b86b90d56349219fc33f0d1b1a343284cdf8306337a6a0c5b50b72279269fc4910c91054627f81509a7b12145ef4b85865a10045c24d3b8616192269cc47508c934de020814e9a6b0cb43294d338a0e08145964d3185f2049c15b8246970b15745c28d009a5f138409c4cf9814233e25edc20517b534b60558ace8d671acc0e84d2b95ee2cbc694c4e1026d349e300865a8d671a643594d25840a049c0d382dd0485348e09b8d2189ca13843254d1f862e19220cbc2dd032e090a68ec56d18bd346e2e786469a330c843284ce58e76339268bc2fd0b7a18f22a3c3150a8d34561bb84609a270cb46804d11855e083c19f4d0f8b9a342a686c47b07c519be122866f0ddd337606282948c47121c3118cdd0c79342e18a84910c8d2f5e17e8bd70c79342636086948a8f12442a34d0789f60542682c15b160d340e34786ee9a0315743294cff8bda194267ec1c119f7138409d45878a0e08442c34463882a118a67cc5ad04cd33de2d985b51289151e2a386488e8717bc67085b30e851c7638e86529807300c1f84b8b865a2e2c3284cf589fa0e0a679c5630ca533c62f785f5144533be05280f497af2f5c1224ced97422f7a675c2eb038533a620a843a99cf121c2d9863c99cb16cc34e47438c4619a43a14ce38bea1942670c3270bde194207cc0ad01f1337e09f81ec99bb19a439a46f98df21d1a66dc4e5026d3366015813499af03142f5829299ab136c09b4cd3808e0e12668c6770d2d0e261d78388828f13b40a34ccf813208ca01fc03f01ad3336251865a899f010426744c9898e1322665c0290271332636483428107139c0414cc180563302663c5a5046532a6273802f1951098601584e504c204ea662c25b0275020e017835c805b00b40414cc381f6017a660c4db197f096409d44d18476134265ec047180d164e2698366875713cc1d544d189a204aa1d8c5930762147a65dc3c50a5d32e6279851e996f08a41494cb5807e314a1d5c3ab032932ce280811e8d8b1bac3624cb184520cd41494caf88e61192656c30d179132ae26d81389953055408f813b175204e2653c4e70275329617481c69947139c09c41b9837204e21c3c03d070d008e01181348e0f008c02a43e7802203021f0c3e108ee0f9a267c1eb0e0d006e267801a994316fc2654c9f865e0d4a64ec4ad083e1c2a64dc22904c532561188c5498ef064c265471189ee1c42633c4ef09aa162428e4c5989aa1472622c10d182a03fa619c48f096d1b5601c86d498130cdc1764bd58952043a5d2c4910c852dfe25481108e7f13e45f747338cc61a1236ac6d500a902ce24783dc813f02cc04f401b80363112394c0cb01922622391c025007a015a38cc4f10c4e2f9236cc43d08fa0f7a041c43901051a8e01e8384871300f41c4400180021a8a36ac00701ad133e36a84ce8a171b241a044cf899e142a0f2c6d903c91c4e31b85a10c691c465ea86148e0f13ec08f438989e60e22234c4f708d11c1617f8b7e8e07009c64a4701807e302237fc03f17491bf601b80548da330cc618412b822a04aa1b4c35506d1051e08b81468d371b4434d468f8da21a3a341c6d10d0519e636886788ddb1c4c38846c78e261bb2340c7130d010d7e363835e80031c1c00046db8e461b6a352c7230d4919de39186768d731ca435c441f8e66107a16fc73305bd198e39f86628d7f1cfc35f44bd8e3212f2238c70508e11b1638084708ccb1c0c23846638dfa11c220fc6ff08e10b7e36282de8003198c000435f8cca00020f2c03518ed06561af8c66823b047462c415380820792090c1210329047e08f815282a3047c0a8413d823a04f209dc11d027504de08e81368273047409c414f823e053a1c4c35f071108ce091823286c70d8c20f4135823a04d234ec3030d390a36022828c88bf)) (q (ReplayFast.packedGroup 6 0x39274bc5190c6d017e001805e9d2b101404a4e938d123a4633f80e69cd3029c7344e8f858203aa6ffc5611bfd3a26199835296fb01a45be4e8789ba135c2ca4d0594c6294c0b98a6895eb12247444ae995d22bd46828a7695d33a1c0b4817515d13a361928d969d17122417a8e89814e03d230bc617168d2cb62838b2c961329ec584815b15ed3a1e52a815d14c13a0e68f810e9cdf0cc410a83529cc73a0c44d4e4f855a216a6fcc2ab1cdd361627a851c98cb0cb411482911cfa17ac0628c649a6f07e41088928825f393c097833102212c360bb817b02c22c32485cdf90d2904be727812f066604421a5c5ed17150c8e1818730825f04bc08842758a1a18d2097ce4f0692393c1978d3706460d2c727832f063204bc485885b03f2041c34b867710b60ba4186804f04ea0232380c41b0bf2170c703427580ca3612097ce4f065e09d472782e70556013c0648add025e2a1213ac89b01921c0413a8ad48647393c1978e6306450d2e1a58e4e9857104c6154e4f9c9e0442631c32d18c634d2742c9a90bda2672741cb91112939ce5c889a69c9f002410a8e730012062c727810e9d0339ec44d4b8d865a2e3273fc04f14da29ec0b18a9e9cfb08a41474e73801208547394e7b912e2e2442d4e4580ca391273cca7b157e037456c4e77819203ac33d8e75972630f25e7c30309162f3a739c30d06a539c60ff81f9112939be16089a89cdb0b0c088407f80fe2a12735c51d189613c432c461789e2185a734c3030e6233963478ce49cc7398c02782ab01922b746358a849cc7398c4854e6786c611fa5bec27d16fa023213ac32d15ba041413a86990e8e368a732c32d19c6033c6314e63934e26b42afc3290abd0c8e41f889510b6226c191855e9cc32d1c72fcaef02ce059454f4e5d849e0bb2097c30d007204bc02a4aef961e29b40b88aee9c8b19b413e412f825e391203fc03700fd396e5a28ae501c22a6a72cc2290c020a4272bc6771c1519e604985850cf21c9272ac33106a52e3629285551719341e10a800882a3341c0a886589ca700ec0aa4e51867604422afc55f1719053e44a8929134e013c0a08a7b029e2c22727c30d1c4a01dc12c81c098d731ac5fe4e4d819209ea6e7c4991b9d392e027805110f139261fd80929c8f013c5424e3b814238ea722c02104c5390e06489aa925724ac4d54e4185ee18f271fc6110cbd38f62e78d4c8d67157c3594e3b80ca03c221bc43701e138e616b833c9c6f18046308646838b15240e24d8f8802363a1b0c361018538d620080909c671514613492b913205044954e319b8e1d2266bcda319ae0412717c1231c0538b610b818b067215b46c38df509fe14925e7c63f179e09f2715c4731a1938a60c782ec82630c3409885d304c9389603b8dfc977b2ef434b446f9c4a0de423784529c4f01946fe4e2587f60de41f74e138b5a384a70cce1906791b0e11286c28b03122c1818e2101e9140e28185809c47104c61646238b66188a6abc0b51aad38865e7869c9c3f1aac3454e1d86d6359a08fc045023d37ee6fd86929c37177c13346af8d5e1a12057c0af016a005a70ccb950201375624a8dd49c2f2e541a14e15863e0afc6708d949c2714c431d4c87897e321a708c0cd01d1383e2d685d50c7a121c5044e0d86da377263bc2eb05ca31da705c40101253826065899c9c0b16b42ea8e049c0f08b42d54e058c7618f429a848711c11dae1328267005604e23b3c7670ed6132a701c22b002d38062e986309b7b12541b58dbd087537fe61d83290d6537f624e80fe9bf71a1c6dd4df98cfe03aa6e5c60f1b9537de1068207105d37d66f881ec82430f141e381209be70ce4307860b18ef2f3463b82ec9be301040aa4def809e024a6f6c5190b3937ae11682ec9bd3130c25f861a9ba70c346e94de7809e225a6f2cce11879378e5fe82989bc32e5419e4ddf8d061bea6eec3c1076e00f45f7414f8076053a6edc5550cbd2ece0c5830d176607026ecc0770225375e03b88189bab0dac1ee4dd38386374612482ec9757220c41784871755373e05c80fe9b9b15c42654dcb8c16132a6e4c18f1975371e36783409b8b0c7c0834dc3862601dc0e34dc18ade32ea0dcc029037136fe06781049b7b11f41ee4db5841a36d26dcc0b91b7136ee2458d509b730dac1ba4db7975a122c5e78d509b6b0aec1a24db3899636bc0a682909b6307140e4818b044136be2fd8605099536b635786c89b53159c2b584ca9ae3126c6d4419785f2065a692c5d51ae10ade15b8d2499df0bec67743b189b20ec2671c32719c536461888d9084fb0c0c13e4593803a164a0a3c035028d04de27281369a2f121c68b4cc784a2331a651c02f194534fe1858d3e9a9b127c6a6411d805e04726d5c3170c96152c29d847f0836132a6d4c3c908fd369e1968b93170e369a60fcd13183e0d1a6d3cda3020a17ac06284649b4b02dc07f4d71845202e46b84da3865a194267cc30309161a1c5d080f519f21a726d0c487014e0c0c07a4d9f8bf618146b540db8946036a6cec48f081a12da6cdc2f3040e0cf2016c49d005936662448d50985730ac0824d97820e33440494d9581960412382c20b0e09364e2578d8d0e1136462e7864499d70c3467582649b170bdc673427d891603da0e9c3331b1626f413e81d29b0b15240e3427d86660ce448781f910c9) (q (ReplayFast.packedGroup 6 0xc0c3984ea59c463732073c05101cd315e19385f518ae338a5f9c4dd17e53a8e18f833c9d4316b43184e4b824e392a742c18b17923a060e18e7b805239de26d813a993308c42e08c5483ab075464c4e73955630d457b4dfb9bf627c2738cb9313e139b639e8e598d2627c272ac20316f919b6245866d145d393e5f8847d1881392e537802315e1388e347873b177d19b63368bbe9c0b0ad416089688ba317442e0822c9bf3135c2f34dcd891633ba6dfc5d10c6d34de17d8489015a03d2653c31b06811cf6181848b0d0e2e8439e4c8b864a36fa39ec27d0e7a18fa557caaf186a2be2017c02f194d1cc63438ba10e6208f434e4c65843239525d5c6b90d292a8615582b512651c6e38d82448cdb1ce43368cee907f174426547379ce234dc41f462388f60f7a30bcd0111e1113e2278e851359113e2278a370be22882227c5ef0bea28721dac2f3034d08b62b78dcc817f02fc088412f85e606aa05fc0bf062204bc39b822d06a20b0c75e810f093e353412e80ff00ca0ed47678a7b177a3ae21ddc0c915b10ed61da89a6845b002419880bf062204bc1168353077608a461f8aa118f2076c08786471cfa0a4430b85c70bb2183c75143bb80120cc405f8311045a1cdc087849f1c7a347c6a6844f0bb239ac5d5825101fe0f5c1ed862318a6010c01b83ba845b08b41148baa969f0c44754864a817b02f476a461781f63aba116c0bf062208b4281c49b0c8d08b65d5822d00120cc405f831106a607bc39b85cf021e2d3c281844f0c2e0ed2311c62316792d3e73989ac8c2f31942f78e7b169e141c30b4c659136013c5f54bab80120cc405f831106a6075c1764aa1866211cc6458c2e94db0cb408249f1865a041a39bc0bf0e570c447194443892a0f9423e84428c4710044f845039bce3a02227ce4f1bf2225a1dacb850e5502fe088844f00120ed419a8229017e04bc18282c3021e3b5c50685031472076c61f8291143e17ac711450384520cd4281455382ce29b2227c11100120ed419a8229017e04bc18282c30432043c76b8c79089e076c14885eb0e6e0c04311853516de154c7544623945e22543118a088e6f23cc41782c11689113e1da82c3060a002419a8229017e113c1da82c3021e002419a8229025e02fc76b8219060a31941808e4b1542013c29a873695433b643978baa8e6f04bc1da82291aae002419a80bf0e6e3aa455081db17fa39f239bc0bf03de04bc7028e570e6d392e0048229066a140c5194c65801208a419a812f11ee140e0ed8c64889f076c72c43b5876a04421f5c0651ced0ed605f8351076a0fac75c8de71c9e032437f8adc87d7043c05f81ef06a20ed41828e811c9e2a146ab86fc876b002405f821903de0ed44d58ea517d628c21dac10f001202fc10c833106a20c140f783b5170a3ae41f5804f1cc50fae0978ea10a6a0c046a4804f0192222c2008bbd187a019434986970d2a1a6c6e78ba10e421bd4441848708261904227844d08e216b42f583eb0a0618c25c2c04f11290ed600480bf04320cc40f783b50602392c4d38535170a382c4d686731a922e4c7684e4b83de002410c810f060a2fac395c72b11290ed609783b4973f135473543b5917e2fac47840bf9d8239b40888ec11c960d341a4810f017e0ed4027885b01921bfc56c43b5817e0b240978e81173e29ec02d8c6b15b2032445f885b134e34cc20083b5164d2fae2008e8c973f02fc0048d870ada29ec5f581ed03222e7a74cccd119513a064d4872b112d39de05080fe9c973b041a6810f017e0a6c72589ab1d4a28e41968c3d01921a5433f8eb31ced392e76082c91d02013c760834d0592043c05f8e4b1d9a2cc42d98e991b9e3b4a766cec1069a043c05f825d1c4e2aac74ccecf14f539de0468cd10201392e74089a90e5730f406486970d2a19dc33f8e99014218a6713808c817f0b2414d8009025e3af47668d870ada30bc2f5847908e6129405f8629025e3a84101885b1116032461e8e4b0d2a30b433f84130e56220c1b584428c5318a41018e7710b53b8633f86948c5339dc45f40bf84ba18a407f84f1017e0f5c2ce4ecd9d02080c7664edf882a2fc61b58bf093e30fec4f8455389ba154a099c20310d502d605a813304d13b766a18659094a13fc30d4ec19d82044276dc04f1b2d3b6666b889a9c9f37e47274ed7861e373c05c8eae9a13342413c4c4f989e07b276ac26309ca04e2769c9951712283a768cca913393b3e01b8c529d9b22fc47b8b8911e53b2e2fa86548e4b08a42e985c31b651ab635687248e3b1574200871c9d93105424a836b08752ef62008bbd18793b1e26a851d1d8b13142a94ec386620c141a94ec1860a39540044ebf91ee2e444784ebd9d7a20bc10588949d7b080c10888f09d770c4468d4c0b892a302a75cc04f10b53ace1878eb29aaf12741878d569d6f322412a80fe9d67019424e8eb301fd3ad620e847e9d6702840764eb185e60d0a707c6950cfe03a2702ce051c1d3aae2ea84991d553abe2728ccb04c5335e1968b93170e335a693c3371a4d139613184e504cd06160c28dfe9d5b2e4c65446b386521aca755c0b917451ace35981069d530994270876a8c470b0431140e58d2a19fc0724ea78e8e1952752c04f11313a8e07f8367012d3a86027882e9d3f33440464e9d86420d0a74dc2c1009e03b274cc2ab009e) (ReplayFast.packedGroup 6 0x43c1848353000a13a421a4005800a01ec0878309066613a41a9400580f6182c3078c3f021e0c24199822f12aa24a41a98009042a30bc239836700f60ccc5cf810f061225544948bcd184a00fc002800f006e276415b89d4800b043c184807b0666309401f8b9f12aa24a45e6807d18a6001400a80ff00aa03044ec89d51a9a14ec2eb49d592aa27542838b4693b3379c50e80cb14910d9e0878d1f13aa11ec239847912aa075c4e9852f006e0d9c4ec8507168e136426b843b10322d324eccde7146a23cc29a8a8293ab212477b882e93a7309423d847300fa314c00289d301fd24a65c28a1b088724a4654422f821e0c2403d833306a6002461f860118be07542b7857103be0bb414a8ee7045e035c1b3844309aa1374318444380f6349c23d860118c2110c300863493a72f4406049559c0a212415c88969253032c48548f1819238221b0c49f06c122561928f0090d70bdc5ce481990323bb44b548198b6a255204ec28b01391cde01b8bba846708cc5e484e102761cd6002800300f908ce0148c530276002c26182328cdb136c735454d894a1972221c51709b210441ee43278a9a172c32242b78a76030a04ec09d035716a411940f985f6122407c411d89ba179a03dc0bf023a25b444d8a33042201ec4ec814f85e20c7c1578b97067901fe1898e2480f706ac779811d147206ac08783091466226c10880bf12da013c15a807b031608541988a7b05da08945eb8a0f029e1bf203dc0bf12da226c15a804f061208444968329056e0cbc03f82c7146e16d403b835114f601ec39a42b7817e25b415a89ad020e089c06481411a1106ae087811d146606ac68f8531017e0c24788896d113623dc0938211056a2bdc1a88f12835702fc08e896d113623dc093810f061228cc10882b503563c5455741ab817e04744b6889b056a013c51988f714720adc51b8127021e0c241088065093a03fc66c81ab058e32344d68a55019200845fe8ad08357295c01086fc823b02fc435811d0221053e24c831300e2369208ec1ab029e0474183810f00120cc410a8353064e110a30bc5311b85110e05f82cd03160bb413f8b8c864f0c1c198821506a60a6c77183270422013c22143278316226442d82fd1ce2089c1934443853629ec6358ad91c86062c176822505fa39c4193c6b51e0d053e0d58a3105fa0474183814f145e19b42da8327042a39c4397863b0a62375c5e443279252067619581070d321d1c679414f912a0ad408e8307029e0cc410a8ee3134e089c1938c3d171a032434a813f1de1053e08e83070e6e0674771814e847f03fc13081c084730c9c76542378656041a0d5c11d060e36220cecd07023b02fc75e81ab0676047445982f31d9904760d5833b04463af405f82f1023a2e0475e88f1033a2bdc7398cdb00d2353440c411d85e23af419083430d962e843648b870676088c05f811d021d067644a812711e1047608e8617046e22640938af71a5639cc66d8cd9033a2cc455f823905bd08de5d085351a5618ec11f8237157e066c07d8aaa823b0cec1118ebd017e22544788a31024e345c57b8a0919b634a461a811d19b2110a0d5c1ab13a525562d9895493a702fc435cb9112cd06ae75e80bf1542043c0d5886b0446274c46489d5024e34cc66a8af683573afc1848ebd017e2fcc7888e27053606ac0938c8d15ed06ae5f98d1f0a6235342d6849f06123af40d588949c4f02fc1848bf31e22398c0938e2697e73af405f8f19165e049c78b4b2f912a225c44c85b50a6a32345988bf3165d3c6618480bf1dee049c7028aae9def225444b88990b6a14d415c8ef69c4f381457c4aa19d7a02fc0878aa110d6088c4e988c9024e34ac29885351a3e275a550ce631c4e3afc75e80bf024e2a8478bcf1500ca0c2424e80ff06a2336457b4f1586a239ca550c127061202fc5508aae9c4f3afc1638e63061202fc09382b5155f2abc57c8cd91c4d3c4e5a48d2915f13c4666d8d290c893c3e644802100160302786c3270192039607281049e170c2c771c32f1dc51c6e113871a9e130c2c6b74f07862601dc71281c1014204941204f0581562eda781cc3d0bde3c0634a86c11c993bfe192832d13593bf617e8efb8b6a18ea77cc5491b85393611382a11c991c7e050824487cf00141f344a7894e11fa1f5c07101fd06ae17c855d08021c742c182db05b21c7c35486b703560fac1224ef796922fcc5a642378d520b7c11b81a69deb310c2f34ef3862a3622778c6c104f135ce18a8d7280270a746f0400d8026003403e4bd1892a0f945e883e28e370bec38d8d369ddf17fc14b4bd186d6104239ac2fd17a2071c35c85310e6a311a776c5b9141939b610a83071cd93bae05082409dd30cb46f24ee784620a42772c22704852ace5598a7b1556021c593461f8c6a187c31b4ab39566290e044808b14852ace55980851525371e1098b8097af16f424380ab17ad1ace0ff86b28e930c0c3a087490e62371a771c2c706a535be24b8d6e8e3702b438d4c57819a315a76cce710d913b4e159834080030d5c0004ed188020fb275ccb931d7138fe24d8e3e9d9b24f45c089669d830c2c3234e3f8a96172c3214ca1866e38fa2dbc49b184e191c29d854b194116be2d785b70979051e2b083f0806b17343214001806a00040a34eb98d92366a759cb93020102ee01380ba8e63)))) (q (q (ReplayFast.packedGroup 6 0x18ac02d8e4680b304546c88b450c8a21fc15280591b2217ac3008229140204c415d832117720cfa08ace3f129d01664c88d91125d007601c812b09b2135428984db0a2e1334315862709e204b411d8059022a211400e82a5125d045602c84f10c4e18ac28b84db0a26135426c812b007204b411d82f7099a17ac09482af028a2cdc5a68b4915f20c841aa85b10a66045468885930d921b4c5c386610ab21952094c855053a2cdc5a48af90a6a04a20a2c059007213c4313862b0a2e136c28984d509b204ac096823b099a0abc59b8b4d16922be41aa85b10a6604542c986d30cc237c45878145029e111c346414f82b613b4542838916750166300803909e2189c315851709b6144c26a84d9025604b411d85eb029e2544422820f00b1053e28b860109e2189c31584db0a26135426c812b007204b411d85eb09822204107814e8ae70c7c5cb83448983016426081ef03fa0824107883b10520c4c74244c18642016468c820f0e921f2211dc93915fa180426084cd0ae627145e9855d160208ec5bb4573938a1e2c3c48b37169a2d2457c85b10a66164c36986610ab215cc5a54afd90ca24e44bd829f168904b6266812d15fa25ec43282350556007257ec2290262231429a8b6e825b08d42668645003a0a9c15d85eb10aa180402c8880803b2cdc5a48af90a6a0074096468d8d1a181c30089ee8d1b26242ff89928c8b07bc104820f19d620a202cc3210d1a2aaa01cc12b0a26145c684803910f60aec4df403989b22d6401c8d091a4a189c31584db0a2604ac278805904522bf457f816b17062caa02ccaff0c8a05647298b148073342428b803909a22a6a01cc513025621b4684862b0c4e136c6928afd04d2145c01082a7007200ee15d885c8073016401c803b1cf93496289812b1a4a24fc42582bb1a1134ae1908e311a3134963158d25056a2d12692c513025621b41588d098c562d1221dc47d08ee10ea5b9c479096d1b5e28b805a8d3f125421d412b8256136c28b862b00b619165a28aff02e22a6a1b4c05110f504ae313862b0a2e136c26c8645099a2d645b9836916b216f45a28aff003a04ac34f86d70b2613445f0c05b153513461c9845f81c22d8c22f8ae486d32bfc5b98b45003a13445f0836899d3123467446458a2e189c26a864510fe341602d8051153533ce2478c6f096d1916185864498eb120c63a8bb699b7032419281ac991b124c07f4c7b891a2e8a635c32318f6041262bc22718ad30861048eb09813160c390870e97e7151401a4bed861638ca5edc3390cb12f5e279838297a314ec65d4bcd865a33fa5ddc2f11da52eae2ea8db8864f0c541934b9f832637025c6c32b19e52e161878d249703127c6d54b2f890a2fb2596c30f015e38bc1354a2f945e2c2258ecc2109592c4e73a8708961b21cc732885287372a1c1cd8a94960f0c0431e4b0594e6056c5824a77863e3652022c045012d25564aa84ae94cf29dc54a816314cd192e188864a95fb0b9c170826495e7055c0b68a6495db127c3254ad1861e373a04fc419013d28c61cf8b548ecf28c43b34abf85ea03da557cb1b14ea05c45794aab85ee3a72550c32d1aa52a0e539816516092a0626b84db04c929de0b0817b16251b362f785f513991b1e36386cc94b317bc3fa4a338622358c3254a31961a28c40b1817914c528c65868a6902be2a02517ca2f14ce055c52c4a2f82da058457646718ce2040a115cead0e11027e115809e9413282410681f9121d282641d81fb10c927665ad8b6507322a3a4eac3370c163b9a4e9c2f7068125563488104835b06b40824929863e2e5a41fc2531ba105d61148c0882bb398472f883f02ba05d4682483f94ae05a45754839907220fc0ae817514cd20fe52c816915d920e657e8a9502b62c4a410c4e30bbd1d9e3b38b03160e05f453047678ece29dc0b38a6e8ecf05a40b28b1c8c3b18743b34779979a380c17647678ece07e40f988268ecf22a410188388d43362c17b86a08ebf2aa40d18af28e3f099c2d084e51c35187610381fb041a2082307cd3718f6322a1b3c3291d650ade2e0883e806b125c01a4281994634a461a83e084ff049c1028af6845f089c052827f045e056c786427f844e0bec0528c3d17560902117c32d019208ba119c0cb1c1e3652117cd09187901ee2d6871e800b044405f810f06120014117827f00f60ccc1668d49050200240c582ed046601dc0e0428191e2036475e8ad884ff0d44117c00500f6043c199830906a6002427481d7184a187432c4005821e0c2403d8333045e30fc002829b058e24a40048bcd06ce2e7c140818b05da09fc11881ed0ade15c415b860f04222cb2307c75f0a9e132a15bc8970422183a140c07b066600141638367173e043c184822f187e0a6c4948009179a3af469482810ade15c40f482ed0462183c15b8d4d09ba08b43b3875f17b61de215bcebd165a0ada307cde7143a3a64705428186ce34a475e807b066600141638b9f021e0c241178009179a10d4617860f050e0a0423981ed18f2064403e800f006e030c57482b686cf043c117800906ce062c6e14367821e347c184807b066608bc00282c700123af44aa81eb03d20bb414083670cb52556087822f1d7a347c03d8005058e0c2421a8c2f050e0d9e4e98003006e04d458482b79d7a2124597882e845f0d44002c07b0666) (q (ReplayFast.packedGroup 6 0x34ce18f8d329bb712146ed88911d3b0ffc74cc22b0961376e242846d169621c458988a7094a0ccc1ff84b11ab61c241928be710c20fc43088dda9bdb0ccc6a44aeb881637b2531c18b1df105b619c82ec82af2bac0ab816d14c5004e18f8013191516ee0fd85728b630cd414c44bd8b7616c425e4e618b5a398269ccd39096d3a2e20981bc80af015c5474e7d89463672739c4a31a8d2b2e54d8ae501ba2b2a731c48319b539860508c7a9cbf01a40784e53881a167a646c30f19192a9624f8aa494b739d4342434d869a0bb20b1c16314b52c0e14f8af894df2bac537815b1605390e2078dec9c633b646b64e2f97e203ec6204e278b5a0912712c31f1db22a9a70cc1fb1c31386e24684b6845f0ad41174e17881212da707c40f096d382675c81069a1b12446ce840d0a8a3432702c2131b1d380e2528eee9be7014407645378bfa17dc6b2803488ef14dc23b865d08e611ec32482e50a5d11de17082e90c9211dc29744359b7210d238dc29d0e35197e2b6865e9be313cc6404ce199c204125e8c48d06d62fa423e843c9363121c20f4997863e07ec70b8c3a93030fec1bc83f286c31a1c745419383262f4201dc36100760442201c403096100ee1b08981132e24d418f8b97007626c415489af06c2260415f8d8910b9269e05585bd0065265e1b08981121b0c7c5cb8aa680770d844c0831f020e0bdc5c986c9007635b23c1cb9518750d864d383ff09621c243858b9317ce2e8461d890d06620c243c1810713e232a416989b3133e352425289af0cb6197427b85550ade0d841f889b10786339c24e847f082a265a6f7c7150125269e08589a6976f373c32d460d8c1a18242654033976e00cc6ca45a585da16943234de7894608ea32bc4a50cad378620f86931b2930ae18f8c039c1e0412375c4a30922196c6e7865c884f300c61d41bd891202b42134149865202060658c2a80671bac34a40198032056c0198081029106d60da81bd05d9375e27885a90995374626282c50452131c25f8dae8a7b0c546b983270c9214f42654dcf89ee192429380c281b7180406d438580860e126e5c52709f2132a217cc43085e179a19fc33f05a62cba611c5190c5d19666b7803505c60b8461186590ad235926e0c4830959325e1b7807307bd2cb62508c968c37186c0ba8614801f003c5964a33801e28ca3bcc00f0ef102be00780ae856f003c15b45b7801e16da392c00f0e4908b6007822c8ba3003c2e84c77801e31da6dcc00f1b9536ce0078df2990b003c6424d9f801e367a6d7c00f1b652e060078b809b53003c6d44dab801e36ba6b4c00f1ad135960078d649ad7003c6b54d63801e358a5fbc00f17ed11a6007846898a3003c62845d7801e175a368c00f0da1030e00780c28997003c2654017801e005a6d2c4a50bfe195a661c2c51821009e0138cc29b270a9c7744d8b9cd2279a2b1c5631242157449345638ac615845134d41897e185267bcd4119ee253a634c2b116ed03ce05380f2803b148c278801d0a3d06a609381a8909b213415c82b110dd213642182bf1099001e0038c6893ab003c4ea822c857b0af46c4c20d068934ce1038eb0854b0bd41524d25880e12c2553c2f1154d346e25186569a3308446f74d09865e3422688c2c318212f4e1998bd28a4b0cc410a85249a130b0c65b4d03865a3652676c04f0406365a675c5190c69333e199865896270cb46ad4b05890a0ffc2574af382d62bea578c70f0cee023a534cafb15e62c120b7c16d02ae05bc5344aeb95d62bc40b08a56951b378453b4a89962612ba52fc30514bd0e460288a8907222a32610c31f18410e461c88a9e997f0c741a14c09981212c258ec32d1639329e17f81a101ed327e0658ae497a70c2c1a94bcf863e0bd45d84abb81c62aea5c1c2f10562329a5bbca77172a35b259bc305166d2d361148ed4835b032c0d64b4b86762dfa5a4cced0e152cee055820e966f0b241a94533858614ca580c0a501d12bf62a28d1e884f34dc681842695df29dc0658e0e954f0ac41a0418583ea0612552c31701fd297e1618c9e92ab0bdc70a472d860a1cb23c4c49b1d751d2624b843c8e5b08a416182668daf08a4161832f051d1b4e28c859e8d1b1244330c4a3096d191610a872c8c4f124400ac4a1096d003e007801500f9164e2248aa48ab3129423f4533860a3a2208dc32512a9046608c811b05bd0e2619483888a37085c6564367860a0d9a27fc065179d04a61c684d509e204a428d44ed860214d4242863e89a3124476044cd807a1c1a08bc02b197d000608b8000898313fc30a445f984a00fa0f2cc49131e0a9c4e0405983ca01621d9c40901050ec60cf8aa686cf0b24632424f849e333a19ec31f05e20cf41b386c886570cac61d85630d323a9a1c4c407067d0dee1808535165d0cfe2428d9285530c442488d1a854b0aa4653423b8666196a107c0c9187a0a84707412d825a2d8a0a7ca9b16c60e5c5b441459536038c565413195de05940ac8a5e825313c4684812902620e3422f8a9a826304b454d839716d20f541d88ab7010a2caa096ca9b07262d62095c3c507c504a61c6805a822b0ecc02d405989da0dea01cc6d7003b13645ac8a9b0c56145c00e84d1168900760958517003a00e471f89c28073007428b80391c7e21fa01cc6270c56145c26d84d50072007402c82af0a2e) (ReplayFast.packedGroup 6 0x6c619687610362006472241b184ee06c400c844b07f23b5c3d2444b80323b5c3d743f99e1203e41fc848b0f420cb463143f986b60d643aa427783621dec3ca878d00321dec3c780f90f160d5c1ac832d04ee1e5c5f987930aba0fe41f686e50d36365213bc32d00321dec3c7835b06b2122c6f041b1889600643bd878f01f21e6c310832d03621ec45f687ad0a0a11520d8c48b1e01030e185853b018500662508c3301f212841aa84bb09720d5c25a8b6316b21be45fc83d507920f4c58a8ab708fe06c45b7841508ae2dd4041827715fe068c00c46c78d8e10a2610c3111ac11e7e5d086870646398434e477b984203e46ae877b0f3d11561aa835716da2d8c22a8b589abb014407c86f887470d541ab850507f20e8a680c4a1052d30a6614844c98c70fec1f7477b81f21dec73e8d9d0f46128476b879a8ef70fec3bd46f986aa0d5c37c4b8d86aa0d5c5c64c2188021dea602c4930cc12e365478b5b0e462d5237cca9b16b21c8c5b143a586aa0d5c02883a48dc70ce437541bd8b5a06f2346c5b903790d861b086ca8b033404371864c89ff0dac2c085ad1b7a10ec29884ff188119361ab83590aba3b4207cc4090c9a1be407c849106ae0d643468799096e12843d980cb1b0610045f687be81f3193407c868d07ee1dea5a9c3170dd51dee18f83ef86ae0d645a940f9863e2e3437c864d06ae0d6408386930d2e1a1c33583ef08021efc6ce8e330a8a343423d83170622375403287590ef603e43d44b8d86ae0d641fb8b53980a041a367c6cf18411be61ab835916a60fdc37c4b538c9a124425b84a10f820cb41ab8359020e1a5c34a866b0dea0fbc2008ccb0f5926c602f8d5c8f832fb43dece33062e04323b0cf131b291be61f786f90dc91d5623886f98d3627c2326c4090ec21f0432686f9091a12dc23c847b09461d542458e2f0eb11d563e0864d0ec21be424684b709463c1c3d9474d8d3632a237cc35b06b21be43a687a50e9e121c3998da08e9b1bcc3a6848b1e0d1bce1ad835913621bca37cc493021612dc25187a90f661e6424380cb063e1ef2326c7c10ec20d6c1ac864d01961be43d289b11cb11be63e0864d01961d8424684b708f211ec5c6835b06b2122c18186630d0a375a326c32d0c9a1f043b08a6d0f7a1a64240848b0e8e12dc23c847b16a61be45c68cff18c63c0c3aa875306d631047778d89807a0952631c32d0f7a120425b847908f638bc37c4b8d9c5e1d3a5a9c6f906aa0d5c1b58b528df31d8419687bd14da2e4c3648487091619343a6810b0df11f062508c328f7b0d6c1ac84710d3604123b0c7610f621dce2508e168ec30d5c1ac80cb0ec21f0c2518773096e0fdc6c1477389023c1a3b0c44b0f820cb4065835b06ae3654631869517261a642aa86f50d921d1c22985eb0aba2e343de87731c86146410c86350f2e1d8414d8d889e2b29dc789c6950dea332a225c35708963c1a788c2f71ad93c1e1ad8359083e1bce3798cca9c2f123c70b4f039a261d62780c35b06b211c434d81068eb70d5c1ac83ee8df31ea43c6875b041a2aaa225c44b0df22f3277bc0a708490c6666586fb0d360c5c37583191b293b5e66586fb0d36340a722c10b0e9d358619b86ea99970d6c1ab80cb089911ae02782b501d910b61828c4c885310a4235842c968f0c442e78e36962f2b4405c830f1dae06cc1314a9f8b5a189238ac4b10e2a358239cc229199609aa36ccb47153e059458b444b88d617b42254581892a160434e80a10e72391436c4ef18a76132a777c51908160f02776cd170ddb1ce43768dc09d7320644b48a0b0b7a28d20c0c20b0e421a9433b8507009e3584160858703460602759c5490c892ede199830b09362eda4a4c0bf129109de58a827715c939be73780a501562002737c7eb014e2512006c00d1cdd14de0068536976f00345db4ea7801a3a9a6e8c00d1d65373e0068eb8983b003460e4435801a10d26e5c00d1b951836006860c9b7300346e7453d801a14f2375c00d0dd536be0068dd093ab00344ea400f801a003a519c00d146502be00680ae856f003415b45b7801a16da392c00d0e4908b6006822c8ba300342e84dab801a36e2642c00d1909367e0068d9e9b5300346d74b81801a2e026b5c00d1b5135a60068daa9acb00346b44d63801a3592606c00d1ad52fde0068d62972b00345fb4469801a11a22ebc00d0bad1b4600686d08187003406144cb801a132a00bc00d002d2de60af816b14a52be62508bee8f071e0c606415b987a2e545bc401385e2004a098c131161e2be40ad8a849dd312846ce4edd972e3ac2707c48d1c1d3b4e5c9870916093b3676c8aaa86f7101c1bd4ecb844e0b7a737c30b0b6d370e2ce85270b3d2cbe6e18531165d38ee27381169baf11ec23c8c411c762fc26dfc0391b7d1c9e24285b50e4e2f7a576c31715d9196601783e08a6f14dc2e686588e4b0b143924c97893a325a634c2f118d103ce24480f2802b123400a41238246375a6e4c3071cdd197e19c865e9a230cbc6884c7785d231da3fbc03b0fed0b5629f8dc884e30b541384daf866a36ba11fc313047d3afe19c8edc8e4b0cd43924ebd864a3c0a708c2ad1c2139361928e4c983b129460e81930c193ae6252860d0cb53ace2528ea786160ccc5db45ab846216aa5dbcbb7185d098618b8bc50aa201dc03f82611b61))) (q (ReplayFast.packedGroup 6 0xfb61568742879f17f468d4315862a1baa1d2cea10c810b6e44a8c3c825f0b6c70f812e87471bb4673436185923b0a1adc305045233e41a3435989161a143978ca71af50d5e0588bf0868f1a4c3a08da314da17ac0628d088633086c77140198746006213bc5150b3d08f624b85d70c8506f62ea872c81f30adc31885131932132a07ac2311ae902b630185f90995006600c80ad068d03a61618ec2815b006407487a7015a1eec07c80f509161ee47848bed0f6e1ed405f877705f6029415c864d0b02157436f86e10cd60b6435b867f0e8a09146f9864f0b5a1e7476487aa81eb0d641ad86630d0a03e400c827681d3006407c835b06b2122405f87770e6634da056c019017e006407a878101d21e9c05687ab01f2183c3bb40f5803203d43db823d0f720d5c3c8830b01d21e9c07c835b168e38dc0de877681eb006407487a7063203d21abc019015a3c543d5431981f20d6c34640e9803208f43dc80e90f6e14dc3da8f090f2235bc18a87690412173424b8ebb0eee02b43d580130f0206143b884970c8e190c171854b0a7636ac21a8c55045903a600c823d0f7202b43d580f906b60d5c2ed87770196029415c844d1bbe03a2159c41b1c0d02b605684a5003208f43dc865b0cae0b8418c82b30a4e309a18cc019047a140c3dc42b380320c643d380f9015a129432d83330f220ce43b88c3f0f02195c11e87b90b5a1c6c3bb85cf17ee1edc2b482bf0f6a07f42b940ad803218443c085ff0f6e08f43dc83190f4e0d8405687770622126c6dc40ad81f2122417d82270b720a8c056866f05650d8600c84a5185e1e442ff87b706321e9c308878101f20a941b080f886ab159423b4319803208f43dc84a506320d1e5fd80f884f7184432f423d803209ec3c8831f01f20c0c245835b06b2198c20f86850d921cbc3498abf064630ec03287711c8235b431f8343047a14c40f78ca70eee32b43b4427b81f2122c31c801906b60d5c1ac827b0f6e37b43d586630cca107c342866b0d2609f46458c3b00ca1e043b88d270c020b1c62f8c611b92361c23d855507da0fdc1ef84df07c50ace07c835506b602b4215427b803209ec2da80f484f703e4710801901f2122c13bccef01e9079e158831f1c1106c63068dcf0cae0ce427c857480e701b4039801682432fb408840f9824203e419683a481f3048407c827700321eac0d880190eba0ad407a41b18032044400c81e70f4e06c405580f483cf079c24c8d6709320c2407f80191c3a0f543ce805107f62e320f3c019014206c43d380b90eee083c3c0832d00320d540f382c7166a0dac631879c83cf00643db832d0032041c34a867f1d361d720d8c01906aa079c3dc81b100321bbc34180ed009e1d720f3c35b06b2121c362835506b6121c212412181f209dc00c827b05660e8c3dc87ab0f76006424f8dd10f220c7c3db82bf06aa079c05083470f4e0f3c3bb8c2b019203140908780879f0bc42dc86c706810d1e05082bf094a006405c8777041e0d1c61541e780322bf43da849f1ba21e445528065063e3812090c4a519420cdc308831702ea08a465b829904ba13ec0f38bc502422e021d1c3ff07de1d6a159c019083a0e8c00c87bb00321edc1e7879105ee0c7c00c80bf020e1ddc5c982b30a150f3e2528019185e30fc2aa878106ae0d641fa86e50d3630f21a3c0c50f02184414b427b81f209dc00c8347079e09ec21183a30f5637b43c844238f6237b43cb427b867609ea20ec3a30f550f3e13b80f9068e1f0c00c83a30f750d1e18b801906aa0d6c68f8d4d1ade16b41a387bb0f52120c2a284230f7e14a438580191a4a1eea1a3cd4d0b5a0c5c6b7801906aa0d6c1a383cf0f561e9424184231de638cc37787650d9e1eb21e7cd4d1a3e0c5c6b7849f1d7610a425283db079e2a9420e8c0e868f0c5c6b7801908e212041a384830f5611543c84347862e35bc2388d4d0b5a00641aa835b08461b9c5f383471b4a37b42aa84530f210d1e6a685ad06b60d5418b8d6f08e2108c294870b00320d1c3d5448189022bf43d64481862e37b4719879288e31e943c68455894a2eda214c5bf09ba0d541ab8da51b962d421fcc5691b4903e600c875101f212143ab842907fe0fe43a58bed0ea60fbc326445386ae0d641fe83ec81f3006407c8750885309dc3a780190ea20d6c1ac8759094a0fe43a58c9d00321d4424084851d4e1d5a1fcc31f0032356c3a843ef8dba12c21d2c3ff07dd0e8e1ac835b090a107c3858b0484f70064088427184e209ea18cc4971d4d09de13b8cca836310a42d68d4c81f30d6c1ac8c9c81eb1ddc05f8019803203d408581b101f21d3c76b875881f303e4244835506b60d6433186e71ded06c607a810b07f103d607c80190ef61e3c1aa835b03621d2c24480a7084a1b9c3778b930d1e03d41698d94836303e400c877b0f1e3b5c379879906321e5a07cc0190ef60e943c781b10f3203e43c58ccb0dee1bec36d869b1b2a30f4194877d0eda036c739879507461e4a1d2c1b1003203e41ad835702160fe43d987a30196113437b86db07f60e921fccde70bd61b4400c835b07f230b43d843f980320fe43a7848b06b60d64238869b0d1e30f461d8cef1aa21dfc3b787750eca112e10a8a5e87f3379c2f5835b06ae032c22982778e9a1bea0d8c0190ef60d6c1ab81b10f1e0cb40658c291b29) (q (ReplayFast.packedGroup 6 0x3a618382150e7a1a4c29b8e6d14563a940744359972216121a6ca2b1d4a25920d5ca231cd2280a01cc03909be06ac09688e91bf6289a01cc039035604b451389e911d227c40288b7d17260d62096cdb7025906ae1838dc9042a39b439e82c70d2614d2096cb9111dd00e619884a31bce349c2f5803913d2267c02883fb05b63a344af81ef166d00e62518c37186208b46f3803919ea06ac2e883710c6e0d4402d812d071221da0d5c4a3186e30c41168de70072349c1988c2503c607a459b81ab0b721a3c39d869d0b5a0d3431b45b9891633bc6d089528b0b28ac7348a068b0339c4342453793e214d218cc307063114d661e89a488ef0294053895288ab0d9c10c83070a92062c7598e810b3d053e03e8455081a11dc10c8e73102e0cb44f886930d322e843a386530aaa166c29885490fb60c0431d814f10262e242da87f514be1fb20a7c59d1c861434401838300b6053a23bc7e9033a39f440b4455902201f45c88401102e0ccc2518c311bce155427b85eb0cce1f6c18384551b92062c23b850b85062fd223bcd2706c21fd416d87ec88ab10043f484550f95101620284768a0b103c36945038252043227fc0a718d5137e24784090cc112ee0288e948973102427f447780a2141433c412980fa042c094447193e210ee668808e825301f4094847708e239cc4e8832d020e1a643a386970cee1a4c5d086b7042e231c180840d1a6a368c2aa85eb0972273467389c710d2080c1b5804f011a01946208e4f15a210ec050893b0b5a34c225cc5191846384c2ca44719ce6274419681070d321d1c34b86770d262e8410b88c7060210344dd805107f6365c04781ef0342019469a863f0c7615542438471138e273456885b5127511de03e812908ee244225ac54900ee38aa23bc19d1cfa2742238ce431376016c0288a92825301f423889cb1722274423b81291809125e1db84fd1bb904a64e68339139610244dd8505025214c429a88c70626062c03b81c9090319b45b64129881226ec4e58505199a2db40948b6e88ef2e444e883390946100406d897d1a8633342aa856f0bd6199c64282db09d2231c2a7893b00ee32b2238c9cb122207fc19484931876363c20085610d2e365c032866b0e4201441f8858313760f0c298840907c510ae1b58eee842f085c53141c580ee07120e8ce3903a10e26027821114f50d8610a836086b72f8c258433f91d636dc51142879bd6186a0bfc21b166d01f603e811082eb0a9c6f24151863e22447388141841a332209bc04f16f904d6161835a80fb043c09b807d1442002400280bf12ba0c2410c8c651b0e17ac16d899d0506222c0c58191009e125c473407d826e043c03e814102a205fc09a8351042a07bc242833f050e336c0ba433f890a101c1bd84af08ee20b2143c1ef111a013c1ff8e8d0126267c3398c5f0c022e4c0ef8cdd020504d6242838919b605d420384af0e162e8409a8287090a101c257870f0cee1c2c5d0837b067e2ea468c888f17be211a19fc8eb105a0b041088b1a826b121420384af0e1e19dc19f8135084708440278e0a867f101c1bd82c30856062c30b833e82eb1214184888d133e288c02784ad05821c2c3868ba10cfe2f7c0758e9b12be031405082c302ea08a46848b170e3d0e26242833106122cdc7718471080e0dec2578709172630f449888bd05fa062c597428793422f7c761893082ff12145138407095e1c3c33b8d1911250546512840702a207bc448804f1c1619dc38784b082a3101c18488910422013c0a88a2909620b04283870f0d4a1c840c0817f0b0a23b409f85550a4905467718beb1345050603e8137021e0a1c211814103de12140a88407071212bc41e84778e1e013c72b4151924212044464141890a0c240a0847719b62c14384870b17262e8461d8bdf1242242441e890304220b041618b1a82830ccc2428ee301b205440a0840707122a2448441419242267c44680c9028207e4569447794460e244914423924e0e245134287924a2894203847680fb043c1848137001212d42428219097201f4716813519b62cac10188bc826b121466d885880fb361c2f582191d120a6c771853305060a1c0c5819100fa000c01b813509761c9c2118b09108d12ee44788eb12c2013c101812714a912e6449804f097226940648c3d0556242a25cc48504320c247718a2b160a1c2c5d08bdf01d303a44b244b5861228b41ff8891009e12d44d18e2d064a33b447644b59122361c2b682191d1214cc143828312c614940c888ed092f01f40938203000600dc09a8a5489030ffc22a447791221156194804f03f2365a09bc10f026e115423b8b91143511de10d819d14c6247a22ac47708a6115223bc137021e11dc10d8a6288ef04dc087847709023b4c11b8c3d12111206242821b06123b8c58287090e162e4c5c38ba1046e29b46d1892317be03142f58d09120511de0ce8924826f2c4c50f800511ce043c1848477043204dc06c88f115b2080c4454137843202fc4ae88e71dc6222c50e8203009e0ad409385b5026e392a23bc19d123d11c666d899e88ab2e4451243bb81b20eec4d14137966204dc57b4453890a2a82226c8bd171223aa211c42b040622444238ddb0846223a215c8ed11d622c4214c48508472d24582441d95ee008e0118a7a87eb049c58143ef8bd6011668480451a21) (ReplayFast.packedGroup 6 0x2a6c0b08b148bef057c53245cd95862a3c06e8ae0815b02b431a4117838216e408b45c589062a822dcc1c709c207022dbcb1102c22a4a2d8cc431bf1110660984bc81a7052c06984408b5f0c7c6bc4543856e150a2d2c3b7004a0efa2c5c4a51a8d16162e985130c6d15ee27e84f1077d08fe2ee823e852f10542308047052d150e2ff862f0a32150a2b9c49b146515860fd8cbe8aa708b460e427b894a09ea2a1c415094a17fc7018657175e1182071cb41158e038c549416d831605b229fc31f177514f653e8b0b02c22c6229bcd2f0cb914d606980d1002d148643782ad10a5145e23a8cae8a1708a414c44bd8a9e14fc26544a7878e2e52219ce77005e0ef20a8c1510db10d7e6f784b084c318bc12e863484a3144428b84ca847f0dc434f4071842e0982035c06b00e1018602c806117da0612061c00b0006030204acc850ad2333a030c185021612f402c8061154a025403b835e812b01640c28095093e34ec0308aa507ae2c9a04cc0dd158102560c2810b00b20184552835103de019425e800509621c3c33b8095009605145a24061830a016424f80fb00123534030823f06be2caa030c185021612f402c8d4d00120264061818502160c2c198849f1a760944030843316d20f2c2534061830a016424f8d3b1a9a1374198830b0bca01842d242519a9a09442904099830a002407d8059093e38f46a6823f06be2cac2df8d3b09ba0c2c784833106a214ec00685351ad236a40a68099052a001c060423f842a062c11f40c3830a002402c849f1d8234ec26e84050a76142c5e9825d0186171411684350599030e02c849f030a3b045e9825d080a34ec26e83310616357c2f280c30b4a07a45ed450b893e3b041988d3b09ba0c2c1a8850b0a6b331c290c06105d9142e21a858b13a912f61ff8401143510666b5859a830b01643de8184838705342d8418580b2061420c831f020e2e4c36484bd10220bd477981c3068512f620c80590222061418f810717261b2425e8a23057e366c13088e8897b0aa4779895f03ce23a221bc2b1014a10da22ac0691b1d10660c2845500b23bcc20c8929179d106620c87da897310241b583b888ab061402c8111042612f425c831f0a062e5c22a45039de6016225cc2a90972347c298831f04261c7225cc213097112f602c831702221b8c0044185821a272c0c28b9113a1061602c8317139604443718ef31222061446344b9863e041c4b28b9305e20ac438b4327864e321222aceb1068a0afc475444d857e16ea038c071002d10661798b9c880b0c5c6a68e3f0b6e16fc202440f864e14f46b98405845a17f45ed43bb8bee08b21abc41906ad0e362b08c5a83a3013c15a80ea838707440e14389944e33c44cf41b7836e23ba1afc35f105a082c446435f8422080c47442719b7e3212124c859111e17bc44941e385ee1cc46b641d1840e082c4e541c3918e084c47441b791d617bc45e41af9026296440b41ab805e0f920a8c17d0aa501f60d781b705d9016603e81ab03a20e24512835f124a39cc5168059139e081c4768217102a0bd40a84059871228941af89251ce628b420681ef021620544f886930d0e078c1c683070316152475980591b92070c2cf859b00ca01d428a857b198239ec6b580f30e5a0924502861918a9078e1b3845512c623b405282fb1cbd074603e81ab001207444e781e3144a39cc5168321172e0d0c75882f511da085c40a41e38356078c0d581d1139e01f41dd840104e1074603e81ab0012074410c8e73081a28b44f886990e8e2c9c69a83e90aaa2c846f8859c84e3137c06d89ed1346014474641d1835601f40048a2503a2078e5c88a2c83a330c46f3810b0aaa078c40a88ed080201a43828bcb1c69040613881010bd61a5c5c98d1b0d621b242aa81d084e30c7c15380c902021a5c34a8b930d621b043648270877728a41d2c2bf0ae50e36476820311210e26108889086bf07e444841e3860e372410a818b05060eea0d5c1e3001200e403e835f063e06ac1038edc849f081c18f8edc835723bc12786c9172606aa1afc2f706be081c5cd435f9ce60bdc5ce88e886b3084c5cc434d80ca01441fd808e849f2aac103820d1059078e01c8009191e0c7c17b821703c62e620f5c339031601fc03b831303d607242618deb027700ac09d41eb862601dc03f82ed049e07220f1c213041a22320a7c0511c91006600c84bc825b00642d7412980320d7a074c40f0cc100e603e81290a06053c01c840d0012086473981e301d207ac2068e7301d208641b385191872390c09685430d0a35ac5c98713058e14da074c45501d1078e01c807d001239cc10c840d029e01640f181eb83d61a145c9853714be27c41a641eb9b7604b44778a5f0899078e03e80390012086420680591ce60cc40a7830309160d9c09686850d1e2e4c39d8537058e3b8c17181e30a260d642cd85671ad635a40f58ee680f301e406b43599b3e0cfe22f829283c7167c2988d9f074906ae4f888ee825b122c6778dbb1161016610c83070a92062c22a859b0b3e070c2b584db0a4100e603e814f001200e4096838d081212e40d58359186215c42008c25007e078c0f58ae3164e2c44064821100b232045ae412d825a34144f4412d807204b46db8c311bce15542b88389067e2354202821110590e2619883071b92062c285412d825a))))) (q (q (q (ReplayFast.packedGroup 6 0x8b45728b6d1d7e05cc58a83ff04e6037c63a885682c3002412e84a902220d440878151067215341598c3f03be05845a28b1502b2059c2408afe84bb12a400481510222043c19c830506a61dc412e8a5f02c20ddc595425d860a0ce461386d31a9a152c2e3825d1cd608b45528bdb07ae0f6c24b43778422080c01d8e6311c50a3e252846508c2156406283770786360a126cddb0d9905861ff84b10e121c2c5c98ba1020e0c9401d882509da21820a8c4a9022200240a88a5f03ae10b20a8c15109520364572810f019601820a9c5ed10c505460048153066212a40a882290586043c24e8d5703ba0a3c688853508b211741e3847e82a32f546ab800902a60cc40ee81d70dfa1dd40a8883f0d8d054e254830500120cc40878d5714be0d4c37f81530dfa058422280410dd2119a0b0c6030ead054e52f830500120cc437f84a9021e355c37e849d06a6309c323825d049a2a9417683d702a61dd473c85b70eee058452847778192101c01d477587fe12c43848b93187a27c4431477189521d623abc7571bb637043848b8719b600ec68988628edf10bc2e985c30e4a31dc6068d6b19751db63b5849b1c011da61cb8b5e8ecb2a6452684491515045e0c581168ec3081c4184165962a059454d449b95021daa071c05b08220ffc071441997fa015401e849a84ef102c3628c0d04ee10623aecae108922d6a0a8c151195604c23adc229060a076c36b475988220ffc5b4449b95ca2d8c2248b748327126c1148193169d1d5e443888506f620aa131cabb1499097e52f82c304520cbc1828d09008a001c13141d5860a097c0ea47019df2043a2c7c00714be098e131807d1da907ce0f98c5a8a1b14342c785911976132a327c59b0b3a143460645658c9e3b521fcc7010bfe0fe46d28565027a132c3aac5130c5d0ff62428483142508ae24183fd045507560ea842c8ea70ffc3a8cd5918790e3602881f5829e068430b414583ea0e3204cc14501311d3e56c8b2108922cca3a6c13119aa054228ac5151c1909de20582768e9726043eb46c38bda1fe232dc5f11371192e31081b70be2230a324c5fb193118363fd8991175626622ecc31f1519165e3618cd682130ca408445739a5233542cb439b87362a3a06bc04701ad154e27b84ca89e30cb42f68080893f3a1c21a423d86aa13ec11e43e19092089c42d4311858608a4540851d1b0a13c4688419386220ce42ec819286e70f841f18373078e005a159c49f0a76152c2a9860d0b8e0aca24fc49b0c962e7c2b985d90ae230720c9c5c7093e08b46088193029a2fda24fc49b1b72064c6d54029862e127c690802886833b641a045d7824e216a11ec355047a175c2a0874b1ac5156e6af8c16881f119c28b8dcb0c910c9e19c840f08e6350c32d856f064d155e1168d42825b156c2ab812c8e9736ac64a46ad8ada361c2fe8df4847308e46454569982a19821e7c569079d161e627874a8353082c2c386ad03511d2e39a860e8e930bf4765426b89b609aa3a2c5ff1a351d0e0628d008e670a2c6d9473180c2180606c8c9e89f712fc39841d5858618047718c5f03aa14b427d47318ad210d2393c4850d991c8e10c8a5e8e3b3c2402c40af815e03fa12fc229066e18041628d8704bd033606685f517691c6e30286348b9f0c442e78d91058a08a475446eb8b7a3c1211cc6990e8e08e22bac56d18be38b227dcd2f0aea13ec68844ab8586326a23bc04f1d1d08ae11584aa876b11dc3f680ab101d05860b08ad485bb0bcc17888b884030bc41008127076a0b7412046cd845612b2272c9571e1225ba102c14d0a49069e17c8205056a049c27281a700ca0b7437544e5840a06a2149c6cd0bda260a132c32d0359097e31a82930522143408f40b58c0e0cd418782c5085e08a438086e101a631e426580d10e4a139405a801704ca064412f4175863e05d21afc04f04060d7a38bc04f055603aa37cc20315ed1bde2aa864c8de7106c6ba46ef98323b8a373cded0221141e38686690e1e1c842c38507058214c437346ed866a3132362c56b0d891bae7758aa48dcf2a7c57646e587ee1672370c2c5196117a642682b50bd11b7e60f88c28dbb049c55e46db9d6a005a36cc0c9055a300a369c49f1ba11b3e18083a28133026454246c786a204c2362c50f0b3919be15c8b00822f0c4c08b402b805619ba12fc25f1cb902562628094807318e401c442d865e10b207ac5fb01e91a961d487228d3f0854761442f866a36ba19ec4e3085d0a7614e833c8d1b0c7c67045439b4a0fe42b285428d070324241811a8cf30c740f88eb08ce717ac68a466f8cde244c10588a88cdf07fc0f988ca827b1c042e984ca8057084c0fd8207115500a609e802b00522a92331c215060e0cc41a9818b0cc519b633f870d0955199e5bf80090ccb372410a818b060e12a4331c10f022f01fc03b81168cbf12541b8843c8133026456e45b78b6e2c9a14ac14d0529195e20a87488ca711cc637464f81423a6a326c4a5194118c61df83b909b2312a070c0e115c105f60bc817d14e515de1e285768c2f2bc425842958c260a52010c025004210f22fbc517087d14f630b8464838f3a040e341698a7a2a0c0bb85f682a31b640a88a8502d22c3a30bccbd08c1183e10a818b060e33f43224163809e058a0b7c59d1b8615da0b1cae902de058c52946039656) (ReplayFast.packedGroup 6 0x18f431f85ad1d92104402b837b071a27ea02bc04d1d92127447f88df058e2e8c02880d3016e015a018c04d142a0dec4724029805200c41ff804d0012085c5f6890106be229a018c04d00522bf44ef402996fe0ffc026809300521d444dc4029893a002403880311e1234ec298804d005226cc59d8a148053005c014804d015a3704444899b025a2392056c04d0e121c2c5c986a90d6e30f446181a710c500c602680310ea226ca018c4b1001201340388709172630f44db87870062230a049c309009a127400b8009012602b41638e990cce018448080d3114e09d475b82b5009e049c52b40ad809a024c51e8a3f09621c3c00b804d001204ec4808181114d024e00b804d001201c40148e9900c2024c784800d058e053414a80ad01a60314068805b00e604c45528889110202840c980e6812700240268071040a23ec258870f0cee024c450420580120134038820511fe0d7c45242058962002402680710a0e20dc3b1803082770c4c0c5807f00ee08540e085b9027504b61fa835104fd01c603b80710aa2191206ec8091e12202a063c1fd0f0501360268b7e80cf0ccc1ad8571040901360048665001212a40268ded00ce101408740679d3a0162026cbd500ce013406e8407018e005c1bd8b050e1e19dc68c882281bb013418880c7002e22d4582870f0cee212c049c203009e024a063c017062225c44ba88b7080e12c43878181109d01360268bd500cf1b4c15e404d801212a4331804d1bda01641aa804d1bda0164188872711f2227c1ff835e809b0da4203804d066e1214203837b095e1c3c33b8d19106501361b9805906d2101c02688fd06be228a026c40709621c245c98c3d06ea23043c2803184160be420384b10e1e19dc38586b70e122e4c15c8d5b012638d408182d901ba01340188067018e09041228129034604b46044375880e12c438786770c9a15541ba8d1910690dd620384b10e1e1c8433b870b0d6e0ae417c820b0302160c6ed8d5b012638d433882d901ba068c120437386aa0da65ea836900b20ffc25280ef06220dcc2428eed085212bc50887091aa6302c5f3832507860fc437b87f686e70c4447c835f113d0da6071831101961c3433f81d1113a10a444f435b83160c1c220864486af062c10a858686ab101c74c433786b634f2188cbd50012162c15ece9d00c10ace065896f10960abe6548ee108ed024e1ff8092853f303420583e2852710ec61e4273881609ca0d7c519081610ac1b58357076e00f40398c41094e393a08bc117035d09d661a8cd901fd03e629c8d9f04ea03e2139c51906d6125c67542718122334408142658ade1744138863284bf166c26a859c835b352417381ad05c217fc6d2840f0a2e172c32341df83be27742f8898484bb0cdc1aa865d093e10d423985410c85045e08b881f0be21ff2126c5130a1908ae24a837284030c1418841df888e0a4a0ecc4870dd5075626284fa835b17e43794095897e02520c9c4830cd905f655088fe82f7256c0938888815b0c2c0068e3f184e14ec28880ac81731d7c0d083b08083010405c416785f2049c0b34173855e08020b3c29f1dc90596062868c82c30af443d415589fa32020a8c4bf0a29046e63b852e822f17d436140df840e250205cc44502aa13d41df409f82fa2c940bb8a90802f12a40888017001212a434f8215022e043a01dcd6b04520b142178da9181a31dc65d401796fe005c004872300761214256870917262f5400b800906ce114c04f8ad10172019406f8ca900c1037e66d858b1dbe264c1ff80510c2d027e2428cdb013e26dc4cd86cf118500ee00b8bd50076002406f80e387fe12c206fc2c3043214cc1148d5717da0c141b387090e1a39c433f8a3f0aca229a01dc0090076027e2c5873080772fb43a98b131371005e5bf8bd5013e005c06f80610196038c0a8848504ca06b42568cdb05a61c24385803b0de22e845c281d50c7a28542d6811a82a303bc0a883fd170a2eac3fb89f9187a1a44201415184ca336c51e81d50075038e5ea80df00c21c9c5ea80df00c203bc04f801701c610845688b8500ca101c25887090e1e2e4c33b8c3d0c1a230410584ba81c7032c0a88483080e12c43848b93187a29b407181d514310546065800906620c3c13284ad19b61c2437880e30452075463c8a190e4a046e5da83ef0e59038e115899881bf2f54077809f002e00246f68eab016a037c1fe8cdb0fed037e071848501be0dec36f40e381c6120c5c88a1881c7037c60f89b881bf0324203811a813f1e2400b406d800e3b5200bc4a9021e037c5688d5701720444182801706a23abc114806d01b212a408883510dfa0262036c4a91dbe038a00bc4a9021e037c00480b9002e1d641b58bf106ea11e420b85dd0aad005e254811114be037c2ed810f15a201b46ab80b902a2018406c809f002e176c12680410dfa180a0a8c4a91dbe10441ff805b0a462c9c5b58a9302f60da46ed857d163a04e6105883681bf12a40878d5700120974088830502a21dc40b080df02720c443ad825f17fa1ccc1c5836d077904e6254811106a22d14087806100120c1419c824d02ca2f6c6f48e6b02722db40b98afe82cb0ce40ec81df0ae237ac30d841902c9037e254811104ba0d440b08b45021e01846ab8009060a054419c8c271a9a064c2a58cc50b5a171c06c8e6b15fe)) (q (ReplayFast.packedGroup 6 0xcda067c3370946349c3e98c3d0d2a1bd4067823b18620ccc2f58bb505b61f643e882c9166e099410f4149866e128c69387d30fb630f434a86f50d2e19ac0678e730f9e04043ea806d0476383c2f5846f0fad042608687db19521f8434c87470d2e19ac19b806d179a1f942518c311c1e15543a5402186d6123c2158d9d0a32377423c83b700420e0402a406d821201b43f041098fb61f640a484f10fc901b63ec83ff0fb601b41b387ce80db032c19b806d0fca128c11d85eb02122ed2036c2370d2a1bd433f832d088e032c04080cd0bd61f4c03687d103a21f12036c32f058e0c14114804500da32da1b3c3371ce61f9419683ff0fb608643ec8bed0fc60fb424387e106ce269c3e843ed8c421f6431c85b307da1f4c52f87d100ba178c69643ff9dd20cda0a4c3371bce17ac73981490f9d0f861b9812707450ec600482190009098e25f8ec48397098c56d419387fe17bc202414f8a02072a0a6c22914be0cbc16186130522053410f413b819613fa033c0670276043209bc3291aa21abc0f94067876204ec0a789730da225c46f387ef032624141f086930d0e09f403283b10da225c409b884b009e395445a83071b92062c03385b902660b321f0cc3d195224d4308895e802f005c1f0445d802e3ae222cc0171291114e00b88f0889f005c40c4445802e3bfa220c017125510ee00b8a34886b005c40d442f802e24ca214c0171315108600b897e8833005c4d44417802e26aa208c0171359103e00b8994880f005c4e44405802e282a201c01714190ffe00b8a0e87fb005c50f43f5802e275a1f7c01713790f1e00b88b28777005c49e43b1802e259a1d1c01712d10e6e00b896a871b005c4b6437b802e22fa1bbc01711e90dd600b88e086e7005c4794369802e21221afc017105d0d5600b885a867b005c44c4337802e1f7218bc01710090c4600b889a85bb005c44142bd802e21e2159c017112d0a8e00b8a38852b005c51b428f802e24b2102c01711ed07d600b89f4838f005c4f941ab802e235a09bc1ef042a22d409b884a8327005c4b3814f12e630c409d86d112e21fbc2478de709ee073461d8d2f18fe1a4c1e2852d0d0e36ec13e88b500ca0c1c0d581c8829f005c4b3819312de0cb409d87ef020e1a4c34b86950d0e19dc33586f5038e0284053895709ca25c46dd827d116a01941838bd11296053c0f78ee3126a03240fa895f03ef17d423741f5891a128400a841518f610f41e4833c83270cb409d87ef0c42041c3498687038e0284053895703ea064c00b841512ce128400a8d710cad07d631082b312bd071e19189711de622d40d3c2ff1cbd04ee00b81a712ce124c085893f094212dc1fb813b12e60cb4425820d1db5069e4af801712ce069c085893e834f04ec4b9832d1b2a2e4c3648db5109504ee00b8967021624fc09d83170dc63584482893502030a9c064831f03f6040209dc01712ce042c49f81a712de036c49a82a7019225c417b831f0276257c6a58e19120904ee00b81c712ae259c085893f034e25bc06d8935054e25c417b831f0b5e020448285eb0275071e00b8967021624fc0d3896f01b624d4153897105ee071c4af85d9041a212a0e3c01712ce128c24984b707ee17fc20a828e834f005c4b3810b127e25c417b82bf1c2a35b44af86c9187e2e4c61e89348327005c4b7897112ce0604734895683030cb43cf87410d26368c08285eb0e8505f66ee837f076d042637d869b021105ee17b81f705763a8a099c13302770ce4666413387763512096c4db0a39039e1708ca481c7005c51b89ad054625b206fc017117e17d447340d3802e37da05fc39b017e2d941ce8b56817f0e8451840b9802e04cc464406b8626314403581c0816f16240e34005802e0012056c5fb0b5501c600b80be8063005c018404d802e113a018c5d7117d00a60f7873c802f2f542548e51162600a400b804d1286005c004804d00e2085c01488b917da25e41808485015a12b4385870f174219dc583863f0b5a02dc0308ec90062254205bc029002e01340388bed0e4e25e2056c0ad001201c410b8029002e02dc22980ad063e01c401480171aa6120c57e8958816f01344ad88b905ba120c06f40ad80e202b42298071015a00a400b8b7f17da17144ac40ad8012013410b8029002e250c4ad88b906122fb410c848312f2336c18083a3126e3b8c4bb407189523944038845300e200a400b804d0012250c4b9837b027622e2038c4a91ca22c4c0388029002e01344a1897312f2101c78489770962141c4284071895239440388017005217145c8895680e300a400b804d0012250c4b9897912b6101c03886831b8222e449b88510a0e1c544bb8065001a0b1c552814d1e1e1d32049c213114100a65a5802880f72e4c6814029962600a202bcedf00f63b22018c05107fe07d2014c49d002e002401484851dda0bf4018821716fe0c2410c87270072024c7718275015a038c02b870b174218f431f85ad17461c0c05c40ad809a2394444817b0df1024e00482171dda024c17e8485009a10a40be83ff160a1c2c3878ba10cee18f431f85ad1d920e344ff4093809a10a450b40318052121402680310cce0ffc25787091726015c1bd8c3d1365015e0268cdb118500c65bf802905fa3bb4242804d001212a439380390cce00c41ff84af0e161c3c5d086771a7a) (q (ReplayFast.packedGroup 6 0xc3c0b98229058a059453b89fb0d262e8420f83c302ea028464d8267010616b43208531081a0f720bac1bb15dd05ce01a8a01026e04ce17b8174825f0074009810b03e900d60fa82a912a201b4099401d828227bc0fa801d14021f0415489fb12a2029417d803513ce2bd4745868b0d1216b435586b909a2342c5d289c511be14c40b98880806b07d4154895105f602947848d0f006a271446f8531041201a4078812f03ed00760a089ef0606076c4e281e912a20c1416480cb1102016c02781eb045207c44f385d5003a18dc18c849a83e3029c7498af4803b175400e41eb826e03641558a4883d33734756868483b727bc1818b7703770aec44041ad9c4e13420a0c9ef13fe032c1578880827f3ab433d413382162712098c2f71c610426084821103f226fc46c8645122d042643d8865105207fc322883a820311d45b940dd894234e206ac3cf0946351c06d81370676124c6b2866101ba0354080891a81bb17fc6d283f90b1a0b2c31a40d58946351c03080db05ee04dc153833b14121762061ce7d0136119c06d8137054e030c6a5813300c203740f580d481bb0a9c2a780d597722f1c2ec40c3923621ac48b409b8926198406d84a3055235346a78d1f0b7e0f2c1eb847f154a026c061836301aa06b2009c13f10160c5c06e880d09461b443ff80130262201c2a380211a8e07c43f34013862e0d0440480dd101a036c09b813f10161b443ff82a90fd6042400987e71a96200a098c13f10160c5c36887ff0682202410481fd0fae0c9c3f340dd991e1ffc09f834101ba20041968141026e04c41a088090bd6181c0408802826304fc40583171a7e0d044048f0b058e0aa431a805b037635f409887c882830c5c09f880b0682202415480dd1cde1fac1508f0d009e1f2209fc1410ffe0c5c18d8803027e04dc732880d1bce17ac61884f706660b6c3f58305039e0a1c0f48008839f13a459b413f8636200c0a087ff062e0cbc1a0880901b60b1c406832d1a061a5c34c86b10e8e19442f582e31dc604fc17582310c6a09341ac413f83de0a4409f82ed03b6060c0e787e685c705043ff831706822024163831b1006036c406832d1a061a643a386510bd60cbc171833e86830c6c40180cb19521a5433f84770f910c6e18d880d06820d665c8880686833ba418b431b862e30fc09b84a10636201c24784b707ee30f434b86771a321f2218dce7d062d05060a08341101a0d6418d8c3f026d0d661ac87e7068220340a08317187e10a21acc341101a0c5c31c8ba71ce60d6440343419d9a08343e441418c722e9c1a0880d064239c40a087c886830d04401846f12aa2022237c3171ce61f9c233c0db0853040409b434190d6201a178c31f05ee15e45e38b9882cb0cec0c2831f05ee29dc5c986c9176104de0b2897b026e26441788bed13190bc617887f3068222ec034816512f610a409b89910da2264c196820b1b1d0d0609b8ef313210bc60b2897b021610a209bc16512f610a409b810b0fe504de004816512f60bc44c984291862155409b88bb060e39cc10a898d08021cf433a8d1910a904de24584291b7604dc34789070e7639cc5d6898c85e3122c0b2897b065a041c0ce8693120e1a1c7368d511175059618f82f1132205944c7833b18922e5c7884165863e0bc44c8816505ee24a46998561068622ec48382130aea2632178cef3117610a4127897b0da20c2c4c98b911c6626320b2c99302ca10a42068b91131905960b282bb10a90596214832102ca24bc154899105ee0d020b2c42906420bc40b28b77154e34ac4c486cb0bd6189c5d08d011322345c4c3446581de39bc191894e88c7015402d803d076d0a7610a83071d0a319c26a829c8883197c2f04435860a12aa20bc0430e7d103e018842e8327064c20743fd882a17e42e085f681a701a40fb40b981a602e2117c00502222fb420b8325019201c41cd8227054208bc1518c3d05b61a542f586c11b0e1102117c41700e20e6c15080c9064a3af462b843b07fa118c1988219067a013c11780e5086a0284055830908060d4c24c8415087a03fc5d184e300ca17043168d6b0dca0a4a231c41701920c94038839b044e0a8461e86950d821106220827888c30e345c483a2886f1a4c34a86c104f2337c16f429d9b0a1492139c9d904e60a745454405947633c44d743ff8bda196a1f6c4c31a810b0616082b505720aca160c36905820e8a1f5ccf7159d0276596809d08c50e5618983ea86cf0d44523434d8a963bc219bc2bb0582276a174c0d90e52072a14ec395152909ce1d08768836314ac0d8423b847614820a9c5f102a5099615d82c10556260a11dc2bf05760a9c42f401d8c66007431b4237857208ca0fdc9291e2107de17a8436831f128c174818b031e14dc66641498baa31ea067c91703f626fa010c0cf0fc2323c3ea80210fbe05243f281f70fb630fc3e982ad168a0d4459582110f8907de06787e1191e1f5419b81490fca379c22380cb15ca03641448b4505821f120a4cc8f0faa00845c887de819f323c3ea80210fbe033c5c887e4820b0cb44858104819f323c3ea80211bda033c3ed410981920a72036c2b101562bba010c3ff02120ffc3ed80cb00da0cdc65481490d2e1a543f286770cd61bd411b840d047600843e981f70fad08ee19b840d00da0b1c13980f90fae0d3471542379b3a) (ReplayFast.packedGroup 6 0x4160418013020a01ec672806c820b01ec03686890cfe020c00989e5014e3a6c43f409180f601b401a86870106004c04880c51cd2030c4a240c580f601b401a86870186253a048c0830026362c500407b818e1a145c9807b088e051203dc6851726016406782c70c0e18d431984d700f6297c6888d0909ea047c10c851e80f7181c6f680c7006a1a145c9895114da03146808104806b1a145c980c7012201ec01a8059028b322c681813701b6007201ac07b01221a145c980c70da20074681803510ed01ee04880c70d1219fc036814501aa1b4400e807b0d0a2e1c5c98d031a2627a20a2c68f0e76020c5df801281ab020c00989ed019619ba067cc3d026d024606780c7094201ec041801305f608d434486b901aa0b1c30386330c6a16b426b848f096e05941fb847d082a106c77a812f1a7e3c2c779853b03de087c6d48225048a1a2c33b808300260ad404880691051035611a80d5187e1a140a2808300ba031c097806d02c2178c1f54161894234fc26884dd0bca168c6d34145818e08d409786890cfe11ac44040d580da105461f80c709421a146d3808300260bec347873b0d121ae43428b93018e2efc05282b9020e280416c81ac80f7020c009868f0e76031c06780d500f605842508415028a059616386070a7a18d20b0c0d50c72016406780c70d0a2e4c0b0806d01b6340c00e41618106004c71180d480f7035431c80c7046a020c097805d00f601b42f185b5159101ee0b080cf018e036c00e80d50c72016403d868482c33ba40634145977e01b2082c4a1058e181c6aa851702c903565f686851726031c06a8a011ce630ec48d40d5818e340c77489ec819f296c09b40c78106043a061cb89018d020e041810b000a020c03884590612127415e80090432085c0d58275024e080c02d8bdc810700a404189c507de030c03080cb17222e3c4df840d070a117c5b483e915bd030e01483ef01863ba44df40c38052020c5c889c4810700a41f784a303a6197401483ef0aaa020c06180cf1189030e01483ef1ce626fc0618bd91385033e01481d3199a0c4c03b818b02da16a411684e90b71020e01481d307de333427b855509461274487832918761a5c358866b03e62314189807700fe19841fb840d07e231fc0c783c307ca07242188082818f0d1c09b40c38052074c5a94029818600a406780d5123a04140638a00820b033c06a8029123a030c08281339de6237a082c31d0cf236b40a240d5991e0414061c0291ca2030c06a8e7d122d035606a844d00d9035664780c3005204cc06a89168267030c2338e5081ab035472840c3819e27ec0678e511dd20072014c24f019e394401488df1ce6236406188dd0dc60bbc5ce40c38c7205ca014ce51026639cc19c83150052004c08289f91ca2030c03682bf03f50416728821301860e9403640299ca204cc19c83151ce60cec082818502c20c7c17a830d14ee1a4c5c986c9179e0d0c01489f8820b352c036817512520a9408241759ca239cc0b0c929179e05840334133819e04cc48689508267033c0c5830d0dda04dc7798133140105ce46c82f111b905867288b830a7e01b406d8136819f093c06789f117261b246da882882b702040c240cf82c2033c712894f033a246c5d4813702b6083443f41619c4a0584422820d1d99058617b817306762ea45048ecc81a7152472940cf819e01b43e08b911b8a2e4c3648160819f05d40098e510c722e4419087c11de60aa406780d3129505d65c88afd1de6093c46c41739b2604da0b2c6330b6218d20a0c34b128d03de1968b93170e29b43288bcd018a17ac680818480db05044ff806d1382059400982f501ee371c4fb40f780da27040b2801305ea05044ff81c7132e24640b988db0a8e15244fe848b01ee27c403286931726146c36481e3129905ce036824f138105960a089ff02ca2e444fb4165828227fc03689c1033a093c48c821711b501b60e3806d0282071c0b289f702ea236c10d817313fa0c0c24580f700ca3acc247840d0a92394c1f1859b09de15da0bac17313fa0c0c245806901ef05044ff858101ed05ce0b28bed13ed05960e3816513fa05044ff832d1de6236c105810b08aa004a0b2c14113fe071c2af891902ca39b40364165838e236c6db806c8283071c0a089c11b8a2e4c364816513fa21ac4fb8e73123205ec43e4165828227046e28b930d920c7c0e38ef311b6079c6cd894d184207920a0c1c70da2050461e8ca9026e30fc02c4141838e042c00986d113fa379c2f58141129a0ccc34986871b7609f446d806500121a7c10a8bb2828337343428b930d7e393409b8c3f195227aa082cba9026d034e5e380d2806b0aa401a832d009e05044dd893901960ad40824141809e016c15487c11e1204bc0a0806113d2251c02e8211056a0d9c52241419b2a032c7488694825f042c737403585760cec0c28c690069033e46c87c111b900d61968d9517261b2478886990e8e33fc5bb8ce305e604dc01a88db11ba173c4574035868a3c4419d8db50b76084c01a8ba9108900d648d87c1019d00760fa89ef0282007400980351a9e28040978951170a04dc0858325191627145c982a70d92274a097c9ef025e31a44e2406d8216004a01ac9ef13ce04bc4e2803500da254201ac9ef0282007400989e7006a280409789c505ee121c20981f50926)))) (q (q (ReplayFast.packedGroup 6 0x16d4151415382a239cc30e4147880a051c2f689b282a3054410682110406232a0a8c1510416084c41341518ec221b20a6c15310be17d445241498942302a0a3c5f10809051656d8b3908922d0a0a0c463015901e6003805f00f1025e06c8007012e2d32059cca3016606fc35e413782160ec209ac2190011049631b8635024a1672099ce431d2e1414293812519d504be2048c40825b159c2b58d6b056e1d52092c5a10aa5004e1cf801282130fec0094105873a004a080c399002503c61cb801281cf0e4c00940e1871e004a06dc3a1002503562848012819f102c0a840cd89ea04b2063c3390d5902be3638a2e81371c740c2402b8bfe37b401586e701b61d146a580c71cfa02bc2648c870136179c1658632818f37b408640af8dce352c3a284a50bfe150c2468b2d082a321c0d8402b805601c2016c0af167900ae2ff802b04c2137c3a284ef07f2352c648402b894a123c25b84df002617fc6f68d4b07f2352417382e1044205243a280c70c5e043402d8c8d00fe00b41e6802b072211fc22b8e78818f137c277851f0ba609aa062c1851a760162061c18b060e0cc4176405180a2004a05fc50100922be2057c0e1151d02b605f83c1002502761bc801280771dbc16281010b0a02b401d408387c20aca03ec41905420e8a03dcaad01122cfa036c2650475014e0298012806b0efc139801280530e44009401d84ea09fa00ac30f015d004e00980830219004e063802900f600d40418013002a04bc0d38ef311a634dc457401580523c2403680c70da201ec01a808300263bcc00a801d065a01f4052814080fb020c00981a7115e08dc46a4015818e34fc25080150796302a014c07b006a031c0418013005201b403e82fb1b9a34dc05282b913ca03c403281a711ba0c1c061891b066208540c58645038204940da822504821ad435d8e750d0204dc06a835b09422ffc04e40c3806a020c009807d1b9a33bc69b89e508da00a403682b9014a031c1948c3b04661a5c4f6866b094200546ce83f7028e27e203ec07b0106004c01a894f06460284232802900da031c03e89511bce030c20a844118f5030e4a380918196117c572407d8106004c5c585ed0302251a014c07b006a031c041801300fa11944a7848d04fa019404888af0052005470d8661003a38ac5c8854900cd00a603d8083002600d4457827d00ca031c01483f7081a252c5c889510946379c06d8c370bfa04dc25e8845064a042476d4091810601a4009407d806a020c00982fb1b9a0294078807d00d2237203ec0350106004c6e680c719de11b4183807d026e036c18c8ee3140227e410a855d12361004213407d8106004c052820e80f701ec01a80c70106004c03e86d10122279c6cc813281230cb406384911d7601b426885c71a7e00d404180130122029c6cc84f10db204dc5f68ef3069a053446a4091818e124475d806d09a2171c69f8bed1de60d345c4834b026e05344f0407d80f600d4041801300fa09f403280910592030c6d08dbb11a61a7c48a855f13c605fc10d854901cd030e03d80910592031c0418013006a01f419180a11b42279c6f380db1bda09b4394805b039502460418013006a01f419180a1060a031c048813704520b0c09a871f1bce36844f340918106004c01a807d1b42032461e86950cfe1c5c43a407d806a031c041801313ca2bd40538d9905ae0b4c46e807d026e02445008de70bd602044f68ded0db201b2048c0350106004c57a82d71b322374053807d026e0b4c0638c3d0d2a1bd406689ed0db201b41b08ee912361acc4fc407d8896246c52f81ef043637fc4fc407b812201ec2ed8a5f006a020c009807d086a02840d38d0711b901f603d80910bb6297c06380830026030c500807d00d2237410a821b1236157c4fc407d812201ec2ed8a01065a049452f81ef058608a41978083002601f446e82ff085a060c0d285970d4d024603d8a5f045200d404180130646028421a8135006a031c1978091018713a461840918106004c6dd807d11bd01ee0418013006a01ec0508323026e031c2ed80c3066630c404886950cfe03144f68e11039e01b2062cde718621054304823f045a0022061c083002600d403d80a10646176c09b8325018e280461e86970d3219ac3a380c30942105400a83f71b3a27e42ae83f30ce61952061c083002600d403d80a10646176c09b8a01187a1a643a38325060a27b411c85f5019e0b24195855d123631944fc407b826e0c9406380c3018a176c02c8c8b0d321d1c03d80cf803a33fc03640c5818e00542468415087a12841e48c0a8187031c6f38c3100f6030c63d86090bba11a400440c39bce123463985c90b4e10fa03dc48d0baa0b240de8ba300b60ba201ac07b018e1b4401a86851726030c4f889508187031c03d84910da21a2433f8685170e1a1c75d85db00da030c6d183470bde04da061c06d0106004c4f38881014e3a6a048cc3d195204dc61f89ec80f701ec3428b931952016203dc07b0d0a2e4c61f80ce80f70244347873b0d0a2e4c06380830026031434e8d7b0b5a14c403d801d020a005467489fb175a237c1ea86451876247203dc0c5012201ec03680350d0a2e4c34380c70106004c68181810186251a062c0c51401041604880c7003a103400a40918122031c082868b0cee1a145c98c3b122a39cc4f1842310e9) (q (ReplayFast.packedGroup 6 0x66c046407d821e04441d8803100e20c241668e88806302540888087076200c4377807d06f500c604a8111010e01c41d886ef021e10bc018803f0839025608883b100120cc4087830906a60a6c01f808700e20c94064810701ca1a5c0508677012a00cc3144095864a041c34a86c1000a09bc117809506021a4c08c86b70222043c01f83b100120cc418483530536032407280d1044e0b6c055874904f206240c384eb0e6e006437f82dd149610ac0844095800a09bc117811100120cc4043807107620f1c19282fd044e041c34987490306043c01f80c905420b6c02080c701ca17ac10280a10156037c1ba812d0dfe0ff2045c0950221021e0028111076201c408780230a92071403b8658809b111c22980d9009a1864573407d84060d52025c2dd1a2e0cf201fc10b0762012c04380c300b2042c027833d00e20da403e830902061a4c29481d905ba1264045803f01fd022e65a808780fa042c028808b000a03ec205808716460214551407d8096030c065805880c702d403e82ad085d00fe058803e8097042c038805100960c2439a8c250046127403180c1011632d407f4063882a0dac71783b90086018a045c051076203542058004810f021c0458aa881ab012c2e6808b1cf1008e011800481a3005c00240c3821602565f68004811f3a7c4f8401395362d640098b6c806f370c09240238216005e04a813508160fdc00b86ef006e008c33a867d0d2627c414a80510572023c07580ec806f01c404a840b07ee0e3419680511b2e2e3c2aa8009006e00ca011c135002e1bbc5f6809508160fdc061843b054601444f882b908e21a54032867f01da0284011810e81872e8404a82fd01a20bac0908329065a0354061828e81a30bf409a870101a2035635b8135002e1bbc0388bed012a0b64196829502c20ae4098824281a304d438080d11742005c377840b07ee0352090c40b00a204d400b82e51dc6102c1fb812101ab0bf403882c11b2e041c34b86950cee19a404780d506be0acc0d08efa81ab080c1b985b501a904860618008802f04d400b87010316002200bc095088a041c349840b00a201c41fb8017078e0dec102829305423c34075c10f00ca0284011c3091bf9005e11783010816014404a844500e20fdc01182df1b2e080c00b4023881601441fb80230332080c14983548047102c0288071026a0fdc0114095801239cc04a822f0c72102c087811104320c242c58e8908a6016414d813f01d502560048e730816025411e827b00b215b4087811106123194667828900b60144089c0cb1499025603881130c720254028845d0bc6016c54b409582760254088805103de1bbc02d845301b2293204ac0711ca204f404a83bb080e2cec2104095822618e409d8059026a02541c1809d163d044e090822f0276044c2018059082600246c385eb1859044e12e81430a8a167c68f83b10225050e2c48e828243102c0a18121027608bc72881d5070601641fa843b026a14cc04e844f0bc62d820a1c22f027b3474004413b894a351c0044131840a0c44093838c81cf2a6c5ac80e716c504a65aa8a8f01ce2d6a080c147071103e60a6824881ab035431240f7813a1142075c05101d500661508227024e059c0a18241003202a4051812881a3102c02840b988c210ba05ac2b900f9025e54d8b6302022db2040c10907e501ee10a833103160c1c62787351792070441f8cfa80e701a41384055860e3b8a011c02315ee3a342074041819230f41928436806f0cc41ab403386d2080c1e3402d8172054c02a8033040623440a8861d005a103419689f10d2a1a6433f87471dd206140658cff119a00ec0e888ac8067015402081510172054c016882710e60c04019886f06960614250803710ce03dc0c0872f0f8e10345c585eb1a020a5c068807315a208ac42185311df500de05c815300aa21cc020803310de0cb4413830119ce363439740338172054c02a8873065a01040a8802d00f60b14421803710ce121c05585bd00663ba40c240378172054c02a8873104e01040a889f10d261a1c6dd87c71dd206bc0c2805b00a200da03dc0b902a2054c02a8873065a010430e802d03de01ec324840d01f233cc32783711ad501ee433807b0bd6181c0ad407b90ce3ba419a81851b2a04ec34987c70a520764421830f0dc2330c0a5809680ab0104016861d066a02e40a98207041a0c7c41b810d00aa20cc098829b0562208c11480b5170a0c3c0c2882b18f2020439285eb0ed9015618f82bf1e221a8436480f7105501060a88041040e08343e088348083054402087bd10e101060a882030f7a233a01bc09d070a2a2a016c02d02ca1024088402d822215a4020802d006e095403d8c8900aa043460a8395191a0b2c09e4037806e00b2049c75d16cd01062508c15096d00b60b2877302ca061401682cf0dfe0104045808901261d946c08a40812715ec3158c81006901060f78165005a0b3c0b680410596024c37f8a6904b217320b6c5191c86105c01a4093830a15a4049402d82da1bfc016407b80da0b3c0c2861900f6053410681de82db290c0b983f702ea01b40b6813c82eb022c53f41739bb202e209ec16503de187409e815082db01dc086416580a22f8209ec7c11ce6390c28c8e970d8a14142b3861f0e2604f415b811c81272c3410980931cca21720b0c295071a) (ReplayFast.packedGroup 6 0x12c01c8e2b1786002c1c0800e8073000c0158037003e1a94017815d059e0b44114836b06da001405185df06de303427e83810072004406b81c3001100e60ae82d1001f003c086401f80060014043847b018d00166c48003003e018c023803900e2001410e80ad06da0f6c6b58594800b007c03180470072000c03880ad06da0f6c2cc8d6b1966001200fc003008e00bc01c8063003e01d40248c5280eb088c0168ae8803f01c41d4801f0281018e6c4806280df0d440b1403780e200dc075813509f209dc0b74063805e000c06380bf015d011e01c800300e2012c1c383a7008e006407f89b0808f000c1d384f3007200bc038804b008e132c5bd85390446018c05f80c680c70e1c5174047874e01c426a80a08073000c0388039008e13cc07840479b1200e40018071015900e6352802f00060e9c025807500de0f4401c845b107100be001804b008e0dbc651808f07a201bc017803981060dfc36d402f808e328c04781b30006018c01c802f04a638ec1b78c8100de01fc1c0877906920432058c04b099612f4095408f808e000c03186a504b601c40098d7f1cfd011e001806300e2011c1c087070159011e0018071008e018c26584e1011605f405840478096011a031c071009613cc1d384db0996011e1e28b7b037e034201cc003099a01c4056825b06da0dbc3b381b9198a004e71580c68007016c001801300062f5c279808300c6136c01c804680c7023428f40478006011c65c80a0808f0e1c5fc8a2e8007000c3528bf91072011c1e4808f01a60f4c352804b19a603140298112808f011c02580b5019e139c0dc8e2b00c5033e3528bf9107102d63528bf91afe20e2023c0b517f21a9402340b5816a0f241c2808318161cd41ae40b5897e0652023ca67008e2ca2058c25501590136081804c81270ee406f4025804a1bf2026c6190202293a023ca7501b62c8a005c04b17de132c00583c51ccd00ee47f8069103d00e602d80390756039a01cc05b002500de040840b0096018a015c40b0a3200dc01580b5016200e40828c3880730f646ee4037807200dc09a82c718723a5c26e80dc806f00dc0d7810c806f00e428c87c10816043402680ff00c611ec06784b5192e00dc01d8c230bce131c1188093066a011c01a8c931bc5011e05f8bef008e0a62049c21d02dd00ee2fd86051ad202cc10e8dc2806f013403184b5058a00ec10e8036807300e408580090a32102c049849706de02e60aa86fd0069024e205810f0096018c23d81111846138c28c86350f82016420580b30b8602e41ed811915d6105c049874f01122ad42c98ab0823304d416540b98a3202e416540b3981a02ca088c5190c6a308c205856b01d6165416583db04ae0984622410f8a32102c05683b7007a0954046847b010d042e01c80d8820b04d460a4103819603244cf40b789de31f2055c103060e0cc410a818b189e13bc0828e85016e30040558d76820b062c10a833106c21a7c6338dd28207002439a860f042a0cc45d9869e81ff020c03140fb853a0022078c4bd014102e609a80b881db018440b40eb826a1672020c3ff0081000e02584d917ae301c041800306ba034c1e4806281d303243fa40e585a2142c16740e396d22a6c0788b6281830a1431580c081c33054031409d813a2d6a018c04b0061037e09480df150e038454540df825203c40828b508167132c6b5811a800b187400240018166000206ec13300010356097800081a70524000403b8076000205fc0bf0001034635e8000818f385c00040c381a60002060c0dd000102e67298000816b0f3c00040b181d20002055c4df000102a673e80008147343400040a199e6000204ac4d10001023e1d98000811b3674000408b98ba0002043cbe90001020e25080008103128c000407d881a0002038c4090001018e25b800080af12cc000404d89260002025c48f0001010651f85f5136900e677480008067061406c8619028900a621c83bd005100c60008623096d008e25c80008033042c000401780322bdc00b8a6e8033055c0bb8b78802f05640b88a60800b02b46518ae88003044408780230222043c01f8031010e01c41d8800106e6020c00b82b2800300140438001040a0444087803f00e20ec41888131002f080c20e4005802e04440438071000a0ec44f88693171e2e842aa8019078e16d404a8c468033043c00b8b8f0aaa022c1a5805913e21a4c5d086b7065a044401f803100e20c0400c8033011e365c0d181090c7616b4764845c8067021c0388033033e3bf200cc017060200c403882c10116021c00c8033040616d40258281048e2bec0508edf021100660388087000a04441d8857315ed005e045808700e204441d8837707360cf4101812705022bda000c10f0002044400280090ada333c30581d507620c2474482830046097c63b4001821e01f422281070d2a1b0434b866b0d261adc046822f006204440048331039a021c03883b1067600fc03180b9009a00e417e8119002e10641b982271e1a032416d87490082028c05480ab04f217cc0c481870aaa064c00c800100ae020200bc005045e0444018807d00e202e422281070d262e840468017076216d45c78c470aaa0256298859a811b01f4222822f0c7200c404380710222038c2088161040a0e3461e810f05f21a4c34b803f0d6e1d2433b8ee5032e))) (q (ReplayFast.packedGroup 6 0x3c0418081002600c401940098106003c065802103fe08440f78007060e15e404080090026008c1978711003e01ec420400983de003c04180550011001e04080250802020c00380d9004e0074065805715ad0076041808111de00740764027801e020c0408137004e205c477801d934a0c9400b4007800e10040078083010211e400c801d004e016444980f50005009e20080811952032c34b86771a3200b43e6401d8106003c785805700b2032c22f8ad6800f003c0408007060a0c2400e8025005d007600780070612100404088ff041600aa003c007001e0204041802100260cbc2008473003e0a6c1618025004e23fc0158977003a2292013c081004a020c007802f007e110c0304025842204e2003c00f0102020c0108013080215e40f78137004e00ac017830500361d6c100822905860fb4003838b0daa02f43b580291699008600784010106020401080ed19521a5c33b8d1900321f32010c0210802020c0408025006e23bc04d87050912281a01bc0250802020465480cb0d2e19dc68c8837041601ca016c08103de306c13840258042003c18380391a0e020c00780cb1dc60022010c401004200e465486970cee346404185eb004a008401680390046036465486930d0e032c2008081006e0144779807100822b5c042827c8047020400d88a50046214201cc0830a0500de01080250106140c00783070106020407c8033801e0cbc00f829b088500b60078401010602040768ca90d2e19dc68c801901021f32010c4010106003c040802d01da32a434b86771a3200841058e0b006300fc3e64021801e0064010402d8bd6020c040802d041623fc477864b0046006c45c402d81de17ac200802b0062006c01640318802020c0408030804b17ac2008083001e02040f78137004a00ac017801b022e00c63258069177a09c406589a4805f020c040802d01da1f343f8804f056a110a016c401005e00b2015c083010228ac01d802a805f1004041808108e6008c47780c5112601a429881a8805b020c04088b912ca01a4015c0cb04e1009e2bc821e804b341c00740239952032c34a867f0cdd007e1a9800e8037003c19780831a12011411483050586163a00bc20b08a9005604186d4801f020c22f8083001d002e00580348027002430080c917162692004c0d915c900060048001026a004c05580c280271cdc00080190026017c6294013800204d403e8ab28023042404e400180020432007cc9f030900060048217000200b4595400180fa0384008807d1c56314c021808308be0614004821708f6000432984e903ae32ec0ee81e10e6e2bf401a84d9004e03f41768123001e00ac1b580e518da00540a24011801207740f087370e6a01f42c8808d0106117c05c8035070a00ac0728e5a801b104c212400b82ca002c2d286fc801705941d78b6d07522d641d68b69001600f4383825515fe2adc0448b2b082e053c5b8801b1629002e0098164800b061404a80588007000c0088005001a00bc0388093006a136400b86310a3a361400f80250af60b3c0058008802f0044001802f00e200d4002809309b2144400680170046024c1118ca3145d008e011810c802f000c002800d005e004403880350126136400b82510062133c16a4031844600b46518aae802f14440388c8301820a140c2810d002e008e03b80b0802f088c016874e801b0044001800d001f01f4071400d80fa012c07f8003005602a4002800d00da0b3c019400d80560044001807d006a143c04984d9001e008c002800d0e562084046807d021a31c418784b50e7100360468011000601f4049836f0866001401585e905a202a401a850f0c2a136400783d10166303402580c5021a051425a811f043a005a002c02f000a04d413b8008800b00c40178011000601c4049836f000a13640118019006e0944288800d00720364023805d1595011e1648e5a80730cbc0238b37060a08a401c4047858e0cbc00c843300ba179c04c8633051a0a2c00b834f007331e4714821e806f00bc0018011000a01c4011809306de00c40638081003200dc06c82010ab603ec04a8ec700f238aa01bc09309b2361401c8201009e00da01cc433015d00de0268401152500c6017801380e2004a017c05300222a6a002c01100060012012c01f059e00c4168401f809e007c008800300e2009431883370bd200bc018c2211752088a017c02f006205a404f8a73019a2bca018c3e90afe29c2017ca7902d605e40af8a5d153a0334535402580222a1200fc06d0022391a00ac2690bd1004e02580fe8023009402d800300260edc00981150021004e038805a80233b3c068847b018e016a005c33503da0bac0c88bc10385001601a8071012d000e0018005018e020c64040058006007c3528005001600c4017850102ba01bc001801f000a002c01886a5005e140400880130aa2088c5174013802a0432008c003000a01c40088012802b01d41898db08023007c3528003000a002c018802f0a0205741c0836f09fa0dac0258263021a0c4c6fe8011002a047431782d0802300440c683e700d6092c0f08008806313cc1d3808701160f141288c5880170014001807100160e9c018400b800a000c00f836d001e0df4280800a801f012c26583c5053d002e001802b006e007c352802f02ba0b441b5836d000a028c2ef836f00e2) (q (ReplayFast.packedGroup 4 0x1c00480c500c2000400680110016026c16383b500ba015c0018013180202dc38d4003810600240058059000a16fc00080031119002e02b801101060024030800500b211ec00580151de6017421c870301a1002e02b8001010611cc00480c50102319c269800a802b005400880830012018423c8165159a2fc41da40158022003c006832f0002020c004805906160184003808108e6158c2ae83571022019c474888d1a46029436e4011801a020c004800500b2003c04087890036171c02b8be50e32130427e86d7002a00d2006c0110019004e200855d15890036041800900c201640068789013601741da80d9000203a4408840100ae2ae2008c0090106018402c800d0f12026c1da8007065a041c3498687034e020c02c80050b7e3bcc001882c801b0004041800900c2016400380810026040408b832d002e3bcc0db400981060242003c007001e020c040800900b22fb4513400981020004003800f0032207465486930a521a1c02b801108f2003403280f304fa285451e800917e10036040847b08e60f7c06a8365142a1224053800c8023015c084808300a200443518a8e80133bcc2ed80ba800f020423d84010042001c01c8ca90196002434b869504e219dc37a80651a3203dc5da80d51111002610881ef001e001c18380210012) (ReplayFast.packedGroup 0 0x406381648003020c007808108e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21673 : (runProg 6 (evenMask 217) (s21673,get4 s21673 0) p21673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h44 h64 h72 h76 h79 h80 h84 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u71 := (R (R (R (R (R Z7157 u7 7) u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s21673 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5150,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1212,Z5788,Z1212,Z1212⟩,(R u39 (R u8 Z2040 8) 39),Z3032⟩,⟨⟨(R (R (R (R u71 Z350 71) u72 72) u79 79) u103 103),(R Z5381 u84 84),(R (R (R (R u71 Z350 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z350 71) u72 72) u79 79) u103 103)⟩,⟨Z1390,Z6833,Z1390,Z1390⟩,Z2329,Z3437⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z5508,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z7563 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2617 113),Z3737⟩,⟨⟨Z1015,Z5659,Z1015,Z1015⟩,Z1801,Z2863,Z4495⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5313 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5856,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,Z2136,Z3052⟩,⟨⟨Z459,(R Z5414 u84 84),Z459,Z459⟩,⟨(R u12 Z1416 12),(R (R Z6877 u64 64) u128 128),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2409 109),Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5573,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z7659 u64 64) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2678 u84 84),Z3829⟩,⟨⟨Z1111,Z5695,Z1111,Z1111⟩,Z1837,(R u113 Z2921 113),Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5339 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1328,(R (R Z6724 u44 44) u108 108),Z1328,Z1328⟩,(R Z2186 u108 108),(R Z3183 u61 61)⟩,⟨⟨(R Z509 u76 76),Z5452,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1433 12),(R (R Z7247 u64 64) u128 128),(R u12 Z1433 12),(R u12 Z1433 12)⟩,(R u113 Z2507 113),Z3575⟩,⟨⟨Z941,Z5605,Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7711 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2771,Z3882⟩,⟨⟨Z1142,Z5714,Z1142,Z1142⟩,(R Z1870 u108 108),Z2975,Z4723⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5361 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1353,Z6806,Z1353,Z1353⟩,(R Z2236 u108 108),Z3318⟩,⟨⟨(R u12 Z573 12),Z5489,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1484 93),(R (R Z7370 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2555 113),Z3683⟩,⟨⟨Z995,Z5640,Z995,Z995⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7779 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u39 Z2797 39),(R Z4307 u84 84)⟩,⟨⟨(R u71 Z1182 71),Z5768,(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R u102 Z1973 102),Z2994,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5154,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1216,Z5843,Z1216,Z1216⟩,(R u102 Z2067 102),Z3037⟩,⟨⟨(R u8 Z369 8),(R Z5402 u84 84),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1396,(R (R Z6847 u64 64) u128 128),Z1396,Z1396⟩,(R u45 Z2336 45),Z3454⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z5526,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u93 Z1529 93),(R (R Z7577 u64 64) u128 128),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2648,Z3758⟩,⟨⟨(R u29 Z1051 29),Z5666,(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z1815,Z2867,Z4513⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5317 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),Z5860,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2160 u44 44),Z3082⟩,⟨⟨(R u12 Z473 12),Z5420,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1420,(R (R Z6975 u44 44) u108 108),Z1420,Z1420⟩,Z2435,Z3528⟩,⟨⟨Z906,Z5577,Z906,Z906⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z7667 u44 44) u108 108),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u113 Z2714 113),Z3861⟩,⟨⟨Z1118,Z5699,Z1118,Z1118⟩,Z1848,(R u113 Z2934 113),Z4671⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5347 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,Z6768,Z1335,Z1335⟩,Z2209,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5459,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1452,(R (R Z7275 u44 44) u108 108),Z1452,Z1452⟩,(R u113 Z2515 113),Z3614⟩,⟨⟨Z960,Z5612,Z960,Z960⟩,⟨(R u80 Z1638 80),(R (R Z7726 u64 64) u128 128),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u102 Z2776 102),Z3886⟩,⟨⟨Z1146,Z5733,Z1146,Z1146⟩,(R u102 Z1951 102),Z2982,(R Z5078 u84 84)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z5367 u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1357,Z6812,Z1357,Z1357⟩,(R Z2240 u108 108),Z3333⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5495,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z7489,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2588 49),Z3708⟩,⟨⟨Z999,Z5644,Z999,Z999⟩,⟨(R Z1737 u38 38),(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2818,Z4351⟩,⟨⟨(R u71 Z1190 71),Z5775,(R u71 Z1190 71),(R u71 Z1190 71)⟩,(R u39 Z1983 39),Z2998,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5179,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1220 8),Z5847,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R (R Z2081 u72 72) u103 103),Z3044⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),(R Z5406 u84 84),(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1408,Z6857,Z1408,Z1408⟩,(R u109 Z2358 109),Z3460⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z5536,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1533 93),(R (R Z7611 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2662,Z3762⟩,⟨⟨(R u93 Z1082 93),Z5670,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1821,Z2879,Z4535⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5323 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),Z5864,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2171,(R Z3100 u128 128)⟩,⟨⟨Z492,Z5437,Z492,Z492⟩,⟨(R u12 Z1425 12),(R (R Z7002 u44 44) u108 108),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3540⟩,⟨⟨Z927,Z5592,Z927,Z927⟩,⟨(R u93 Z1581 93),(R (R Z7686 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2734,Z3874⟩,⟨⟨Z1125,Z5703,Z1125,Z1125⟩,Z1856,Z2953,Z4687⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z5351 u84 84),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1343,(R (R Z6778 u64 64) u128 128),Z1343,Z1343⟩,(R (R Z2214 u44 44) u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z554,Z5463,Z554,Z554⟩,⟨(R (R Z1465 u76 76) u84 84),Z7308,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,(R u49 Z2531 49),Z3620⟩,⟨⟨(R Z984 u84 84),Z5616,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u80 Z1649 80),(R (R Z7734 u44 44) u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u102 Z2780 102),Z4171⟩,⟨⟨(R Z1172 u7 7),Z5742,(R Z1172 u7 7),(R Z1172 u7 7)⟩,(R u102 Z1957 102),Z2986,Z5089⟩⟩,⟨⟨⟨Z290,(R Z5371 u84 84),Z290,Z290⟩,⟨Z1362,Z6820,Z1362,Z1362⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3341⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5499,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z7501,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2603 113),Z3716⟩,⟨⟨Z1003,Z5648,Z1003,Z1003⟩,⟨(R u102 Z1755 102),(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2831,Z4403⟩,⟨⟨Z1203,Z5779,Z1203,Z1203⟩,(R (R u39 (R Z2001 u7 7) 39) u47 47),Z3009,Z5126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5183,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1236,Z5852,Z1236,Z1236⟩,(R u109 Z2116 109),Z3048⟩,⟨⟨(R u65 Z440 65),(R Z5410 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z6867 u44 44) u108 108),Z1412,Z1412⟩,(R u109 Z2362 109),Z3465⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5548,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z7635,Z1553,Z1553⟩,Z2671,Z3774⟩,⟨⟨Z1098,Z5691,Z1098,Z1098⟩,Z1828,Z2889,Z4551⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5329 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1317,Z5868,Z1317,Z1317⟩,Z2182,Z3158⟩,⟨⟨Z504,Z5442,Z504,Z504⟩,⟨(R u12 Z1429 12),Z7180,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u49 Z2493 49),Z3566⟩,⟨⟨(R Z932 u84 84),Z5598,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1594 93),(R (R Z7698 u44 44) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u102 Z2763 102),Z3878⟩,⟨⟨Z1133,Z5707,Z1133,Z1133⟩,(R Z1866 u108 108),Z2962,Z4703⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5357 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1347,(R (R Z6799 u44 44) u108 108),Z1347,Z1347⟩,Z2231,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5469,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),(R (R Z7342 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2551 113),Z3649⟩,⟨⟨Z991,Z5636,Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2792,Z4187⟩,⟨⟨Z1178,Z5746,Z1178,Z1178⟩,(R u102 Z1967 102),Z2990,Z5095⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5377 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1381,Z6825,Z1381,Z1381⟩,(R u109 Z2318 109),Z3399⟩,⟨⟨(R Z696 u13 13),Z5504,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1505 29),(R (R Z7521 u64 64) u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2613 113),Z3722⟩,⟨⟨Z1007,Z5652,Z1007,Z1007⟩,(R u39 Z1770 39),Z2840,Z4452⟩,⟨⟨(R u8 Z1207 8),Z5784,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u39 Z2036 39),Z3028,Z5135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5151,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1213 8),Z5839,(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u8 Z2048 8),Z3033⟩,⟨⟨(R (R (R (R u71 Z351 71) u72 72) u79 79) u103 103),(R Z5398 u84 84),(R (R (R (R u71 Z351 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z351 71) u72 72) u79 79) u103 103)⟩,⟨Z1393,Z6834,Z1393,Z1393⟩,(R u45 Z2330 45),Z3439⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z5515,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1510 29),Z7567,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2628,Z3738⟩,⟨⟨Z1042,Z5660,Z1042,Z1042⟩,(R Z1812 u103 103),(R Z2864 u64 64),Z4498⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5314 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5857,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R Z2157 u44 44),(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u12 Z462 12),(R Z5415 u84 84),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1417,Z6924,Z1417,Z1417⟩,(R u109 Z2411 109),Z3505⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5574,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z7660 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2679 u84 84),Z3830⟩,⟨⟨Z1114,Z5696,Z1114,Z1114⟩,(R Z1839 u44 44),(R u113 Z2927 113),Z4587⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5341 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1329,(R (R Z6730 u64 64) u128 128),Z1329,Z1329⟩,Z2187,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z511 u76 76),Z5453,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1440,(R (R Z7265 u44 44) u108 108),Z1440,Z1440⟩,(R u113 Z2508 113),Z3589⟩,⟨⟨Z944,Z5607,Z944,Z944⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7716 u44 44) u108 108),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u102 Z2772 102),Z3883⟩,⟨⟨Z1143,Z5715,Z1143,Z1143⟩,Z1871,Z2976,Z4731⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5362 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1354,Z6807,Z1354,Z1354⟩,(R Z2237 u108 108),Z3325⟩,⟨⟨(R u12 Z579 12),Z5490,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1485 93),(R (R Z7376 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2556 113),Z3684⟩,⟨⟨Z996,Z5641,Z996,Z996⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u39 Z2807 39),(R Z4309 u84 84)⟩,⟨⟨(R u71 Z1184 71),Z5770,(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R u102 Z1974 102),Z2995,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5155,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1217 8),Z5844,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u102 Z2068 102),Z3038⟩,⟨⟨(R u8 Z372 8),(R Z5403 u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1402,(R (R Z6849 u44 44) u108 108),Z1402,Z1402⟩,(R u45 Z2339 45),Z3455⟩,⟨⟨(R u80 Z819 80),Z5527,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1530 93),Z7580,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2651,Z3759⟩,⟨⟨(R u93 Z1070 93),Z5667,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1817 u103 103),Z2870,Z4515⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5320 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),Z5861,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2161,Z3087⟩,⟨⟨(R u12 Z475 12),Z5427,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1421 12),(R (R Z6981 u64 64) u128 128),(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3531⟩,⟨⟨Z907,Z5579,Z907,Z907⟩,⟨(R u29 Z1568 29),(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2719 113),Z3866⟩,⟨⟨Z1119,Z5700,Z1119,Z1119⟩,Z1850,(R Z2942 u125 125),Z4675⟩⟩,⟨⟨⟨Z141,(R Z5348 u84 84),Z141,Z141⟩,⟨Z1336,Z6771,Z1336,Z1336⟩,(R (R Z2210 u44 44) u47 47),(R Z3209 u125 125)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5460,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u113 Z2521 113),Z3615⟩,⟨⟨Z979,Z5613,Z979,Z979⟩,⟨(R u80 Z1640 80),(R (R Z7729 u64 64) u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u102 Z2777 102),Z4147⟩,⟨⟨Z1147,Z5739,Z1147,Z1147⟩,(R u102 Z1953 102),Z2983,(R Z5082 u84 84)⟩⟩,⟨⟨⟨Z281,(R Z5368 u84 84),Z281,Z281⟩,⟨Z1358,Z6814,Z1358,Z1358⟩,(R u45 Z2298 45),Z3335⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z5496,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1493 93),Z7490,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2590 49),Z3710⟩,⟨⟨Z1000,Z5645,Z1000,Z1000⟩,⟨(R u102 Z1749 102),(R (R Z7807 u64 64) u128 128),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2820,Z4352⟩,⟨⟨(R u71 Z1193 71),Z5776,(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u39 Z1989 39),Z2999,Z5117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5180,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1221 8),Z5848,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u45 Z2084 45),Z3045⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),(R Z5407 u84 84),(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1409,(R (R Z6862 u64 64) u128 128),Z1409,Z1409⟩,(R u109 Z2359 109),Z3462⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5538,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z7612 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2665,Z3763⟩,⟨⟨(R u93 Z1083 93),Z5671,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1822,Z2885,Z4539⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5324 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,Z5865,Z1304,Z1304⟩,Z2172,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z495,Z5438,Z495,Z495⟩,⟨Z1426,(R (R Z7015 u64 64) u128 128),Z1426,Z1426⟩,(R u80 Z2470 80),Z3542⟩,⟨⟨Z929,Z5593,Z929,Z929⟩,⟨(R u93 Z1583 93),(R (R Z7687 u64 64) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2736,Z3875⟩,⟨⟨Z1127,Z5704,Z1127,Z1127⟩,Z1860,Z2958,Z4691⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5352 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1344,Z6793,Z1344,Z1344⟩,(R Z2215 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z558,Z5466,Z558,Z558⟩,⟨(R u29 Z1468 29),Z7320,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2532 49),Z3632⟩,⟨⟨(R Z985 u84 84),Z5632,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1654 u128 128),(R (R Z7740 u64 64) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2782,Z4175⟩,⟨⟨(R Z1173 u7 7),Z5743,(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R u102 Z1962 102),Z2987,Z5090⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5372 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1368,Z6821,Z1368,Z1368⟩,(R u109 Z2313 109),Z3392⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5500,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z7505 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2604 113),Z3718⟩,⟨⟨Z1004,Z5649,Z1004,Z1004⟩,⟨(R u102 Z1756 102),(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R Z2834 u103 103),Z4415⟩,⟨⟨(R u8 Z1204 8),Z5780,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R (R u39 (R Z2002 u7 7) 39) u47 47),Z3017,Z5128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5185,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1242,Z5853,Z1242,Z1242⟩,(R u109 Z2121 109),Z3049⟩,⟨⟨(R u65 Z441 65),(R Z5411 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z1413,Z1413⟩,(R u109 (R u102 Z2363 102) 109),Z3467⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5549,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z7636 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2675,Z3794⟩,⟨⟨Z1101,Z5692,Z1101,Z1101⟩,Z1830,(R Z2890 u128 128),Z4567⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5330 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,Z5870,Z1322,Z1322⟩,(R Z2183 u108 108),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z506 u76 76),Z5444,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1430 12),(R (R Z7181 u44 44) u108 108),(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u49 Z2497 49),Z3569⟩,⟨⟨(R Z933 u84 84),Z5602,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1606,(R (R Z7704 u64 64) u128 128),Z1606,Z1606⟩,(R u102 Z2768 102),Z3879⟩,⟨⟨Z1134,Z5711,Z1134,Z1134⟩,Z1867,Z2964,Z4707⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5358 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1348,Z6800,Z1348,Z1348⟩,Z2232,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z5470,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1474 29),(R (R Z7346 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2552 113),Z3656⟩,⟨⟨Z992,Z5637,Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7769 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u39 Z2793 39),(R Z4287 u84 84)⟩,⟨⟨Z1179,Z5747,Z1179,Z1179⟩,(R u102 Z1969 102),Z2991,Z5096⟩⟩,⟨⟨⟨(R (R (R u71 Z347 71) u72 72) u79 79),(R Z5378 u84 84),(R (R (R u71 Z347 71) u72 72) u79 79),(R (R (R u71 Z347 71) u72 72) u79 79)⟩,⟨Z1383,(R (R Z6828 u64 64) u128 128),Z1383,Z1383⟩,(R u109 Z2319 109),Z3432⟩,⟨⟨(R u80 Z708 80),Z5505,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),(R (R Z7545 u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2614 113),Z3724⟩,⟨⟨Z1008,Z5653,Z1008,Z1008⟩,Z1789,Z2846,Z4467⟩,⟨⟨(R u8 Z1209 8),Z5785,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u39 (R u8 Z2037 8) 39),Z3029,Z5136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5152,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1214,Z5841,Z1214,Z1214⟩,(R u8 Z2049 8),Z3034⟩,⟨⟨(R u8 Z365 8),(R Z5399 u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1394,(R (R Z6838 u64 64) u128 128),Z1394,Z1394⟩,(R u45 Z2332 45),Z3451⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5517,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1527 93),Z7570,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2645,Z3741⟩,⟨⟨(R u29 Z1044 29),Z5662,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1813 u103 103),(R Z2865 u64 64),Z4505⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5315 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,Z5858,Z1254,Z1254⟩,(R Z2158 u44 44),(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u12 Z471 12),(R Z5416 u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1418,(R (R Z6925 u44 44) u108 108),Z1418,Z1418⟩,(R u109 Z2420 109),Z3512⟩,⟨⟨Z883,Z5575,Z883,Z883⟩,⟨(R u29 (R u15 Z1565 15) 29),Z7661,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R Z2680 u84 84),Z3832⟩,⟨⟨Z1116,Z5697,Z1116,Z1116⟩,(R Z1840 u44 44),(R u113 Z2928 113),Z4651⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5342 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1330,Z6752,Z1330,Z1330⟩,(R Z2188 u108 108),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z512,Z5454,Z512,Z512⟩,⟨Z1443,Z7268,Z1443,Z1443⟩,(R u113 Z2511 113),Z3591⟩,⟨⟨Z945,Z5610,Z945,Z945⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u102 Z2774 102),Z3884⟩,⟨⟨Z1144,Z5716,Z1144,Z1144⟩,(R u109 (R u102 Z1905 102) 109),Z2978,(R Z5073 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5363 u84 84),Z247,Z247⟩,⟨Z1355,Z6810,Z1355,Z1355⟩,(R Z2238 u108 108),Z3327⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5493,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1486 93),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2557 113),Z3688⟩,⟨⟨Z997,Z5642,Z997,Z997⟩,⟨Z1712,(R (R Z7797 u44 44) u108 108),Z1712,Z1712⟩,Z2815,Z4347⟩,⟨⟨(R u71 Z1186 71),Z5772,(R u71 Z1186 71),(R u71 Z1186 71)⟩,(R u102 Z1975 102),Z2996,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5156,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1218 8),Z5845,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u102 Z2070 102),Z3042⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),(R Z5404 u84 84),(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1406,(R (R Z6855 u64 64) u128 128),Z1406,Z1406⟩,(R u109 Z2356 109),Z3456⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z5528,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1531 93),Z7582,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2659,Z3760⟩,⟨⟨(R u93 Z1076 93),Z5668,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1818,Z2872,Z4527⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5321 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),Z5862,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2162 u44 44),Z3093⟩,⟨⟨Z478,Z5432,Z478,Z478⟩,⟨(R u12 Z1423 12),Z6990,(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3534⟩,⟨⟨Z908,Z5580,Z908,Z908⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z7677 u64 64) u128 128),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u113 Z2720 113),Z3868⟩,⟨⟨Z1121,Z5701,Z1121,Z1121⟩,Z1851,Z2946,Z4679⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z5349 u84 84),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1337,(R (R Z6772 u44 44) u108 108),Z1337,Z1337⟩,(R (R Z2211 u44 44) u47 47),Z3211⟩,⟨⟨(R u12 Z522 12),Z5461,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z7289 u64 64) u128 128),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,Z2522,Z3618⟩,⟨⟨Z980,Z5614,Z980,Z980⟩,⟨(R u80 Z1644 80),(R (R Z7731 u64 64) u128 128),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2778,Z4163⟩,⟨⟨Z1148,Z5740,Z1148,Z1148⟩,(R u102 Z1954 102),Z2984,(R Z5087 u84 84)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z5369 u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1359,(R (R Z6817 u64 64) u128 128),Z1359,Z1359⟩,(R u45 Z2299 45),Z3337⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5497,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7494 u44 44) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2591 49),Z3713⟩,⟨⟨Z1001,Z5646,Z1001,Z1001⟩,⟨(R u102 Z1750 102),(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2822,Z4379⟩,⟨⟨Z1196,Z5777,Z1196,Z1196⟩,(R (R u39 Z1998 39) u47 47),Z3005,Z5121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5181,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1229,Z5849,Z1229,Z1229⟩,(R u109 Z2110 109),Z3046⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5408 u84 84),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1410,(R (R Z6863 u44 44) u108 108),Z1410,Z1410⟩,(R u109 (R u102 Z2360 102) 109),Z3463⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5544,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2666,Z3764⟩,⟨⟨Z1091,Z5688,Z1091,Z1091⟩,Z1824,(R Z2887 u128 128),Z4543⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5325 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,Z5866,Z1307,Z1307⟩,Z2179,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z502,Z5439,Z502,Z502⟩,⟨(R u12 Z1427 12),(R (R Z7020 u44 44) u108 108),(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u80 Z2476 80),Z3563⟩,⟨⟨(R Z930 u84 84),Z5594,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z7690 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2749,Z3876⟩,⟨⟨Z1128,Z5705,Z1128,Z1128⟩,Z1863,Z2959,Z4695⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5353 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1345,Z6794,Z1345,Z1345⟩,Z2229,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5467,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1469 29),(R (R Z7331 u64 64) u128 128),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2549 113),Z3633⟩,⟨⟨(R Z986 u84 84),Z5633,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7741 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2787,Z4179⟩,⟨⟨Z1175,Z5744,Z1175,Z1175⟩,(R u102 Z1963 102),Z2988,Z5091⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5375 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1369,(R (R Z6822 u44 44) u108 108),Z1369,Z1369⟩,(R u109 Z2314 109),Z3393⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5501,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),Z7506,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2605 113),Z3719⟩,⟨⟨Z1005,Z5650,Z1005,Z1005⟩,⟨Z1762,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z1762,Z1762⟩,(R Z2836 u103 103),Z4447⟩,⟨⟨Z1205,Z5782,Z1205,Z1205⟩,(R (R u39 (R Z2003 u7 7) 39) u47 47),Z3018,Z5132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5189,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5854,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u109 Z2122 109),Z3050⟩,⟨⟨(R u65 Z446 65),(R Z5412 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z6870,Z1414,Z1414⟩,(R u109 (R u102 Z2364 102) 109),Z3488⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5550,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z7637,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2676 u84 84),Z3826⟩,⟨⟨Z1105,Z5693,Z1105,Z1105⟩,Z1831,(R Z2891 u128 128),Z4571⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5334 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1323,Z5871,Z1323,Z1323⟩,(R Z2184 u108 108),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z507 u76 76),Z5448,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1431,(R (R Z7214 u64 64) u128 128),Z1431,Z1431⟩,(R u49 Z2505 49),Z3570⟩,⟨⟨Z934,Z5603,Z934,Z934⟩,⟨(R Z1627 u16 16),(R (R Z7705 u44 44) u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2769,Z3880⟩,⟨⟨Z1139,Z5712,Z1139,Z1139⟩,(R Z1868 u108 108),Z2965,Z4715⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5359 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1349,Z6802,Z1349,Z1349⟩,Z2234,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u12 Z567 12),Z5471,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R (R Z7352 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2553 113),Z3680⟩,⟨⟨Z993,Z5638,Z993,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7775 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u39 Z2795 39),(R Z4295 u84 84)⟩,⟨⟨(R u71 Z1180 71),Z5751,(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R u102 Z1971 102),Z2992,Z5097⟩⟩,⟨⟨⟨(R (R (R (R u71 Z348 71) u72 72) u79 79) u103 103),(R Z5379 u84 84),(R (R (R (R u71 Z348 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z348 71) u72 72) u79 79) u103 103)⟩,⟨Z1386,Z6831,Z1386,Z1386⟩,(R u109 Z2322 109),Z3433⟩,⟨⟨(R u80 Z711 80),Z5506,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1507 29),(R (R Z7546 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2615 113),Z3733⟩,⟨⟨Z1009,Z5657,Z1009,Z1009⟩,Z1799,Z2847,Z4471⟩,⟨⟨Z1210,Z5786,Z1210,Z1210⟩,(R u39 Z2038 39),Z3030,Z5137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5153,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1215 8),Z5842,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u8 Z2050 8),Z3035⟩,⟨⟨(R u8 Z366 8),(R Z5401 u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1395,(R (R Z6841 u44 44) u108 108),Z1395,Z1395⟩,(R u45 Z2335 45),Z3452⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z5522,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1528 93),Z7572,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2646,Z3756⟩,⟨⟨(R u29 Z1050 29),Z5665,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R Z1814 u103 103),(R Z2866 u64 64),Z4509⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5316 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),Z5859,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2159 u44 44),Z3080⟩,⟨⟨(R u12 Z472 12),(R Z5417 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1419 12),(R (R Z6952 u44 44) u108 108),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R (R Z2433 u79 79) u103 103),Z3527⟩,⟨⟨Z894,Z5576,Z894,Z894⟩,⟨(R u29 Z1566 29),(R (R Z7666 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2708 113),Z3860⟩,⟨⟨Z1117,Z5698,Z1117,Z1117⟩,Z1847,(R u113 Z2933 113),Z4655⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5346 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1333,Z6753,Z1333,Z1333⟩,Z2189,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5458,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1446,(R (R Z7271 u64 64) u128 128),Z1446,Z1446⟩,(R u113 Z2512 113),Z3613⟩,⟨⟨Z959,Z5611,Z959,Z959⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7722 u64 64) u128 128),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2775,Z3885⟩,⟨⟨Z1145,Z5732,Z1145,Z1145⟩,(R u109 (R u102 Z1906 102) 109),Z2979,(R Z5077 u84 84)⟩⟩,⟨⟨⟨(R u8 Z250 8),(R Z5366 u84 84),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1356,(R (R Z6811 u44 44) u108 108),Z1356,Z1356⟩,(R Z2239 u108 108),Z3331⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5494,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R (R Z7397 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2558 113),Z3707⟩,⟨⟨Z998,Z5643,Z998,Z998⟩,⟨(R Z1735 u38 38),(R (R Z7801 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2817,Z4350⟩,⟨⟨Z1187,Z5773,Z1187,Z1187⟩,(R u102 Z1976 102),Z2997,Z5105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1219,Z5846,Z1219,Z1219⟩,Z2073,Z3043⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),(R Z5405 u84 84),(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1407,(R (R Z6856 u44 44) u108 108),Z1407,Z1407⟩,(R u109 (R u102 Z2357 102) 109),Z3458⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z5532,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1532 93),(R (R Z7587 u64 64) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2660,Z3761⟩,⟨⟨(R u93 Z1077 93),Z5669,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1819,Z2873,Z4531⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5322 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z5863,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2170,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z491,Z5433,Z491,Z491⟩,⟨Z1424,(R (R Z6991 u64 64) u128 128),Z1424,Z1424⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3536⟩,⟨⟨Z926,Z5588,Z926,Z926⟩,⟨(R u93 Z1580 93),(R (R Z7681 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2731 u125 125),Z3873⟩,⟨⟨Z1122,Z5702,Z1122,Z1122⟩,Z1854,Z2950,Z4683⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z5350 u84 84),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1341,Z6777,Z1341,Z1341⟩,(R (R Z2212 u44 44) u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u15 Z531 15),Z5462,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z7291 u64 64) u128 128),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,(R u49 Z2525 49),Z3619⟩,⟨⟨(R Z983 u84 84),Z5615,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u80 Z1646 80),(R (R Z7732 u64 64) u128 128),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u102 Z2779 102),Z4167⟩,⟨⟨(R Z1169 u7 7),Z5741,(R Z1169 u7 7),(R Z1169 u7 7)⟩,(R u102 Z1956 102),Z2985,Z5088⟩⟩,⟨⟨⟨(R u102 Z283 102),(R Z5370 u84 84),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1360,Z6818,Z1360,Z1360⟩,(R u45 Z2306 45),Z3339⟩,⟨⟨Z671,Z5498,Z671,Z671⟩,⟨Z1500,(R (R Z7500 u64 64) u128 128),Z1500,Z1500⟩,(R u113 Z2602 113),Z3715⟩,⟨⟨Z1002,Z5647,Z1002,Z1002⟩,⟨(R u102 Z1751 102),(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2828,Z4399⟩,⟨⟨Z1201,Z5778,Z1201,Z1201⟩,(R (R u39 (R Z1999 u7 7) 39) u47 47),Z3006,Z5123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5182,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1231,Z5851,Z1231,Z1231⟩,(R u109 Z2115 109),Z3047⟩,⟨⟨(R u65 Z434 65),(R Z5409 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R (R Z6866 u44 44) u108 108),Z1411,Z1411⟩,(R u109 Z2361 109),Z3464⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5547,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z7622 u64 64) u128 128),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2668,Z3765⟩,⟨⟨Z1096,Z5689,Z1096,Z1096⟩,Z1825,(R Z2888 u128 128),Z4547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5326 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1316,Z5867,Z1316,Z1316⟩,Z2180,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z503,Z5441,Z503,Z503⟩,⟨Z1428,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),Z1428,Z1428⟩,(R (R Z2482 u108 108) u128 128),Z3564⟩,⟨⟨(R Z931 u84 84),Z5597,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z7696 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2762,Z3877⟩,⟨⟨Z1132,Z5706,Z1132,Z1132⟩,(R Z1865 u108 108),Z2961,Z4699⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5356 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1346,Z6795,Z1346,Z1346⟩,Z2230,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5468,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1470 29),Z7335,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2550 113),Z3639⟩,⟨⟨Z990,Z5634,Z990,Z990⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7748 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u39 Z2790 39),Z4183⟩,⟨⟨(R u71 Z1177 71),Z5745,(R u71 Z1177 71),(R u71 Z1177 71)⟩,(R u102 Z1966 102),Z2989,Z5092⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5376 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1380,Z6823,Z1380,Z1380⟩,(R u109 Z2315 109),Z3395⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5502,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z7511 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2612 113),Z3721⟩,⟨⟨Z1006,Z5651,Z1006,Z1006⟩,⟨Z1765,(R (R Z7850 u64 64) u128 128),Z1765,Z1765⟩,(R Z2839 u103 103),Z4451⟩,⟨⟨Z1206,Z5783,Z1206,Z1206⟩,Z2030,Z3026,Z5134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5191,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5855,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,Z2133,Z3051⟩,⟨⟨(R Z455 u77 77),(R Z5413 u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1415,(R (R Z6873 u64 64) u128 128),Z1415,Z1415⟩,(R u109 Z2365 109),Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5572,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z7653 u44 44) u108 108),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R Z2677 u84 84),Z3827⟩,⟨⟨Z1108,Z5694,Z1108,Z1108⟩,Z1834,(R Z2892 u128 128),Z4575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5335 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1327,Z5872,Z1327,Z1327⟩,(R Z2185 u108 108),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z508 u76 76),Z5449,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1432 12),(R (R Z7237 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u113 Z2506 113),Z3572⟩,⟨⟨Z936,Z5604,Z936,Z936⟩,⟨(R Z1628 u64 64),Z7710,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u102 Z2770 102),Z3881⟩,⟨⟨Z1140,Z5713,Z1140,Z1140⟩,(R Z1869 u108 108),Z2973,Z4719⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5360 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1350,(R (R Z6805 u64 64) u128 128),Z1350,Z1350⟩,Z2235,(R Z3263 u125 125)⟩,⟨⟨(R u12 Z568 12),Z5472,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7369 u64 64) u128 128),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2554 113),Z3682⟩,⟨⟨Z994,Z5639,Z994,Z994⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7776 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2796,(R Z4296 u84 84)⟩,⟨⟨Z1181,Z5752,Z1181,Z1181⟩,(R u102 Z1972 102),Z2993,Z5098⟩⟩,⟨⟨⟨(R (R (R u71 Z349 71) u72 72) u103 103),(R Z5380 u84 84),(R (R (R u71 Z349 71) u72 72) u103 103),(R (R (R u71 Z349 71) u72 72) u103 103)⟩,⟨Z1388,(R (R Z6832 u44 44) u108 108),Z1388,Z1388⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3434⟩,⟨⟨(R Z722 u77 77),Z5507,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1508 29),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2616 113),Z3735⟩,⟨⟨Z1014,Z5658,Z1014,Z1014⟩,Z1800,Z2850,Z4491⟩,⟨⟨(R u8 Z1211 8),Z5787,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u39 (R u8 Z2039 8) 39),Z3031,Z5138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21673 ok21673)
