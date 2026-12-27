import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 828752500785184780) (lf 57349)) (node (lf 128105521160359) (lf 131955758227542) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 7527136368864564609070) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 101165472776204) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11342520453) (lf 3441023) (lf 8707745989688981749780) (lf 11342520453)) (node (lf 1071961176664260750) (lf 810734799982854174) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 9150593965840568942644) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 1130531059885998102) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1220629) (lf 864785690951942188) (lf 1098968476817162276) (lf 1220629)) (node (lf 135801968418983) (lf 6715398561528040243240) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353229) (lf 9150548936441364922432) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 138005084799024) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 319523) (lf 105558753960000) (lf 1044942872669372484) (lf 319523)) (node (lf 1135012671898681516) (lf 7084369473998944649260) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676901) (lf 16107159636) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 1071984265065775208) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3375457) (lf 9076861010750892507148) (lf 1335443)) (node (lf 11611234443) (lf 136355549569144) (lf 11611234443) (lf 11611234443)) (node (lf 127557845983368) (lf 1135002771931168814) (lf 127557845983368) (lf 127557845983368)) (node (lf 9298240007368016167116) (lf 1098963530625744908) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 864777994370547742) (lf 8560027923010472411158) (lf 5167751181)) (node (lf 12282405043) (lf 819742002056183838) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621101266) (lf 900819986669961270) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 65427854778423) (lf 1044925283906158628) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 5838659603) (lf 94568939765804) (lf 1044936279760633894) (lf 5838659603)) (node (lf 136902151184565) (lf 8264961092519480180776) (lf 136902151184565) (lf 136902151184565)) (node (lf 193520556818524) (lf 9150503904843137646664) (lf 193520556818524) (lf 193520556818524)) (node (lf 16980385985) (lf 138005219573878) (lf 16980385985) (lf 16980385985))) (node (node (lf 99517145063557) (lf 105561572507683) (lf 1071984262045827142) (lf 99517145063557)) (node (lf 12819292319) (lf 900814489111822380) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 9298276029010826690656) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 972859992011096072) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 747675608838094862) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 7084306415907579953182) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 8264961099116549947444) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1130494775867523092) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480971) (lf 89620801896478) (lf 8560036937906308562980) (lf 10671480971)) (node (lf 134702322573477) (lf 7896125284738862252062) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 1080981570527608886) (lf 761939) (lf 761939)) (node (lf 66528440393833) (lf 91269867552806) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870386419851410) (lf 107214061682734) (lf 130854232637488) (lf 963870386419851410)) (node (lf 1548467) (lf 9150503887250951602216) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 9298276015816687157320) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 10402529350) (lf 3260675) (lf 3260675))) (node (node (lf 88858040197222780681601030) (lf 112155823800355) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 1080981569856520236) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1130494775062216712) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 1044909887320358920) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 738671707447132180) (lf 2617434119)) (node (lf 61026184060943) (lf 1080958479172468766) (lf 61026184060943) (lf 61026184060943)) (node (lf 14899822734) (lf 7896125296833490157620) (lf 14899822734) (lf 14899822734)) (node (lf 68727597867093) (lf 1130533258775068692) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722761) (lf 107213658685480) (lf 1062950678135930916) (lf 9597722761)) (node (lf 65424633258023) (lf 1080987066475216926) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728667) (lf 900825487046672448) (lf 1728667) (lf 1728667)) (node (lf 16712114361) (lf 12349300784) (lf 16712114361) (lf 16712114361))) (node (node (lf 156136825651212) (lf 98966986276916) (lf 1108015258624950320) (lf 156136825651212)) (node (lf 4362575925) (lf 6715398563727063498796) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 1117024662674407500) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 127553751547984) (lf 3244301) (lf 3244301))) (node (node (lf 1384489) (lf 117653516222499) (lf 1384489) (lf 1384489)) (node (lf 125907571875973) (lf 7896017207143898185774) (lf 125907571875973) (lf 125907571875973)) (node (lf 9150634525732254580904) (lf 1130533257969762312) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293509) (lf 1071931485487415304) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 972867688861040652) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 117660831432790) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 9150449847353957941294) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 85221546967052) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 109964249595939) (lf 1044953870738718740) (lf 1006739467)) (node (lf 35737416622125) (lf 9150395795362336374814) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200348022960848916) (lf 131953475960884) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69827109511283) (lf 1130494776941264932) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 434197) (lf 918828892922937388) (lf 1098997067341004836) (lf 434197)) (node (lf 9076653869361651925158) (lf 1080959579355201576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523620447) (lf 9150593972437638709312) (lf 8523620447) (lf 8523620447)) (node (lf 16980549821) (lf 138001864130628) (lf 16980549821) (lf 16980549821))) (node (node (lf 1368227) (lf 963875879145463872) (lf 1044942872669454404) (lf 1368227)) (node (lf 4362592287) (lf 1080963977670213676) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041038983332) (lf 9150593984532266614870) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 1108013062084804712) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3514795) (lf 6051207674188580175886) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1135043456478969976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 963865986225324078) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 137998239137806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 89620801552414) (lf 1044917583901753366) (lf 11610988677)) (node (lf 16308953267) (lf 7896071241543333707806) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568621101206) (lf 900819989488533558) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775440087) (lf 1130533259848810532) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3691175943) (lf 819750800632234030) (lf 1044926379994955814) (lf 3691175943)) (node (lf 1116998273120780468) (lf 7527172394363048755240) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321433) (lf 1117002666804412488) (lf 15101321433) (lf 15101321433)) (node (lf 16175079617) (lf 138001863278660) (lf 16175079617) (lf 16175079617))) (node (node (lf 125906229502117) (lf 918844286085726280) (lf 129756868477008) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 9298059827641410191404) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911015) (lf 136355549003896) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 738665111048454152) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 101164599869454) (lf 11074183301)) (node (lf 130303739076749) (lf 9150341752166807830558) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 7527136372163099492404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194345) (lf 138001058529300) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222791) (lf 878296496611885096) (lf 882795691481890852) (lf 11745222791)) (node (lf 101716973625493) (lf 9298077834343338311710) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844770111562) (lf 1080987068085829686) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 206716307144808) (lf 118758397141030) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1543675913) (lf 900827139937992756) (lf 107757508788272) (lf 1543675913)) (node (lf 1564851) (lf 131952670310440) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 1008918473160163404) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 127553751547974) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 963882476215304259) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 1080987067414741036) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 138001058430984) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506491) (lf 118759604944904) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 747678905225494548) (lf 10134560903)) (node (lf 34637770711055) (lf 6641611579735509680158) (lf 34637770711055) (lf 34637770711055)) (node (lf 130856783528078) (lf 918833288486420532) (lf 130856783528078) (lf 130856783528078)) (node (lf 112434676557187077582389300) (lf 1130538756333289492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9530605704) (lf 131954482937896) (lf 8560172045895129923620) (lf 9530605704)) (node (lf 11437512784544503578662) (lf 1117024659587399710) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 1080976073640476736) (lf 1810525) (lf 1810525)) (node (lf 16712016089) (lf 10402447408) (lf 16712016089) (lf 16712016089))) (node (node (lf 1288081172555022350) (lf 100066497560630) (lf 12348686406) (lf 1288081172555022350)) (node (lf 4094074925) (lf 9150368781461153497132) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 1135019264740130892) (lf 7852630117) (lf 7852630117)) (node (lf 3326223) (lf 138004682096720) (lf 3326223) (lf 3326223))) (node (node (lf 26940786663433) (lf 123156241842260) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 9297969756748374245422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742795) (lf 1130537656016338952) (lf 7315742795) (lf 7315742795)) (node (lf 3227975) (lf 1062968268442927112) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 118756651433996) (lf 1597573)) (node (lf 1044928033423917192) (lf 1117015863829921888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906181) (lf 900815591442022446) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 118757658820620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 9076861015148939018260) (lf 11476787339)) (node (lf 1369121227842879528) (lf 7379517371482252951582) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 65426781003847) (lf 7527136373262611120182) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440279127) (lf 138001058660388) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 98966046916740) (lf 963864884028997667) (lf 101166210220070) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 6715425583125804515368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523603999) (lf 1135039060378615872) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 16846094520) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 29140078370853) (lf 131954281570368) (lf 1107993268392165444) (lf 29140078370853)) (node (lf 8523341879) (lf 864785692092792876) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 1135039061855010902) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 1130537662727225452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 7231862345302922264590) (lf 1409392645)) (node (lf 59926403964941) (lf 136352529105016) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663115) (lf 1008901982499110958) (lf 1663115) (lf 1663115)) (node (lf 69826438291503) (lf 137998239318030) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891447050372) (lf 1008893184392585246) (lf 118757322784790) (lf 918828891447050372)) (node (lf 64324987412517) (lf 9298023791147809767454) (lf 64324987412517) (lf 64324987412517)) (node (lf 136903762043081) (lf 9150503894947532996662) (lf 136903762043081) (lf 136903762043081)) (node (lf 135805189939383) (lf 1107975678689460260) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532435) (lf 918841538044854318) (lf 1071975469710950438) (lf 118208171532435)) (node (lf 516157) (lf 1080973873006575656) (lf 516157) (lf 516157)) (node (lf 843877) (lf 1080981571735568456) (lf 843877) (lf 843877)) (node (lf 138554573062336) (lf 1130531062973005892) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 8412490009117514285188) (lf 963880277192015907) (lf 1099005866923688040) (lf 8412490009117514285188)) (node (lf 175926223028272) (lf 8265060173910305767468) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500754985) (lf 698134917183275016) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244337) (lf 7231871349203642138632) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3309935) (lf 118756785913870) (lf 1105927)) (node (lf 1062952877763674252) (lf 6641602572536254922782) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 9150449850652492824628) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679251) (lf 137998641971220) (lf 7852679251) (lf 7852679251))) (node (node (lf 1433743) (lf 819747502097350696) (lf 1044925280483147812) (lf 1433743)) (node (lf 134702322458773) (lf 131951999221790) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 1135039059707527222) (lf 2056413) (lf 2056413)) (node (lf 16712130793) (lf 1062940781927301158) (lf 16712130793) (lf 16712130793))) (node (node (lf 18790645768) (lf 107214463991860) (lf 127550328717360) (lf 18790645768)) (node (lf 1466539) (lf 9150593959243499175976) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 8265105227498765598796) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 130852286480454) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 131955086876748) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 1117024660526923820) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 137997836664840) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408193) (lf 882780299124572168) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 1044916484390125588) (lf 11208417415)) (node (lf 96218744414351) (lf 8264925058224903012382) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1135006070466052148) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 85222217875478) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570207763) (lf 92369916510248) (lf 118758262226980) (lf 5570207763)) (node (lf 101717107957927) (lf 1116979577463177246) (lf 101717107957927) (lf 101717107957927)) (node (lf 794717) (lf 963875879145603136) (lf 794717) (lf 794717)) (node (lf 9187586568371679461560) (lf 14496784432) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12819095703) (lf 100066497904694) (lf 129754720993360) (lf 12819095703)) (node (lf 8389107757) (lf 7527082324569524437036) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 1135024762163740756) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 127557845606504) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128485) (lf 16107724884) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027664485213765386246) (lf 7527091332868290822190) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943787) (lf 1130484879725854732) (lf 16040943787) (lf 16040943787)) (node (lf 3408201) (lf 666609713886167052) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 972885281047347212) (lf 1597575)) (node (lf 1400875) (lf 1135030264486920288) (lf 1400875) (lf 1400875)) (node (lf 127557845983428) (lf 9298077843139431333934) (lf 127557845983428) (lf 127557845983428)) (node (lf 139104127590605) (lf 1062934733606715404) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3020005387) (lf 810737553727979550) (lf 7231862349700968775702) (lf 3020005387)) (node (lf 3691421747) (lf 8264961087021922041886) (lf 3691421747) (lf 3691421747)) (node (lf 12617996332616565440534) (lf 1080969475899523126) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 65428660084791) (lf 137999715713060) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12080816260) (lf 1008913530458210348) (lf 1098969576328527910) (lf 12080816260)) (node (lf 106115288719529) (lf 8264952085320225423400) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038111) (lf 1135012667670364224) (lf 14967038111) (lf 14967038111)) (node (lf 16980582625) (lf 138004548485228) (lf 16980582625) (lf 16980582625))) (node (node (lf 88255274414894044026257412) (lf 1116998268757762112) (lf 14496170054) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 9150449846254446313516) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 1135024762298269782) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 1130537662861443182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 8560027918612425900046) (lf 4630814725)) (node (lf 33538124849165) (lf 6346436652957855711262) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 1116988373556199470) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 1130538755930636302) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448981879698046982) (lf 1116982328389730334) (lf 7231871364596804927524) (lf 9961448981879698046982)) (node (lf 11363716799950764670996) (lf 9150485867354883948574) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 136354006221000) (lf 131953609834550) (lf 136354006221000) (lf 136354006221000)) (node (lf 9150697582724241866934) (lf 101166211096614) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782210711) (lf 1116988376039227438) (lf 12348686384) (lf 118209782210711)) (node (lf 1007679) (lf 918826688598081576) (lf 1007679) (lf 1007679)) (node (lf 843843) (lf 9298167929425630068808) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 1130534361507938372) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 131954818703432) (lf 9076897092324469669996) (lf 30239724216359)) (node (lf 12953559225) (lf 918828890439909420) (lf 12953559225) (lf 12953559225)) (node (lf 13282128667113555558440) (lf 1130485978969063432) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391797) (lf 882780298319101960) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 6125057704176870785044) (lf 4764803079)) (node (lf 26941189349391) (lf 7527046288075924013086) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 8265042163909842763828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 138003206012948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96217938911367) (lf 900827139132686376) (lf 101166076182564) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 1080981568916996126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 8265042170506912530496) (lf 2056415) (lf 2056415)) (node (lf 136905775456441) (lf 1098969578946330662) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4093812749) (lf 1008913530995081268) (lf 127557845188656) (lf 4093812749)) (node (lf 2056363) (lf 1135039058768003112) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 1080987069562224716) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 135250333057094) (lf 3227913) (lf 3227913))) (node (node (lf 8486322024707362447522) (lf 1117004870861127756) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115941660810297348) (lf 1116987274044571692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835670185) (lf 138003205914632) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 74772159971336) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282953) (lf 3539325) (lf 101165002522644) (lf 4899282953)) (node (lf 131403384938639) (lf 783713205037154334) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 9150548929844295155764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 85222218055702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 118758262308900) (lf 14161191059)) (node (lf 101717107859607) (lf 8264916056523206393896) (lf 101717107859607) (lf 101717107859607)) (node (lf 761933) (lf 1135012667535818816) (lf 761933) (lf 761933)) (node (lf 2056435) (lf 129752774836272) (lf 2056435) (lf 2056435))) (node (node (lf 1843359) (lf 918839882200645667) (lf 1099008063799459948) (lf 1843359)) (node (lf 16980123837) (lf 1080962878158569516) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 1135030259721961556) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 130856380489838) (lf 3440925) (lf 3440925))) (node (node (lf 101716168335525) (lf 10939777108) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 1080963977804431406) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 747682759690207244) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211601) (lf 6051207673089068548108) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 7231862344203410636812) (lf 90117)) (node (lf 128104447402121) (lf 1117010368419266646) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 864786791604420654) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429720636300764741676) (lf 138001058463756) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13490004101) (lf 3506559) (lf 118757188485140) (lf 13490004101)) (node (lf 1071961176664227982) (lf 7896017198347805163550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 9298167918430513791028) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980596) (lf 1130534358420930582) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 172051) (lf 900814494413422636) (lf 1107975676206120996) (lf 172051)) (node (lf 135802505322663) (lf 7084333443002902364200) (lf 135802505322663) (lf 135802505322663)) (node (lf 138553499295948) (lf 9298122889031309770816) (lf 138553499295948) (lf 138553499295948)) (node (lf 114852565098911132447113276) (lf 135250333057072) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 352291) (lf 107215269298240) (lf 1062957271447289924) (lf 352291)) (node (lf 1564735) (lf 7527091331768779194412) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 136347898544212) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 1130534363923857512) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3408225) (lf 6051198666989325418510) (lf 1597587)) (node (lf 15772000427) (lf 138554572562556) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296242312) (lf 95665968021550) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007368016167084) (lf 1130537656284774412) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887797121270128132100) (lf 900809546275553310) (lf 747680004737122326) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 7379562407478526738462) (lf 12148170899) (lf 12148170899)) (node (lf 999917878962176150) (lf 8265042165009354391606) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 113038991888536552793096246) (lf 1044925281758674980) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 2080563207) (lf 107213927465004) (lf 1062950678270148646) (lf 2080563207)) (node (lf 136901614280873) (lf 819747499614322728) (lf 136901614280873) (lf 136901614280873)) (node (lf 1585320401457348688) (lf 9298077857433082495048) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712081633) (lf 107762541969476) (lf 16712081633) (lf 16712081633))) (node (node (lf 125906229469349) (lf 105564056043584) (lf 1108013059601662022) (lf 125906229469349)) (node (lf 12819226783) (lf 7896107278036934131756) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 1117015861346893920) (lf 16577798375) (lf 16577798375)) (node (lf 3375405) (lf 738665108900970504) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 101164599607310) (lf 10000375941)) (node (lf 95119232770189) (lf 7379454321087469649950) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 9297978767246163886132) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080995317913796782) (lf 85222083657748) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745222795) (lf 86869874860062) (lf 8707610890496253411364) (lf 11745222795)) (node (lf 103916265447589) (lf 8265060166213724373022) (lf 103916265447589) (lf 103916265447589)) (node (lf 761931) (lf 9150548930943806783542) (lf 761931) (lf 761931)) (node (lf 206716307161204) (lf 137999849930790) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 963870385950048390) (lf 819754099167117364) (lf 134152767569968) (lf 963870385950048390)) (node (lf 1548459) (lf 9298077839840896450600) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 1117002667207360584) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 16844980294) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 112161125466188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 9150548925446248644652) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 85221278351368) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 882806691161735176) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 738671708118220820) (lf 4764917767)) (node (lf 25841409253391) (lf 9150359766565317345310) (lf 25841409253391) (lf 25841409253391)) (node (lf 15973564558) (lf 8265060178308352278580) (lf 15973564558) (lf 15973564558)) (node (lf 68727597867061) (lf 1071941933398343700) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171597) (lf 1008898686447255592) (lf 882795691616272420) (lf 1171597)) (node (lf 65424633258007) (lf 9150593953745941037086) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056395) (lf 918839882737614912) (lf 2056395) (lf 2056395)) (node (lf 136905641238745) (lf 16845832240) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1279072875734794252) (lf 864791194952532022) (lf 107764488126532) (lf 1279072875734794252)) (node (lf 4362575917) (lf 7084333445201925619756) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 131955086573644) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 138004279394384) (lf 3162383) (lf 3162383))) (node (node (lf 26940786663461) (lf 117658683621460) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840311429) (lf 8264952088618760306734) (lf 125907840311429) (lf 125907840311429)) (node (lf 9150666052579047833768) (lf 1071941932593037320) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342661) (lf 118756383260680) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 8560027917512914272268) (lf 1106053)) (node (lf 128105521160329) (lf 131956429054048) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 9298023799943902789678) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 137998105100300) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5033271307) (lf 16107724835) (lf 1098997066267262996) (lf 5033271307)) (node (lf 35737416622121) (lf 9297969747952281223198) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 1116991672091082804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69827109511271) (lf 90170355744804) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 696341) (lf 918841537910636588) (lf 1108004266595762212) (lf 696341)) (node (lf 9076653869361651925142) (lf 9150368779262130241576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 9298167925027583557696) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 12349300806) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 1062957271447371844) (lf 1400995)) (node (lf 8523358271) (lf 9297978762848117375020) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 9298167937122211463254) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1130538761970434152) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 6125057700878335901710) (lf 1409359877)) (node (lf 1417261) (lf 1135043453861691459) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 1080987067548958766) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007367613317292) (lf 138001058480142) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472325) (lf 86867056287774) (lf 101165136740374) (lf 13758472325)) (node (lf 16308920467) (lf 8265006123018195828766) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 7896125297933001785398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440055) (lf 1071946881670430756) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 118758396526630) (lf 5838921751)) (node (lf 1116994424628740264) (lf 900812290088566824) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1843423) (lf 1135017065582329928) (lf 1843423) (lf 1843423)) (node (lf 138555110064352) (lf 118760410406980) (lf 138555110064352) (lf 138555110064352))) (node (node (lf 125905692565637) (lf 918844288233209928) (lf 130856380121168) (lf 125905692565637)) (node (lf 1441187619047702576) (lf 900814491930394668) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 138554572259452) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 972867688592605192) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3211631) (lf 118759604994062) (lf 13221666949)) (node (lf 846771849111306380) (lf 9297915704756752678942) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 7896071253637961613364) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177961) (lf 882790749048438804) (lf 16175177961) (lf 16175177961))) (node (node (lf 1171591) (lf 783718705078321192) (lf 90164651491364) (lf 1171591)) (node (lf 134702591025317) (lf 918821193858514974) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 9150593966940080570422) (lf 1827037) (lf 1827037)) (node (lf 16712130805) (lf 138003206160422) (lf 16712130805) (lf 16712130805))) (node (node (lf 153933104447496) (lf 918833290969448500) (lf 118760409694256) (lf 153933104447496)) (node (lf 1564843) (lf 8265105207707556298792) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 131955086229580) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 138004279394374) (lf 3416479) (lf 3416479))) (node (node (lf 96218610196615) (lf 963882483530252364) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 9150593961442522431532) (lf 1614019) (lf 1614019)) (node (lf 128108608430249) (lf 882790748243132424) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522875) (lf 1044936277747367944) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 9002758786880050085908) (lf 11208302727)) (node (lf 61026049777679) (lf 6715398556030482104350) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 963869282075836468) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434528969722038816768052) (lf 738675561106538518) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1204243) (lf 1116999921246863400) (lf 8781532974780047196196) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1135039058096914462) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321749) (lf 9150503900445091135552) (lf 6510321749) (lf 6510321749)) (node (lf 16712016057) (lf 16844898352) (lf 16712016057) (lf 16712016057))) (node (node (lf 1288081174635470870) (lf 1008906383028650038) (lf 14497022022) (lf 1288081174635470870)) (node (lf 499765) (lf 9297942734051098345516) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 1008923970718318676) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 134150821412944) (lf 3375385) (lf 3375385))) (node (node (lf 57727649128487) (lf 123151745450051) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026930679425286276) (lf 810743598894448686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 1130538755527983112) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 1108004264716713992) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1062950676525318156) (lf 1138823)) (node (lf 8560118005452542083208) (lf 1117015865977405536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 8265060175009817395246) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091597) (lf 138003205947404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 878296495940796446) (lf 6125057705276382412822) (lf 13624270987)) (node (lf 1369129474381430824) (lf 7527091324072197799966) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 65427317907527) (lf 864791189650931766) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440148023) (lf 882795697320525860) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10000416900) (lf 963864889196724268) (lf 91264834207782) (lf 10000416900)) (node (lf 106115288719541) (lf 7379508369780556333096) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 131954281267264) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 127555698122856) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078338053) (lf 131954280783936) (lf 1044953873959944260) (lf 29140078338053)) (node (lf 4228243487) (lf 7896071249239915102252) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 131955757662294) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1108015261108060268) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 738668408912248846) (lf 2483134469)) (node (lf 26941055082509) (lf 138549404876924) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 1135039059170656302) (lf 15772246155) (lf 15772246155)) (node (lf 1648378493627318318) (lf 137998239399950) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 9076861016248450646038) (lf 1171471)) (node (lf 64324987297813) (lf 864777998329970718) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930377) (lf 9298077847537477845046) (lf 136904298930377) (lf 136904298930377)) (node (lf 1117028513516142806) (lf 1130538757407031332) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 118209782145171) (lf 963865988708352046) (lf 9076861025044543668262) (lf 118209782145171)) (node (lf 499763) (lf 9150485872852442087464) (lf 499763) (lf 499763)) (node (lf 876645) (lf 9150548940839411433544) (lf 876645) (lf 876645)) (node (lf 136355549806784) (lf 1062957274601717828) (lf 136355549806784) (lf 136355549806784))) (node (node (lf 8412526037914533249156) (lf 963880284506996808) (lf 1108015265201700972) (lf 8412526037914533249156)) (node (lf 175926223011888) (lf 1080976072298299436) (lf 175926223011888) (lf 175926223011888)) (node (lf 66527500509225) (lf 1130480481410842632) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309873) (lf 747672310303211528) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1071934784022380558) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 6715389548831227346974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 9298023803242437673012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 85222083919892) (lf 7852679219) (lf 7852679219))) (node (node (lf 96217938911371) (lf 864783498371137576) (lf 1098968476816900132) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 1116979577060229150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810587) (lf 131953610178614) (lf 1810587) (lf 1810587)) (node (lf 16712130777) (lf 1130533259983028262) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302683) (lf 963869282075574307) (lf 14496170032) (lf 1302683)) (node (lf 1466523) (lf 9298167911833444024360) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 9150548943038434689100) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 138004682096710) (lf 3383707) (lf 3383707))) (node (node (lf 100617059360903) (lf 131955087138892) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 1135039059036438572) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803273) (lf 85221278613512) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440961) (lf 972885280778911752) (lf 3440961) (lf 3440961)))) (node (node (node (lf 747680011046158471) (lf 3416479) (lf 1062930883168043028) (lf 747680011046158471)) (node (lf 131403384971431) (lf 1080959578684112926) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 98964502904884) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028069) (lf 138001058545686) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422740499) (lf 107213659029544) (lf 1044925280483328036) (lf 3422740499)) (node (lf 135802102669491) (lf 1134993975972691998) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 1008911876090396736) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 16846094384) (lf 1024123) (lf 1024123))) (node (node (lf 14966579351) (lf 900825489529700416) (lf 127557845844072) (lf 14966579351)) (node (lf 1024061) (lf 810742496564248620) (lf 1024061) (lf 1024061)) (node (lf 6778560549) (lf 117656200593492) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 138004280311912) (lf 3522841) (lf 3522841))) (node (node (lf 57727112224777) (lf 136350381572180) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 819750795330633774) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234301610) (lf 698140415009931276) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 828743704692031500) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1044912086343794700) (lf 1204363)) (node (lf 3154485291) (lf 123156242088032) (lf 3154485291) (lf 3154485291)) (node (lf 118760746287240) (lf 918829989951537198) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104127590573) (lf 1130533258238197772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167489035) (lf 819744752982736926) (lf 738672806958759958) (lf 5167489035)) (node (lf 3557187603) (lf 1080963976730689566) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672278) (lf 9150449851752004452406) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975162455) (lf 90170356006948) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1237015) (lf 131952939393068) (lf 882806693175001126) (lf 1237015)) (node (lf 136902151184567) (lf 9297969753449839362088) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826975) (lf 918844280784126024) (lf 1826975) (lf 1826975)) (node (lf 16980582593) (lf 130854233006190) (lf 16980582593) (lf 16980582593))) (node (node (lf 99517413531813) (lf 1116999922857476160) (lf 127550328799302) (lf 99517413531813)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 1117024664016584800) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 1130538762373087342) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 8707601871202370748430) (lf 9463472261)) (node (lf 59926403915789) (lf 6420223629252828135454) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1135002772065714222) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 738675560972320788) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215988393071165446) (lf 1116999920575774750) (lf 747687702794911780) (lf 1215988393071165446)) (node (lf 101716973740197) (lf 9298059819944828796958) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454570696) (lf 1116992771199762486) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1117028512710705334) (lf 138001058676774) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782145159) (lf 1135002774548742190) (lf 14497022000) (lf 118209782145159)) (node (lf 417835) (lf 7896125290236420390952) (lf 417835) (lf 417835)) (node (lf 843811) (lf 1008916276150272072) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 1130537660042870852) (lf 3195139) (lf 3195139))) (node (node (lf 56627600613383) (lf 1117002669690388552) (lf 56627600613383) (lf 56627600613383)) (node (lf 12953559225) (lf 1008900880974118956) (lf 12953559225) (lf 12953559225)) (node (lf 108807751456828358694338600) (lf 738675560167014408) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 74771488702472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3309941) (lf 738671705970737172) (lf 1543626759)) (node (lf 26941189316623) (lf 774706002963824670) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 9150485879449511854132) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 1044920335634071572) (lf 2007157) (lf 2007157))) (node (node (lf 10671480967) (lf 918826693899681832) (lf 101166076264484) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 9150548917749667250206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 1080973874617188416) (lf 1826971) (lf 1826971)) (node (lf 136905775325369) (lf 1130537658029604902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 156134677839884) (lf 131953476263988) (lf 129756868476976) (lf 156134677839884)) (node (lf 2056347) (lf 131952670654504) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 9150593979034708475980) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 138005219033158) (lf 3293449) (lf 3293449))) (node (node (lf 8486285992611741450374) (lf 1135019267223158860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943859833552900) (lf 1135001672554086444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150666052579048063176) (lf 1044920334828765192) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178821) (lf 118756383178760) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152082650513412) (lf 3359103) (lf 118759605043220) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 7084360459103108497438) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 9298122882434240004148) (lf 16309215443) (lf 16309215443)) (node (lf 1135043461982863588) (lf 137998776188950) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 1044925280483409956) (lf 12013723795)) (node (lf 135802102669479) (lf 1080958479843557416) (lf 135802102669479) (lf 135802102669479)) (node (lf 1024093) (lf 105561572671552) (lf 1024093) (lf 1024093)) (node (lf 2056427) (lf 138004547862576) (lf 2056427) (lf 2056427))) (node (node (lf 1843393) (lf 918839888039215168) (lf 1108015263054217324) (lf 1843393)) (node (lf 12685058221) (lf 9150395803058917769260) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 123153758814292) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 138005085618292) (lf 3473693) (lf 3473693))) (node (node (lf 92919941079177) (lf 8456405059) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 9150404811357684154414) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792429645) (lf 1130494775330652172) (lf 68726792429645) (lf 68726792429645)) (node (lf 3244369) (lf 828744804203675660) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 738667309400621068) (lf 90119)) (node (lf 101716168319113) (lf 1135024762163740739) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 8265006131814288850990) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 882790748511567884) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490266249) (lf 3539327) (lf 118757188567060) (lf 13490266249)) (node (lf 8781505959233624260750) (lf 8264952079822667284510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1008905281033994292) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748852) (lf 1130538756467507222) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5704425491) (lf 900814488306475052) (lf 1044953871812460580) (lf 5704425491)) (node (lf 135801968320663) (lf 7379481348182792060968) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 963875881829974080) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 138005219033136) (lf 16980549869) (lf 16980549869))) (node (node (lf 417827) (lf 963875879145439267) (lf 1071964470836248644) (lf 417827)) (node (lf 4362592311) (lf 819749695819005996) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 138546921832532) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 1099005862830047336) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 828743704826249230) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 16107462782) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1080981569990737966) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 1107970729880502284) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988683) (lf 900827138461597726) (lf 101165136478230) (lf 11610988683)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 1080973873946099766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775538391) (lf 1130531060825522212) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3691241495) (lf 810743601377476654) (lf 882796791127900198) (lf 3691241495)) (node (lf 136902151184553) (lf 8265006128515753967656) (lf 136902151184553) (lf 136902151184553)) (node (lf 193520556818512) (lf 963880277192114248) (lf 193520556818512) (lf 193520556818512)) (node (lf 16712081601) (lf 138001863196740) (lf 16712081601) (lf 16712081601))) (node (node (lf 125905424130181) (lf 105561572532288) (lf 1108015258624950342) (lf 125905424130181)) (node (lf 864796144030826654) (lf 1080973873275011116) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257831) (lf 1135030259856408672) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 828752500516749320) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 78070694674446) (lf 11074117765)) (node (lf 130303739125925) (lf 756691604454309918) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 819754096684089396) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 101165472841748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171595) (lf 107212987940894) (lf 9076545771971115532324) (lf 1171595)) (node (lf 103916265447573) (lf 1080976071358775326) (lf 103916265447573) (lf 103916265447573)) (node (lf 778323) (lf 9298122883533751631926) (lf 778323) (lf 778323)) (node (lf 1693419988264583272) (lf 91269867634726) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 963870386419851398) (lf 864790095440904244) (lf 135252279214128) (lf 963870386419851398)) (node (lf 1548443) (lf 918826691416653864) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 1135017065716875336) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 14496784454) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 112155823800387) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 9298122878036193493036) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 137997836484616) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 101164197134344) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 972867689397911572) (lf 4765048839)) (node (lf 61026049810471) (lf 9297933719155262193694) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783528078) (lf 1080976072835170356) (lf 130856783528078) (lf 130856783528078)) (node (lf 66528305913909) (lf 1130534358286712852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171593) (lf 1008913530189774888) (lf 882795692287361060) (lf 1171593)) (node (lf 65424633159703) (lf 9298167906335885885470) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 7896125303430559924288) (lf 1663131) (lf 1663131)) (node (lf 136905641238713) (lf 107762541953072) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1302559) (lf 900819991971561526) (lf 107764488208452) (lf 1302559)) (node (lf 532541) (lf 7895990184446622285868) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 9298276018015710412876) (lf 7047258181) (lf 7047258181)) (node (lf 3211535) (lf 129752774836304) (lf 3211535) (lf 3211535))) (node (node (lf 22542605918217) (lf 117653516222531) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878649893058) (lf 1080962878292787246) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9150666052578913616040) (lf 1130534357481406472) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162439) (lf 1044909887320621064) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 9076536751577721241612) (lf 1204357)) (node (lf 828755251310133384) (lf 131956429316192) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 864786794422992942) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 85221547048972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 756694358199435294) (lf 9003056024455457079316) (lf 9597722763)) (node (lf 35737416605737) (lf 810734802801426462) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509764628) (lf 1135006070600597556) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 69827109511255) (lf 137999715532836) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704687637) (lf 94568939421740) (lf 9076843009546522525732) (lf 5704687637)) (node (lf 9076626847213796245654) (lf 9297942731852075089960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 1008911878103760960) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 16845832262) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1466531) (lf 1008911876090257472) (lf 1071964470836330564) (lf 1466531)) (node (lf 4228309039) (lf 819749698637578284) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 1008923972731666518) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 1130534364192292972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 738668407435853838) (lf 2483101701)) (node (lf 26941055131685) (lf 136350381621368) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 9150593962542034059310) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1130511268139532302) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 107212987596830) (lf 1062950677196406806) (lf 13758734477)) (node (lf 8929043885775664726162) (lf 1080969474288910366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509769) (lf 8265060179407863906358) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775308983) (lf 1130534359360454692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 900815593925050414) (lf 1071947978161913894) (lf 47832447049751)) (node (lf 1116998273120780456) (lf 7896107275837910876200) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843421) (lf 109959619182664) (lf 1843421) (lf 1843421)) (node (lf 138555110064320) (lf 138003206406212) (lf 138555110064320) (lf 138555110064320))) (node (node (lf 6641602578041397330052) (lf 109956800512035) (lf 135254426697808) (lf 6641602578041397330052)) (node (lf 175926223028284) (lf 918828887621337132) (lf 175926223028284) (lf 175926223028284)) (node (lf 1108016365787996326) (lf 1135043453995942008) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3178801) (lf 747672308155727880) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 882783597659455502) (lf 13221798021)) (node (lf 1062952877763674276) (lf 756691607272882206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 8265006135112823734324) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507124990184) (lf 1130511268542185492) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745353871) (lf 878297596123529256) (lf 90165322580004) (lf 11745353871)) (node (lf 134702591025301) (lf 963857187447930910) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 9298167919530025418806) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 1044926383417786406) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18790662164) (lf 918841538447507508) (lf 1044942872669356080) (lf 18790662164)) (node (lf 1564827) (lf 963862687690440744) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 1135019264605585484) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 129752774836294) (lf 3449251) (lf 3449251))) (node (node (lf 127005338443943) (lf 1008918477656555596) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 132506789388489) (lf 1130511267736879112) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 1062950676256882696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 101165002260500) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 7084333437505344225310) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 184723389907016) (lf 1008905279020630068) (lf 184723389907016) (lf 184723389907016)) (node (lf 139104933028083) (lf 747682760361295894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1543675923) (lf 1134999476013858856) (lf 9076680879959936892964) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 131951999565854) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321741) (lf 9298077853035035983936) (lf 6510321741) (lf 6510321741)) (node (lf 16711884985) (lf 10402529328) (lf 16711884985) (lf 16711884985))) (node (node (lf 1288081174635470862) (lf 1116992774085738550) (lf 127555697705030) (lf 1288081174635470862)) (node (lf 8389107765) (lf 783720901618548780) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 131955757334612) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 138005084799056) (lf 3408153) (lf 3408153))) (node (node (lf 57727112241161) (lf 123158389325908) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878448541828) (lf 7084369475098456277038) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726059) (lf 1130481581190922252) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 9076861008551869251592) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 882782497476739084) (lf 1204359)) (node (lf 1044936279962468488) (lf 1135030259721961507) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 1080976072432517166) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091565) (lf 1044920335097200652) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7453250302387237781643) (lf 783715955963707422) (lf 738672805482364950) (lf 7453250302387237781643)) (node (lf 1369129474381414440) (lf 819741999237611550) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 65426780905495) (lf 7896071254737473241142) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 1130511269615927332) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12080816274) (lf 963877534184423468) (lf 118758396264486) (lf 12080816274)) (node (lf 101717107974313) (lf 7527082322370501181480) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843423) (lf 9298276011418640646208) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 138004280049768) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274378863047984037892) (lf 1116998268757737507) (lf 1062968272469459012) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 8265006130714777223212) (lf 8523341871) (lf 8523341871)) (node (lf 7986864231) (lf 9298276023513268551766) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 1108015258960576620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 738668409583337486) (lf 4630618117)) (node (lf 59926672416805) (lf 138546921832515) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 131953073307694) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 1130531059349127182) (lf 16175194347) (lf 16175194347))) (node (node (lf 25840603750411) (lf 131952335372318) (lf 747687701318516772) (lf 25840603750411)) (node (lf 11363464594523139899412) (lf 900806792530427934) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123159866687688) (lf 918834387998048310) (lf 123159866687688) (lf 123159866687688)) (node (lf 1117028513516142774) (lf 91269867372582) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 100615985488007) (lf 1008901984982138926) (lf 107764488110128) (lf 100615985488007)) (node (lf 1007677) (lf 9298059825442386935848) (lf 1007677) (lf 1007677)) (node (lf 827427) (lf 1080987069293789256) (lf 827427) (lf 827427)) (node (lf 1135043461647171776) (lf 1130533261996294212) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 8412526040113556504708) (lf 1008916274136809507) (lf 9076861061328427384936) (lf 8412526040113556504708)) (node (lf 12953575609) (lf 9150503889449974857772) (lf 12953575609) (lf 12953575609)) (node (lf 13282196222757368004680) (lf 698136016694919176) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277107) (lf 972868788104249352) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 9076861011850404134926) (lf 1543577607)) (node (lf 1062952877763625100) (lf 7084324430306089467934) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 864790092957876276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 137998642053140) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 864783491928686632) (lf 1107975676205858852) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 1134993975838146590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 1135007170112225334) (lf 1827027) (lf 1827027)) (node (lf 16712130745) (lf 1071947981182058534) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269907) (lf 963869287243235380) (lf 127550328799280) (lf 1269907)) (node (lf 2056371) (lf 1008898683964227624) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 9298122895628379537484) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 134150821412934) (lf 3178761) (lf 3178761))) (node (node (lf 127005875364007) (lf 1117004865827602467) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 131952939089964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803241) (lf 137997836746760) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 8560172030501967134728) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3441021) (lf 1098959680723877908) (lf 1122313)) (node (lf 131403384971407) (lf 9150368773764572102686) (lf 131403384971407) (lf 131403384971407)) (node (lf 7718232147) (lf 8265105214304626065460) (lf 7718232147) (lf 7718232147)) (node (lf 139104933028021) (lf 882790749182656534) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 1098968476817080356) (lf 10134659219)) (node (lf 105015777091751) (lf 7379472340983537303592) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 131954280923200) (lf 761941) (lf 761941)) (node (lf 1040507) (lf 127553751547952) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140077751713934) (lf 900825483422752832) (lf 129756869099628) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 7896017206044386557996) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 131956428505172) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 129756868862060) (lf 3375389) (lf 3375389))) (node (node (lf 57727649128457) (lf 138549404860500) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217821732469624815622) (lf 7896026214343152943150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 738675560435449868) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 7231790286609372577804) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 118756651696140) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 123153758814275) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127556839309448) (lf 1008901980485746734) (lf 127556839309448) (lf 127556839309448)) (node (lf 130307497500845) (lf 1071941932861472780) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020005381) (lf 878301993499017246) (lf 738672807629848598) (lf 3020005381)) (node (lf 7717953587) (lf 9150404802561591132190) (lf 7717953587) (lf 7717953587)) (node (lf 135804653084887) (lf 9298023804341949300790) (lf 135804653084887) (lf 135804653084887)) (node (lf 69826975162423) (lf 137999715794980) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 2080563219) (lf 1116987276527599660) (lf 101166210482214) (lf 2080563219)) (node (lf 136901614297257) (lf 7379517376979811090472) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 8265060189303468556360) (lf 1843297) (lf 1843297)) (node (lf 16980517089) (lf 138004682702958) (lf 16980517089) (lf 16980517089))) (node (node (lf 95119098552453) (lf 1135012670153392192) (lf 127557845188678) (lf 95119098552453)) (node (lf 12953575583) (lf 864785694911365164) (lf 12953575583) (lf 12953575583)) (node (lf 7986798631) (lf 1135039062526099552) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 7231754255613330292744) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 9002749776382260445198) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 6641584558137745408030) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710733) (lf 7084369478396991160372) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 1130493676355878932) (lf 16175194287) (lf 16175194287))) (node (node (lf 1215997189164187654) (lf 1134996726899245086) (lf 747687703466000420) (lf 1215997189164187654)) (node (lf 134702591025331) (lf 900806795349000222) (lf 134702591025331) (lf 134702591025331)) (node (lf 136354476007624) (lf 1135007169977679926) (lf 136354476007624) (lf 136354476007624)) (node (lf 1112522164304265398) (lf 882796796832153638) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 819742003734659206) (lf 95665967710243) (lf 127555697705008) (lf 819742003734659206)) (node (lf 11585104751533025017898) (lf 8265060171711282511912) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 876579) (lf 1135039060915486792) (lf 876579) (lf 876579)) (node (lf 3219847) (lf 1107993270875504708) (lf 3219847) (lf 3219847))) (node (node (lf 30239724199943) (lf 1117002671837872200) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581245) (lf 94566456393772) (lf 1581245) (lf 1581245)) (node (lf 13282196222757367775272) (lf 1130493675550572552) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359031) (lf 74772159791112) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 828752501322055700) (lf 2617368583)) (node (lf 61026184060967) (lf 7895981169550786134046) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040681615) (lf 900818889976905780) (lf 16040681615) (lf 16040681615)) (node (lf 68727597867123) (lf 1130531059751780372) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 918841537642201128) (lf 118759605174308) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 9298122870339612098590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 9150485886046581620800) (lf 1728715) (lf 1728715)) (node (lf 16712114409) (lf 1107976778201088038) (lf 16712114409) (lf 16712114409))) (node (node (lf 156136825323532) (lf 1116991674574110772) (lf 130856380121136) (lf 156136825323532)) (node (lf 9224227824150015983770) (lf 1134999473530830888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8929278100447367282850) (lf 9298167931624653324364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 14496784464) (lf 3326217) (lf 3326217))) (node (node (lf 8486322021408760414342) (lf 1135019269370642508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840344261) (lf 7084360467899201519662) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063144) (lf 1130531058946473992) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195205) (lf 1044909887320539144) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342520455) (lf 3383707) (lf 1062950677062189076) (lf 11342520455)) (node (lf 1071961176664260774) (lf 7379508364282998194206) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 963869284760207412) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513076) (lf 137998776270870) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161207443) (lf 864785690750451747) (lf 1062939679261327396) (lf 14161207443)) (node (lf 135802102669463) (lf 774711503340535848) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 8265105220901695832128) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 138004682096688) (lf 2072701) (lf 2072701))) (node (node (lf 15033958558) (lf 918839882200670272) (lf 107757508804676) (lf 15033958558)) (node (lf 16980091061) (lf 9297969755648862617644) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 136355548954708) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 1062977065811017832) (lf 3490077) (lf 3490077))) (node (node (lf 128104447402149) (lf 13087260756) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 9297978763947629002798) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429613) (lf 85221546786828) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227987) (lf 6125057699778824273932) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 286727) (lf 3424597) (lf 738667310071709708) (lf 286727)) (node (lf 128105521160357) (lf 117656200593475) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 1080969475362652206) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873069) (lf 1130511268005314572) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 900812293645844612) (lf 107213658325027) (lf 1098959680724140052) (lf 900812293645844612)) (node (lf 26941189365801) (lf 1080962877219045406) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879364) (lf 1135039059573309492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 747687708499165220) (lf 2023543) (lf 2023543))) (node (node (lf 172037) (lf 900827139401121836) (lf 1071975469576732708) (lf 172037)) (node (lf 7010591510958326464662) (lf 8264925063722461151272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 1080987068756918336) (lf 6510338135) (lf 6510338135)) (node (lf 16980549853) (lf 107764488822852) (lf 16980549853) (lf 16980549853))) (node (node (lf 1351843) (lf 963875884313002048) (lf 118760409792580) (lf 1351843)) (node (lf 4362592303) (lf 8264961094718503436332) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 1080987070233313366) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 1130537662458789992) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3490145) (lf 666610815545278478) (lf 1089541)) (node (lf 15772016811) (lf 16107724926) (lf 15772016811) (lf 15772016811)) (node (lf 12175328511995280900106) (lf 9298122879135705120814) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9298240007368015970476) (lf 1130538755796418572) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758472331) (lf 918841536971112478) (lf 118757322522646) (lf 13758472331)) (node (lf 12282388627) (lf 864777995511398430) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068054) (lf 9298059833138968330294) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775538359) (lf 1062939682415673380) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838725143) (lf 819750793317302307) (lf 882796791798988838) (lf 5838725143)) (node (lf 864792845495992488) (lf 864783495888109608) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 193520556802128) (lf 131954817794120) (lf 193520556802128) (lf 193520556802128)) (node (lf 16711950529) (lf 107762542051396) (lf 16711950529) (lf 16711950529))) (node (node (lf 99517413499013) (lf 918844280247222307) (lf 127557845188688) (lf 99517413499013)) (node (lf 1581121) (lf 9150485875051465343020) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 1135043461646352504) (lf 16577847527) (lf 16577847527)) (node (lf 3506477) (lf 738665110377365512) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 118756785651726) (lf 13221601413)) (node (lf 103915460010125) (lf 8264898036627138740254) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 7379562419573154644020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194349) (lf 101165002874900) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671480967) (lf 774711505823563816) (lf 101166076002340) (lf 10671480967)) (node (lf 134702859493557) (lf 9150503881753393463326) (lf 134702859493557) (lf 134702859493557)) (node (lf 680011) (lf 963870384271835190) (lf 680011) (lf 680011)) (node (lf 206716307161192) (lf 137999850012710) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7896026205551422750854) (lf 864790088998453300) (lf 107756837699632) (lf 7896026205551422750854)) (node (lf 2056381) (lf 1008898681950863400) (lf 2056381) (lf 2056381)) (node (lf 1876163) (lf 963882476215369804) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 16846094406) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120685952352403462) (lf 112163272949836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 963864886713696300) (lf 614467) (lf 614467)) (node (lf 136904835915977) (lf 101165472743432) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473723) (lf 101164197216264) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 8560027921910960783380) (lf 9597689991)) (node (lf 61026049810447) (lf 774706005782396958) (lf 61026049810447) (lf 61026049810447)) (node (lf 15973728398) (lf 9150503893848021368884) (lf 15973728398) (lf 15973728398)) (node (lf 68727329169461) (lf 1130537656821645332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155209) (lf 131952670957608) (lf 972885282657959972) (lf 1155209)) (node (lf 11437260579116744491030) (lf 1008893186406088734) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224371956932425629850) (lf 8265060184905422045248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641107641) (lf 138001863180336) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1288063580368977934) (lf 918834384642424867) (lf 118760410644548) (lf 1288063580368977934)) (node (lf 8389140541) (lf 8264925065921484406828) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 1117004866230616140) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 138004547862608) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241189) (lf 117660831105108) (lf 57727112241189) (lf 57727112241189)) (node (lf 918844288368394372) (lf 9150395804158429397038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449976939) (lf 1098963530357309448) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 1044953869933412360) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 101164465389580) (lf 1335429)) (node (lf 1044936279962468516) (lf 1117015860944044067) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101424440460528091144) (lf 9150485876150976970798) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507057823949) (lf 137998105182220) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476770955) (lf 878294296917508126) (lf 9003074038853966594068) (lf 11476770955)) (node (lf 11215908654132681343016) (lf 7084369466302363254814) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 7379562420672666271798) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 101166076878884) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5704687637) (lf 107213927120940) (lf 9076861023945032040484) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 783718702595293224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054815) (lf 1117024661869101120) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529086) (lf 16845832272) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 1098986069003206724) (lf 1351717)) (node (lf 4228309023) (lf 7527136367765052981292) (lf 4228309023) (lf 4228309023)) (node (lf 7986815079) (lf 1117024663345496150) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 1099008061853302892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 828752500919402510) (lf 4630585349)) (node (lf 24741897609229) (lf 136347898544195) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925323) (lf 9298167915131978907694) (lf 1925323) (lf 1925323)) (node (lf 69826438324271) (lf 85221681184782) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835717) (lf 963877533244899358) (lf 8560172038198548529174) (lf 112711552835717)) (node (lf 1482805) (lf 9150449838557864919070) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 1080976072969388086) (lf 136904298930391) (lf 136904298930391)) (node (lf 135805995245751) (lf 1130537657895387172) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488019) (lf 918829992434565166) (lf 1044953871946678310) (lf 100615985488019)) (node (lf 1116998273120764072) (lf 8265042157312772997160) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1843417) (lf 8265105225299742343240) (lf 1843417) (lf 1843417)) (node (lf 138555109933248) (lf 1044942876092203076) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 8412526040113757855906) (lf 109964249694280) (lf 1108015258624950352) (lf 8412526040113757855906)) (node (lf 1441187619047702576) (lf 7896125292435443646508) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908841) (lf 10402881584) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 828753600028393480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 1044913185855422478) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 6420241643651337650206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1080969475765305396) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 85222083837972) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302671) (lf 810740302842593320) (lf 118758262046756) (lf 1302671)) (node (lf 103915996881045) (lf 1008893184392724510) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 1008906380545622070) (lf 1810635) (lf 1810635)) (node (lf 136905775554745) (lf 1130531060959739942) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18790662152) (lf 98966985932852) (lf 5369282608) (lf 18790662152)) (node (lf 2056383) (lf 1080987067146305576) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 112158642438220) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 138004547862598) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 1008918479804039244) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728707) (lf 1008900882987483180) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 85221278531592) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 882780298453483528) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 118757188304916) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 783713202218582046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 184724396580936) (lf 131953475616820) (lf 184724396580936) (lf 184724396580936)) (node (lf 136905641320629) (lf 1130494776001740822) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422724115) (lf 1135014319756378152) (lf 90165322760228) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 9298275992726942973982) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389402717) (lf 918839885556187200) (lf 8389402717) (lf 8389402717)) (node (lf 136904835801273) (lf 16844980272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671546511) (lf 1135007172595253302) (lf 14497022032) (lf 10671546511)) (node (lf 499757) (lf 7084360466799689891884) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 1117010363385823316) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 138005219033168) (lf 3424537) (lf 3424537))) (node (node (lf 26940786647049) (lf 16107462740) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736550504451858498) (lf 7379517380278345973806) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943819) (lf 698139315498287116) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 6051171644292049518604) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 882782498147827724) (lf 1335431)) (node (lf 1044936279962452104) (lf 1135030262339436640) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906121) (lf 9150503890549486485550) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057627309) (lf 1130531059214909452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 878297595452440606) (lf 828752501456273430) (lf 1155085)) (node (lf 1466419) (lf 7896026205547059920926) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 8265006136212335362102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975260727) (lf 90170355925028) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 98966046916740) (lf 1008900885470511148) (lf 1044926379994775590) (lf 98966046916740)) (node (lf 136901614297269) (lf 810740297540993064) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827031) (lf 1116998269160849472) (lf 1827031) (lf 1827031)) (node (lf 16980582641) (lf 129754721378412) (lf 16980582641) (lf 16980582641))) (node (node (lf 88255274414891845003001860) (lf 1116998271643877440) (lf 9076861041537218084932) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 1080969475228434476) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 1117010363788755030) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 1130538762238869612) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 972867688995258382) (lf 4630683653)) (node (lf 59926672416781) (lf 138551552360572) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 9298276001523035996206) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090799) (lf 1130534357884059662) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603750407) (lf 131954482855966) (lf 828753601907441700) (lf 25840603750407)) (node (lf 11363716799950764785684) (lf 8265042151815214858270) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136354476007638) (lf 1008906378532257846) (lf 136354476007638) (lf 136354476007638)) (node (lf 1117028513516011702) (lf 137999849750566) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118208171532423) (lf 131953073610798) (lf 12348604464) (lf 118208171532423)) (node (lf 516147) (lf 900812292907139112) (lf 516147) (lf 516147)) (node (lf 876647) (lf 9150593976835685220424) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 1071964473856475204) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1008916280780783688) (lf 9076870070726705397868) (lf 1368103)) (node (lf 1581247) (lf 9298077842039919706156) (lf 1581247) (lf 1581247)) (node (lf 13282196222757368004648) (lf 1130481580922486792) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 101164196954120) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 972859992816402452) (lf 2617319431)) (node (lf 1433647) (lf 7379472335485979164702) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 7527172400960118521908) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 118757658886164) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 900812289282998307) (lf 882806693040783396) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 86869874999326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 900825484228100160) (lf 1827019) (lf 1827019)) (node (lf 136905775456473) (lf 1130534359494672422) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269899) (lf 1008905283517022260) (lf 130849266335792) (lf 1269899)) (node (lf 1400987) (lf 1117024660258488360) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 963882478899740748) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 138005084799046) (lf 3211529) (lf 3211529))) (node (node (lf 6715398561535624495238) (lf 1117004865827602499) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 9298276000423524368428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 118757658787848) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522881) (lf 8707745983091911983112) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2751537159) (lf 3506557) (lf 882806691967041556) (lf 2751537159)) (node (lf 131404458746023) (lf 9297942726354516951070) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839151123) (lf 1080981570393391156) (lf 5839151123) (lf 5839151123)) (node (lf 136905641205941) (lf 1130511268676403222) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013707411) (lf 810742494416699427) (lf 1107975676206039076) (lf 12013707411)) (node (lf 105015777091735) (lf 7527046293573482151976) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389369933) (lf 1116998268757901376) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 138004279394352) (lf 2072827) (lf 2072827))) (node (node (lf 1581215) (lf 900827140743299136) (lf 1062977067757174888) (lf 1581215)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 1117015860944044116) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 138004548747372) (lf 3391773) (lf 3391773))) (node (node (lf 10920940888539839889416) (lf 8456405027) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12027736550504384708614) (lf 8264961095818015064110) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792478797) (lf 1130493675819008012) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178833) (lf 972858892767887372) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 1062968268711362572) (lf 1597579)) (node (lf 11745468587) (lf 123158389571680) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296242312) (lf 1116988373153251374) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127393965) (lf 1130534357749841932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167489029) (lf 864780749256523806) (lf 972867689532129302) (lf 5167489029)) (node (lf 92487031301390908245950482) (lf 9297978755151535980574) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415255) (lf 864791192469504054) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 138003206144036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691175955) (lf 1116999921515298860) (lf 118759605190694) (lf 3691175955)) (node (lf 106115288703145) (lf 7527091329569755938856) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348688) (lf 1080976074177347656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16980517057) (lf 138005085356148) (lf 16980517057) (lf 16980517057))) (node (node (lf 125905692598437) (lf 1135012667535679552) (lf 1062977062656868422) (lf 125905692598437)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 131956428750944) (lf 6912794663) (lf 6912794663)) (node (lf 3506473) (lf 972858892499451912) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 9076536752677232869390) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 6715371534432717832222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 7379517383576880857140) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 747682760227078164) (lf 16040943791) (lf 16040943791))) (node (node (lf 1215997190170861574) (lf 1135014319085289502) (lf 972868789983297572) (lf 1215997190170861574)) (node (lf 99517816152213) (lf 918821191039942686) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 100064014532662) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 1130511269750145062) (lf 2039929) (lf 2039929))) (node (node (lf 963857191810515078) (lf 95668451393582) (lf 129754720993328) (lf 963857191810515078)) (node (lf 1564861) (lf 1080976072029863976) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 131954818138184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 1130538759554515012) (lf 3227907) (lf 3227907))) (node (node (lf 56628540203047) (lf 109962102554696) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581241) (lf 8265105209906579554348) (lf 1581241) (lf 1581241)) (node (lf 13282196222757233557544) (lf 747682759421771784) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424567) (lf 118756382998536) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3277175) (lf 7231862348601457147924) (lf 4764852231)) (node (lf 34637904994319) (lf 8264916051025648255006) (lf 34637904994319) (lf 34637904994319)) (node (lf 15973728458) (lf 918833285667848244) (lf 15973728458) (lf 15973728458)) (node (lf 68727597867109) (lf 1062934734143586324) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745353871) (lf 92369916166184) (lf 1044936279626416164) (lf 11745353871)) (node (lf 1499191) (lf 963857190132301854) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 9298059838636526469184) (lf 2056403) (lf 2056403)) (node (lf 16712114393) (lf 1130538757541249062) (lf 16712114393) (lf 16712114393))) (node (node (lf 156136825651220) (lf 1135006073083625524) (lf 1099005860212703280) (lf 156136825651220)) (node (lf 1548349) (lf 6641611587432091074604) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1008918475173527628) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 16846094416) (lf 3178765) (lf 3178765))) (node (node (lf 8486322024707295297670) (lf 112163273293900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 7527082325669036064814) (lf 112713432342661) (lf 112713432342661)) (node (lf 8855486620552901755048) (lf 1062934733338279944) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227973) (lf 1062924286098456584) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490004103) (lf 3408255) (lf 972885281584218132) (lf 13490004103)) (node (lf 1071952929991475342) (lf 7527082316872943042590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 1080987067951611956) (lf 16309182611) (lf 16309182611)) (node (lf 1135043461982863540) (lf 1044920335768289302) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7748434236364146507923) (lf 864785697394393132) (lf 1071946878650286116) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 6641611585233067819048) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 1080981571198697536) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 134150821412912) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 303139) (lf 105564055699520) (lf 118760409710660) (lf 303139)) (node (lf 16980091053) (lf 810742499382820908) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 138554572243028) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 1130533264412213352) (lf 3522845) (lf 3522845))) (node (node (lf 101716168335497) (lf 1008923977362178134) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 819750798149206062) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930162339885) (lf 137998104920076) (lf 59930162339885) (lf 59930162339885)) (node (lf 3277139) (lf 738667307924226060) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p33747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9498d5327838e4b46968879ca64b4c0c0f0855f0b4a17742f0932521ca15ac32590fca64b104487c43038e0a1cb2180c30106060d72990c53124f54c0e87790f90a624c0a1f8c7cd0fde0fd424784b8803743ec1f8930f00364c842d2931aa64721b4417853ea64315d40f0930aa63f06240ee47458e8a1f8298ec5790bc1006e87790fd03c2436c00d931ba17a4c660f490cca5ff0b34340523f8fce4a4a00dc059078a06242d2923f03ba076c84e82fb05ea440c96487e710da1f7487c83c526020524831801b21ca0f5e2bc92fe80373a7474d83d7086a111480380430232044c8eb801b01614c5e17d81dca62b0f0c01783d8a6274c0487c531182ee0cb2987c6eb21b54bfe1e592fea61b167c93d530b8c961772984c57907d54c1e3bb8782a60b089c1ae5283a5061f721f8d0ef21f20fc487d52ff80964bfa97cc1810b3e071236bc5a5247d0fc698083f12206166c93d43f1a5f242f402c930100f61d743e687ef0dae0fc417d90daa6074c0493d43f1878a1adc24783f0a5f3016498092f900f54c06013802f21ca0f2c2bc92ff88220faa97ec02b24f54bee12d81c2a5f31d743e687ef25254bde02192568d47193c35152f58a5e12da979d0f925e314bc25e52ef8d7e127c976c52f09754bae09583f4a5d30f64973d20d0fcd4b96005801502254b8e40f879aa5c34a8c3ed52df8b4e47c42a98642a5bb4a4496dd26110714b6612e81c2a5af188c96ac5530cf54b4e3ae92d18f9a1fbc94844a9878a0fc2253c4a709aa12a2967c58324dd472e1e591caa59b0b9416e52cb805a00a480352c98b3612541fa52c7903e1d6a187c069010d0c361868349061d4b162bb86e30bc14b0e2bb86e50bc14b0602d808900110b760c082dca57f033c0a052bd8f324aee42e8766a5730034005813ca56f002c09f42dd8b2601840e242d985ba0d0416c52b58dea14241cb8711256747040b54b7d8a2e12820a2c14518a60dc45b7414586ce0d841b18b7c8283051400a8140a49f061c02281ac8d0b0e24285924e8cff10a4230462b8d0a151433f46278c56150c31347a590aa1e92958c5910b754abe2c381b4a55b19542c1867c83bf0e841d181dea5570e7c18352a981ea04fa953c5410a86190a420c7cd10814a962bf91faa54721ac3f29290832b05fc019823b03294a8607a8116a53f1bdc39746bb8caa1a0235bc6b70a9a1aea94ec39b24291f2e19e87d90f954a6e17588810f7f219c3df52998796161c1f6529783160884012527b80b249ea94ac0170ab94a4e2cf9291878a0fca947c3c500ca0fd242cc84f10b14a36150835ca51706242d4855ca5131f5c3aa5279880649e2943c51508c14a160ff85a900d6076a3c6c07b0f1a4a0e43687568f6321743d852818b72070c93fc7d710711eb643587aca4f349b493c807aa4fb49843fb527b878a0fcc03d87e524f321ac3aa487b90f621f440152779e021b0478252758d823dba939c40d08023742938c21f04f5201e4338806a4df0f2c209804107d549b61e281810f2a1f940e2869307e949ae20885daa4d316842ee5267867a1f3c43e87c290e30e1c1d5474b90e21d2c932c8230a4121961b283ac8e9b1d34432526387860f5a1f7c3c507dd498643587e4a4bf134c2728452a4bb05fc0ca46578df2195a92dc3c30aca101c1eb52598ec21e3a32bc65709cd495e07a8112a49f493c2905255871e04940b55235870e48d2929c6f50d1a1c32928c3710c021c02927c3af249b209c41487d4a497126c4078784822b04540068118a493061c01f8585059608140d9524780960f9a39ec0090e7a1cea922c5230e26490e8df88208edf219c3b752418af20f9291fc18905f208040ee523d8ace065291dc5770bb948e6154835ca46f0a84184523586ce0eba919c04b022d48c607a814290b70f2c0c3804d00491d163a2885aa45f48a441d522d8b0e01341f4522b903e1f82914c86d0f191e4e15783288e931d243c9409582ae0252913c4fd244b10a42295217833a00923c0d2170f01488e31682808ea71e043a988210a4548862d581dca43f06240ef521d81f604f290dc0f50279486606f8280a42f21f44105215843e0a02909d2070a4548463ef876190ba1d82423c85d108d483e32a867aa41b21b43ee520b908e21743ef480b90fa202a904c7771045481e8e38822902320a4408480f8e9a203a902c7e1103e1e42901c37723d148063dd88670ef147fe3ee886d107547f6331836d0dfd47ee2f58622a3f31eec4338874a3ef087c13e45e58a821ad22f1c5e30a8217928fac3b310ed47ce04b85f523d147c62d386b4a3df0e5c54851eda37e21ba8f2c36b23c947ae0c5818d06b947a610f8250a3cf1bdc1bf861f0e15473637991cca3cb1bcc27d86630dfd478e8e883aca3c31f443bbc8730eed477e8e883aaa3bb066c1bd824a8f7321cc3dc51db879a0f3c27351d9857647528ebc2a123ab087c1bd835ca3a713ec0af51d1a38e1f428e7c7531016126a8e6c4fb0dfd472e2c183ea905b1e2c3ebc86b0f291d463a887d68e731ce4416853e8f5721543d547a990fa1ea28e4c0f50049471e4398870a38b1f3c8e1c87d0f014706441878790521e1a8dfc87d10f546f604b82508efb0dec126474f90f621f43e743b38e9e1df21d8c3b306620ec2293c4f106ca057a292c527097e14928ddc42f08bd) (ReplayFast.packedGroup 6 0xfd4964848f213a0be40ee81d70b524c6c87f535980360b7416f9358a6c301ac0ff884aa6bb006c2c8935ca6bf1f343ce535d83d616e29adc1dd05e20d72980c1df0036157c2b29300a6b3077c0c081c304ba43fc8f8854524dd4d5e2148456a6ab145c33f53538b4e1aca940c18104ba4a029a8d27f0b714d160208413061d4cde2f591baa5a31644968427186ba09c4231531b84ae05040b280cd206a4c0c3f492bb017d48860c4830524414c5e96d85b8a61f137425552ed84ae05040b280be858b10a422f4119858a0462425c1891095201637692ec8f6721cc40246cf8d9e1eca32bd1e10751120632b84e701fa12020efc1df21994c2624283d987860f6297fc18103890fce1e282df07e64be2426c84d25614bbe2c892d287e71e743e687ef07e54b763f7801b25b3164494852cb81ae0092922c18125b143f600d86c122020b3487dc3bf065d3ea62c992fa852715942c685b883bf43e47d4801b03ea43bc20281df21b61b6c3739103220243ec87e41df9f5243bc02c801b080a16441e281df03ea0a4c85e90db25ea123c1fa87ed103e1e6c9a592f8a1fb158c36092b0a1f7016400d840510a7164496e484d907221ac3f283f28f6719542c192fe852743bc7d48059003610142c883c503be07d40c490db25ea123c1fa87ed103e1ecc426909d00e20be419681d7074e095c149484d803643bc2c883c51f52101402c92f5091e0fd43f6881f107e436c0c481df03ea16bc0a4906325e2107402592e502320b34880856325621b04881884b8b564c5a0efc01b0b5e085c376801b0b5e085c0ef909d04223ea487783c50b22101402c92f1083a213424783f50fca21ac3aa884b20c6012c92b484d85f205040bc84b69097016400d840503ea2116015807a893b4bbc88141df9f52052483180550236006c2d78217042243bc1e28591080a4bc420e804b25ea123c25683f50fca21ac3aa81df0232044c18f80f902fa146425541df8096062400d81f51d3616ac24e807b25964b9408c831f02fa038c0ef8174908347fc958482f8eba21042dc476990821d723adc6330a7e212c436882e88cf1424922401ba1f64c3c3ad805121de0f1487d88451f5201a40358067213a42f481a81810b3e006c2d085a321fe440c135849505ca119a00dd0cd108a3ea486d90fb003643bc10583f90bc215d487e85e30eb6019c81a806b217a01a484e8051266e096c2cf8181078a4c24426885310ba1f343f487990ed20fdc0e3812d017d4c262f38632908b1d6c005801921de006c1fc90fb07fe4c2487247e190da21123add0fb261e1d6a233d351038d118e23184d708cd1e5e2b784850cd51d6e87790db0eb643e23b1c86b0ec51d9e42e884c8eb70f1400d83f921f643343ad820b269e021c8318027008200ec87290070ece162c2d285a10b4642f487f910304ba1e5c3f0909ca62308dc2b5844526591f8698882df26891e5e0c083c500c603b417281c70f2e21b439d92c1247d1d9e00d83f921f6178c2f0855f0aea43f411b844526361f8440f88490c06179c99b475b9f5243ec00d83ff21ca0f5c83193530b4a42f486681e9029242742c580590302168487f825d03861e6442e87670af20fe41f58047200e1d6c0b2816f206a022405c475b80360fe48668fa907fe439487d857926a6169485e85a121fe0f5c83181e9029242741f5800d0b1601640c0825d03861e743e687ef0eb54d4e7d4935321f6006c1fc83ff21ca15e42f0820103c201641f5804701d2003485e859f078a05bc95c813f05be123c9a892f88f5b1eb41485353a1f6006c1ff90e507ae418c0a4909ca6a31e743e687ef07ed4cee0c0933aa69f00f4043531b8af243942af931b006e0f6a3e1c16f027d1d6e1e2813f091e0fda1f8c87d0f860cf200dc01b21f643bc86d875b0dd643e403590bd00ce40d4866825b00a2167c0c0820b082e0fc40e3934b85be4c661df832ca60349bc872475ba1f6006c877934b217a167c7d4875b26024332989c37b05b54c06036903500a207a497d879510d61d54989807aa5f706040f492fa8eb73ea484e90f926024d2c87790bd00a24c6403d859f078a1d743ad87cd103e1fbc3cd83f502564be29a6c6550d654c6e2bc8577263643929a5cfa900e2427400580150292044c83153498aea17ac3228624a68f14c494853458302039c0729007206a022412d805d038e4c9e95e80bc803743ec987801aa5d30ddc125401ba1de006c7d490fb21b64d14974909d0dae42f410580870416167c03281812622039416f90cd206a096c99352e9a5d24d1620b90f8a5d3018c10583c5010e003c0138041007a00ec8729063200e03b407290cd206a4d1485e85a503ba178496182fb0abe4404881848525d24b22988d31125714d162cf806503020f14044825b25821d1c3a1873b0f9a207c43687ef0f361d941fa81c7025a02e21f5c3cb07d50fc62cf8065078a0fc43ce5343817a4d0695d87e8a67f137426b84a0a67b17742ae82270c6e0a0291fc0e520691f763ee886d00ca48fa99dc1c305261eb63d68794a673151435953378c9243fa98ec41526394cd6230933389ba1282992c3cb008e4c92998c49f05fa0502997c42908c94cb62f38602a6570f1417292c925f24b8e97187eca65314bc20d5325889e0fa298dc48522014c0e2cb9290803743ec00d930f2606)) (q (ReplayFast.packedGroup 6 0x3a8e75190f3080e438a3a3d23f0aca00dc41d920d07b114f603480870a7a0784101820b216e40bc86390d90b3e096c02e81c30f324aec05e808901ce400229ec0690036021c07381e1244214f40ff902f21be43642c8805f20764a4435f87e90ff611bc28e84bb21b914f60f085390e8e47f429e851d0d7e12ec4394747a16a1d1c8e6905905be48c229ec53d207640e229ec53d219a40ec86047478a7a0f1481690b51ffe060474e91cd011200c43f782df0e8e03ac0a1522d886a11b2910c069010e0784073801b247a48b49108539080214f486090ff201547f69289033205647f474e525188de1fdc3eb926124a243cc74e90c0a4a3491c85d853d25b1491e02e825b0b26070a920c7fb08dd48fe2b285b8a47b07fc86f840121b148b681c840120654886865840121a147f693e846ea3cf017412d81c3257a02fa8e6ce9d22074b8c83151018a5e1ba425d50ff84b602242cf8fa88a7340cc80280892176432c12d805d0a7202f407a92bb02861e6416f81c0a0cf110492d4ea388020fec87448738a7a40dc86790cd217d124e02f90cc84b321cc74e4159878a046c86890391d464434805906700be166c044803125221fa43f792bb017a02ec12c825f02ca04fc0758747030a26c4249816b0f0605643d0503b8b2216f441c883d24c21fec948846d00be10d47f78441088640c481d90fd8afe0fa287cc0310e7943be26a84dd08c143961cf83088a73432c81990bb20c240140c0825b00ba00c404480bd0eca4aec3cc81c103860b7c29c814301d61cf286dc57907d5416629e905b20464164866ce9d0b3e096c43946bd85be1af27d4c0bd257a070a43ed0f108024412439c7ef26be070a436c5a903b521ae87883fb21cd2156265885490cf4c9c0e3485f8a2a19fa42ec2df028121562678460909f167493c483789e21482240d1db09010eee03883ba83bb164c0ee4835809a4a62419c0531f5120c602b92fa905301949954827878a4b2240fc17f2479207637992509037143492948198af249aa381c6f30e0506660bf8198832f05fc0cb43d587860f521edc3c307b5071e0c081c6838306040e043f5878a0fd20e1c18103851c3e37a870e8e2b1bd438a47118dea1c42386c6f50e191f6637991fc8dff1bcc37f43f7878a0fda380c6f30e011c4e37a87128f131f643c4477f8fb21dfa3b9c7d90ee51f3641488268ee320a43b8429f8f9a0a7a3a3c7cd0e8d1d763e6875c8e87207c3a147ed903e1fb23fac8550fe91eee43387ba8f8f21cc3e347a190e61e823e4c87d0f911ef643e87bc8f6f213c3db4741909e1d0240bc84f10bd087642e821c8ff721743fd442790da109a39bc86b0e6d14fe41b853e902b20d429f4801906614fa3ffc8310a7d132640e84c88ffb206426447f3903613223e4c81509911f1e40b84c888f3200423c47c58ffa11e23dbc7ff08f1109e3f98426867b1f2419e47b58f8e0cf23d0c7c506790a7e3db829e8e831ed414f421d8f420872004c74100111cfe39f80088e6f1cdc00447438e8600223a3c747001142f6382857d25ad427602f9302a0c7019497c5035830e4aba803c189250906562b681949d3b01949494e9b8796491a428c3cb248103fe0aa80fe8cb31be432c4229831608a20edc18903b507660c481d8836b061c0da41b3830e06ca0d7c187035d06c60c381b083af06240eb43e787960f9a1f6c3cb07d917ce37d85f2855b063415641ad830e06b20bac15302e91c2e37b870a909b0dcc8e643e987960fa21f2c3cb07c91e7603892208daf01c436b4795879648b239dc50123cd14f602f80652055077e1a8834b0611006e0ef90ef0036017c91f449d804a153c0ed43bb8312050406681d686571d8c3ed40c18182009212ac2af0229093e127834304a90b1e2678464857b18f432641dd83d64a0200dc1df003643bc3ca82c703ba0fe41fe90f921ca4b3c88086c10939077687c90cd0f2a4c0400d90ef0b2214f488181dd217a07ac936886b107216e2138c5eb0c410776163879521b6077c00d86c1220201a435f8e9d1d3606240ff82f9065a0cac0eb81dd076a0eec15e85a904e114f686d82c70f2a1afc24f82fd0d6d0b1e3ca86bf003643bc2c883c503be4274426906301da436c87c82c707fa16cc87292cf22021b048819361217a060407280e7206a401c01892c10e86433440f879b26b10b1e866909d109a418c87c930121b603b43ca86bf003643bc2c883c503be3a7474d879d217a4c6c9b081ff0fce1fb4881886d103e1b0439d885122020efc967832f21ca0b1c01b935b21fe03940739035200e4b04130853d0c65213686687950d7e21341fc92f2909b427442690bd0f3a4c0487c479da1de006c0f58591078a4b743e6879d25f204ac1fa87ed103e20fc9ae484d8f2a436c35f81df03fe4d8487e91028f2b43e486d86ed0f291f962bf93248f2b4d8c00d90cd03d643bc3ca83f9260216441e284b9091e16dc41c886b0fca0fda3cad0cd26024d8c00d90ef0b220f140f5884c838b06042c883c5256220e443587950fca4bac0e251d7873e475a9b1c01b21de077c85e806b26c60fe41fe90e50082021c0ff90daa6b707fc0358189250a16a4139827726b54d961578116a6c742f400d90ef0b22436c98d87ed103e20fc87c801b260216d298dc1df26c2440c0ff806b0312006c8778591078a) (ReplayFast.packedGroup 6 0x1841fc85bf1d3a1fbc9af87e92576167c02f89b104b602fc0e3885d024a42824d8d0c71362433a801c43507d903ae74e87e70302017c1e2806901ce494c7ff816501124aa409f905b01d643e242ec85d017d16fe2df90ba9ffb11b480681f69ff315ac0448035046e028c90892628b7f006c0308ff9082a438c86583f90b7e1fae12d805d0fd53fe686583f921e6494484f92470fae20e491f86a28fd7022422087ea9a6714740be485d82ca21740e34d318b4215d432285dc91af483402f83c520be400c076808911ae1cf2692c43f24b51a8e35190f0974710a422849b18dda4bd246bc1f70062417a43ec7770a4d205e2b085b4900b15fc1f6479f810a0182351c41321c514ee8fe92468a534c5c948432b8caa1b2c9a94159907202e69308e9c80c3006c0ac852900c201ac05c90292066018c1958087004e010401d803d20623fbc81184410a7640e42d286a3258a40bc81e93610ade121481f83db25ce209a29dc06324610cae0ff902e8173006c0ac852900c201ac05c8203010e009c020803b0b4a076c12b832b007a14ec88086a38b4a080c87390dd26c24b0c832910b221212542428d248a77016c871900520c2436404492c1258602f487a8765090a15bc90683da8657426c84c8ff900be02242208121a4fe02f205cc06100d614a40ac801b0242016c1958087004e010401d803d017214ec40290e7220a164494887e7241a07dc804453ba1be400491890d68953434486492311ffd02e602d90f321c6401483083c303ee110404480ed0fb61f7c3b187370ec226c446b80a3024e02e414390ca8657006c0ac852900c2048402d81e103fe436404080e721ba437c2c8903b25221afc92041f7806a419a090c06b0242021c020803b21d904860ff909680c3048403090330a52006c0738fef065610d422092bd2061048603085af0a52056403a801b0d46205c1e2805f10fa424c96b80e71ffa02240fb879f0ee22e8c05d876525761fa494884a90a76048439e803102a12e8e044805f078a047409389b109521f9c3f4873d0ff600d45d190b890fb205c02f801b078a056429480610302167c74e87e70fd21fbc3fd935f10fa039c9298125023a071c12d80b51ffe1cf401a90c9174748b495e4b2d8ade0f6243ece9d0fd24aec02f909504b602f4044887381ce3fe240bc0612176432c12d81592136016c00d852901ce401404492c10fd702f43b187f708d91a8e0f0820b0d4642dc02f90cd218d1a8e10590d88b7f039c80240618a5205643519029205640e40308593205a07ac3f58b2d25ba04ac0bc92ff206e12ec3eb86bf0b7d1fae351902b0a5240e4816801b03d6164c04090331d3a1fa493087fb107211b491f85b9086a4ac481846a38a52056400d887301ce428402d92d724a24a0435190c11ffa42d42c8808925221fa495d87fb017602f42368127050e10d491e84431a622e8c02090c30c220fa2351c3c500b6060484f8e9d24a61f9c3f587ef024a0474093881726be071c12d80b521a23ffc39e926b004e43248e590d30d461afc25c90ce8d4734cc36a86a321a921ce29481590036428402d820f03c20204073887d10e612a43f492610ff620e486290c11ffa164493590b925c311b42dc8435256143168e6812524a521ce02d849510e64b8486090c50b221b6c948924189761fa428e9240a5c34734096925290fb43cc85d90cb200a164c43e52d7a5ae4b2496ecb2d024e290a96bcb2d02562c72964c51b1d470e840ba486b84b6070a294c86b220221ac00d8ea3008212d429483e690cf167c12d88668e7f1cfc05e52c1886a110487192bd808215e41f450f78c7a118a43ec08910f9427e2c9859f21e514a6294867e90fb096c7d4486b803621ac84f903690d721ac020806b010e080c43e509f803621ac0ac90dd10fa427c2bc820b00b6039c867900901124b0487b90bf2216167c12d8495017a4d041fb50f78af24b0402d90bb04b64af487b82e510cd4b062d186d90bc14af62c5859d0bc21b6487b52b18abe0fa2957d29125b616f2850d09300ba426c850909503d6433294cc6490bb51b362d186cd26994a4e15380fea503437c85b81eb218d49b629892628e7f4aec39f526b806a164483392e707e948c601a90670b224b82876cff92142426c84c859100be00d49709066a01b1fec3ef45bf907216f62df85310b791e7621680948a7b3a5c74c84e682b3006c034853d001a009c020803b02b249ac09f8165246249b43ce8fef2062110419586d7205d0cae8158e9d06561fa23cec05f24a64a043ce85a503b6095c05f8765257648343f492910a62166c876900d250b1104931528180be3ff485c923d011202ec93fc765257648343f4927da68e498a936c53d001a01a409f817924d949e62ba86450bbd49b625a90f0a4d7056429e8041003644044354159803614f4020803b1d46009c0ac90391fde40c422090670a731f7c195c7fb08d9056691880690a7a00340a182df027e059400d804100763a8c01e802708c6146c33f832b0f3a0be42d481db04ae436402f8159017e164495d87e925210cae29c925100be494c7fe90b921820224833832b0175494e02f8e9d0fd24aec05d80bf0112096c7ff5251a1e642ec0f590ca8a7314e459491cd247b3ff422090b8a463020429e5221a3fe48fa8fed27f247d416686b84412001))) (q (q (ReplayFast.packedGroup 6 0x400c2d484131fda014c0ed8013001646942028591221a443c93fc02d0ace20ba886cf971f2649fc8739021048e4432873c59108263fb420290e6a4ff06b40d882c30a8649ae114835c8be317c411452538ace163481b909aa4a300a4029807aa48b01648d25241a05e01ea91ec587009a0faa918c83f245b4b1c03d482f905e01ea87ac41324423fb2801d0f5236a104c7f69003244310348d75211886a498a8fed02f082601ec7f650d988263fb40a490d8a36f07e48bd510d84860d72801d0032349442607a90b8a00746dc87a91b50b1a40bc2098fed00b24a4493d87e9004e00b401787fb221e465c2c391af200611b2294c58d0a5143d62098fed234a419c8db91a522c240bc87a8767226543d68849197236e46942cb84131fda43d48178f971f2601bc886910f005a49ea886c04d2045442e02591caa21346dc8d2859708263fb4817802f24f5408e0fe9022a20f166492250f5a36e4154883926121ea46923acc07b08da1fec3ac5107a2f644042098fed00a640bc3aa807b214342848d2510587ae46ca861c41321863fb2880c4131fda009c016802b221e424487fc2070af643e616481b2a1eb428484e50f18aee1b742ed50ed8ae6498a875c573250943a62cb90e7805249ea871c2a12439437621585f2a1b70a8418550d982de42ca86bc04721b5435694481c2a177165c93d502fa05e42ec8da84131fda45840f481ef226645ec88786d70092433643390b2a1971fb494850c9a61246e2862d0672349430e20491aea183104c7f6814922f60b2484850bb88263fb40fa9160a1730b24088502f88263fb4817910f03de4582850c4131fda419e20191aea05f104c7f6917b205e44cc0f49160a05f07842098fed22c207d48da857b0dae06cc85982c910cf052484842478586091a209c0e7082607848bd81ff2266458410591b50b2608148879021006608cc40f92291076419c85047eb880216e2209d1af204246cc3f58867205e021c1fc8413082e46948cb91b50b220462817c7eb20424584020803f232e443c12782332175219e8b0805100d6019c8d2913321fe41523f5d161204246cc8bd87eb0082104c043805100d6019c8d2913320aa07ac04491b510ce1bbc9a547eba2c2408481790b3232e0f0c01a84412172039482a808900b6430403591a522660fec3f550c1a05e42cc8109161269e021c848803f01da443c0bf82330e6e1d7c05150b987f246940319032a05f40848d990b9268a465c81783f9082e46bc0e391b4a05f40848d990b9268a465c8b0830f007e443c127902f046646bc85dc44108aa2bda85cd17b22c20784102820b03fe443c8da91330ace164c84d9229107642868d785b90802469284fd26323fe16e284dc0330466497284cc48f07ed424e16f92bea0cf46cc2b28563232e4b3c8dc47fd900e1ff2830c5850365417e01f8086a0b30dec8f444938926458281fc06b010d40e62bd81b0a06f48a441d85b8a06301942cf9244a05f07c40f191b522661b5c8bd4247848e06b2814c5a12531408e2d2857b201b4c7c0ed81b323ae06c2805c587036540261a58250a00f161c0d84fef807e06b246bc517265d210601c9365032d14ee2c9853a88b7164c0f681c288ab1154267845a8ecf167c032825d04b11a8e30b864c8c67159442081f68b7f489421484cb08bd14d62c8840125221fa493087fb10724b82299c2790b52487a254c0f501824aa2090c27910d9046691081f6817f0e841854061817e018481b40eb82ca05f2030c0bf00c2104c81884172072006c1fc80e7038e3fba05fc0bf01d6080c03580e70b4a076c12b8061082a105c1fc801b0232017c87390090112110401a8120823303ac2df806081d702fc03083f90d46017c811936101ce03ac886900b0b36022494887e9257602f412b900708c503ae00d86a300be01841fc85912522498441c87e90ece1fec95d87e7204602fc03581ff01ce4034814841321da11bc28e84a9023203ac2da41198b22039c29985350aca18cc74a8e9311ae43ac9ad803d023140a602f83f90b224a443f492bb01ce433c8048089205202f48838257200d408e00d806107f21a8c8118413205e43a402f903d01ce402a81ec035088240ca81dc5210f8e208a819c46d0ff21fdc906926124f940be02f859125221fa43fd846d01ce4162816c57f2057113c1f65023a0464412814c05f213a09849a150238d46018402f80bf00d60fe42c892910fd24aec23185a9010a039c0ed8257017a0224800500585420b4a3cfc5ab03b51a8e03083f900361a8c3cf80e7038e401226ac4d509ba1192806c2f925da075a7ffc4db09ca1182319c2610c6526c62a5862090e7146c0ba485d8be2023c114479fa1e616fe20b90f0838f07dc2208538817f02fc815801b00c21e7c819902d07f216fc81c841520623a743f487fb08da11040e345bf87f207ac74e91cd24c20b7c41c85bd205e1afc98c41c781ce3fba05fc06107f2006c2df805f017e42fc20b8413218242e42c8856525221fa493087fb107211bc2da851d01d71afc25b40bf8b7e017c03083f91d3a1fbc9af859f01d6096c0e387e9257602fc09285bf00be01841fc8e9d0fde4d7c2cf80eb04b61fa495d80bd0112217443940eb8b7e01841fc80eb212a26c420a90c901ce3a743f3818100be0f149298fff011200d408e873c9363) (ReplayFast.packedGroup 6 0x11cc346848b10f61c42958c0a925614af60cd82d2a5630294012524583360832920c2a105ad135e26b8456a46715fc1f546c58d0e16bc36251dfa3be1bfa0e7c1cf060d48b628890b2a0cf13cc36190670dfd0eae1d591d10e0143ee1b690fb0dfd48863df8784a3fb16a40ec51f9a37e1c4a88bc1e5222d472e0e980c904f547263bf8808a3731d4443451b58d1a1c428d9c24b0b0206ca8d7c37309f617d438051a58336465c382824ca32f066c16a517b8cb60b5a8b0c06f004944ce30b80ad04a1443e068929ca21b0b343155105872e1c44880d1c102d943fe084815ea1f747e415b50f585b643661a8824ca19b025c0b150c989e6198437f50c58cc22132861c74d1101430634f8710a1670e44850c68f0e210ac61588240a123043c0b150678e9a21d2408c811110541562c281aea05f1ddc3b650218496088c3105003809206b27f6c11b0d0e0c2a7cac0a114c12cb60e4827a906715ec0d747ab8ae6426a209c03f0361091e2bb824684d301b48e441c5965a09a42098fed038a009c016802f221e465c2bd83ea838b07148d284131fda46bc20187ab248107168d284131fda46bc201826910660712596c269038a0fe48d28b2d10671d549308e9d10652cb61fc87ab205e104c7f6807b04d244048bd486780da210607a885a906744cc100917a90631e3484d47ab882649147f6426988263fb492291a508263fb43d5802b212209a4887917b0f6b0b2408a47ab88263fb48da84050b224b4c8fe47a38d7e16f2249c06f0a6509a62098fed236a4694202859104d10fce016878d24fd09be2c9805708b64bfc14c838d04de1eac3da43d78ace16e20e2c1c52349091e2d086490dba17720e2d003048e0484899859f2142104c7f681c5221e09a60168268838b104c7f690c5234a104c7f681c5212200ac8018247024244cc2cf8269a05e49ea0a3c16f028d098e2428b2c838b07148da804921fe45ea0e2d17b2006091c09091330b3e104c7f6902f038a0b2497e9090838b091c0e290b304c6424486c90b32006091c09091330b3e104c7f68057205e09a40d983f3257109a62098fed00561f74420426384c6061c123804901ea4ac40d981ad0a8e009494b808d04a107162098fed2006091c090913300ae40bc0a4909100920712131c4131fda400c12381212266015c817800b00da46948598263236a10148bd90c1038b06cc2af81c50d7e43ea131c24700da42cc005857b218206ca090c06f0241091e2098fed048e44cc433826303ca419c024910e84c709a42098fed20aa014c1319197005e01ec3aa87d7048e44cc1eb886b22c10f5e8bd826908263fb482a805304c6465c017807b0eae48a44338247226614c42c991b51f260954887426984c6430c8cb426390ce091c89984131fda41540298f95009620c483391b307ae46d4249910f005a40842b3802d0b26014c3ab875524521f5c40f81971066116c97f829906d2098c13483f10f4608fa249c2472266219c025906720aa161c1f591a507f2124a833c867048e44cc2098fed03ca07b4887917b21fe46d2418d067236a219c0258831239646e42b182472266104c7f681ed20aa00a402983eb0b0e443c8648757204143262098fed005248a412a483187f2091c89984131fda415483391b50b2607b492887550fae20c48b05067a20a219e8bd886721211e4e3c9819690cf219c8da9161048e44cc2098fed03da00ac82a8053248e1e6c9639021a44201ea433c4131fda00ac123913320aa014c433910f03ca46942cf916110d61e6c963906700f5219e8b082070af6400c2d084131fda00ac123913320aa014c0f491a52366167c37788310bc209de3cd83f92459091e2098fed04ee46d48bd86d72166219c13b91b522f645842098fed1f26443c0f782469f27012487f424784ee46d48bd82012202091c2098fed20aa014c7c98791258e01ec1fc85e30dde46ca7c9d003048e09dc8da917b1f2646e42b8910104ab09540cb4f97808a03a27c9c57704021b9493448418abe161c2c290c9232d09de88690030b5209dc1dc917a84ef104c7f6827721990ee603882f9263d09de87a910d08263fb48b081f520aa400c2d480531f2e3e4c1dc807101ea076c98f827704e60bfc1ae92b1221e00b42b3902100f61d5c9148841032e465c1579232a563012416792a0877343d42098fed20aa014c8b090b3077204548dc856308263fb40fa82af257e1d5c91492bd032e4ac295ec413257a3fb295fc4131fda01ec95ec02d2563430488743b987720b348bd43b9a0aa45848869285221e40841dc8116a043104c7f681f50086012c810919724fe102c3c892c724a14a16024858505a206ca1dcd10d200616a47cb8f93002a03dc0ed931f04ee09cc185835d059a0ee4370832ea21b44348d251b7808e0f9a886c4131fda10142c8905500a64b4c942424788263fb482a8053048e078488691a505ea46da94cc58307d94a160f084131fda01ec01691b6a4ff159c84d51b7a36e443a886d10d2005091e82a91612006091c886c64923690bc631e81da848f104c7f681f5200616a40298f971f2645ec17881d9263e09dc13991a5002a002c17a910f048e0d7415d82ad0a8a06ca178d17b08263fb40fa90030c7a0bc2873c7d10759091e2098fed00a60bd4887824721ce408217ac591080a49fa178c2f105ea)) (q (ReplayFast.packedGroup 6 0x15ec0d78553062e4cf257dc02710323854706840315f607840f481211bf12bee02c807b24f61d5c298859f245237e409081fd105f432c92e8df4903301642b081f5080a164441746e390321b8c2218f408dc7206427284d308ae1b8c0d2834506ae09447a0823700ea3dac5cf8afb08393dae2068f4895f7012c5d68a598216393a40cc4e509a6115c371823700ea06941a2835704a2054c40c8a5901d202cc57d8403173e10842978bad176213d4285935d072e2ee257dc05900ea05540ab8f6103ea0bd4202801b173e216c20e481980b2110c9c88f61009a07d417a801a8dc708dc95181a5004e0d141ab825109ca134c1a98afb031e05fc2b681ef21361e2c371845710320f1402c883107fe100c7938f6b00960b6c72982b316e2026c722c1030e6d206637185a10c92134c1a2870b03de15b484d8791245608dc013835704a23d547a286e909ca134c40c84591e4611141ed8bb50cc22eda371c1ef0ada426c3c78761046e009c72280a3000a20c41fc857725061b8c81452839e8a100c7ae4e4583de15b40138443272239141fc883100b23d02722c43510a12bee9518237034a0d141ab825109ca0554269815715f64a0c42d80490342081c22c939d16e20424722539d888a3c1a941c237068a0d5c12893a309ca134c22b864917653b66941807a95f74ea411b807525460d141ab82511db24e3c3248afa9db308dc0d2834506ae0944272815509a6055c42d80490af611649ce9385277207a475e8e3f1db211149ddc48517594ee69c88af6a73b08dc75c8f0703d24e729d4d3b903fa4ea29dcd3b925453fe62228ff8a773048403a80e8a76b0d4c270884b27694ede1a984e11bea3854700857b0b4a212c9db4849909248ac93153b78aba4ed69c28658a767039414053b19c420b6c24282b316e54ebe9d7804d008236ea9d7cdcb007e3a4a9d6c2f925714eae0aa815302923a3c73582f902794ea61008e8ea74f142c9ae53a5809638ea9d1c44300354e866f781491be54e7e1308290a73b111457b539982122dc29c6c5a503b54e2e02c938980f61da491f52a389ca136c22f50cba1964e2470c50cb846608dc75341a5868a0d5c12884e509a6069477c8dfd2196115c745823b2726110c77650cb9bfa3be41a2835704a213940aa84d302ae061c42d90cb004a116477281e1088a15ac01a8ee9254626ac93180850fc6370c3ae938ca5470ff41ff8ef50412370a865c15502ae4e620d2d0cb068a0d5c128938b09ca134c22b81a503c24a8c6fc81e303d637d481c8e14a54705540ab823727264e44221885b1d8a078c00d41a582aa055c0d2823727264e4422183cb10b63b147a080250036167c0328549032a0fa43c583f9254506960aa8157273a37d411a939327220f2c012855b0a9215442ab88c712360fa404281a4a73b3824706815502ae061c42d80251c0a4e441fd88dd13a626ac9cdc0850bae10729ccc1b1030e151c012539787120eb29c9c15502ae24244858024a7234e44221843f1c094e4670684451e4d4e3e9c781e303de36fa9c7ce8703d236ea865c34506ae09449c5815502ae3b448658025030e3a9c0f1938f1e663d342cf8e19030e3a9c11988c7006615249c883e907f249ec0428ddea72313942698456a71f0d141ab8251030e3a9c70c823309ca134c1e88459271e2422865c34506ae09449c58e1909ca134c1e584591e66432c9c88ea6a1973b447a6859f07963ccc01a8547036207848658f7d0412377c1ff927aa19707847688f4d00ca167c1e58f3307fa1594865859f107e1fac7b2538b89ca05542698157031200941e5854708b24e2c70c8f331e9a00d49c98ea7036207840fd81fd1bbe3df420593958b2249ea9c9c3cb1e664e46119890b271f11047b2538d80b201ea9c5c4d309ca0f2c22c938d271540de0f89037103d4e3626984e50796116411a890b271a381421f8e0ca71b0f2c9c6538b8a8e0f2c9c5823712164e3622284431e4d4e2e6fa81b103f238029c4c2351be94e1e0938168a70b0b2c0d75383814205820d2c5d70422061c01281a50ab94e06302860f0ab94dfe1e784a2a6fb13bc8f18700a6f7037c87b5379870a0b9c1d693778f7e1f4a2f7c6fb0bde139a9bac18b031209ea9b9c4f121fd4dc6098813700494dbe28486f509e21f1a9b6c22505014dae1e583cd08a14da633886790ab94d9e28490a1248614829b2c5070a123412850c39121414d8e9048520a6bb05b43c0c7810a414d6e8df91c3072e4bf40b6862d016611a2987c517261e11a28cdc39d0e653f968c48fe507fe466a7e2c3fb08123f129acc1c904fd131e0658462886f11cc2454283898e10dc244427f85060d2c13f521381a218f4140481d89da484c40e534b8c2611429a3c1c9268b077c13e53418ea21322995c68f191d4c9e3a78710a64b198c3328d2aa63718b40db839b04f94c5e2d581d8a61313bc3ec530388fa03fa980c06f03ad4b869708874a5fb0e5c2888712a5f70a6417352f986d2064415c52f5886202528bdc10122f508b611682b4a44702cc91152f38b0206ba976c1c904f91e9e3d383b302c5428628490a0a5d713dc40e50fb8cce43ea971c63d01a21192970c80709154b7621880c501294b5e3a188148c0f1844303855ca36b14348da52d387161c42961c87921894b061b686670dfd4afe408849a90f7) (q (ReplayFast.packedGroup 6 0x378c2f586470afe0f2c0aa81570c4a2e9448d845987be0092137c6470c45095602c83f4845f17ac94541a5834a3bd46fe8153045e0954774859104de370c020803f1dca3a2c1fe81e71dc23ad4776936103ee4eb478187db1ce24984031849507e909be0f981ed1d163b8475a80491c86054c9d6845884ab069477a822f04aa09bc6e1840d1dd909be0208ee5080e3bb212ac1a51dea08bc35d80271bfa0954020803f007a3b947458e431dda07dc3f187490212065a12ac1a51dea08bc35d826f004e3bc46e1855f00f6095477046bb8aca159c772804d1d1509563ab9229241a009c3c88f030db61aec77282550092390c1318eff0caa0b2c3404255804e3a2c12a804e8d77009c026804b1d16390c0cb82af05661aec77f4791a58e20fc2c785b88ddf069c125455f80b23ba2137c22f004e069477a8dfd000a0d5c1a2855f0a8215fc2c0857d1dca092c1378851009e3bd46e1840b1d161bbc3c882548ddf48ac37748519dfe3a2c772834506a600f472182db090a0acc0408b1684df3a2c0bf8ee507863bfc013834506a6054c0f081f303ce3b846e18eb5007a4d841dc8e4305b63c0c73884850566193c36080ed16e62a043cb809902461cdc42b423983c207cc77090f91d1508be77881a51dea36bc6fe815502ae21440128187031215247458eb50066159c2c981e7176e346c2dc883b107220fc91487d7258e49740cb8239045e49bc6e18ee921d249441374d1b8a920fe41f54c5f8a5e0efc0be4bb79dda37f47728afb880e0462428ceed034a3bd46fe83cb1dca07dc3ef87fb0882101c23641a59bfa13940aa84d302ae069457d802507963b947748eed08a611041fd89ab1de2105c4288dc295f73bc41a28357030e092c2ab81a5000a15d427284d315f6114c325862495f710441f546efa1d63bb20d2c6ef1b8606947728dfd1dda1024774885180b240f2377c1a51de2105c772803d1c8637f4776925f08823ba41fd810b1a351b8e2a5862887ef1d2429f41af80aa01ea0d2c0050aea0134020804b1d16370c0d28ef1082206bc32582f18dd2176a0d7ce431b86054c2c585a51d6a3ba402b81491ce206bc24792b905be418c3cd87ed07ed06be0aa8153027d06960f081e51dc23ad42d28ef108221bbc2f04005834a0bc40d78ee5009a01047458dc31de200140f081f303ca3bd47708eb50af2104437785a50bc100160d282f11df237f40d78ee51de20134745823b0082370c01381950f1e1e443b092c70dc63bd47768443081a028c002807a8dc7104427284d308ae214222cc1491ce106be1788dfd1df206941a2835704a2139426983d10ad6111422c86e304763a2c77880491c8600fc6e1802715f62edc93187db0fae377c0d785851dfe12140848c5e9bbf0124721803f1b86054c0f081491ce23b8495c81f905be3ad48318ee8976f102c77a8833040e3b8257dc03f1b862bec1ff8ee895f706840248e43007e370c1e1802724c61f6c57d89a7165201dc04c8e4495f70124721803f1b8605540a981491ce23b8495c813f062612b40be46e389a613941e8845905e237f477c8445034a0d141ab82510dc601247708afb1c860b2c9cc4afb9c864eec77f46e389a613941e8845905e237f477c84450ad606941a2835704a21b8c0278ee1022a0b345d6870b1dfe2edc3308bb50dda3bc2371ce8b004e00f4721810903321e44915810b07b50bc6178834506ae09440d28afb1e661b8c6ef803f007a397c86584d309ca116470c8f6508824b12371c2f1068a0d5c12881a515f63ccc70c8027001e004471d8ea700921b8c7be8f4d08162ece0fa93948dc73ccc71d8ea71cae2ecc3714e578af613941ab834d03c207a40d78ed11e2e16940ed93b5263e157418b85f302424cf2371cf331c763a9c2bd8e5f0dc61d5c3aa920d24c2098c7c78f4d1d3a3b440fe93851e2d38ee0f787ab0f2248ac5d990eb1ec92ece2048f6495f73864013804d0082432c7538ddf03de2bec5d980271e9a016403d84031ec92ece0f78757245249742af84e509a6115c1f24afb8082377c0268ea703de009c57d8757245249fc7be84111ee92bee1fc86e380f601647a642f1834a0d141ab825125461b8c1788bb309a6010401e84e508b22bec11b8e3b088a2eb40858e569c7701047954bb385e21b8c6eb482f8112028a178c34506ae09440d292a30dc62bec11b802709ca134c17884571ba6110c5d9882f275e372c71d8b9f1b9e10043248dda9c7715b42088ddb1b9e07c42c887eb245e0652417c237088615ac71d83f9105d38ee5cf83fb1b9d0bc657d84e509a6010422c82f1275e010401e8e4b046e4e440408af703e2020c7b58f2e85e3134c272804108b200f401f8237088a4b1471d8bb301022bdc0f18e3f0b520bc2962c10b17593dae01f803d273a16847b592c4a73b0d141a982db27313dae01e803f068a0d4c10582d327312bee0138db1008200fc01e8e05219637d457d8e150b423dac7088417258a082c7004f6b9bde37d4702834506a64ec257dc1f1103e1e449158d251c1920be29c92628dc71b8c70486e3254606940138afb103238542d08f6b105e100c706482f804e016403d8757241a48a49ce8df50ada20ba9cec02702aa055c42d8e050ad64e449314f6b9c2a06940078011068a0d5c128834d03c207a40f78df91bea4edc70081db263e) (ReplayFast.packedGroup 6 0x2cc2304a5984d616647d449158a2205b2464c56103da16e23d6c5b523fe07da3d5c4fb06e61c023c8d1c507591d6627284db08c2032c002466d8cda3ad40fa8ecc8cdb07a40f68ef48a67144491691c124a9116620190e886a7001412a80cb1b690bc612e87ad220d095605980e8838f05540158533217237ba0d2c0390ae61eac9029262823304842304005800a041627284db01ca1182002c1c71ba63d0402c8759034a383408c810509ca136c22f8461000a1d74762812108b207845d9801a800b071c6e981a50232041400283f905e24a0a0e3c005034a0464082857509ca0d5c0aa834509b6055c12a843506a61d6422f84610c8a4d24125885b038e116433684411e463af43aec1e9261919b67048df90b3e19b23acc15502ae14cc42d86ba8cdb49ec0f481ef1bf237d47008f930dae4e821a9c255086a069408c8105000a13941ab8155068a136c0ab8db10882372c42d824b1a35095600281a5023204142ba84e502aa136c269815704aa36c46e783531b76216c2298dcb006a0fec95185eb0c8a188423087051bce15bc93187db24c23a746df845983fa04821eac0d101d10d4e12a84e509b6117c1a28357031e092c0d28005023204142ba85eb0c8a16849a4862324be0d4c1ea84111bad0f562ed85df0dd60832178c57505e1095600281a5023204142ba825507f2100c94183d51ea20bc632282f087ab139426d862d08bd09560d2815502ae0954704805907aa07bc6fa885b0d7640cc70243d580b205540ab83d51bea216c35d8e0507e701ec3ab920d2642498a1eac059005a1d6212ac1a50232041400284e506ae0d14269802904aa063c0f783f304960f542298f23269243a479b43d587aa069412a81ef068a0d5c0c7824b08b21d749c9804b258a19b4727475d87960d141ab818f049606940028119020a15d40aa81570eba00940c485571206175c311866d03de00a476080570e0a20c42b88f548ebb0d141ab818f0496069402583df17422964336c1ef005201645d9445982aa055c4638af711922bd422c925e84ab0f540d28119020a0014272835702aa0d1426d84d309c2055c12a824b0a7a19b40f0938f0abe062436b884b1cd612ac7588495122a2ebc9d58025274a497a336c059005215d4874807b1d561d542f586452692498470c425587aa069408c810509ca0554269815710b6114c12a866d040e3c2a336c15702aa061c3368af711ba009402481a71c9e042458a466d83d2315c76042558052069408c8105000a016412a87ef0eba01ec0f081e909ca136c22f84611a6204843758eb884ab069408c810500b2055c0aa885b0052378c12a866d1d3a4a449368ebc8cdb3e4c02c815702aa216c36b903d0f22392a12acf930cda01640ab815510b61f8c3ae807b03d2095436b884b1c7639d44138f3c84ab05540a98e3f029239b47649331027e3b74247859b04a938ee02c90329bc701640ab815510b600a47838de30ff211b26f1d20d24f919b60fe82071d3a3ae21eac1a5000a0464082823307aa1d549308de309ca136c26984e10a7a3a3c02c866d04021b5c4258e6b104e3ac270cc62324be0d4c336ce9d1d0d0d4e1e585a102aa0d4c270815703124a2c01283df0cda176a6f1c22b09ca055426d84d302ae216c2298d1ba692117a1eac1a5023204141ea805900ae01547608e790dae3c2a1eac1a5046600a408c810500f607a41ea8ec11d2e315e78586d71f2639e40a48e4e87ab06940f4823302320414002815502ae0f1423687f724c24a442c5859707aa0f2c42d8e871d56346c74743d5834a08cc1158119020a001427284d308a64d2479b83d51d563c6c7c98e6287ab00a404c810b02060f543ed89c10e6d0416272815509a6055c0a98e151bb63d847a4802908060f1402c8e1918ae08cc750818710b6114c20e8f2f134e26ac04c80250092396c082875700f607a40a48ecd16e63c4a082d20d0e7a04141ea4c579c2a376c7b08f491c32100c272815509a6055c6f18ea1030e216c229841d173e26ac0128049034e396c0848c569bc7016420180291bc5386602c8403005205540ab84411e5e216c7508de383de2ece990883087e710245d983f29a3706241008d1a9bbf092c3134daf8a22441268dc57506a613842f58d310aba1b9436c8658976f01ec94491068cdb19b43688658976748148754b73a75a39fa35dc029005e38122afc1ef1d1d028e92c80a28a6700b40148df487e707bc3d541c787f2071c1ff8f491e8a0bc62d082f0838f0fe479785a10bb61ba47954119823205540ab81c710b60a5614a840b081a3c9a14acdd3080e372a0e3c119034a054c0e38db11b7608cc0f8927f0f1e375c3d88295074e14bc0be41c7881a10147a04119834a071c0fa855f034a071c08c81a5038e1aec0fa85af09ca136c26984e10a7a0fcc929805700a601547a88ec11c5e39e4090853305f2085a58bcf2305ea3a4a08cc02903ea16bc272815509a6055c42d8453083a0464428d3951e45046601481191e8216449c54119830e05540ab8441023226ac5948591004a06840248c570212393a3c8c1491ce9157e0aa81571c12157c2c8805910b6381436dc02f27111aee0148bb28abf37d470482f580b20bd20e3c55f1b9636c40e38dd283bb01940ee455f9b620694002835702aa0d140ab885b049636ec11981f124a6))))) (q (q (q (ReplayFast.packedGroup 6 0x6c248cc917123215723b8c7710fa9282e5058a0d0ab93b8606f92148be710bc2f94edd8546009276ac76f029d3b4626e845e885710ac21682289d9b011481c4bf7870e2fda764d1e107613b163b988689d8348841764bf7870a2fda75ec2a506b91aae35582da9d73211c3c74eb586ba47ac111855c9d630f3422f4e8f86f63a3a755c1a9049d3a9e03581d69d43087c1bd805323b2092a74bc09104513a4e0d3824e9d1f093415dc2bb06b93a2e811824e9d0f1d441d64e7f871205b273cc3a106b939d611185f29ce30dec0cd8db505b539b60d182168d570d4412945ed8bda0d72353c6a70d561572735c6350c72157205fc2a1017d398e0c782169cbf066c10b4e5b86f606a472bc21f049918de31b863b0ab920c60f7883094b30fec81e44678dea119a367c4010d9d232602e8a588987164c464428389860a0a727c36726f914a620085288c67100431947eb8b221faa29dc4070a75205e2c68816900b158c4024e4b8a1e4e1a722c36b21fd390e1bd919685eb07cc17a47c380da1f0a435c05d10d51f161e487c48f6f0f243db4479879211e214fc185053d1d060c28740843b060c10e4427878e109a70ac36f1c2938362888e0c9bfb0e446fe4e3f8a2a4cba58bc373162d38ee27e93569c5f00e48764e2589e64b02131c03704c5209e0f5924680c7018c4134df58a3637d2226c581089938862c188509c3b01348034e19809a40d270ac4f92705384e27c83ad23c24e0a708c4f106d6148490493729c1b0e5c3884e0986e613ec3bb91c702be45ec4264e0589e6042c1b9815e9c0307249554dfd8a1a43026fcc6a70d564e026fac3a301be05d26f9c5090a412ede1518bb69bdf033c23148378a0e20da6f3ce131c22139a6f1c1392591376e925816a85c346fc38782e107e1375e1a58dcf867e09326e5c50f024e05aa6e3c4290a02187c22b4dc3872247ba6dfc5211b77490c3884b2d873e2cb26dac3510682066c1264bb784fa0a040469160975f0dec86c82d497430dec191819b21b2465a5b9c36721912c5e27d8160962b05843bf88790e011d4e3a9816c889b011412481b48897112c22684e685df15f411742ed85de0cdc176445b80ae116a428c04b07d91aee0aa81570d7520162c786c10b751b3e032852883874d440e1466d9e8a3cac1fd8f5c86a715cc3674105815a1882029c10500a619b41a941dd80ca0772367c0390d9d1e6e073820c8eb300e42b9925c80a719b4029453d80324a52029c00500a62ebc29e92a28d9f498c902925c8cdb139426d855f81c6118229ec5a109ca136c2af80dd08c10fce0718004852b09e4230425981a209ea0eec59f04b1071e071846480a701d45d781c700a60fe43f2829500a6071c5d783f90fca3cbc2048f6080a708e402983f31d9a3d2429e859f03b914f602983f31d9a015c0e3853d1e5e00bc03a8239175e19b403d8ea10eae160462f8249036a483410a82c90596396c1318f848d77061c022802487e7014c0e3853d1e5e00bc11c8baf02ae3d2402c86bb1d42092402280b1086a0fca35dc0590a7a3cbc33680431cb615cc02c802f04722ebc0a9807b0eae1d54789920d2452498413181971f0a3dc4157857d0dce1a0432a8f89104e2dca336c53d1e5e15cc017823902ae01ec58a87570456483490880b08a7b2ebc2bf8047205511a62c985b880a7071c11c8baf00a6009c017802d005611a42278b171c96160412481b505923c1a234c157016209244028e9280a7014c2348f4080a719b411c853d0eae01ec02c805301c638ba29ec239175e139426d84d309c2055c90692290d9e1aec92d8435016208ac124881f08d214f2367d02d175d1aee11c88508cdb011402180470472054c336875700f6016402b80551d8239e49d68f0a8cdb08e458b9229241a08e42b283d908d2393c74b810d032d11a611c939483bb009c93d41c7847200147ff806f038e11a40ee8df91d8243a476a41dd847200147ff806f038e11a43ac806d0f361aec014802b1bfa38243368e1d1bde07742b18e010d9e38823cdc593000a014411c807b0eaa1f5c22d879b04ba49ec774479b9ef22e8478d4759800a014477a8e151d9a3e040148bb6838f00147ff806f08d2071c77a8f491c2a3b34014875c838f11a40028051001608e43ac879b258e071c03d475984723ffc2348759175e0014036806f1b6a164493d8029105219b26dac2391ffe1d645d7800500da01bc7608e79259a3d64414c5a70abd1d6606480048cdb38546f98df91c4a101441441c78052071c700455f8bd6191c321446988d210142018f6088d33d242068f4084732ebc0f0855f0eb211a462f80050cda01bc11c446988d23bd40f98e8a88d307d40f78ea084731d6427284db047211a23acc55f020a07841a98dc31bb6317c0f88dba8473157c0f0866d0b521d641dc823903ea07bc73f8ea10b02317c002800b03660b240a48e5a8473157c0f08e711dea07cc745858118be001400582390292390a3accf1303ea3b822afc1e10abe1d6462fc04518bd157e08281e11a3616942af8db11b8d157e0828d1b03c236d4745855f0b4a36c62ba8db09b6b16942ba81e103de3b846d8c6eb2615346e9c78eb51d1607946e147978e8a1e5a62fc581049206c262bc11305b52ece0738004975f3c5c7ba8ba182a6317a58ac57300721e363c6925c95ef) (ReplayFast.packedGroup 6 0x173c91654238b0218829e6c36b279a4f72a10c5f5049d507e08482b8a83b198463653d586d604249ea8e44a83719946bc53e987360ddc9f451c5872e4712a0cc2a906110b1e26582c6a7470e2c9d1541788fe19629bcc29926f150561d180df26e9504e8e191bf1eb150461b0940484cb0a64132540fa7ba47d4712540da1a23912a05c1870312083a9fac33b052e4fd29e6c10f279950260ce80af049d501e2a08642a53704ac94d42658dea1a3c132540587160eb2a01c7cf237e46d2a00c3850716333a142c62d05090ade0878665056d4ffe280861326ad4ff608a906ca7f7176410a5345873e072418c93fb0f0e220c70692fd0d0e18b49a253fb86320e5c288891502d602cc08d93f9965a0d44700533d8c7a4d6213ad33d0ef1024613a8090a7ef1dd43bc83f10f7608b29fac309036e09b29f0d3e127bd4a6e1c8869f253637f29f9c109056d3e261a18f88a7db092c2c093eca7e3074c13d42ff85fe09ea9f7c2a706b94fb601f81b2a7d7470c8df8f6b06a23d629f4c21f23e621fc3c18f58a7cf402c12753e58af6093a9f1c5f508a94f863bf887923c94f7e27d8e44a7bb0dac27a810f02bd43ee27d810f21f547ce1b984fb0eee471c8f94f59872e3d629edc7751c894f667128bbaa3e72c5c8f98700a7af1ddc0af500b809a402a9eac7790f760ad29e9c5770cf94f4610c83f0a79f099c1f853cda4020ada9e5c84d09f64f2643b83b31c891c0e27d83730e062c5a9e3c251049a011483053c583e207bc7e553c3808a010c16952c9a5921f3a9e0c5d7042d4efe1be8ee50e154ef692b9398a7770df4008936927730b5c02482d4a76f00f410653b58a220e5c0b54915872e24529d8c04108a91dc63b8814ea38b0eb48e29034a75f18f499753ad8c023562803c517200d4ea606f93a8a75718b4059827ea75318f413f53a58afa188a998cc97266234329d1cf750e254bd611292f4a743062c0c4827ca73b44fc863823b201d488691082e6a2034bf41cb8511220107ce0f98fb6a7330b4c99081b0a72b073413f53058df64c129c9c63f0c8215729c8c0f505ad4e268df925b0dea0e3c8e191bf122a4e2405983f104320a029c7c135025e00929c5c2d50092495a9c4c3910a223834171816a9d7b1be475e5387850209ec2f8c5a9263d024604885f0a70b197439c53838476431a9bec74f26a30d8c1d753498f0a4cf63b7814c939b27344e78024a66333cc67e850d0d3e37f4239812b257d10ae21584569ed714441cb91c3237e3daa990c2d30b0a0b5a987c68709554c362178464839f0e840e74e79854239e2985d1c31c953b9616a85811dc903e616a82d7009203e408952d78a02184c38552cba36a220c3c38dcaa59346fc7064f1b9e3608fa962c38b075d06f60df81bd25ad09961c691bf0f7a09941f852c38a3205d2960c3af23c242d28e8d1d11099123627a848ca56710fc717448d82161232955c10b23814a8e33b866f1cd54a2628d932ea4d70e341ca8cce847b3c6c11e47038efe1c0a88bc393072a2b9a049c4e3012610bc93550d1a3c20eb26edc4730a1e376a817d02f02a142d627a92889f473e8c86891171f813e8e7d181ed03e642d294ac4f506ca4a26085815e85830d44160824ca5071a3c3614fad83ae4442747c6f706f63a3c12684d305961c2a7d1cfa303ce3eb293fc10b086d49f608d8df4a1d70dec0d390eaa4df16a4321526d8b4a17727b8c511072e0a84184924b0d0e046c7b8525f83ea07a4890525b8c5a4bf276aced50f09474e1b991d28d4b11ec352866f1dd1496630385f38be61572929c3970a224acc97e525187fa3f62860c39721813d461b98f50a4970a841835247a38640d258ac37309f62c52381c8790e0548be3248462a45b17142ae5223a38e2132908c51708bd482e3bb8b16a40b0d441254f7d8a2e3df28f7c11305a547663168462a3830dcc8e9877f258504b628783971bfa04b49595197a39210da8bdc39523690afe15f835ca2c321dc1d98e04a20b06e47d750ff80d2050a876c7bf05d943ae01d824aa1d31a1c38a50c1843e09ec8fb80b30c5a430448a50d983522eba865c06b263d43068e092fc839f04d40e750b9843e3e22833c3a323a9396e3088e5a9f130e8c7c4503d823605d2175c12505d540d62889254a05b13dc2218700a05701c49875007a1de128a7f6c38507593ea615180f505a53e3e1b386fe9f1318f490c4f798c5a3de26dac6151b690996132870e9f0b066c12741a38cee068c16c4f818c2e093a7beced109451c1e38391db26d13de6059932e9eeb3a1c4424bb786920d445db4f71a56638327b5ce0d1fda05aa7b2c51b0c7a037c9974f61831a3b727acd2fd244624527aac44522c93d468e3877709f62c5c38080970bea416226bc4cb09ad3d3637d822306b93d261bd81a90cee0b527a2c62d0166235a06dc62d0c99030606d80c09e8317540cd820e9e7b13ec3804f37852e0fc2132c33b04ca0ba206ec0dd25953cbe0aa82a323a9036627d83731e5e057a069c0d901a53cce33090669e5f47d44264f1b8f4a1dea3cbc64f0d821e5a78bc67b05a93c4e03881da9e1719ec16b4f07a416180a781c3890f22372a77fc4850e8d3be62f5824c9deb0dec1a882bf04953bc625884a69ddb0d441a182d481a7034c0124ee9854a19623cbc79704c53b9616a82d70092)) (q (ReplayFast.packedGroup 6 0x471c1f485c50b9e290410681a11f42156444986b3246e4c2a7d0d4cd09e214844118777016617cca298e970aa63c2c359810103be4c2ca5b945c948307f490f82a106ba0b5416986cd297d0fa60598375271a1f0c9258a4125aa15e470e83e900963eac85347c38f8603d400682a327312906278924b25aa1adc5f7930b293629047d08409223544c6898915d222942fe1b886fe947314742318a3928d6192c38f8725217d4b5627891bba9ba520c51f839726b942fe25e84b7083a484421492d49473118c06880cf0166147432686e9299e1cbc1be90bf099e12f425b94b50bae170c2e68517242219c475891bb09ca17cc2ae8093070653940718a38a9cb13b427589c29473061c9d38a39273a2242a67c46301c60dd432686e908c6032c068851d000a0edc25e84b70b86173428b92111d62533aa71c17d0a364cbc23294e1886202c2a6fc36f02c149661be94970c6a18e492c54dd8a12142c52654db947e148492192fca9b300640ed8fcb162e23baa6bc3cd08c149669b49258a9530dbca5440138026002c058449d83121272a6ace151701534e8688160a9a348bc30a864ca99f17cc0494fbd9f7a079488950d78a2e168c76850bf8852184c85f850126ae193486b84290c9a10442678450a237446c0f48fc2a99b1424285850715bd532e8a48fbd07fe453aa64d355096d0f7631a86391d7a12f478b83dca98f136423054c5897a107441a8e219c420b4a195c2a106160cac16b54c3a3ea4baaa60c3891b9552fe1a581df21b601c495454bd8eee2c5c04b837b04a20d4470451bd9c122c5c1a891bca977142c9b154b987122192a56c4d909c61192a44c51709454a8e1bd94972546496296ac57f106a0fb496a94888be706342f954959d7a39aa2f9c351054a17ca92cc37b292e2ebc16b81a9295945368a683ff22a13f267e4913aa25f15741119258982330447e994951fcd3ed68978fe703d63ed27e0d38f10e53ee67e08fb907fa3eeaa5bc36f02bd52d61be870a9b7736ec29151f9a3f22082a59c43108c152c61a4833f05a952be8fe81db074204d443954ad854a39aa383c37d0e0e1c2a7d9c1e303de3ecaa4bc187292d0f7620e83cb07ba1572524cfa305763bdc6e281ed1d6d28fe5248a3f26ce2932a51d4a31dc52fbe2788bef28a22ae45489367157952ae26c84e308bd52a61b98b9aa94f061c0c5824aa94b3eac89d4e7982a639e2709c36f1c25528e6e481f51e29528636f82d6a93f0f3c2ac854f0d6a1282a30ce0910453f2e7e59460a93b1424291549b948244ac0f48fe2982330448c983ff233952667f190b102924212a4bc18b049952561fe8fda98231014205917e981f13b42758ce297df303c5f7936718214b161b392c4a92716043145471a47a11527f5c5f500a53fa6980879f21b53b4676884aa9f43129c7f48fa11fd63f6c24a9470a9231e541f28e9b0b060b627e4cfc903ea45ca96ac57d25aa18a2a47c5770af60b52897c1e903ea44baa46c11b0945522e191831f0e5d522602582d8a90f481c37f548586fa4b5c41a82d49b7f14246df8521072a0e444118e0917f9520e587945114995206285935d071e0e4c5ff42c186f60b02a3fc3bf0e5d51f6007801128f70df49b4870a899f132c267525f8a1236fa7e5d25f1f9607ac7d74fcba4be3f2a85fc50108a13eae85f8fb503c63eaa85fc1ef03d242fa985c50b274e14841cb838f10424c2c663547987260b0aa3bc1870312084aa34c18728d151d69e180b0a8e7385452a547194ba2b743008ac08f0302ac01244138b02104a371c5410dc505a6285878102d151be1bd82d69d6b0dec75a51719eaa45c2a36c77702c12e666758e15173151ae067817ca8d306241065333a332469c2028fe29c43388416a50f586f643d276ed33308bd09161bd8245034e3b72a33c57f07c9519615182da94734e9c51c42c38a161e040b542bb85860aeaa31c5830cf551868888fb703da44f2a2fc021001e044aa2eca6314b64aac532545b80da01bc925545989de3e3aa2bc4ef09da33b2a2ad1c324a9514e8f58edd9dba0d72898c26104b644c28aec26b22b9477e2a685410cf53c5e0c3818d1e2d133e267845ea2970d9c8ef4f178ab6152478b4a41a2a63efc204914a947328e45208a6d050e2952a28c393274d513e28581689127229c44992eb117d513627784ed09d6353251dc39326b928e6a26944f14760a2451c544f85160a34527544d8a160e249ae544b85ae195478550a7a14e3efc0a4906ea8931f342925447851244ea785d3211e153d668df91c3043e0e7c7ac54459c2a47849a8544387160e2457353f7821e4fdc9ee5349824e0e4c9a454418726372aa1fc1b7218147b68f691e4a87b3874979924f08a950d60ea864104fd50861cb81252869417608a905c9e7b0dcc3bb91c7162e3cf404b9420a8770424a1cc12726934d246e553cd8cca4f32a1bc10b029950d69109034a867072412c51fb8aea47eaa0ec5850cf9506ea0e941b19055076331941c83470c8c0d1509186d613d484850c3a1861b1a9f5c39f27d550c65a7819117914f669ec8bcca85f04e46fa542d8b321674387542b821a10da175d0350d1e1e143df82eaa8530e3c1cb8cce85d70a6417552cb872e4b2aa13d1fb0bd6501a9d6cd9d275a2f22764cec91c894dde7f6937705d950961bf835ca45b) (q (ReplayFast.packedGroup 6 0x1c1e1918f408d470e8c770453b83d614ea254c365295111961b5937286af035c97a42ab8556505a1a2c35700a617d41a2825087bb00b400d42e187220b82163c51708c10af6288935a8453143443d40b186f64692048c3fb2065023e03684a880e70194427401380261474039808f06f602c405480a501220c5c3978615292e038c0be851b0742535c7e040918a3a01cc05880e3002601cc047851d0162025c0be90b902a6146c15e84630c5a192432386390c6a08a438b832309e247f451c8091058e2c9a114c37b292e054c28d872f253e08a215ec37b0dda1cbc94f94d10c2a18e431a9497045321543834093a7ae1f42047c093019e0b44009808f0dd61bb418b83230e2e147403980b1012e0af4326862d23fa08a2195c39117d90b1e2f6824484531f0c048cfb522b23efc0f69114811f024c067851b0a3a01cc05880130e5e4a7c1be8091074239e4439808f05f24ea4114885d2619024628e80730e5e024c067851b0162004c19680910c92192c2e28465058e538c217947c8123024c067809105a3191c231409180e614743978093019e02c432686390c6a0242122c36529a5024e28e817d00e70efc009c0930c8e004c28e80730e3e02c40548245003200540899258848b004c04986490c7a397c31c81db1f9601cc28e871f016202b427880a501521c5c1bd8647292e18d4316889311e62d149b48f61290a53148b79167087e45d2039c0130126191c28e807301621cbc05482450032005408992a2848b004c039851d016213c404b80930c92397c31c863d03b63f2c323863d0c5a28e45938b5d161e0d9ca5e838721cd01ce00980930c92397c1bd8647292e18d431c863d0c5a1474392817705a202b405484f1048a032c1db832b1f9653740398521246e20844118687237e52f43868b5c865700543248e5f0c7218f41bd8f1323fa0f74803811306550f76150837b298909160bb862d1cbe076c7e594dd09e20294054809706f60edc29088230eee53649588f6100e648dc925824502661aca168c1771cbe0deca4b862d01d2093c12880b3019604841db81a703523f2c278835106f6290496a855d048a4a5a049c0130126147438f94d101c602c2049c0930a3a02c40b4c0e308c502c6a3580e88127004c23180b10c96024c0718f848127118c0718725002602c432584f106f609441a883b7049e118c06580d1271a02cc0bb83dd01260f340118eb12422141409f85212496208498591bf1176227485988c4812702c42e184f10026069c1bd864b292e024c23180c50196034405981770e4a00948978169048b48dc9258655272105a623f837b02d20b5c77481010d0e36fca408af315e2470456b416988fe0b4407f811b02d209145798af1099f4aac56b43dd89e24e3404985e10b460c2404985e123762fbc1ee81692616046c86b43dd80f20914550910514f109162848521104652f45779367153d02c623184f101c6004c32685f500a618443518e5f018a032c06880b302ee0deca5383b701620f747e594dd048a233451d888e848b004c7e583b70c9a17d40298e5f0e4a00940bb837b295609147d4924b25a90f761bd81db093a3fa4a55854f048a3ea2058c0131cbe05dc392837b0a3a069c12583511dda531490791df03b6077c26740938aee4362009c0130e3e1474a3580130e3e024c31a86390c8e1474074809190aa51f41ee40138126192400982151cda02c404880cf0a3a05f424980cb019e02cc31a863d0c5a0dd41cc80e3000a3af494584f1148329044a09451118929063028397072a225a058c09301d2004c3248217034239b4a3b851d01620f7251fd46d104528e628486050a420e2c1ca88232416302a058c63d10ba191c1ba83b7147202c442a867f26d6136ca4a4a39803e055ca4a40138a3a004ca3580930a3a004c074863d012e18e4324862d02fa52bc7e587c389e21f0c449c60507160e5458147c3964e2bf45ae8b0f162e0a248f092348c0b14248fc852087bb05f428d867f29c21182009c1770e4a0dd4049863d0c9214741db80130c0a02cc065809101c6048400284211f960f74a6282a125a9181600987250126192428e80e9084210740238605299202c2302c43108c2145c25b4013876e05dc3928375012618f43248013016604847e584f129ba520c8dd852105423dc44118e09149501cea6e8a3f29b6148459194551041004e049863d01d221741db817706ea191c42a8013014e02ac33f936b09b2136c28b835d28a60a848fe814100e5004e049863d01d205dc39286390c9218b428e84f10026076c7e594dd0a4220848df84bd2922304452192fd166d17ce28b8edc8bdb0e2c1c3838517fd0fa628d80cf265d024e23180cf1a6652ac1f485f500a6192c23180c5019603440bb87250e3e0dd451c80e3076e47ac04986050b7e3a5c1e58ebd28a64e04025804d23be0b62049d4ab0bea014c05984f10bda08542f98fcb0a2e117c8dd82a1012517ce10a80b31f921f0c92591ba8bdb1b8c2fa805303b6487c73682a10bda18a2267d4a525a90fa623184cf07d21736071935687d319341ba8a3907d2175c2e185cd08360f2c70e85f31c410fa623180e308c6032c068817706ea28e400283b707d2145c7be845f21c6024a1f4c71f09e252ac1db837508c6032c002864d018a034405981770e4a28e4a6685211046) (ReplayFast.packedGroup 6 0x16ac74e8ebe8b331bb42cc45c98df216ac17d86b48b772cd45958667162514a602490f888df1bb478a44698df21bdc33d444f8b8e1572102c3f9040a113c3ca846908de100c1ff8f2888df37541fd8dcc88d308141fc844f0f2a374479284091e85113e1fc923d05fb019427184d108a6317c22842dda4e616ec6ea4205840a019c8ae420587f2019482f41fd9e5a3d1c1fd8f5e83bb01941ac8347035a06cc2c08250835f1afc3608f0908d23cea08bcf151e123c7c77f8e4881eb00bc692406581ea01940fc8f0c81eb01940fc82051b9201940fe80f503f23c5207ac06501ea42cc2d584050b2201640fc81e11e42172495740f5880a164402c806503f2078436d8f0880cb0784237806505ba3afc76181171076483407a41178aca1fac76340f580ca11bc1028dc105ba3afc20581dd03c23b2c05c8edb107e4b1c01782631c820124164811701ea06bc73742dd80ca3b0c026820500ca37040ee846f040e078402c806d084214d4763406d9d8e02e476d8563080a0164859804d0a521fac76b8839107e169c93092c71dbe018c03d8e6f00564424720406580da08140ee80650dda3762032c46f040a01b40ee81e10b26371422788390fae209c6db82fd24c20b746f592cd1b7237440329099212516de1fe826285fb418c6e842dd8b6e0b7c17e82dd1b7116de37c91f11ba240c46f2444f840a0774036846f0b26078422786bf08d237a42b185b924e63752234c6f90dee1e62227c06d040a0774237859303c216dc2b18de901723762036c46f00da113c202805725a1113e03687d7107211bc2c981dd03c21be437b86e708d2161c22786830ac63dea234c4c308d11b9e03687d7107211bc2c981dd03c202e437386828ebb3d5c3608f5a8dcf158c7ab46839e8610342dc446990d611a4206840b1e5101b6237806d081a16ee2028f4281731be437b82cb0dce5072036c1dd098607840ee846f00da16ec341883f258e1d74036883901723c923aec02f1e811a0e43581e108d116ee2c9805725fe0b7c37c8ee70aca130c780875d0b76201435f8f050d6a1a0c775475d805e48c2261c6f90dee130a036c46f03ba0784036814689870b2c370941c828f051c85980571dd61a0c2618f008d07158c4028f050b4e3bf42948eee8987161c37c86f7089f0b2c341414780ae20e493092d91dd501b602b846f0b26077410381e1220e051c03682cb05923e647328563005611362dc87691e8101b602b9107104e38dc2c992ff05be1d747cd8f530f463b8470f844d1f1a130c41c92611dba04ac741806d089d1e8e3aa92c724c220fc76e85bd091e1afc35b475da1661a1c2d6444f80ae11340468f8d10b6130c07a883f1cca4b1c422414788de209c85981e10b26015c97f81dd0df21bdc2d3875d25de3b840a38841098620142278853089a1e8c71148538df21bdc7c887a38f465072227c5870df61bdc165819b1f22388c2278628908311bc0f081dd00ae214c3ae414780ae3b8416f8e391c4e01ec0158e69059211340e284c31072498476e848f0256051c742475da166169c41386f90dee38c47ad92cd1cf61d74963883f100a16f47ab86bf0f330b2ca0e475d80da015c770807b1c1600ac04688411ca116661df929e88df43648ac81dd040e08146ee8ecf00ae3bdc0f086f91ec645742378f831e9647343ae82df005e00a401591f11e62385c72e8f8b011a0b944338e8088df1bdc2cc825d220e4cec3cc83a70ff611bc8bac51d0e5d457627194c6a1b3077410382051bba43648ae8f30a2b307741039158a2bb10247b151598dda3dca0a3c06d01ea051a882c6f90d661ad424782df2207440c76e4f1d805200ac6f845c98dee1afc36091df1e3d07760ee8f092166456478a85c90b8a441478841dd840a08541028dc91e1a0ffc75d81e11dc607742d08f1c83bb3b8c75d81e103ba3c763b38f1c83bb078432486fb0c86095c0ee5159840a16bc10a514d888a498a739c2e51ce5441637b852f0e55438e79684071ebd40ce78683fd1e110816102903307f248f486ed0dd0802101c79250dd9e860ff479450d987f248f2102c209040a3c52819c20504123c5407281fb040a40cc77187d71d76209c7155033840a3b8c41c820503f608240f090331e2942ce37d86f9030e0f2c2c3855ca06740cc8598f0d1e1215943f58f0ea1af16442c98ec2a1671bec37c81870796161c2ae85a71e223c8496788051e3d40ce7868f1d0ece3aea435c5650ac63cea416c59f03c621ac4168758838701740f5825b03853fa62d085a904213f261fd843f0ad64a4400092629f83168432485de8387164c0e142ff86a20bfa7dfcdf3249a3fb27dac10b04ea42d254fc38b09de2a7a7d5c37723e53ea608591d31f43482441b4f7590d620bc3b087989ee30b7c3eb90629dc300a47704f4180ae3b860f4807a9dbb167c9474849888a00d442493109d2f0e2c286932725893a1e7ba92d29cdb50c463f4e2181ce11526ddc5091b7536fe092838f05851aae1bd819b0d552fbe4118777238e2c5c3d5809727c52ede8e9930702d52c8e72293071b952bf614c929a953f0d9c521cdf314833a1c4154a3b854a4e4c5db4a398cea52d2479c3ad28921f52466c5c50c99227630490dc91270e5c8da488f86c20eb243dc5070a412176712866725c1213e1ca925e8f8745342058405228d)))) (q (q (ReplayFast.packedGroup 6 0x138c26c83ba80071bec27184d92956000c2d086490777190c048c0d108c1000e05c8065000610fc22080911efe317c70b4091a95602e400184410b71000ea5580b905fa08140328003035e02448ae8ef70166347c20e80e11c2e11bc2274091a95602e4102915d1ffa1582001d4ab00ca0eec0018c5f1c2e0fbc2b08dec80070eeca5580b90092081403285bb1efe3bdc70b80031c6a048476781e901c23772001c56b00be11b404887f90fee000c3f0920d24c21d8c7e480bd0a6e0a1c30145bba9560eec2dcc4e309b211842b0c04900ca04842b085b91d6e07d40708dc08b7301240f681eb01c237122b0cdff03d637ea1f7c4e309b22bda1ddd4ab0172012423485610776081403286f91df63bdc714856b0dce0fbc09087db0d7e3adc93081ed1dba3714771848f24924d4c93b456188d202e41dd94ab05fa0814032844f1ffa11be35f809706b20d1c12886f91efe38d42b586e7046e04843ed8bb91d9e498476e848f0d1a4d4c7c5444f812e0d641a3825107de3dfc11b8bb5173e11bc20c43ef8b2215943d643bb80be29620d8c4e309b204620d7c6fb0dee508a08bc2af0f2d02e617e86fb0dee02e4798857b022e210479a4117a95645742fa80b91e6215ec03286fb06b21be41a381870b42157400881b104a201940908ebf00923b9c0f480e11b9902e602482050b2202e471685610fda20fc773820500ca07d40f58f091b9a3afc924806b109621ac79f81af0b6902e62c88049040a019477381f503d63c246e68ebf00ce4924425886b1e7e06bc2da883924c20fbc031848f1cee0be41dd4049840a019405c81171c9a4a142278f310b2221ac0248e070b7220e4930856101c638b22b0c05f25b1012604b80b9022e393402481dd05923c2208bc0b905fa1bec37b81171e6a160431084698c8e52aa08bc0b905fa081403286fb0df21bdc0c385f5089e3cc42c885610b7220e408b88d9166a2ca4598860115ea193423486db25163cfc3198ebe88d3081403286f70b0a06a42dd8f3a822f02e42278f310ac2164410285b910721f5c08086f90832107423485410b0a1a6479f81171d7e441483184b10d79045e0809361022d1a6605c844f1e6215842c882050b7220e417e806509c6136437b86332956046475f4469889e107401f841901723cc42b08591040a16e441c926105fa019437d86f9068e1bdc1aa81b308d23cfc0d780631cee52ac3198ebf251616a447583b9294118ce93087d7078a06048318edd0d321a7c39c8b5d0bee2d12234c0b9089e3cc42b08f290df61be40c384690aba16ac2d38ebf0d9e3ce2234c44f083202e479885610b2208142dc883905fa0f1403286f90dee23bc44388dd0bee1ce436988eb0cba19ec79d444f8172081403286fb0df2061c2bd8633089e11a479f85a311d21572319c6fb0df223642ae85c38b4252aa234c57b00ca1bec37c81870452019410280b90af6113c35f8b5b24da1a3c34691031d7d113e32494aa845308a4474844f16ad08a62e985c311d6157205cc2fd040a019437d86f9030e11a4319857b017210fc59488dd0aba170c59f40b98c6615ec05c820500ca061c11486f90dee19ec3728f0e84531bec37c8f6d04521214470855d0b862d22319c469017200dc17e820500ca18cc2c287470b221da477f8f6c8ed334948ff88448e8f3d8c7c3843f090a2ce2319c46905fa01943b486330e8e3d8a319c76908d20bf403286330e8f10fc59f46338b221da405c820500ca1be437b8b310e8e106424286328ed311a42b580b9006e081437c86f70f3216442dc8747107612149068d250ed11e66234856b017200dc17e820500ca1be40c38f63087e2ca446e9263083a1f7c01f8847036208ac9968e6b1f0511a605c82fd040a1bec37c86f708d23d9c2c086210c963d8c2c88747090a1da67af863390ce3db2234c2fd040a01940c387690f32161423486bf0c661bec37c86f71eee3dcc31085c10ba623642ae463380ca138c26c84d109be18cc7bb8c5f1bcd1e6605c8769040a01943cc85af08322cac2428f7a8f3302e43b482fd040a01945a087b5090a2cac470841b08322d0c3cc476981720bf41028065163e2cec5a087b50ade121459588e116863dfc3cc87689687019437d86f90dee061c62f85811c2e15742e1862096830194220810b16712cee2c88afb01722c7c2c882051dfe1ed258fc6f90dee1614433c6df0cf5214e94594aa908b164491f47b580ca3e4462f8e228ed30814032876918be378402c802f1db24c52114c6f716562cd43308f5f0dd22cca05cc22901721ed478746e7806a4532114c0b90dce08a2420c6210c8a52aa3ccc57b040a019437d86f9030e3bec3cc855d0b4a168476987fd8ece3e323ccc8d9082e3dda3b4c57b040a1bec37b8db31c3600bc31086452176387a373c441087e1ed4701806518be3c62114c0b905fa019459c87b5017208a417e80650dee2d0c1028b290dce19845a084b109662cec7d48b3c8dcf02e403292851e3d171e23987fd086d08a603282fd0dee2d0c2798b4511ba081459486fb0df213641a7835509be061c20c857b1f2615742d285c70b460c245a084a1163e198459d8391045102e617e80651caa1b9c7248b391cb2019437b8b430172399c33086ed16811b9e032843f0882398462f8df088d3161423446dba4c21bec37c88d90aba) (ReplayFast.packedGroup 6 0x13ec290444f86e60fbe3bb91c7037740b458b4009837626dc00483ef0a490026004837307961ddc8e38b170f56025c81685f508aa26aa004c1bb136e00241e683cf0f06208c41b89b30a2e5224230811b0166033ca2788a4889b110421f8b1487b747d43d543bb8eee471c8e98485109906ee4d7837302f605e44bb88a50712434470240f18cb6040406c40099372002424780f10e4612e2078c009091e0eec4d5844d09f61bcc4db852110461ddc8e391d3162e385442687ab020200c404b843d0136241c2fa84450bf617dc3e3847308ee11d432d88890782008c00c80110796007c25d8e450d7e252433586ab20b2215c46c849d010e1ce40dd873680130eec4d5844d111213ec37983c10046006400883cb003e26cc1ed89b70a42208c3bb91c723a62c5c70a884d0f5604040188097087a026c483865b0bea11142fd85f70f8e120c32880f10f6e20040048e4512921aac82c88d9093a021c0ddc07703763ec2226c3cd0a0a113c4d983db136e142c226444f8a0a0f34287844d914a1046067846087b712bc4d792ab13790eee1ed83ba87df208c3bb91d3021626ba1edc50505fa13f44db850b114a033c33f43bb89f60f2c17e84fd136e2fbc290435ba16a26ba17ec3cd07964dac22985f505e3025c58a4229a23644d2102c48507b507de073901d003608cc8a941ed8a82152c31241dd80d64d3a0d7c059005a1e320d2c7c31f71056622081a4828f08dc178412187f61f7495941198ace07c43f540f58bd6501c31040b99b362d3c2d98d34811f00e41ec4003811e000c7af408f80e6000c787406d86e6478c3d540659dc607ac75d40038006001e072915c8007000c2c3806500da023c29480b901ea000c859858b040a3d2c72885a10b4a00ac7758f53000e3b0a07ac0b900ca000c2c3808f0a52402c165806d2166162c70e822b0796081437d86f91eae39442b1802b1dd607d402486831d8620f494587b11ea60a449cf814904ae38c473d82f9260102e60368dd0811f3c34036c6fb00060f2c37c858710a601b2039c52f0b3101b6001820500da01cc77b8eb71d3a1fa43fd846d1de610d407a4073840a000c859806d0172023c2c5806500e616847bf8ecf18be07a408c927a80e7016400190b30b1608140398ecf25221fa43fd846d086a3b2c07ac4110f2901ce04780032166161c0328e1d040a1bec37c818703d21d9c7c68f8318be168c0908f9b005201cc11487950c2e2cc205cc5c31bb901b6102806d017237146e08de503d61d9a05cc5af000642cc2d6808f00ca402c1028059017203d40a3807b0052048462f87fd1df5051e3aa8f710f4504866ff87671c3d03d604780651da63b5c62f84591bf501b62d7800300ca402c07a80b902423b2c0368eba82430194001900b0b5e02e4047820502b204840a38ee28243016410281211e810566001858700ca00ac08c8c5f1cc214a478c4121840a4bba08cc0030b0e01940148f1d0a52380a07ac0032166169c032900b040a37146e08deb03d637241658de902b2201202bc05703d20bc205cc07506b20d6c1a794a303ea2922047c0650006387441a84e309a217d40568456809307b42c9844c800f09740474003800e01d402482fd000608140328f2501723d2c20e80f51e9e317c7058eeb088207d459440f580063c9405c8f4b0aca01240038075083a0f0c17e820500ca138c26c86f7087e03d469189a716521f6c90681ed10763c3476184c302323d5c7a985e70b1a4e1440b40b9800e000c792802f00920bf410281870af604847a7856b087e498c3ef8847017208ac99681af1ea502e60018f25009204847a7843f000e00bc102856b24c61f6c2bd83c300ca1bec37c8187106640e4008855d01723d5c1658f0c800f012417e8003030e001c2bd8f2502423d3c21f94ab035f1bec37c85a10aba19244e9412185fa192c0d740078006374402480031e4a3d2c0038f4f040a019477581211c160774761853b01c238c20eed4ab00ca06c2090c56510923fe40ee8f53024238c2003c0031e4a159402482fd040a019462f80071c163bac1158035088207dc3ef920d0ec220ec4178e3103ba04847a9858d0b6a3c3426193610eb9077676190d703d62bea08bc6eb0bb902e62c585a10b4616947a98f5b1d86179c32781810e71023e0f4805721aa3d02024c0031e85001e37d86f72925000e1028065009202e400183bb1ec616442b283ef1eda023c00381171c1e493c78782c91caa16dc906883b1dde07d40f58dd51d8e16d49b09274822f0bf402480b900060eec7b183ef1eda023c0038f670b220f141028065022e400c1648f0e822f1594373920d107648ac2228f6d0dee39542428bad138235342fc88150cba16d2047c20500ca317c2c08eef03ea07ac6ea8f0f1d8e00fc9b0852903ba3dbc08b8e54800f08ac05c800307763d8c2b282051ece113c7b485e7000e383c2228f070dcd001e0018f6707763d8c2278f690bce012405c83ef1eda15942c883c5040a061c0228eef0c9a07d40f58dd51e1e3b1c9b08f6f0c9e1b0440b883b10724834991926104c6001c44583f500c6427472a848f1cfa023c719444f8006012405c83bb1ec60fbc7b685650b2208140328eef03ea07ac6ea8f0f1d8e4d842d48f6f07721b0473e85b525b6018a1f7ceef03ea37549248f0e877752ac32486fb0b42)) (q (ReplayFast.packedGroup 6 0x43244f64205881649420cac0090046006400883cb003e27b41e989cd08aa17d40b4d1610f55051e0f08009079614944118777238e120c8e98b17109a1eac01880970ade17d422a82050fc61d240ca801b27be25340cd890b046e453ca6583fd0412455202bc3cb00ae45f48c3800907f2153c2a3814701ce038c7e8840523121ba417e41478796015c7938f2922fa461c24e81e100120fe42aa854f0a8e0f0400c80110ab2405c0b48fd100b210148c486e90bb640a4325918d2292462c2cb85e7028e08dc89390230036093c0bf856d032a246448f878b0a4a1ce4411865d244505a6072816905a205a41e580572292461c80b849d231608dc163852510461ddc8e3884d0cb60f2c80b9149231608dc24e800907f20dcc23290b5097a243c5d08950858f0dcc27d82c708ee4f84509416980ae15542a785470ab212843bb882302d112861b9853a858f15542a785470ab224647c2895882d31494505405780120dcc1e5816922fe015c8c0840d1f9e039c07282c70bea1eac43b83b3094214ee85a89f089430f2c8ec864723090b1e1e590152306110c163405782d20f2c004917f0a6e3f3c2a383f90a9e1ba42ed864b2052461402b80e30941015e1e59183228e3c8c79280190022405422a8443046e015c4858e8b224912860b483cb0a8e00241fc917f0dd2153c17ed22f0bb505a6004849d0942100420183cb02d23f54072853b08d60b1e00483f9079a215420882fd058e05f44e98725097514ee0118019079a0f2c20882c7116604fc4ff8127215d05a6004849d0942100c1fc84fb0a9e151c37485db2052192c29b816907963f5c01180190022007c22a8f9d08862734074841101a202cc4539451126114de2a383f90a9e1ba42ed852981ca48ba250c40108060f2c7e991930416459a24ec00907f200640088087001214a41fc854f0a8e0f2c24e8fe31fa23f641fe84a0893b0fe42a785470a6e0fec2038fdb093a3f7229bc3f90a9e151c1e58fd31f9e100424e8fd48a5300241fc854f0a8e0f2c29b8529104614942048403081a45fc24e91808a5300241e58777238e14a458b87ab012e17d422a807911b914de004807911c914a600483f90a9e151c1e5844f090645f4202918709433f9424ec6e90bc10f6e1ed91d289230a841bd92bc88ef1c9450f898f0716503221cd4c31c290eee0c181850f41022e41187771c09002623b83bb092200244f680230022044c085908480130eec24889ed02160eec24889ed0116002427d86f3079647048e98a130eea1dfc258887913fe1eac23985610bea1f243748439083a38844e744918a5e11dc2968f5f1eba14ac8ed448586ea109e15083131c110eee23b8525084e0eec1e58bee884f022c213882309071ddc8e38b17088a1eaa213c4770a490eee23b85250116208c1dd89c68117121423b800906e613ec1e5808b0a76461a045c477079645f47938f29093a13ec37e86f30942148c4108823238646fc3bb91c723a62c5c42687ab012e17d422a850323b6145c241851b09221f2421e808b0bd2109c45389df0fce245484e92fc892311cc24888ad1c1a27f2241c9cb13ce10f424187c88943142c28484111189121623b849d090a128458b84af8eee208c29244a18796025c25084af13b211542df8647144112be2508477093a121400484fb0dfa151c00880a1123e288425784111176142c2918823238e3cf43d581b30bea51fca5e44a1812e11dc24e84850a5214dc250884c8a6f11dc24e83cb1e4e3ca437e854f0ab2198428191db0a2e1acc4fe89e70d1a4642294c3cb0dfa11542df86470e6a0efc8b244af87964e6a250d44910ed12761e58f291e4e1272242c47714261bf42a38559079627b433d8661231d11de004837309f611dc29b84850a7612bc2a584a10a51152e27d837308ee121429d854b13d914ee25884b313fe14ec4f644af889e121423b84af0a9627b44f3856302f6260a2b1c783298205e44564411879a146c2084561879a141428784111165152e23b8485095e0dcc27d92ab140614ee23990b50216130e3bc8807091112be25684c2890b11dc27d83cd090a113c411852108de14142858509096228c4955853a890b11dc27d84851046152c23784b1095d12161e58777238e121229bc4fb0796113429b852913da152c4118777238e2c5c3d580970bea11544e3454b879a1484282850b0a77104445645298a52271a29bc44d001211dc1b984fb0aaa153c2a3855907960eec41184a1095e12c423789cf216a1dfc43c87ab0bea115450585d301ce1072257c4a109f60f349558a130a4214142858411117511be2378520894311dc25985292556276223bc3cb083212bc2e9853708ee12843e883730e5214ec95589fd280a260a29dca31280a266a29bc3cb083212bc2e984770987284c95589ec895f11dc1e5841b095e130c294c4fd05f9130e011801102261bf42aa8547079618844e989f1089a042c84080e708863fd2257c5550a9e151c2ac8a0a89430f2c3bb91c7089e2c5c3d580970bea11544e389cf07763cb4795849d8a5614b48ed4477879611dc23688230eee471c2278485962e1eac04b85f508aa38144e3447787961064282850b0a1211bc23b85d326fe527c09c88c488ef14141e7846f09420f2c20c841b0a9e151c04286d10bb911be283850b0a0a0f3420888ae88db) (q (ReplayFast.packedGroup 6 0x3a947b18235087e2e7c1fd8f4a8b17002426884e308a2000c1ac8347049a1bec37c858b0aba164c7528f63046a10fc48445938312164c86e8ec7087e26a201bc6cf038a1344271845100060d641a3824d0dc21ca401b858f0b26437439b843f173e08d475985c91d111cde7b785c91d8d1ca6367856b80e63dca01bc4d109c611440018359068e093486e856b00061b9c00d843f173e08dc6fb803703ea039c6de403780061bdc84f8037221a38f2373c56b007208d481b41c580061bdc7b38ea91efe00e42b981f1080e1b9c37081c5247e20ec9148197055e18aa0e2c58f0b2607142e48ed28dcf00247bf80030df61be42c48f910dce162c2c9855d03123b4a373c0031d5215cc01c86f7247e20ec7bb920d24521af4376808f032e19946a046e5846e37da090ceb71dde3bec0908ee68db7000c75b8e8d03ca3712367c6eb0dee52ac32483bf0e591af601c920d2452023c33381968d77042c0ae408d80120944126808d242d1aae004839f043e0a848eb8f2f02ae0d149e1802528b64fc234cc35106860b4a341c009014e1e02336c0090b0208ba32ac0090d760012328c00d256d18ce32a941888831104319901d087e4062319c443088a461a220d1a9203e11048ca4603819a05f22f4c28d0761174e1b28fec8b870a847b5441189e20f366f98091a49a004202bc87d104500260488057001101761d1921880131044004817c80230d94a02400982ee002402e801101220f3422f84630a2e02cc45b8a271402245427891c3104221ea2dbc3990b6d16fe18992368b77142470841c1873647da00fc1c12141002602e80110e3e0244004850909e2148441091c308c610440598915003d16e61b790b48b6f0c4c86d45b5872e372a2d9c3bf2279153e940854f03e2078c890459d8e961c022ccc003003608d4777420b86b2082a2cbc401081a3f3a2c3c01b1f663ef22b1c0030495155685b90c703d23e922a7d11103ce44f206fc38b04890246048801100bb14bc02e40918822153c06f80910c5a18f42aa88a7112e13b410445558a9e142406f862d079a4bf41cb88830f0e05b405984610a2e181427685628a9f024406f89df09da18f42088941118a0e4c20888c5079a4e9c16180b3024e118428b8a088a8f0e4423343cb895e11920fec565007207c484f41678166440206fc41109e202440b38586812302442a785550c86037c3168547079a0f2c0fe80d110aa118422984510a2a02b4311871b02f907f606f83cd0796034442a846108a6145c28a8097015a00442cb8a3103fa22ea2cbc5971412248c41b836f09e228fa2cbc1fd115e206c921883683fb0e5c27886048123153c2aa8643079a07f428a80908417000c12641fd83fa0044105854f0aaa190c06f85878c5a007c0048567872e18120fec5550a9e159c28a85170c86037c0fe817d0e3612da2b3c54f0aaa190c1e6809088df0dbc11b81608013002451b41fd8c5a15542a7864300ba004406f81fd079a0344230851709e211bc4108823238646fc3bb8587118a22b42b387128b0f4bf450489fd1b96159e19890b481bf0f3428d80df08c1158e6e589ca8ac30d847f6455986c23fb43e8854b8eee119229dc3651f6910162028fd08a6f42d4085902e8907049c161420b89de13b44ee40a3a4121192011c3931645007e00488be8033000c80640118416120c4c783650022008c00f8019141a028c0b389cd09f2057c3bb87d1075a0e2c50f452d83220a3486341678a02059a245d3dd2392122a28fc1510ede1f4c1d644a18d0e436a24ec6151cad120e2aa854f0a8e15640048a190e3e282a1e7c38b079d0d6e1ba835a88ef19d4226c37d05ad0f3e1b0940328090f068f68e0c86b70a8418982d685fb0d9c7f642d185420c4c163c399060d09be191819b05b1082e08589ec84130e5430242038716497a0fec5090a1623120e0d2430a3d059e1e683cb269501760b3805d0c92015a0d9c2090365059e28a85550a9e0f34230805701a2190a02ec3cb083201740b3817b12ed059e1e6851508c20d94059851500ba0f3c0bc88a5071207043ba91c32982059ca4689b2838301741ad4195853243ea0a3c39b24e1028e0048a1880bb0f2c0ca814700ba028c105916707f645ba0cac3cb22fe051c02e9199080e06520a3c05d07f2006400880868147028c8c383fd234d028e20083fb232501761e5805d1fa63f6c1fd8fe280bb0f2c02e8403081245fa02ec3cb230e0ffc8cc40578a2a3ac2004c00900ae0f341e583cf0a5e14b429581fd0cda139a02bc49d03c200241fc86fd0a9e151c02b8147081211341fd8407040601747ee86e90bb640a43258fe11f763f7c2b580a31f4e00e411a925d1d724cb2051c409080e0fec7ee82071f89017620383fb03c215542a380e701ca0b44051820903f6413c80d91290112232401a91a100ba08ac11b826f233d017612d805d0a9e15647ba882f0b3a1d7c8d187d70da6070416f86b481470fec20382c701460b4629b9150858f14dc87940a381ca039c20383fb03c200e42b982c70416413c80d80890466028c84d42c78a6e45b2101c0570012051c20383fb081212747ed8195a33a082c8b5414780ae12740048147032a46641ff83fd1fc6469c1048203003644ac8a980e503ee20b4828419580120f2c0ca80e7040a3f9404b8b170efe21e41b986e91426) (ReplayFast.packedGroup 6 0x1e1098067000e071408c85af0002000c1ac834f041e09ec0248065004e16bc017825b0059019634380010232001c03281c500060d1c37b8355161e2c34585829305220b5457f866305090a4e00081192066019a142c2850a5e2c1a142c4ef0a12497c2908331290d01261ac834f04f6000c2d7820f00ca1bdc1aa8309050a012475d8ee30a5e0a4c5838b0f161a2c2c58084ef26cd0a4e12d8e2d080e38ca142c34f06b209ec00185af041e01941a98b0b1dc63aec12d8e2a8427000408c800700ca07142d7800306b20d1c1a786f706aa1b4c36f830905aa083c13d82131d7638ac771852f04b62c3c5868b0715fe2c0458184ef06da3efa109c359069e09ec00185af041e01943928ebb1c563b8c12d8b0880cf001c08c85af0002000c10780010232001c03281c507ae000408c800700ca2cdc37b8b35038a000c1a3834f06aa13bc28485211046471c033868706122c749b38b330dbe0b541494067800204640038065166e142437b8b3509de148441091bf00ce0d641a7884f0e1a0a1458240678002046400380650b5e000c0338213166e1bdc59a81c506b20d1c071824b15ea00e41b885f503620f5e2978b2e836313bc284859c80cf000408c800700ca07142d7800306b21be41a386f706aa019c107934f05a62c4c0cb86df0cfa15f41268af501c200e2003c1190b5e00040018007042e06c41eb8f130b5252aa1ebc1190b5e00040018007042e06c427184d9069e0d5414a806f08c10d4e78f86c11e410bd6279885c83630bd40d894aa85eb000408c85af00060d641a7821727660724249915c85bb01041f342958f3e0c2c0eb4293962638945954291a2160b4c95641fd90ee0ecc23241dd80063a420e3c00928d248b20e2c0011e21070e6e4800303de3a420d7c6dd27a5065e0018e911e3e0acc7244039800600e47468dff04763bea08cc1190002065c788412182423baa0cbc6e925e105fe0f18eba82b3192c311411980023c5207ac6390b5901ce00181f103d63a22024c6f90dee518a000c00100e63bca017cef71dde10047754001805e000402092330091023e27d8244809300bc000804109c61344073845707cd00de0f881e31d9d00b671984011c61009e7678ec308023b1a000c02f006e1b3c0018049011e000400d8ea51d5236f474c81f500b2206401385348003000c07a82dd03e22eac57a8211023220ec41c922924c2207c000802d25b2374208cc1f102323d0c2c883d6823307c408c85bd07ae1afc34585c91eb503d67b18f7f1bba3d2c2b681ef080606ba047c0370df61bdc2bf84690c45012601b80030df61bdc024857f0fca188c323808f00363a946de8e991bee3ab40fa8458811f08cc70b8db305ea382a024c0030092023c07a8ea91efe0bd47a740f5811e00e40238003046a3a9474c81f500b214d2047c0031b7a08d46f040498b323d9a01cc00300721b947544039846a08cc70d403780060d641a3824b0fca082a017c6cf0ad600dc00186fb0dee00bc00d8f29007215cc0f880491ed2163404790dd052607f441d8435245218a40cb857d1eda4c9435e81c71ebd023e001801b03e23ca401c8359068e08ac125881f0f1e48a43d8883b0526102c6ea817f1d8e097414840499e52000c00d86fb0dee191c0248dd5081603d41158627284e4e9421a82571eda38bc3ed920d0fae20ec22d808e81eb102c3238003003600e437d86f706a6207c21a878b245203d431087d71076095c2be845b1eda023e4028f5f0dda1cda024c08f00060d64271834709a21bdc0ac402f806e000c1ac84e3068e134437b81c3005e0124323808f02b3114c6ef408f81c24572024c4070006012475681f101ce0772024c049000601cc74f40498b1a101c37d86f703e205640fe83d7086a20ec9148759045618a42be804901c252b2024c565007248a40cb920d011e138c26c84d10dee137c71186bd0cca071c6f3402f806e070c203800306b2138c1a384d10dee0124229824b0c4e191c0e2802f03ea07742c690bb15f6382a0eec0031d5a056470f41c583ba3792024c6cf006e070c20386fb09c6136402481c503ba3794323829524dd07760018dbd03e200e42b286fb0dee163414981fd107610d49069229011e1d640cb822b0c5215f46f486bd0cca37640e3c6ed1a81071601b81c303ea1b3c02484070bea1bec1ac834f0dee071c5988d3d1a7e07149379433194a0efc1c8806d19b5071e32381c589c613640e34049880e000c27184d90422012474481f11662191c0e34049880e15940018359069e07ac598864704fa2c1412e8ead1bca00e402441c380e63cb20bfc00900760d5426f818903fe0774035830f01fe4ac201bc6cf00060d64271834709a21bdc1268451006e3ca474a8f311e6a05fc2b6823503e207142c486e10b162ea45d58b9f120a2bd45d385f70886381c0e182111b9a17240168f3f103e163c34483f6838707fc0e1458b8b163cc20e2cf31038a162e03990e2838b002479880031d2a07c479a82350ada3ca426884e308a20d641a3824d0df61be45cf8ba512062bd4221864d0aba3fa4703928b0387038475f81c31c5900de26884e308a21b3c00181c5006e16242c585930e52006c86e86e68e5300242c980030df61be421f84071a3e1b9c4d4864d1d5e15742d38e9f1d661bb43608d208b27000c1ac8347049a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a21d4c11b0aa215241fc85db0b5e06240c3868707520a2424f90cf2022411c11d91310c8a456a24fc49f09750ea649c86c71d8a053a09fc363023651a400b80e501ce01d4a058189031600840c6813f027a2cb41d48309093e157c35c944709a51ae6a238894875315442a483f90bb6061c1d488950512192c9ce43a987060d8c1d4828909a724fc28886bc87530e0c1b18771075106fe0ac811b28d201d40f081bf113e268c76a93b4837f265c1fc80e50312062c0c3816502f205c40b9898b04f613c449584d3037e04e425d81f708d619fc4bd41bf81ca15440c4855b0d72258c24f913b223e412c0df91e689a706240c683090467258c9b389a282b351a407280e700ea502c0c4818709a60c340ac899712c608cc092889f02f2262c4d1862389e24d9a0acc189061a16bc0c383630d8208cc0ac81870abe188c1d6851f0fa604043a686c90cb60b6408489428c470494460868f0c4505660c4830d031605e4374815905121b6c1d1827a8dd325c4208896a8db724d4208893e8d830624186818b030e25b40ac8289046624e4092827b074622e2269d46901ca502c2d781890316063434386c1165a0c1c1c183a10db61ba451688b909a624e2374c3630a97152c1d646db8d0e16bc4cb89a3113e430c70646c18aa2156c35a4233a14a425c1198ffa8c471b1c43487511fda4e5c44d454ba3721b1a269c28926fa3832163d2c9002105fea34940b000e06240c581870baa1b74269817f01ca0b1a269d40b05cb1ba489d42c784f60e8ca5884db02f905fe49b891b051226420acd145214a0b9488840738a9621fa003c3b702f6001c03984d30dee05fc0ac8a330b76257a0acc4d300e6001c0bd815882ff008400781110a92156c37b867d12ae1b040848e6682b30084007811102ee15242ad86f70cfa0efc0cb895d12ae258444c84ef072e14cc161894302360b1a003c3bf00e6134c3928007006e502c47340078aae152437b862300020624007855b031a06bc36885d90612056401c8ee302fe233c46881971e424a84003417f81ce070a0acc189030e231c771817f1d2104862a885490dee155c0c481871d1a1b6c98e8159024101ce26983470e5201ca078c2d501e20b4a039c3470dee0efc78b40378312061c01b8ef71d1a079c75b40378312061c03980371d491ca60078021031a061c19091ee89a7062c0c6872906f20d7426980530bea1c84385871b0e3e1d243a58737002e001404b81530312061c68d8211111a237c47188c70a1613d4290920929bd1d2e2a885490bba43c418f808528d11d26394818b031a0de41ae84d300a617d438d870b0e8f15242ad86808e531ca41de87378316005c0c68bb306b91ca60c5818d077a0d741df8017000a025c0c381891a36054ca34817b111a23b458b88e30a1613ec9b1470d8dca28a44af866513e91b96372894f0cc225720f5d06b20ea07ac84646e7a1c244fc119901283cb3edc0f291108dcb198c33389f28dbf13ec9e487aa8d9f062c0c68377292e3fac1ae46c19422255c3318a168cef187c1bf9496873b0e741bc91ea8b6706240c690e48afb1f443bb91c708b50b1e0c4818d058d157e1c4838b118113960c4818d074204e4356831085030a0471244db89b6042c26d84e38212253a26dc17b02f2136c38c894f12fe05e427188bd0b162302271c38907ae13ec4fa44db8e3213d426d89450126258226dc36b27ba503c3bb899d117a1f449cb445186d614da1f9d3dd12fd0f5e1b5940c850321e43a8888e845f072491b40d782aa055c01283f326e901be03784db09ca157c1a2406f89c60e6c10f837523d64754037822f01ad0926855907902923f1a117c39b06ea16cc037824905b2087c75e857d01c60706140822f04f5035e3be81a9008a1142037c4e323ae0e6c8ea821f06ea477412581a700de0f5c06b938680df0dd410f824b0736138c82c85811d7a47ac1a7929d00de07022d9c21f09c60dd41cd85b31dea0d141ae45b38736138c0218f2f022507ce33b85b303e6431a33bd3c521be07d47d244e386ea05ec271835500060b5437c86f70cf61b7c78844e386aa000c16a84e309b21bdc33b92e30e551aae15086ab0df2000c105829105a91af63c8816a8d4f07ec8654637870e0a24a224607844e22722e4c38b19a516f68038463023618b4929459d851221c22ccc38b236a1d3c008459389e237ca1d5c3670755159621b85651b95163610f858c8b1f087c90a858d84f647a4336824a81270d9404980108b170e2c2c4c3610b0713eca06456d86ca434485a448b89ea043c245456b824e376a2b2c8070f09157617c8ea68a6b43bc5be44f3843e373c8fb44df8b4249e2268c4eb0a41124e288845288d31dd4437845a88b313ec122845900d9116e58b87ab08b3025c2fa8e3a88a70e5c8e191bf122a1c4c059862d1c7d09a62c1870a801300241344451801228ea205c0091d690fde004912e87cf0024a3d43d780123d821a9c009271d0d3e004939285df002473540dd80120372060c0090181034e00480d2852700246fc422f801208ba148c00905dd0a1600486068427002431b41c580121a9a0d9c00926e10466004936880cf0024958406580124a5a024c009251500be004855c804b0024012402d862e48da013c03f0365001e7398eba8003001c0338001023203946e4840d1e1d) (ReplayFast.packedGroup 6 0x1b2458a899c8d9318544c844bb8bea0e040c5818704960dfc1bd899d0dbe251224ec49d070206240c5818709760ddc360c6c1028d12eea0a889f0d9212ec4ce46c9913e062c0c686f706fe525c2fa805306ba0e7c4b189a302fa14cc38c8996897706240c38f3d10fe1e0c25d89a28d8b503c4bf449d893a0e022afc50b0a41138e1cf9432893b0d94a0a818709c622d424e88bd0abe3cf487346c181c6092a271c4e3030e28949cb849d0fa23cf451944e383120a021c0c00711fe04fc463828b11ea505413e428185024e5a0b3c1890316059a13ec00711fe157c49088910312062c271891d07020e7c0b3c27d04f618b40b344e38d72244c2888189031a0d948e286bd11f6046c35684e28d730d947814557922a098497e41058aae15240c5818704960414a4b468193a2164e27c8244822f15442a4811683c706240c3855503c607bc7d745598d9e001a2a5c615292d12761bf849c89c70e7c188439d82a61bdc1ce44d386ca13e40af449f874a285a236c2551289116e0c6818706f60b4a12ac3a504aa255c4af8a9f12c1095623683a504aa116c50b42558e1a0d9427884d304aa4f3419b940c84ab0d944fa8255071627e2236c36508da13c424f895f0ab2503224fc49f129e05642938fa90eee25543e8882305fa13444a1850b09ca226224fd40f09e2056429383d70eee0e241c28823115225a441b84e513c511b61d28a1712ae116ea0789e8874b0e9422cc72309c50e9624f845907160e9222cc365075a09543e8865b0eee474c080846d08b6381422c854a893f127c2acc38b1465152e4e184391219138e512838b09c315b44f744d394522574a0789f288db1b940ac80d888b706340c39312845f0c5411743a5945a0d9422d87d1272e0e9222dd1c7218a27e21d2c17911810a063e791c3237e12ea11dc6dd0dc2502a119c281066e43ea0dfc50b24a904fe11d813f000e08cc0df89970e8e0c544b689f3067b0e142b64255a3a20eb2119c23b0a92156c35f867b0d7e08ec09f85490ab608cc18a868084670cf412a823308da0d942b688a91e06278a19ec007046604fc11d86bf02fa144c12a86f70aa2062400b80210ab61c24297855f067a0c5409e86b5094a13848f583a506ca0eb43e787d1238646fc3bb84d30976116a269d29513f112ee48a93ab25f90e0647d88910a66248219ec23b0d7e1d1a12ac233047604fc00388ff06de227c35f85490ab61a0418a838084671afc11d865b027e001c0c4818d030e05e412a898b04660c541d0894508ca04243bc876f0e9a05340a8811b00ea0c44362821084ab08ec0bc825502a61bdc0c5818d0dd20e84384835c84ab174c3e887d50eee1f3494a89e90b2627e211dc25504760cf40bc9415122e24d414483b10fa21ddc94a89e8847712ec11d837d031a061ca2f82da847706fc09f800706520cf411d8255282a138c27884d30a3f033c6f144d390f6134a271c82310561ddc3a883ad070e119449244d392aa244c49982891d9112ee0df800722e9127e2b689f488db0e241c2889a84ab095419e889106c611b43e8855f075911b63bb845ba52a22a21d4c50b08d9095619e800702fa09540078021031a061c08982db06be0df41d443f3824a3ed21d4d3970fa21ddc8e39295121a0e2470992951386116c4fa425582b20cf411d83890a3e01d49cb87d10eee1f3c8e1838902b6025c0af84bf04aa05b219ec1bf027e001c0078021132e23fc19e889f1a66262c1b783a9062a2514088810912fe0fcc9e684f50a6e19943bc8337211615944038987091a421c256840912e50ea61b7889f0703258c0928fb512fd09ae135826122250cf64cb8189031a061c0bc898b04660c541d0894508ca04243bc876f0e9a05440a680750236084418885af0d0e1b1a119c4f10466265a186d2ab12fd06fe09f800706460c7426d81bf11fe25144b1898b06d20a64186889f08ca0ecca0a892b04360e3419e86f513450c364b1898b0a1649548e188210a1613444bf41bf837e04fc19184db000e05f211dc36106c623e20dfc13f0646136c18e81bf11f623e42ac8916837f06fc09f832309b60c7438b8363047650544ab896b1436500449a888f05321bd410d926684770d8ca0a85ed075a1f443bb846512b506fe09f832309b6001c3988153000e04fc191838109b608ec0c4818b031a061c2ea821101ce0214000835d070606fa11dc957142e162c50d41bf86c60eb43e88777037e11944af41bf86c60eb43e891c70eee15240078e4f25d617d40bf83eb08a905fe232894a82e3416c7f8823b20e5056608584e2827f51a4003813f02b202144b9415982e205fc09f815928d2502c0f085510a9206240c5808501ce03942ed89bb037e0a2449685b304f625941d189bf0a66228a0dfc189030e4444807939d2086022432288c9228105c60bf813f02b251a4a0585510a9206240c3808501ce03942ed8171125a0a24888939d208609ac322914082e306240c5855b04fe2cb48f84159a8d20214481413f82fe51a403a940b0b5e001c0c4818b01ca04fc47f891d02b21a1c1b2854b07060e1c13d88f482b305644488171029e1dac8e193b5124105c60c4811b024a0c3447d415982f2245c2088920827f51a407280e700ea502c0c4818b031a056408d81bf06c604fc0bc817104f60ea4184814f0ede1f4c1d882891fda)) (q (ReplayFast.packedGroup 6 0x36e2fa80da827b001c09f81e104aa0cbc01b813d000e04fc0f08255065e00740c58e7902f9059e73c813d86fa1cba082c01d000e095410881fd073e50544d18167113d007609f81e1000e0954196801d0e2e1c8c082821103fa258c4ce898b282a13bc6df889e820b001c12a813f03c20cb400e87230daa1bac3768189002e00840c38fa301ca041419f817d027a21ca082c13f030e001c0f08255065a003c37083270042063462b401d827e07840078187000e095419686e1064e00840c6801d067e315a00ec01d027e001c0f08255065a079c0f1810483cf04fc0f0800704aa0cb43758037064e054c8f5837d02f21cc20f1c45902f904f629a8142820b001c12a8963027e078419686eb0312005c0108187027a227c09290952146079c854401d800e09540824007827e06240c3854f003a192400382e5020b08444c84007831204fc0c3854f003a192413e80070e360ddc082401d83c60074172c189027e061c2a782e504f9078e0c4813f04fe03940f1427d88b6062409f81870a9e16bc0f085510a92005c01085dd0bc20edc32586490b664e84279838307360e8c09e827d03c60ed41468417094e0e7222dc189027e061c2a781e10aa215242ad86d10bba19241db93a1073e1ad21dbc3b5003b00740fe822b000d0ed609f81e103c606240c3854f0aa215242f0841507f2177432590c7227e44e429c913483fb08440fe4255827e07842a8800706ee0954a4b8db1006d0a0609f8189030e434c88c81e722bd09561da8558847704fc0c4818720b641a40f39070842304fc146801c83fb04fc4958287003904fe14081fd027e06240c5818d030e084411d8377292e17d402983b7077e160c107864b0e5508ee140817d04221cbc0a9828103fa04fc0c5818d08b6466c2c14211830e07f433e800f0042062c09f821123ba0444125837f08da1a1411d815904aa41d44ce866712fd08460fe8189030e039c10686eb042119f60fe8189030e1d1c192879a850307f409f828106fe525c2978705030e1a140078021031a044c16d815920dd0a060bd85490ab61c3426d867d0d0a0e944ce89450502003c0108111021241d2386c18d03fa04fc1bd818728be0b6c32d818b0efa1c3418f91dd012e17d41d2870313391c360fe818b027e47740c481870f351a160fe813f045600721cec9a3132e1c344c34281932e198c4a241fd8502234c0fe941506ca05e446588e3070e13c452188f085e304248364281830e001c1bb818b049a17d40fe839d11da0bc43a341fd83fa0a04469800708b6239a140c88d03120d944788685003a0a2414088ca8d0b22340fe836511ce1c7447184f10d0907f60fe88d3074a05f20fec8ed0316061c0fe80068e930ebc79e87d08e8f062c0c392e9000d1cfe1be832e8e6f0e242b6472982364c3a0f2c3a30b05078e0c481870aaa078c0f2470d8d1a430c8da4709842a00fc10746e980b6022439f46e5854e4c0a29cc43f0a724aca165c2cb20c1098e006800b0285018e03192e704c51b7601f903e8d57055403383448b1f14249d1428f9f421192105c24f03bb402c22a404384161bec1cf9215043e09ec37c80490aea0d1c2c7804301ce528a021c39f26ea0d1c37c858f242a087c13d820b052217d435586db165a077404b84d9051e065c0218175162a292a0eec347073e1be42c7809704161bec90a821f04f601242bf82910bea4dd435581d30dba18b436d8b2d03ba0a3c1b081970202010c18586870dca2c545ae46e58712144438a887f0eee056a147cb151635077611582571dc63c2414787af24521d640ee46dd873e0d0415382a900ce163a36dc39f043e09ec0e986f706fe1b6c033815527dd1b6e1bf86f7073e087c1a292390b1d1aae1bd86aa8d7713d435d46cf82a6419a102c40704090bfe1a482fe8d93000c81145bf8c8a47ea2bdc3990b7d010e02192a0804f15ec013420b868e082a362c36f27ed06f60c081bc8d030cdc9fa42e18dea0b821fbc2ef07ed19de1b0937885d70e3c175455f801e4eea019c03310610aee00182ba8a970aa432c44bb8a2e4eba24fd3eb0f9d1276520852088b70dfc2a54381815a3e0200ec3810316063424e801d06ee525c2fa805308b60edc2c1445b8316061c1bb824b012e525c2fa849f08b62c5449d445b86ee525c2fa818b030e092c04b8b150316061c1bb824b012e02b44ed84f90abe05840ae83310666040422d831f062623b433b87c10f9a12ea33bc96f03720b9c09281771179127e24f895f06d6062c0c383770496025c05689db09f205842afc777104612ee25d817b142d12ee0bb855f1179127e0c5818703fb0ddc1258097292e17d458a401d8702062c0c3801d292e1df41bf846d04aa1b144ce401d893a0e040c581870bea12ec24f833f0706092c04b801d03fa19dc340401d8316061c12580970bea185430b85930039127e2fa8053031606342c1849f03f9160e37b942483fb04141af837b08da07f41c38583144507f61d2893b126a07f43d5449f8bea062c0c386150c2e0e9400e849f127624d458a87ab012e21dc12583b306f61b3a24fc61503160d941c3828b0d92127c4768593075a025c3e891dd0eee1b3e232846c8d930e1c0bfc5f500d900760c583a5001e005c010801d13b624bc4e68b150f560a2c04b887711b60ecc8ee817e897717d41c084bb012e) (ReplayFast.packedGroup 6 0x10148be46e987160cae1ca832a8dc304dc0128065012908ee62a8d1726123462069c3a301a50436086823a84a7088c129465988f6196226ac4d529111b7615385828db73454a26936719391b5610f824a8d7b119463c46b58336477412787051dd9079e1b281e68d57186c30580168ab715a42ad4685a1da22022d9c36b02c1156e2d9932c8aa315442ad46838eee46f233ec56d1ae1199e1c58385198d195e2b485e18cd621642ac45db8df248e22dec38b07122b7a2d9c8470b6501e603c86e8837b01e40de45b380f21ffa2adc079102914fe03c853e8ab301e4400455780f21ce22a8c0790e85152603c873c8a73088409045359b2e19846b9450f9c7648cc91344f38212042c63544e5871e04940858bb689c34aac67844db978610e46a944c98376474a261c46518ed122e26188230915130e3bb8e051ad912be03c83711042208c8df91c725fa383485f87010c9e16542b485f90eb5125e1508e0888b70c4c22d448b89a235b223ec31327d62082022c0670089050e30f935681e30dec0cd82a101e103ee07d814281b713bc0d880db0c0911be864920709a1050e038814288db0c84037446985420c4ca30445b86ea0a84704844888b313ec3ba886f08de1eaa229c6870b6d113619f8f6a88931e0c43f8e0d276a0f26343811b0b6d0f1e1cc83130b850a4e1c283d680f301e41e3829313490bd63ba882110de2c5c816852280f301e41e38177118501e603c84f107920cd417a43c980f213c4285852110461ddc1e390b513f50f1e03c850909e20f241e386f520750ede35685b680f301e44f583b7131a2874207c38b0ad90f0e04b93fe876f01e44f5810b09ea0f0c1e483b7100612221dbc079143a0edc207444785324f3220bc61b0e15103e0bb88b087cf46fc1ce43b787920f1c37a83b6878b14640128174873b1c4c388862d0d0e17ca1a9c7050c990bd61e483c70a1640ea172c65b0e7509f618b827c84c7146c0678ea2837704041ad407985ea05ec4d282f502f60f241e386f505ca25f40dd817b05ea0b944be86f504c625d41e183c9078a0f1c0bc88a109f214443e387f30f921fc43fa8775088e112470a8e450bea025c48089471f0a235403c840e8377264c0bc88a109f214443e4877510de1c744cf837303750b9617a817b07860f240bc88a10a22114c4c0880305c90bd61a9839d05ea0f9a1fbc49308d10bd61b2838905ea0eb43e7849313f50f9e17a89c487c313e41eb439d873a0a4a1dbc5110f910e761ce835382f20d4a1cec5110dea0f241e3839c876b0e2c1eb43a586ca195c722429385ea27ea131c17904c60a4c1a9c2f511550d3e332848a85eb0f0c1e484f50216130c94a42efa9123df4803847b08fa192420c811707c20302149c17b04c605e445042638526098c177872113490bbe1a7826385261c6439082f513321bd4177835304c6262217ac2930e320bd41778353074a275c2cc89c8874b124c3e7801085eb0a4c39082ef06a60bd428886f507920f1c4c4839d802213e49a042f58a220e5c37a812709f20f241e384c90f1205aa149c2f5146a1bd4288839d140a098c51587270526267a1cec2f5146a0bbc1a9c511072e0c362de80b302da36bc3c386871106496c2f94293a9821e14407829285eb0c3428883530e4e0bd21a9c30d0a2226941a7c3890ada27ea17aca2f255627ea131c3c504c60bd2193c367061f0e2435e430d8de60bbc1e483c709f60dcc3e487750f9e42d4186939713010c361df83c522d50bd61e483c70a1e1f1c406829284c7098c408889285df0f0c1e482f50f660bbc172c4f505c90bbe25682f50f660bbc287829310261e2409393b513f50bbe4f284f505dd0bd6256880d05ea12fc14984f513c90bd625682f50a22143c50342f5901a0f241e3829313ca0bbc40187c90dea281a177c3c307920b96085848885270f241e2812709310a161ba928c8487090c15d40d381a605d2022c21f06820a9c12691e9008a003a140d1c3237e155a13ec2a10899098e26084bf0d1a125a0adc361021243440ad42558c12005a11dce2505ea21dc26287cd09a1084e27f870a8423506c6408d770cce36820fec39f06324d1a0fdc5090a162b5a0f3c65702c1078e2578e04838b098c18741b3854251ba0c6c1791579062e28a82c48313168c36885da830f07ec36e4007800e1b6a0b3c0070d550236003808c82b3001c3414009800e002209fc00707ed04f600383e68243001c1a94119800e0d3a08bc00705dd037600380dc8183001c06040d3800e034a082c0070525019e0038284806f001c109402f800e0712012c007036500860038118803b001c0334017800e00ba007c025000f041400e800704aa04fc0f085510316061c0078db10dd60cbc3be8121002e059c0be4017801e001c09f81e1022e1c7412a86eb006d003e00780170e3a001c12a8021006f0e944ce830d132d005e09f8037000e0954007813d020a005c0c381891f46039c00291eb070613844c8413d800e04fc0f0825500420cbc1be83a51321008600e8007062e136a007c017027e003c0c3810503123e8c01b801d000e0954010813d01ce00140be83a123d6063418b811102b208ea0c6c00704aa04fc0f0873f0e6904f60038255027a041437082810e2e007418b813f030e06247d1800f00420394236811102fa08ec27282b300c1))) (q (q (ReplayFast.packedGroup 6 0x5dc28b84ed0a422084412870d0ede29cc1ca884f0c0a1a1c316921115a21374255811b286d1fd627685090a461fce41187770fe3385453047ed804a05dc61a84ed15da17961c985e48fd7008477447e787962faa3f2d1ab22a6098482847e397fe36fc53c4767a2ae44b412d9052865729cc05dcdbf17f1009601280bb06550aa600582a883e70efc0f940bb886a02ea105c61104150b3e1b58766857f0b3c15f475d87121d722aec21f16590d360ff855c845f0e7c11740d7869a035a31ac37f0c2a1c2a195c32b082218d23b4c56d1a951d3e2088aca8c6b15b46a743cd89da0f322f6c085002509161c3838b071229e205dc51d02fa02ec0128635019e378c2f684ed0ed213b42b682450e9e36123f0c3651f7d1f362b68d2c8c6b1f3401280cf08c618e431a88551bc613b43b485ed09da15b41eb8e1318e62ef430a813c8fbf15b469347cd89da00940678de308c617b431686050ada36022e4c3850b911da61c580cf08c618b4302432b870e0e2c60d4025865600943b1ccef28ae33b4284852110461ddc7028ce2804b02ec012832b08d6337c2358ce10a12113c41184d119ad1b6e3868820804b14740be86db096200943e646db8a3a1b6c0be470d872e1da236dc0cf0656515c6f184630c5a1b6c3b182090e191b6e36d8d188fbb04245db47d587520fbe1b983ef10451dc61ca86228e77145c39d432b865634ca3b4c517238646fc0b6816b0166046c23190ef0c5a43a42554623a74e17be302846181664762195c4610e2e0cac6778ceb019e378c3118c908657118427680cf1bc61c5c28c815310aa118c87785ef0c5a18e4323813d0ed20cac30247698ed2345a230c0bb1a6633a428c846b09da336c68980cf1bc61dc423184611932169c99f84b126ce343a3e6c0cf0f21179616193a7023602cc2f247c3909a193c04fcb170f56027c04d85f70bf615423bece1517391cd664e92eb170115261bd8f3d0f8614f205dc0bb1a6504a67228a7a81771cd40678de3025202ec3be854903c62fcc0f182fd0faa1f34291850918451f0e0cd832c8a93152461d477397b210e46b3412982521cd2012c4b100491cd605d87351816078c6014761973a10e46774735819e378c05d94570ec21dcc1ca87348ee7078c67d4761a8ae327468c838d0e69047e15180a9022502ee05d80cf1bc617b408f45498a12024429142498ea20042094c387023f0d9447940bb849230042768c0d0a12148c412876f10461ddc41091bf019e378c7228bed06562f748508c091806042c0a6811b0252047c05d42498492152438b84f1172e33a470a87771a26208ca4e4549819e378c12484f10a4a208441191bf0eee2e6412f8cef09ab4d9c648425f9c2a53548508b9c8493033c6f1824904be1c5c1e58c4e84bf0ca427890492272097c130846701a909260678de304921c5c64c838d0a4a208c3bb87c30ec204a408f8ce90177303c38b80cf0a3a1cd40b289a119f6042c35d809b013e15243b280bb204e135474d8ce107a641323b0c52510561dcc3b047c38a4a20ac3b9811b0ec31c5ca1b8cf48e6b47642334249819e378c1248ceb19de3244278801e8493033c6f1837f09da1f6c30a8525104620943bb876f0492046c3e187608493033c439834b0e6a0944196809701ce0924080815c8f87033c6f1811b0f8650dc64947db8a3a1cca3e1d367286e33ea3dbce151c8a2dba3dac11b029a38540858b908f630dfc125824f06a21c1416d47af86f614f23a5c8230eee0d94722874a8f5b4a545de47a386ca12723b0d43719ed16761b1859c804b033c012922f0ec1007e284801e8d07487c31c846289ab12c428b84a31de2135426686cb0e6220a4a5a4045843e011229ed1c70d050a161bb82a1050a3d34032813b0a7a436a3c0c03f007a1a648754683a35e1a0a3b8cfff0ee11cfe00b86ab0e7d1dc628b846310aa43bc3c046438796322a179c6af0d620bca2f5c5eb0b42191432142ad84463be2022c1d3008a19541ae42a9801a067415640458552075402246e18576092a179c2f30ee110c64398131078a10c437047998aea4f9207fc35101fe01922f2cfff0bc91e5e5658dbf196917963cc87968a8b15142f2479b94ee29a49848a748b672c5c2d98a8a8a9711ec2a547998a2e215423190ef09561ac43c047978a2e118c87792df09551b9609986e48f23145c2318461267e10bc3c8454b8d5e152a3cad2df08c51e462d386428f1f087c1bb91b324051e362a089b08f1740841274789a60247f40eb931720551e062f786428b0309442c0824a8c1b176c306477d89de13b460c44a389561b4c25147719e9a005a3b4ccfb18aa111c64f476785324fca3b1ccfb2556345a045c08b09a111de33a938b08ed1d8620c804108410b1608b82c48ebf06a409f475d87160e14550475b898a13423acc10b1a9d1d4e280813c8e9f110c727474ba16a31ca177cc8d27ba36120f2c21f03c9082e2e7864c81ab0f2c62a40af815e502410540258a2e0bbc01280d529651d1e8e191bf0e8724547bc92fc8ce7010487e441786fe19cc20b473f844609420f4cfc7223a07a489c408d86a2023239ec50b0ea51cee87784aa8e7304ec099800e8e6b066c3be42ad855a153498f461d85420c42306c61d0c1a005a29ec6b10d5e14f2386cc0f17da4d9c60442bf80060afa202cfe5040a) (ReplayFast.packedGroup 6 0x142c1d48dbf1042208c3bb91c7162e057c42687ab013610f408081030cb619742fb903b0f8a11e41ad821d053e2e341cb83f087cf0c4c03743cb80020e7606890f686570e6c177c21f24250ac670a80a11e350a161b886010de6385405087750ef61c0c1f887a5056109ae084811b176d09767228b7082671344046d2090b7100961f3877480030004012808d18290096000808d1ac613c40128177011a0004562808d000200941ca85091a96134492f8dbf28f2208c3438caf02361ddc2db846518c9023600080250266306c3928509011a1c7c60c4133804a05dc00081330e4a07ee2788d671596142c3cb8521104603148e39309090a31a2099c133004a000427881770ee21c7c56441e39c2229fa099c02500021c94277850902ee04cc56393670a422a4c41191c72612121453f413389de1dc2062c71f1ad1023627786fd182e14849b3882110462fc48e191bf238e03149da8e0d2612046c34385b717bd00060008729004a02340998c3302ee1f545394133811a00043948025026605dc61d87d514f104ce012808d0e521c940bb84ed02660e5c31141338a1229d49b3852114d60314411408d800211ac39480250266078c0468d3f1b5612c40bb879115da02cc285839302da113c3c141e38266000439484ed004a05dc0f185e515d5078e0bb87d515d205969558ad082771f54576408d8266000439484ed004a0e540bb808d0c462baa099c0010e520094392846b09da04cc09d81771a8a2bcc285882d28f2384408d83cb191904ee0bb83950a12148430288230c5a1ddc3b8846308ca004c5454133811a05dc09987d5099d04ce276844f104614842858af0811b1424276802787de148200fcaf325d6299a000c001004e007c1958024800300940468027003e00043948177096213b409985230a122bcc0f181fa826720848df8aed0a120e541ce40f398764bac5b64027811a0094013801f01e60c6c1cc84ed0a16148c410813305423dac61a413384d61f9a079c4ed0175023600f84aa804f13b428585231042470c00083930e7a05ac059811b004e12c48034027803e13b42f2401f80021ca4012808d003e009c0bb8a78803f009c00f40c5a38e05dc062879a803f13b42848523104603cc408801f018b0dd40bb83130542382453b408d804a1c9401287290002009c04680c50a4a208c0bb83750eee131a062c02704b902362928821237e00943948001004e14241ca87130c5a031440b808c8027039400940c582ee14242928821237e0e54389862d09da36ec343802702ca04ec09983bf103214242928821237e1c4c31684ed1046471c3bb8805101a16cc2318f3d0f56031442d8f5482cb145c76840278e4a0a142858165004e036e27685231046471c61d8c39103a1f8c3ec8b6d17d60ddc1898766804f0a14276882f09da142c2918821237e383434391c3276a046c48a80b3072e0a1441185b70eee204c1b98b1710023cf406d8097004e03a2142c725050a13b440f850b0a4620848e1839302d6046c41182ef079717b440a42efa38e1ddc32182ef0fb2431463942858a1613b436d852280030a1401287f700021c94195c17714e50a1601287f700021c9461a80250fee0004392826b89da059419540f382ee1ddc53b8e150ffe293c1ba805b864214f2000c02504d6000402d817715d9016e3fb802500b60c84000826b0a4a1ca4411837502ee2bac29e87f480b7000413580250e5205dc41c400184d6000401287f70e52016c19083750a4a208c276882906ea0594292882309da36fc3fe853d19a1016e276805b1b7e1fe202dc4ed07261cf4a3c805b0a4a208c8e38777109e18141e58631030a0b8c07987c319a109ae01287250fed000601287290fee05dc392852510461ddc000873b10721ab418d839921b604cc09d82a106ea05dc1358f4902ce00743c581a7050920e65758a87021a2b4239dc7f70d5a13b4a3c811b07261cf4059873a8797149441086f50c0a099c1f883730796321a418c6111d55201640692eb1009007e0bb8a6b003e29d2408c5251046471c0bb879a898f2bcc26e82ab877e14f212ec5251046471c276864302ee20343ec8a8c811b02340bb880c811b13b41ca86050c5a213c34385251046471c9758177077a0efc4268373100a196c0d880db098e17d4408820b0b8a04fc90f82ab0cb2023412e481190221e2412e80e503d120be41785251042470c9da891500b613b41cb860524be165441191c70eee36fc08e89270f8520be6df8bfc903f149441191c709da17bc1de83bf103e20a6414882d9b7e3352414c4ed0eee14f46df87fa903f36fc3218cd50fb231122f7c4ed072617bc39e481989da0e54302862d102f004c0728462902b0e6418982a124960a54035801290270f2c5f448018a4a208c3bb88008ecf471c61d8c3925d64c245b6853d17d509ae3fa84dc84bb1d9c135904504ba4102408c3cb147a36fc588480d87962a2a402c3cb14a120061e58e1516bd1ffe1e58a688ffb1494411877709da1fd46df8e15171106ae00e86ab04a2093c11180650356005a3fdce1517191fe61e58c448fef147425e8025077e45ba3f6d2a720510cae2928821237e470c539832b07964ed470683c917c91ca6394871b00491ca6255871f0049137670a8a66857b46fc8e18517057a4ed470684dd0e5112ae3f680250a12)) (q (ReplayFast.packedGroup 6 0x11f62768467106e208c3bb8e150c462e642428bd681e713b4a66847d0a42208441191c30eee471c26e8e1501e651045e3447d89da11f42908821104646fc3bb91c71c2a1274965917b149d127670a84ed14ba2f145b28911072e4e9c1618e0d016e047434587c288fb119c41b88211046470c3bb85b51c2a298a233c4db1b29036e3cb80da886305dc68b402789da05dc0138d1482771a3442740db80025334276813b01b62bcc5598e110a420ddc54684311045036e00094cd027613b406d85211046113c6cc8c3b07970e4c24140db8002533409d84ed0a4620848e180db1a0a510460640db89da533429188230eee39141bb80db0726120c63e84311b3104ee276813b0a42208441191bf0eee471c722846708fa45ec5368a7707961e6a23ecaa915ba0f2c5414467955e2bbc1e58a8888630c4c29e413b89da0e5c241846708621814708852124be0b0c2ca88230d0e1a2408d811d02461ddc8e3844f027616dc681443189da0e5c241843124c9119e27683970906148c6dd84671042208c343859523861ddc8e393b51c8a046c08e812308621a2409d85b7130a1f0c68144318eee1af46808d9507970c4c3d7413b98f6254c04f4001879600946b18411000101ce1b284f10a160e2424e40018002009409d843119de11f455283a3019a378c9618131026e01cc099447d89e2034409980071b7e3242218c13b004a1d8a1d4ce45189104ce6778b8f19c61424099407399220e44284821f242a00749c3862d23ba1c4c0398c4885531ca439d425d89aa33aa10bcacb196a13c46df41fb8e9e2a9209dc177004a07ec09d8acb0a16085c2688d4e842f142c410882323861ddc92a8465196a31a438d831b06ea0a847048d68827700940fd813b0a121c6c564808b157d04ee0fd8509000204ec0128217104213446a542178736470ca09925506a216cc65741fb82760094562802503f6000409d84f11b7e142c65784f10a42208c7088c6507ce1ddc5dc85b91a9d07ee09d8025158a04ec01281fb042e14cc657421782760094000850909e23844290847d18c907ee0128d6082771c940bb802503f605dc38f8001004a04ec278839b04ae172425894bb04ba0abc15482171aca14cc659421784ae10c42998217075110c61b889d5196216e49c4812510de4ad43d590bf0d3a1a5c2b485f90bc10aa65da85331705097627885090862097429982a90a4117265639367152512c610f84f10a120e6ca0983ee82771c7c2788509096204ec29044b18a12078c2788509095f14843c5882088d7391453f44319c8a319a154ccb3042f259c257413b9046208418993eb090a2b2206ac1a1042d009609d8001074603346f192c302360f2c01284310b9203543e28d8106c63ed206ac4ed1c261f845c440a3a58604c409b801d1bc6054c15440258faa0f2c09d800102ee03346f180a301aa11ac64c8d13172e336c1c885091c2a12c401240d582760f2c0bb8d13000204ec1e580a309da142429188230eee20943b78177074603343da92c281470e8c06692c3026e04c40bb8de3043e485400e93870c5a4774051846b01d2021466d40a39bc613b405180d48fab0f2c09d81770fb510c61d180cd1bc64b0c09b821f0faa4e1a154c37f0b06092c15484308fab4b0c0988137003a03a404084308f8b2e3419e8bbc8a8f021407440a38a12151c29180a318791eb61c58e128f2f05dc8ba47738ee636b23c8c63b27291e2e1df93ea8ebb0e7c946473d87162bc218ec31d039202149fd40458006011209dc13b1a651cee38b882310561cec3a8875d10c91cee3bb8ab11ea204a2394c50b1042208c41591c30ea24954a5c821f193e3274a09833f23e51c0e3bb8d191c8a47cc1bd8c548a4b38543d68b9c88db034499e41c1952a4d9c569413b838204ec000852508da1c6c575446d88da1c6c6d5446d8e36142c1cd846d2386504c92a83510b663342236c4ed0eea391470a8c8708da2f4a36dc8211046470c3bb92550ff5188e7228e1516f5070609d80010a4a070457684ed0c462ba49b38a9a8c47142427686230fe61482311c3e70e06384454541c18a4a04ec00086230382142c276852110461ddc70a8bd48383142c000839b09da0ddc10f86db0e521bdc290847900de3cbc74785f50c36014c7508ebd003a03240e0472980021b6c276882c8e1b142c70846db87ce1b6c381c0d1000d1b6e2858e111919188e285839b09da188c4108823238646fca09877724aa4ed4706821f1c8a385408d868716f216dc5c446238a16188a292c0010276149436d871f15e51b6e284832b0c46208c3bb8e150c871c7c53245ed9c8a38545284525800204ec285832b0a4a188c41187770bd9188e27685208bdb385438f8bda8a4b142c386850b09da0fbe410852082770fbc09d80010a4a17b42848aec8bdb14942f2c08b15a114961b984390736142c2928bd505ea504c9c48351171216ce18d8f6a85eb0dcc27682f48a4b142c04593e91b01131e7228e1516fd12ae092838f0fb911e6410882323861ddc92a8e4518890fbe392813b8796000412b848f07de04ec41187771f562c5c10e8f94827713b429085250a1204ea1f7c3ef08722f421f7cae927d236a210ed3e108720ea410e882110462dfc47b91c3237e1ddc8e393b525fa3834091811d0b2a1f0a10ed3e125560dcc21c86f309da) (q (ReplayFast.packedGroup 6 0xaec81d822108e2048407f8051013e1a442d886c688772bcc8f98a7888270e1c3d143cd85422bcc52683b9862a3822195c2a100e62b7c1d0832b1852087c36780cd00ba2cb413d84d9008605d42d483b886570e1c17ac56d1ae5087615083a102a6160c110837b1e9a0872155c2f509da0aac283852110461ddc1958821238653041e68e4515190f3685c846519110cae2328bea855713b41558c290b7a42e46c942f589da0e1c15585070e961482155c3d718f90aa61a8834305ad0a0e3a08558817f14e405f427d879a007a12fc67504f908ee34f92be829f16dc2bd865100e24aa49cc41298876122200fc01f0252053c689421d862e19d47a493b9005e048486d414f800213b40bb94cd0a42208c3bb814f043a08ec12f86db09b9097e1df806e8477208c3bb8e4508f22a3210ec17709da364c3f183cb15d9053e27694cd0a42208c3bb8e451c2a053c64483e717a9053e2768d9315da0f2c61a4129803e13b4000851d0a1204a40be8cff0a4220848df8dfd193213b4284852110461ddc70a8e45029e03346278b9706f6001c8f98d10829f13b4284852110461ddc72284ed0a12148441187771c2a0e8441091bf02a6301c6278b9722f60dec1508d0f019e21cc18b812f026a382468885830cea4ee403241298a1213b40bb812900b6148441091bf1bfa2a6c27685090a42208c3bb8821237e016c72287770fe22a1c1bb83e7062629cc29e917b15d61c6c574412982ee04a40bb814f02ee142427684af15b1053e2768ad9029e30920d9d2fd052e4f3a0a7c5090a4251e4427882302361a1c3bb85b7098504a62768cc11b7e2b6203bcdfd14d645ec54e4027819601fc074401f8002009c00f84ed0e4a4d94094814f00ee20dc4108823237e1ddc3db877d1bfa535418b82a10e2e1ddc70a8b9b1f1238220a7d0b9025304a40a788371042208c8e1877728e616d43be414fa6ca01de5c98e150eee208c03b412989da1c5c0a788371042208c15481291eb21c0a0a7d3651a0a2aa468182f523863d6481a8c94803f009c2768001003e054c1d180cd029e4d9429088230eee39140d9877d18aa087c10e9214836713b49b2852110461ddc70a8e45104a1d3441091bf019a0e8c0a981b304762e643db825f0d1a46d440d82a1066218b40af816100ba4d64080809706861b1c36185af0cb60b6c326841301d108ee10f92150c5a206c628821d9cb60dec75e8036836734046258b9326ce396c1bd821f242a32542ed8036829f05dc00fc0270a3a05f400094cd029e20dc0d9871f10461ddc70a91c709da0cac00f84c717b6121436d41b3906e208c3bb8e15104246fc276805b1bfa0cac52985ed05420dd41898e090c85053e000871f299a095c276832b08ce148441187771c2a297410e8bc480b70e5c2414027804e1c5c02d407789a233c202dc001004e016c27681b30476135428388371042208c41287bd0eee471c3b78e4502ee30344d08c9f1a321df462a812b0de60dcc58b91d30e023cf40cd8103087a2c9c3e481b908ea053c17680770d42027a11dc001004e016c0d984ed047620dc4108823237e1ddc8e38dfd1c8a05dc3748735193a30f4302837303620dec31685f50a7a1bac326423b8a120004013828300b506ce27681770476341468c883706e61d844118777238e39148e986ff18aa040432d8317036508ee0bb86bf09da0aac41b8821104646fc3bb91c71c8a385411d8b9b095223f45b18fa903621bfc42785f70bf6127634a847d8d36178211dc17708fa302c11d8bdc88fb14241ca8713086318b46f742ab8a120a0e0bb8d03011633c202dc717299a13b402d828305561f8c1e5872515650aaea668cc71b3211f456f428389da0a0c41b882302520f2c3928c0c85071c94682405b89da016c41b88211046470c8df85b51bfa04a43928a8e82531ddc70a87251562295411d812880b70a0c02d8aa91a06325492382f480b713b429088230eee391470a82ab00b62972155c4ed0a4220848e1925505562fd202dc37715ba016c54142ab89da1dc2141c4ed0a42208c3bb8e451c2a1c946818b93189608ee18b87ae804f009c276800101e605dc9b285211042208c41291bf0eee1ecc3b7823b0506341467d8473021642d435d8489066a10ec81d428389da05dc9b382ab192a0e8414142aba2f646d419890b518050a0e0bb8cf10a36033c81e9436847713b4000802701e605dc9b2852110461ecc28e8d011812345c1ca8605096e33dc31680cf0fca11cc085828326dd03ce28e80db8e3e05f2013c00101b613b411d80f3004e1274258887b1042208c8df877702ee097a013c0f3004e1dca11dc4ed055610c424e84d510f6208c8e381771a32152411d44d582ee341224ec50926ce148441091bf093a45ec0bb8bec893b05dc64a44318862009e2768509004e148c41091bf093a37f40bb8c9a893b05dc68042ab89da533424e8e110a421f8c41184d507962a345798ab306f60aaa26accc71b7e2b7a24ec4ed093a4d9c2908821104646fc26a92cb22f629aa26acbf5198a2a5c22785ee893b127441b8821238646fc6fe85b5153912766618adb1b2a11f692a91c305e9036e00080db09da03cc23e849d096221ec411877702ee1df2258cd9908722f1a24ec4ed0a1238442908821104646fc3bb8e15093a45ec5b58b5f090a2d8a24ec1771725) (ReplayFast.packedGroup 6 0x2dc05a8550857311ec667422da60e4ed2048c2810e3e08b45ca8091067108b6048822d189a310419e8c6c845b0a0438b822d0122325c684844719e508b614080910e2e0ca408a81091c8e0ae41c2829920da08b43e886c5282235ea15cc109022a0da46658cb70cca4f749e684850a6e41ec3bc84b100ea12f43dd85d71cc60ae2116c3690f7208b43d042f19c2a357a048c2810e3e0a0438b8471050202441788bcf079e1c5c1c58b7706c20cbc1d2832b285e297a178c2810e2e02441788c85190205f42cc80cd1bc631d2178c3cf065e02440be80cd1bc611d4146852d20060bc223acb5116aa16645a54471972a31341e78b25093e3422236c4770fa111ae1468289160d118648a846125f90f3e048846d05010e965bb8bcb079e2efa13ac5170e850246140871702fa0e8423582751a12147c6268cfd0a1a1a34048811b029b033c439409182120534048810284eb0e2c13a8c2d19022f2c14483a509ea35da13ac36502fa0e2c1d687cf237e46d43e887770a3e09d2235cd0d18622f3c2ce87d10eee4a546bd42819b3e2f2423a8d07050233240bb8ae1206a11c43c142eb8a66366a140c2811b3e11d46838bc902ee2b842388448850311d468382810e36366a140c281169e31fc5e484851ae90a0623a8d07179231fc6cf849705d605dc570934518560a043ba846a892f11d46838c7f1b3e125c175ccc905d605dc570449788ea341c63f8319092d12c658c82991641119e068851708cd12be18982a1291e177493685a30af512a61b78fb4894330c466781b916a9127e2428cf2812302443b5449782124ff2242c665021e4f7490092f88907111c56740578dea46fc3d483f100ae1c3a23dc4471af511e627c810288ef1ddc2dc8e151a9111d66cf838b0ada35d2238c77708d716e46ba44678852235c273847b023110ee067843a887b033421dc51b0cfd104e0c88a46879b146c0a98429019e43bc27343c98c0e005a1dcc6190ea50ce65c3838506710ed65e7838b06710ea6538875d15090ce62b68bba8657127c1d642f58196003a094c1290f8d0b063828ee483cf13e40f342b786d60ada15fc22125b90aee0508b948307060c0c283f084eb35ac9ee8c74809319bc024425f85021dd211ec0a1047a3852111c22300410976256841a84770b049e3420386fe186c2bb870a83c7087c1cf86dc8267066c0e89245041e039c2d181df23b9040e13a8e44812313048e740578d0e1a0200fc057003e02446b1405783c6015c00f8001020603142088c90818b14241c8869f018a130492f410399ca0e2c2b68d4680af08ec12e81e30206007c02b83a104be0df41508317043a04cc27884770942080a12fc01f09e221ec411882b0eee1d4400883a880af0aec12f810109e2016c43d805715490aee278805b154a0ed453f425d83c6024400f8ce90b32358211dc1e3003e00042088ce483c705dc0818091003e078c56281fb89e2016a0f1c01f0a1200042788ac105761c6c6a94103803e0244081841119d1040e0bb84f10122007c081805b1589040e284801f0002040c6aa40c59bfa04ac11d409189e2000400f80c503c621ec41187770a4e02443ac41e39aae14246a3809109a1040e0458d46818b13c412e871703c621ec41191c70eee20848df882b04ba031400f81fb055e05dc4bc8cef19da37f41b991d3162e1eac4268c91020615a432d83a1042e02fc1a18b8f046217e415f921318010afe37a8395109e1f2c34a869b050507ee0f1887b10461ddc062801f03f5097600f80c503c60afc3cb86f710f620848df817719de33ac12e917b054230043678132857f21ec411877703f705dc1d441e3818a007c000817719c9031615f801f018a1c5c278887b1042208c8e191bf0eee39140f181fb154a2b2c5648375042e37f45494217862e125a0fdc87b1042470c2da872519dd078e23585b518d1031627880c5057e007c38f81fa818b0afc00f84f1018a085c02d85c8818b007c00094cd09e203140f141fb99de016c0fd40c5854221ec411851d0e5e0dd41898e09018a016c56441e390f6208c3bb88212386078c2da8e4518d10afe00094cd003e355c2788ce50002007c56082bb0e4a354a15dc39726ce384492f82c319560f246304275821209d205fc37b02a60e8418b82a124824ee416a8f4d1e920afc01780be84fb0c54925405180a233d204fc31320090146332942a803f09f400f800100a2027c1b282bb106e208c41587770ea23fb43fd42bb8cce384c5e342ab862a1e449fc855f0241027e13e801f0002014404f84ed0a0e14844118777074e149204fcbc700e618dc56f8c29019a38543bb87d10c6e30a42f48b4d267a364a028c4ed00a2027c283852110461ddc1b290b50f460e1465f409f8cce0bd2028c4ed05560cac28385211042208c8e187772982104c02886f705420d940b090b5012e027c3678c22813f29e41a291d680a313b428385211042470ca60841310461ddc150837b06ca058404b8051079a027c1508c3b07722c3a028c36509da141c29088230eee058404b88212386530420982a106f610ec04f8c3b00a20c5c704409f86f6087c2b186ce80a30dec27685070a42208c41091c32982104c415875108760d943bb8161012e0d141d683390706149c0818101104a1d348e38c3b127a1d9c61c94590e023cf432e843d034e))))) (q (q (q (ReplayFast.packedGroup 6 0x56048837f0046047c0518007043a19d438b8193026649ac06480b10372002c07d801501be076498b85a503ae3a9c03881a500c61bb48534063a28644d4852906d226e018c8a240df81be444200ac113059200547d640fb81220dfc011811f0146001c10e86750e2e064c099926b019202c40dc800b01f60b6c16c83510dda1bac1258097222a3a9c0d2841f1a3a079c66c40fb8226005415181d705aa037e37691148017002c05481a703ae092c88883510dd60b6c01e8fa28193078c59240c781523a4a051c00700461ccc05186710cf20a02051c091000e047c011873304de031c058832d0c2a0dfc31a8baf099613a40d380a305ae0d241a882a304a2030404b80a502ea0f1406f80fb2662444414584748147008c048811f0e6609bc063832d0c2a2ebc0d3926b01620dfc080811324ae00540eb80c90696028c12840df894206e406f8b248147008c0488615175e20d431a84e901ce028a064c023012218545d788350c6a13a4265800702ea0394051c0a319ce2c940dc81e9045210fc89140c7800e054c011809106fe1bdc15083a11cf23d3411080c7004203240d382cb0242436c2d583068193008c00383a10122054c1bf82a11e9a031c01086f71cf2088430a824f01520484064822301fe4012137cc051862103c60e42238b4a16a41a940ff804619e433880070742024430a815306fe187417993530d9a1932064c2a1059a044c86d80c9060d031e37b837f1cf208841d082a10c2a18d426684cb0356069c0908175018e03fc1648295060d06ae12790f5015206aa0f1c56d168d047e04880230336078c33a83231dda047a0f1c0910046066c003815306fe1ccc30a8db51f0a375c7a681e3004217140738fe906a5078e30a8f850152066c6eb86351ce2132c0d5d25701c605d2099cc05183a2fdc2b640b1992e2fdc058400782fa001c38d871f19922b841758d9e823f4774191826f023e390a058c56d196d00ce2b88032800f05f438f8ae10046024400383130e361c7c058837f095e367c224877702661c140d59285106a35640f186bb1ae9078e0f1810b1ae9078e83e844520ed06ae048824f012e039c35d81f3168d04ce18982a106b64ee492b811305a216dc064c0150f3d02c615081330162088c72140078dee001c8eb80c902cd064e6838c2b05162d3a051c56d012635ea011c0a302ee1c6c0d580231882320454285331909008e04880a30356008c1cd821f0326078c14c828d09062b8a146d43f2841078e6568a9909f2504c9ed4193832606ae05180230736024410f825706fe1bdc00380c902ce078c2ed81ab03aa0a341d490c119090a3604880a300460e6c10f80070192059c2c1829706fe078c00e824b031e0aac2ed81ab03aa43041468ac28557357c146c4f927a9064e15c8da28047028c38f80a302ee31fc08480231abe2b0c0c9828d09ea3522011cae109f2008c6cf828d9c8a0af43ba402389f239143ba91c3004616d46c340239862008c6c6419398262b0c9a48d508147064c1558c4d0122087c1468c971a1a05f457e80cd074633f4051827a8557064c1469401055615b463642ab8122064c14682ab043e05f406683a304f606dc93e86768557500462083e119590a360488603000d0906068811904fd064e1558193180a339c12084f9189a325c048861505320e341bf8d0d0dea04241b593d502be063c3ba93d10499090668381938482064c38b828c8503033c08b846283270aac194817d17ee042408a906d05020d840c980cf204a09849d184bf07ad0a361558bf705190aae04882ab0c2a0dfc07582b105e22aaa158c2ab01d6024430a837f05620aec1788a8485770e2c048861506fe0aec178c3a1019e053409a812f003a093c12880e9007e019215dc3e115850ac6618838703250aae6838d9f07160a32140c28118250a366ac83e118fd0a061f08be2848331b45f183870ad9064e6af83e11909050e09f81171199036e0568dc6816f02b40a1409185021c7c04883b517290246140809106fa02dc96b865b0a02184c51c871f0482036c0c98d0919e6325c1c8868f2506218443191bf0f661c4425f84c5090e0f445d14193812202dc28082810c2628e406d824106fa4b5c32d8363071615b41d68d77196e1f4c3a6928281b7090437a828101220df405b92d70cb6184c280871f0dee0a3467980db032633f41b7810b09ea143421b85c7101210943bf90cd08ad0a36120828101220df405b92d70cb614043098a390dee036c0c982ab1aee0a346c440db81b60a02155c38b0b3215b46b5424185021c7c6bd8d0d048250042b64241850202dc048837d0c2635ec96b865b0a021bdc12081931b1a0a362dc810b09ea465a120c2810e3e34346bd94430ad9064e73c8de301c6033421540b785021c7c05b8bbb016e2e542078bce816f0a0438b80b70e3e0a0205bc0b702fa34346738d090326325c1c8868f1c2a1dd48df84310e1d064e0be851f016e0a040be80910dee0df473c821919ce0aec6868cfd1a121a341b78e150eea1dec3bc91bf0f4a1d3440d917b0c5a30140669359164a1b1c2d7864d0bea0ac40f88240816f05f405b8363071611b41d640b78502054c048837d0dee02dc178838328020e1c3bb82a11cf230c43e89305044a03341d8828d05562d5205bce131abd02d610d8369056208f448a85ff0326) (ReplayFast.packedGroup 6 0x22a05bc0b701621c7c1578013018a0c4c28584f10a42208441193eb0eee047a062c0b701621c7c0b240b781621c7c0f18af303c613c428481d70a4102c60f1851d02fa078c07c8375029e02c4a6680b7018a13bc07f8d93106e36fc411821719a503fe277805b091503166c881fb1b5502de5758ad9106e069406240b183c6053c05b850b016203fc6d540b183c603e40a780b7072e05740f180b702d60dd4058416b8a16022c2778dbf197105762858bd302d61e0c3bb85b91afd053e07c871b027b078c69940f981f2007a09dc4f102b9029e11280c3085a029c04a40f98442078c15780130a3a1ccc395837507360efc28080d101f2053ca1a84e3039208bc13e934d0276495c92040f981a2087428086b7027a07342a6855301f107361208119039a0f2209ec13d08c609cc08c8fff1d79053e1508375277e19c40a786b303aa0b4432893bc829f0a841ba814e81f3008415280f90fd50886157801301a24d520e0c4f103822b5a10ec5410a860ee209ec27f04f6190431f8351027908269eb882283c7078c00f41e98d4e03a20f1c2af00263d940f141e5881a100c8ce415d8a42208c3bb815c80ef03341d192c3026e04c41e2815900ed035604080d483c705dc28e80bb0e61077601f8f96827b0b0409e41a786de13c40af41a18b96174400b40bb8dee02ea09dc1a1276e1a62099c21f06f61bba05dc501079901de112879c8027004c04681bb034e0324046801300ee04cc39282a10e360c841ba80bb10f651845754133834e0324046801300ee1c940624077837601da062ca9b018a2bb203bc37502661c7c05d887b104601dc15083131c122bcc09d8aee82670dd403b82a1062604cc277946110f504ce00f84f110f62bac5748821104646fc3bb87b322f62b5c2dc927f05ca299a03bc07715ae031454a40778a0e20dc2398821237e202c03b8af102662a820ebc8230eee2b542dc8a64837713c41e540258e8e2082009c08d0192069c009802503761c7c00f872503ad0766704926483af0e4c28584f10a4220844118777238e075c58b87ab109a025c2fa853509ae1d1a0ebc2c3023636646df925f08a633120ddc71f15ba53340458acc804b0324009802503ae06ec56c41d781b6007a012c0c9011a069c0098ad9004a06ee285848b1b2100965e0871b09e20e4c285836f0a4236fc4108cc107320a841898f6b09e2142c29082c31b7e208c08d8cc70eee0e6415083070b6e057c2d5934d0375004e00984350049004e0098001011905ae0b5925502360edc66840018002072e2788393274e02cc9aa41658a1613c429088230eee36fc65e85b91715004e0d380c900261c9438d80b795d62bb428485e48027069c04680c9016e1c7c0098af115de03ee284808b15a5004e05b8013099e0e5428484f1109e08249b385210d161a2431788230eee471c07d8371217e11bc32d84c91529004e000871f09e22bcc104862d0026235a05bc0b715d2059457540b7800214040e580b714c1072e576850909e2148441187770b722b420dfc50915e106e6143913a817713bc2758ad48163085c224408d811a032453480bb17c202c45f484ef00b62faa058c1b90e3602c20dcc08d17ce02ec5f0808d019229a49658bea8177023400f80c914d22fac1cb84f1032502c604680c914d201cc5ee408d819202340d380b106421c5c0dc80bb037e13bc28585211b7e20840eb91c317ea16d45ff41bf987606fc6138821106d02ee0dc80b1003e1c5c0e584ef0a1614840eb80ba8397142c0e540bb8a1614846df8821238646fc13a8bfe81631c6c0dc8321016213bc28585210176075e4118375042d02c628580b083970c84058cc3b016206fe8e181bf17fa0e642e141b994f2142438d8a77011629ba05dc4ef0175069610b8822811b03240d3808d0e3e069453a8c370a16022c60f41a58e3e0dd427881a50a1636fc29088211046470c8df8777238e06e41cc82a1062638247b58c3a83732ffc5fe8927122a4ed497e8e0d162e474c42687ab0112048c08e85e70d121a2c018865f0aa10696278837514ee29e428493670a4211a4535408d819202340d341938ace3d149d3408d811a29d42788c390a1636fc2908bfb078e2082046c01f0a3a0694395801f0a0202dc285808d07320a8418984f10a4220844118f6b0eee2db42dc8c22811b142c2788dbf0a42064c0468bf2834b06e40d28a76837313c453c85090a42208c3bb8a6f0d7616e404b8dc7149d02c641080b083570a5416841a7819234ca0d2d2ab14dd064e5b68b6926ce2d820bac54f1fde3f2a099c12b0d26126a08fcd850b722f6a07fc08b1b0103ee28484f10a42208c8e386050dea0dcc0d886ff0776156a06fc56d18dd034e056861728e20e02064c43b003d02d61b280cf0b1e18b494440b189a23082051c0ad0c2e07741c040918a221bd41c9821b06d238543ba91c3237e0fc49da8915052e0a7414d811b06161a1c38a86310c5e098405a40639e6e3daa011c36909f208f419d93d4802b297c2098a848017020c03f800e800f024406d809106fe1bdc011800702a6002c10f805d019a0e8c0f28ebd0b1a09ec79780a9003a16a40e580710d56034c11d84cb2969002e00381770146047c0488023000e087438b81930cea0dfc09980b124d603240dc800b002a20d41f684170c36132c126834b0355)) (q (ReplayFast.packedGroup 6 0x50021b8c001222d0d860008a1486a700045b3434f800229c219ec001185d0cee0008d9c86730004507432d80023682195c0011ab90c360008d5a860f00046b542f580023102179c00119450bc60008c9685d7000466542e58002333216cc001159d0b5e0008cb685ab000467942d180023072167c0011af10b360008d7a859700045df42c9800234ba161c0011aa10b060008cfc857f00046c342bd8002362a15dc001156d0ae60008ac28563000454c42ab80022a12152c00115c50a8e0008ae0853b0004685429b8002339a14ac00119b10a4e0008d06851f0004684428d80022dda142c00118c50a0e0008c6c8503000463a427d8002313213ac00118fd09be0008c8084c3000464142518002321211ec001170d08ee0008bcc846b000452f422f80022ec2114c0011729088e0008bc8844300045dd421d80022f2a10bc00115f108260008b2483f700045a941e980022cf20ebc001169d07560008c12839b000461541cb800230120e0c001185906fe0008d58837700046ba41b1800233220d2c0011b35064e0008ae4828b000469c413b8002343208fc00115cd04360008d9e820700046af40f980023692079c0011b4503b60008c30819b00045e740c9800234d205dc0011a7502d600089b48157000468e409d800234da047c00118b102362a281888117144418640798a220e2409291c524aa0ccc91040538716023a009c5f50c22014c009407380e6344203bc127021650e41988fb480e70004685817915620004685852f0e46345468c92cb0a220e5c1868d02802f1be437d801680df0d94960405b867e4022022c6e7046a08dc800402580024f645bb40158002005200fc51509cd00060378001003e01140eb802500ee142402d808b008a01cc63540778002007c0228073004a075c63e405b8002007c022805b0e3e01cc01281d718f5016e00f80011a66033402d837300f2023403b80ab01d200ec2fa81b0811b01e4284805b01160114039802518d501e602d80011a66033400f804500e6009463e8c5500ee50bc0558c4501d20e1472785f50075016e0228001003e34cc0d280cd00e613c4012805b00f201dca1780ab01d200ec3098c53028a3efc621407980e61044625405b819a323463e861300ee02ac01d80e8808b01140bb805b0dfa1474398405b808a05dc02d8045003e009403c80b518a501e602280bb003d016e022801f004a02ec6464045804a2a1c0228509004a016c0458c6e80b7011402d84f10119016e278804500b6142400f80250002095c63d81c116ea01e42688c6a808b0094546850b039a0094000801f191a07045bf836f09e202740858c72804b16ec3868045019200940bb81fa804b13c423287770fa20004012810d197e040c2b0811b01d903263868045003e000437b850109e211943bc87770f761f4441185210192040c16785610236196c076837902ee1c2ca6685f50c32014c23340ed9bea2aca064c3cd154101162dd8044811b0e5c0c9801e808b007c000836b09e211940848777013a208c2908045285e03e45764045803e10f4a66402589e234641498cd48027087c1cf85db006e087c1cf85db23ee075402280670499000606480010026023453c850908ca1ddc41184d114dd004e01285090002004c07681bf09de14249b193de81db009428480010026007c27880ed15162a04085813b07862a1a076c3950a1211941eb8777104613445688aa70e3e2b52012c00100262a340fd800115ae00040098a8d09d6082408f871b15e10006000870d011900060098001004a007c285808b09de016c0768c6b0a2e1d1c1f740ed89de0dcc0f440258002004c285808b06e613bc0f48c7280030004076801300e6007c28580f30e1a31ec0128c7081db06ec00f8013039613cc63b84f106d60272000c0130376000463e80ed1ae508260098a8d156609141eb41fb95e6043456b402589a2145c01241e9821202720f1c6ab1cad076610f837724060d14306406181ca01820ebc0d109750706056861f06fe47a2039c28f0a0e01cc03781c1039b022c63941c1851e032428384ef00de016c0dfc08b150101ce14780c900de01cc38f8a8b03f63232039c28f019201bc0398a7b03f63152039c28f019201bc0df80730e2e2a2a0dfc06f00e62a342cc8a88834b03341d186a3043e02b41c081a50aba18ec0f4827a834f470c8df8460834b185c1c0814f015a41620bac0a505e903fe34f80fe82d707840ba416586a208ea01dc03b2761057627a927e829f028ca1e4133815204ca087c08d17c5004e1578012814b029415f40ed86d613ac087809d8a16082429040799042470c9da88230eee13c41b781a729be027407691c30dea0e5c0c18078816f02dc4fb413d84360a1208fd3dd0eee208c3ad834e81ff1a146fe40fb889a085a07cc505018b10a497140b78dea0eea03cd3b500f22452058d33f0b524842037c01f0a3a0abc00981e3016205f41bd821f073601bc05683450dc102c609e80c5016e02c415780130a1613bc290882306ea1c9415784270a1613bc2908823238e20846df86f307360dcc04587ab109a32ec5c285fd0bf2197465f91bf23860e5ca0993b525fa383410c811d0b2a0eec14183f0818b02dc058872503c60314150831301f203ec57840f989de0dd40f184cf0a120762062c0b10e4a078c0e092ab037e) (q (ReplayFast.packedGroup 6 0x1c01c80a781f200ee9f080f2807305dc0bd80070e4a00140fe803707524fac3ba93dd27be0b3a01bc17b000e05dc13482610556094427d93e927d60a340cb877510de11640a794df27061eaa002c037001a0ef4002401f89fa10a400f400d873e472a002c17b000e00dc1348039001a029c00282210172072401d80d7022218f41be4111a27e45dc0f881f521c200fc7e640d7807608840cb8649048e20cc1be90e122f2064415983db047502e61cf803704b100ee0fd8217087207a201bc27303bd001601c800d02b20014053839f0bb600dc596839f04f6176c0bd800704d20e9c074803b0106191c2df829101721afc06f83bb037502e610884bd017246c201bc039001a0564053817b000e09a4072827901ae0834088845507be0f8c7e0803702d6075a088c20d0bea191c2df92a502d6013c1e681fa81af50f470c82150b7e1152053c39f043e059c00e85db23d2092c2c0866d048100e6134803906a20a9c088800f01ba029c17f8b2d01ae00743c740d782f6001c0d681970442035c0b881ae81af08840a480d70c920df20b8c0e702e108863238626835f08eca07822082e304240228170832f098414684390509035e0f9814903f6085c30081e88073035c0bd800702ee18b41cf826906120c2c0e4827904e6046c950835d0bb6000c02182c5032e196c0d7803901ce07cc084829e858b0aac92982508073196c148803904764f2c146426982f6001c0bb83e704d208ec11a845b01990a7e06c81fa84d309a41ce817b02ee0a8c0bd845b021909b6003872a84d305ec0038177032603e4126c4490eee16e4167423da7ba0b3a046c545011a0f9460841bd8212037a0c2d083030a42220d4c3e528ce09a20c0c18119b906161fe907e83034cac6704131a2ca45a41ff8fc6820f14bc7be40f581da072c1ca813a81db0e2c1c380ec81df027405d868f05e5031e30782c480df4aac141406b82160a0a033c067000e033c0bb813100de01ac130935501370f84195406b80de05dc09880cf1bc6019c2c4806a80df05dc09880cf1bc60de2035c2f5070a1032033c0cf02ee04c46f1837900de0294033810d0792014c03680970bea016c04d4067819e01bc6f18177000e42e4033806b0e5d026e06383c480d7175419187071cbe01ac3414067819e01bc85c8de302ee1e2404c86a500ce170435480f480cf02941bd80cf027e019c0d4824d018e0d2c1e24099800e1cba037c06f019e378c0bb813106f2026404d8f650ada0b4204dc56d037502660678de302ee04c41bc800701320fbc1e4409980de033c6f1817702620de404c839d06a607540009444813301bc0678de302ee04c41bc8007013603a404080ef067a0d4c0ea809900da08dca2240ef87460d5c1e2409b80de05dc09880cf000e025c04c83a3242618f49b683510686522ca3a409981da014c19e406f800e05dc09882b5019e378c1bc82af00de09b417e8185000e0d940bb82e30f9e1f448df83f10eee471ca16818123a62c5c3d5884d01de041c2b48653013208f414f85f90a7d02660c082e10c5e155c0de88430132026c99642fd82ee04c40678de306f2086c208426d800e0ee4144840480df0de4066828900de0b320c2c1770262033c6f182fd000e0d941bc82e30fa2471c19f84fb1f1e1c042b4837d0ca6001c17187d10eee1f3c3d491bf030a0de41578e0504da18c4317855910b219ac35f872e84db1ddc58b809704ae1c3c136828b051203a411e8217045e01f4347844f0d060874191911c867f001c0bb8131019e378c17187d10eee1f3c3d483e90c5a09b4144841685fb001c1b282b506f205dc1f887cf05c7167417e42b58dea1bcc07c42558c3209520c7c27d05aa503c14e4137a2ce45bc20391728263033c6f182f1000e01cc09d8425039637bc0988229043618b41b982d507221bd485a8775237e0fc438782e31f6904c620f80cf0a3204c409b90ef094504c605282931bde033c098801d001e03a401f8647049d04c605282931bde18e4316800700e60dcc09d80cf1bc60bc41c8800d02620f141a4833f06964c0c08083db23a603642fa87750ef2196c12691bf0f76063c38782b50d0e09f432c875e884b0a4c00380730c7a1a8c7b2829a883f0a3c003807306e604ec0678de305e21a3c79982d4882f38141104413862a1242208c56d044110362b68282880b01bc16743ef86fa01b21e7c4011fcd08161e78405040a165a1e9c83505b615fc42843d1a55601ca1e5cd6d079635f21e7c405079e10241fd8fdc879f3f54201918084a70dfc3058252837f06fc1e7817b19d10f3e6b1838b0ed10f3608083da87971ae40aec15d02f21664576415d800e06ec1b2833b2192198443a880702b90f26003833a878f1a341e1c38b1d0d0eeea0783bb05260cec38d81a487770eec68787191a210eee39387211b4d0ee6003823a81f70c5c15087cf01f61f421dbc39716450ed6256808a847f0dbc3d3823e86ab13f45d14149a15a41f40a48fcc85a70d5400182d2856b0a6408482b487630aac1d4c19327c20a9214dc29b087208a217ec23b04520bf411e43a5a4d2118a1a0c341240909d60a283d3059d037e06f8a8702f209d206fc3a5189e0e2406f43a582f609d2000c00108d5001e00080068423000410840b9800202e21c6c0011cd90e0e000942886fb00049d643798002) (ReplayFast.packedGroup 6 0x1074102804480bb3044022c0ab00ba023c022805d01560a5438e8cda811f017405582950e46336a02ec17b00061c9438f809d017605149f0808f01621ddc8e391d3109a040432d835b00ba14cc07540b180061c7c0a28725013a4f8404780bb016203ae0bb82ba816314cc224805c815702c405583890f9902ae058818d015502d618a80f0816302c405a871d015502d605a80eb015602c40778723013903be1c5856d135a00c2075c38b0ada34aa05ac0ab02f20e2c2b68ab481630e2c3ef40ab817602ac03380ab000e05141b382c90a1a10c49d140ab800e05141b382bb01563c0c16440ab85761444003814507160d9c05a83ad061e0f0c9d187cf0fa20474091862d0b2a470c3bb91c7122a02cc46b87c30155027604e80b102f63372058c0b11a521cdc55c40b182f20272018c36707160eb43e791bf25fa14448e18e7f061e1f448e3877723a61eac4268b170ad2197401882c702460474044868b0bce154203cc179000d01ae084806a80e314341e3405d80ba323c179817915220e242b68ca080bb05ec179404599ba335c9558cde802303ac36b842101d61b5c00680b105f201c498f805d036e046c0778179023606dc17c805d00e202c498f921f03f2487490d801119520114191832518ba19dc6704045808a0c7c670853b1a5901166a18ca918ba0a649e68d2c802303bc6e18045002201e407e93b50f0a1efc17682e70d1e0a6462d40fd94fa2ae42238ab480f30c7c03c8aa315721a3c9bb835f06ce0d8c16d8abb14ae19c40f14079a76a1e143df82ed00f20602008cdc3152214449da91c30f9e03f418f8011191d03f61948c3f0fba1c8465340459b861c641918325008a2a446478ca70a220c9a022c04505ce1f043df87870fa64ed407f404586660a6453e8045188d03be03382bb01760bcc07e8383276a03bc3c283230f7e4bec04740ff877e174c55140fd857602ec17985111d824952058c05d0b5602c2075c2f900e207fc2f8805d26c217ca02ec6d700ba108407582f9036e046c07e82f902f2050207ec2c905e603fc05d405d8dae0be403881ff21fe432c1a681410be207140aa80fd0d4605e420c80070006017432683590dc605cc22540eb8dae0be41fc800d03fe071206bd09105b1032615083990355030e34783910dea0a648df87bd04ca0fc438782e9069e086498d409f86ea027a05cc64f0bce1a7432b406189f21ecc3bb90b5021611cc19a8128808b14441874023867a08ec19581fb050e0644011404385360a7201dc3730e910056003803b002a064c07c82e5053a019c15e850d0d3e4a6c19983c2807700540038177032500de128853304dd005607580030e3e1c9407c82e50a660cb2001c3c9006e000c00a81b0806f037c05c83750792000c0d8826d064205dc1518373006e1e0c81a810c806f0f2427d91c70e021ddc58b800303620e3c3798e09052e1e8411887af0445000e01d80df00860114151810d0a22000c0e6839300760f2406f826b006d0116086803b02ee0a4c06183c8807702e408683c902ee116c151403787921bcc003806101be0db406482a300760e640028037039a06949ef83930eea043402291c3237e1444356816d03660c2a01dc3c901be00ec14940c981be05dc021c0430525030e2c580de80c3018405cc0070e61018618d826c80870f2401dc233037500de19d92ab037500560ca81ba8027019c160400da66607941e78fda800b05ec001c00d0e4a09a4009826f000609a4002868702ee0aac1288e0d10fe471c8628282802705dc0068013000609a41b68037014600ec15280150cc6479443a87bb283d00ee001803b000a1a1c706887f0eee4f7c001403782ee000c0028687006e0ae408183c1061900de00184fb02ee010c01b87d901e64fa41524043801a0e6c177886f237e05dc0028687008603347068234808710e4001403789ee4bac3ec821c801b018410f800d02ce0ddc00180050736034401b827b00860c02030c01300c2075a022c10d0546037c02282be80c309a4002801301720c6c368816b060a1ab4030800725e6400c7f780c3029102e600182690171030ea1e837c80c307cc1c68060817306949f080de80270c640e48007000a09a400980b90e560c7436886d3041e386409b80c881730c641cd800501860d447008225044e001c0e4801302ee09a439280b926b2039410a820d038e173c3578651036902e62d380b9041e1c240da87392671030e0e48007165a4bb4072821501731b44324872a808b13ec1db4003800e000c0fd817703264d1407c4003800e09a4130800503c204240228003002608ec82a8833200602e40f5831b0421004e002839b06ee087c0a391f701c6030c2d392030b02076400982708007000c0e982fb0caa02e411d8377043e0c0205cc1e104564bcc4199003249e06b40888ff3046e41b2022c269000e09840848005008a0bec05c823b0322417205cc00505f6074c1bb821f0496059c18080e703863b8a022c007008a08ec1bb821f0d810116003833b04d2001c13081910172153c2aa90c701ca039c022864504fd02e6134800704c20c6c1968485059d00e627f8006806f0c6c37e872a800b0efc134803701be00dc0bd800702ee0014134910f03fa0e7c19d838d054613ec9ef93d50eea0a5c8e1830b02364ed40864037800a07f4392803702f6)))) (q (q (ReplayFast.packedGroup 6 0xc542ea80d50a8e0fac02e802f0f3a115434c8105030e48da017c503009e10cc01786290de248dc0248032809f013c24082a9012901e603c8177053a0b3c20780f880c313d408584730a1a049c1cb85b5164615ac2b287830f0a1a543bb87b30ede203c35d848902961264030856f006a01f405987450cd1028e2b6803a8073084425b80388137461c7f1807d233101c604293c0809712cc20d403d82fa007415a83650742019c04e8001047603e415e833d019201c4144859d04360cac19687cf07d20c5c316804a80030274076843b00da031c21d809d00ce0abc04d8001007a10e414481d4807b0c5401e83a1029a033c033851b06ca0b2c038821d0baa0354a598120813713ec1b283af2296036c3e787d10ad2060c3bb90b5013608bc16585f700e2127474b409b86ca0ebc3e88777216a1f3c0c184fb229615a421c85f904360b0c1f880711d2e194c23e401d82fa0e8404d80a5029a033c09a812f024200740748781062e1cba04dc0dd01f209841c580a3013503761d080a5013a053406780ed026a04bc090801d03ba05fc12740a3807a02b406780d30a8e028a06dc1d5288a0d4a05dc27d27c20a3a01cc62b00d60454845401f81ba007c01c818a81630704075810e80a74aac01d40238046098201dcad105b22b5c01d8a5b00a602ea01dcad705b205ec55380b100762afa05dc17b154d02c63d68ad680770b640588a6f01de296c144871d0075014e0048ad50716036c01d8ad5049221e43d585f500a6025c7c29059148a0a2c537403b95aa00ec52d80bb157e0e2c16c857d26a100ee56882d9007603be27e80ad0c2e4d5a01dcad509f60e2c55f81e70756110c222803b106a452206dc589150103462a582548193001c039833d0c6e08ea063c0cd0872040a03dc3f900f5030e1fc83d881670fe493140a987f20fd2049c3f9252101162048044811b101c022408788060112040c401008901f61ff804480d30ff4022405b87f6011202bc3130191015628b80c6809f0d1c169404b872a015a000c00106a60a2c10b403786e613ec01b82a50562047c15587d9018621ba01bc037007f03cc9f08250806f144401b82eb27c20bd201bc4ab006d00f60bc8002807311fc08c40338c9a000a010cc1108460112004c009015200840ce824f0e0a001c00480a900420dfc01c852f007a012c04080db02f2067412782530daa06a401f8651214e0fe41a083d30e3a00ca01fc421034217ac2a592b91ef900ce0de8f9f1fee422c82b906500aa00ca01ec007001202a4010837f0a5e1c640ce824b010203a405986d501b605e438e804f022a3bb418a92b9007a011404684a701ed00f60048007015205e4010819d01020dfc38c80e901661b5412e80f68043001c004871d00421afc01f803d0096016a01fc0070e3a05ec01086bf007e0cbc29781bd20f500fe00480a9000e1c7401086bf0f6200fc026805b8a5e106c02285e3182100861bf800900b60084003871d00a235f202dc0a9026647a410f93ed07a9014638c80068043001c0bc817b0e3a021c38c8d0e8013001c38e8021001203a40688719007203c4028808506fe01f402d870b0c3601a2043c2450ad901f62a08069874a106202dc34506fe1bdc382824f00b605942c290610ce2102a028c00900a203440228021001203a40788107000e034438c80450042002407480f102f61c74877807d25ca01a4a4480ff030901f6003851500421c74052800901d2034403e90ef0e320dfc00780870d6a066c18a94650daa040492b8795094a001c06d8021001203a403a817902f61c740a8876d0eee024a03ec00921de034402280070042002408a871901b603a4078817b014a1c7409b8329065e01f40079293023603ba083c705049e492409b40ef837e11e406f40d18a5e001a004c0d1000e1c6400440d181ca05d4010834501e2001c28a803906fe1bdc22e808f09ce1e642d0847f0e7d02ae556812719fd0026004800701ca0344059817901e203dc12e80ab00890026003852f01b603940ba80d1016605e4078871d001203dc12e86e5008a023407740f7800e05ec06d871d01ee1ddc04980ff821603f61e58cf481ef1c743c187d101fa2ab47258cfe8013001c29780db01ca05d4068802102f203c40bd80a50e3a0dfc080800901ee023c083841b0f3206242f182070402024c125877706961f4418880fd155a326468785331a2503f61228864812706fc27c84d302be2ab467f833128710086071802080a3001c38c8039040603f2010c00706fe024c38c8213012e03c438e80e70a5e03fc12e810d084648ec0288021033610bc1568e7480a3036c003871902f61c7402881be81ff001c38c8039008a044410180fe82230444022409381e2024a07fc52f1821024e003861b0e32024c08e80450972039c07180fe823b001c07393288127024c08e405181be06f4028409381ce0972028c4f906d6058c3bc87bb100e01440ad8093066e36a415b8d8080a3343c0288cfe823b011407380e3022314bc07f410d88c6168404740ff982203f6814846281e3036c078861b07d903c61bf800701b64a6410940ef808a144c99f933501ca117c3f68c1081d74f8419e40c589f613e438f832a80df01bc13740bb95aa10e452d40b18a2a0312055c1311f8a3f0c2019162801b10840068044813b05e49bd8002811f) (ReplayFast.packedGroup 6 0x1d949069229018611440cc402b800e013c002800d010a01fc07280e7234e414480e859100be022404987e90fde4aec9af80bd00ae095c43687e48053167c025400b800a055c0aa800b1ba5004600380472162016c03a800d0dd601140278059000a0044014802b00360f742c3807b0eae1d549149261000a004c0a0848f0152008429887928057081c98c4029802201d416f82f7009a014c1ee80290056081c7c9901d1ca60174805404d802215e42c3804d00020fb2029d12b00b2014c002405d84863b32023c04700b7001c8b74047808e001c8a9405384ee418a023c007008e07bc00d811b00ea014a023c11b00ea011c1ee800700a700347c99498808f0014027805900f61d54930805300ea011c00391ad001a44ac36c82fb04024c62029c4950b3602a2023d2610fae167c023404f800e4662025c09304b64d0a023d2ff025602a2001c007000602142ec800c807f2abc093803e808700cc0108047008601ca023c0470716028a023caf30087014c0108015155e010c051403f9732345c1168aae804b01741e8805a803f00ec6788d711ae627840188d6e802f33fc02e8d6c801f4b2c67d4001804a078401f801d001e0004912806509be03840258d30801f001c01f80e5004a003c00e803f03c2003432485790b42177c00b83df003e17ac2e6400f82aa055c11c85f5000200949ab8047001e10a40274067807e00942e64065807e009491280e1011d018e1c4808a808b106c022405d8b7a15b202dcd9715b634041cb856c80ab36042b68d12809f032c027404387121cf2020cdab1afe0184575403995b205745744005800e000e002800300820b740738042800b000c00280e9007e46da013c38b00d90016001800d0af20f94071800d003a00e41ea85ea8007011401380e7000a06fc0018440804f015429480448007000c2ba864b004e4cdc31280090c41015e8d3915320a2209c8954003800e01543398002808b026c0228fd300b63f6a022c09b010e01148bf405580aa461c8bf80812325015602a919900d2469a02ac05b011a4672000c3550001012e0258000803f007c000404fa50e0002024c3b50001010e2878000807f217c000403d8926000201cce3b000100de256800080671c7400040278a560002012c4fd0001008e0f680090f1900860bd8000803b062c00040158e460002009c1790001001e2978000800b489c0004003800214bc00640018006004c3928001000a03cc00e80148003001400a8001004614440028013002a000401b82af000e0ce41759035024a13943c1878724a6471c441884d0f5602e470640198c6218bc2f04007802a14cc95582d6800b0004003801900260014010819301f209341dc40218026001418983750542000470480210892008e02982a4804303cc00ed2ab05990016003802504c200040c980130046008400280b106e250ec00e82bc804b008c01085f5000e00043d5886f238600fc01282ab0b6a00741404025804217d436f401d803a0152011c0210bea004c00c80230002001c00280b106e200cc0cb40238772001c1308369000a02c410d800103260cac07c80a109f204240b0825f047d00860008007002600140588371073200640108025004e00cc0c9836107720cac0488319004500ce003803327c204f410e402780020dc400380f9019a04f408140258042001c05380210002001c00c802503260a9411a866323ca21dc1d9862b00d6045406b9075046e423a012c0070072008400385170422001c3a3806b0eea036411e4021800e01bc1304019804e0a840008007004202641cc83130032066c05a8e43070201c40c980f9059e196c0128f6b1006123200cc007007a4b940b3831307320a841bd805700324bdc9dc88310cf6477c0ed8632807b0c4c1cc82a106f6010a010c03d000e0014010807280870d6c785944b0826477c3198f130b6d006692b831307320a841bd835b013e3c2c209932123be0064319402780860004003800501620dc415a8027007e03e2013c00706ee009c3158048804f001c30b80ad01a644cc057802700ca00e408a86e48093001c00083b1000a02c4062804904c209bc14292cb0502152c02e862d022e4bf443f8f3d033e0efc027405d800e00041d883bf009e082c0a1813f0c96074435885ac809f0dcc0d3877510de05843808097205a17d49f3917080930e641b58e450eea470c8df891525fa099c1df8062808700f400380bb00e500f61d3801382fa00060bb809d01ea00f400980010ada0b32000c001013a03d401e8013008615b416b40439bfa019c2b6830680270004178813b1bfa004a01ec001002a0dcc04e80f510fe22143bb875123a60eb408582d480670cac9f0830c805f0b540bc803b19f60fdc67c871d19e900b685e80d0804b09d4195401d8c56152a000c00302ee000403c86fd031e027407a800100d601e427d86fd07ae474c08787770efe1f4443c801d0b3a0092000c17700f21bf40008317007a008616a92ab051d00060bb809d0002098c09a816f004201e437e81770002027439783a1005a1b2c369803d017e082411481b903950086436846280030e840a683150542073c03c86fd0de60e840a98139025e1cbc2ea80d50182044c2098173004212d42a381590002010a010c3150baa035408981a3001e00bc073815907da0082017c1a30826)) (q (ReplayFast.packedGroup 4 0x8c006400f8026010a006c0130042010c556400180020084006807300ce17d43d5887707663814017400d8002019c01080130c262ab4002800f002200840338613001e0144002803706061824004800119f62e741b783f3193e00b42a5801b164e02140d0800c801f00240008021001e2e4c67885b90eea00040108d05002600f4554400f8002008400b801d00ee003a00ec009000200840098aa714aa2acc2dc8775237e206c316801c802f00040108013002e014455740178002008400b805119ed005e09380090dfa0004010806109522e72008c3970091000600080510002019c3098013004a001400f80210712012402a400387121ae433e40018002019c2fa800306ca008400980290d7e005c7818041004e2bb2001c00106ca008400980150022010a000c035004200e43968003007200040154039800a00dc033864b001900ae03385f5005500d6072935480572d240b48b5880530d940108013007203f485a87750efe470c43c94c11b222dcc6c740258076008e2078aec803f008400980fd0e6e00e200dc001004500467818025003d002e0278011000e00ac0028fe322a603940739051203a017c044800b005244aa005c0051fc610548c380e7203a00d407290510112017c041807f010a002c364938d003607dc12b8573017a) (q (ReplayFast.packedGroup 3 0x440038015001a0004010801319d6265468b8d0109f20e5c0938b230b6a00fc9298c510f061e1c004837b0eee471c441807323e6381442687ab1c1a30242b4864f003100460038015004200440028d1680230084003803300e64aac0028cfa800f001c0108d13000206fc27c8007001a00840098397000a02ac67f93b5259604b459187831a1e326406f877700a20c5c70a80730f5e2e5a007cd0500ee33ea002c00d00220012003c007001a0e240108054800f00140038037002d001e00f800f000e005e031800c801f00341b28f03000206fc006838906ca0f848e280df198201446c880fb0759003600780130076) (ReplayFast.packedGroup 2 0xd00120e24003801506ca00042b68f031b0600146b74001800e00cc0068009297200041c4856d06ca1f4405b8031000a000a000c00d00120004a5c87d1238e0d941c4856d000e353c01985931b0a40b40054009801a0084008800f000e0084004803300e50026010800d00124b2c00884e08013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33747 : (runProg 6 (evenMask 217) (s33747,get4 s33747 0) p33747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h88 h99 h103 h104 h106 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R Z6948 u28 28),(R u1 Z3 1)⟩,⟨Z1024,(R Z4680 u56 56),Z1024,Z1024⟩,⟨Z1824,Z5533,Z1824,Z1824⟩,⟨Z2754,(R Z6058 u28 28),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z179 72),Z3883,Z7252,(R u72 Z179 72)⟩,⟨(R Z1198 u88 88),(R Z5240 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2133 u106 106),Z5644,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2996 u106 106),Z6272,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z459,Z4327,(R Z7543 u104 104),Z459⟩,⟨Z1401,Z5328,Z1401,Z1401⟩,⟨(R u109 Z2363 109),Z5740,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),(R Z6484 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4527 u106 106),(R Z7735 u99 99),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u78 78),Z5443,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2555 113),(R (R (R Z5849 u56 56) u106 106) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,Z6658,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7029,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R Z4712 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5570 u106 106),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2781,Z6090,Z2781,Z2781⟩⟩,⟨⟨(R u14 Z267 14),Z4211,Z7314,(R u14 Z267 14)⟩,⟨(R u93 Z1281 93),(R Z5257 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u99 99),(R Z5665 u106 106),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3019,Z6378,Z3019,Z3019⟩⟩,⟨⟨(R u12 Z516 12),(R Z4366 u127 127),(R Z7582 u28 28),(R u12 Z516 12)⟩,⟨Z1452,Z5358,Z1452,Z1452⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5758,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3306 128),(R Z6528 u28 28),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z923,(R Z4549 u127 127),(R Z7783 u99 99),Z923⟩,⟨(R u93 Z1591 93),(R Z5466 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),Z5866,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3521,(R Z6772 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R Z7099 u104 104),(R u65 Z65 65)⟩,⟨Z1120,Z5197,Z1120,Z1120⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨(R u103 Z2832 103),Z6184,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4250 u127 127),Z7495,(R u72 Z328 72)⟩,⟨Z1342,Z5279,Z1342,Z1342⟩,⟨(R u45 Z2298 45),(R Z5694 u56 56),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3054,(R Z6414 u99 99),Z3054,Z3054⟩⟩,⟨⟨(R Z561 u76 76),(R Z4420 u127 127),(R (R Z7639 u28 28) u88 88),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),Z5387,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),Z5786,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3323,(R (R Z6570 u99 99) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z957,(R Z4593 u106 106),Z957,Z957⟩,⟨Z1659,(R Z5495 u56 56),Z1659,Z1659⟩,⟨Z2659,Z5980,Z2659,Z2659⟩,⟨Z3578,(R Z6823 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R Z7206 u99 99),(R u1 Z102 1)⟩,⟨Z1158,(R Z5218 u56 56),Z1158,Z1158⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5619,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2958,Z6216,Z2958,Z2958⟩⟩,⟨⟨(R u72 Z380 72),(R Z4288 u106 106),(R Z7517 u28 28),(R u72 Z380 72)⟩,⟨Z1375,(R Z5303 u56 56),Z1375,Z1375⟩,⟨(R u109 Z2324 109),(R Z5716 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3091 128),(R (R Z6450 u28 28) u88 88),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4466 u127 127),(R Z7680 u88 88),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),Z5419,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R Z5811 u56 56),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,(R Z6606 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z989,(R Z4649 u106 106),Z989,Z989⟩,⟨Z1754,Z5515,Z1754,Z1754⟩,⟨Z2678,Z6012,Z2678,Z2678⟩,⟨Z3639,(R Z6852 u99 99),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z6952 u44 44),(R u1 Z18 1)⟩,⟨Z1031,(R Z4692 u127 127),Z1031,Z1031⟩,⟨Z1831,Z5539,Z1831,Z1831⟩,⟨Z2768,(R Z6066 u99 99),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3934,(R Z7272 u44 44),(R u1 Z195 1)⟩,⟨Z1203,Z5244,Z1203,Z1203⟩,⟨(R Z2158 u44 44),(R (R Z5649 u56 56) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3000,Z6352,Z3000,Z3000⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4334,(R Z7549 u44 44),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1408,(R Z5336 u56 56),Z1408,Z1408⟩,⟨(R u45 Z2385 45),Z5744,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3197 128),(R Z6496 u28 28),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4531,(R Z7742 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5450 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2574,Z5854,Z2574,Z2574⟩,⟨Z3467,Z6666,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7054,(R u1 Z36 1)⟩,⟨Z1091,Z4722,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5576 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2785,(R Z6124 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z285 72),(R Z4226 u106 106),(R Z7337 u88 88),(R u72 Z285 72)⟩,⟨(R u93 Z1293 93),Z5262,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2240 u99 99),(R Z5671 u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3033,Z6384,Z3033,Z3033⟩⟩,⟨⟨(R u12 Z520 12),Z4374,(R Z7599 u99 99),(R u12 Z520 12)⟩,⟨(R Z1462 u76 76),Z5373,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u80 Z2468 80),(R Z5771 u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u128 Z3310 128),(R Z6540 u104 104),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z927,Z4554,(R (R Z7798 u44 44) u104 104),Z927⟩,⟨(R (R Z1627 u16 16) u28 28),Z5471,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2614 113),(R (R Z5870 u56 56) u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3536,(R Z6798 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R (R Z7120 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z1140,Z5205,Z1140,Z1140⟩,⟨Z1946,Z5599,Z1946,Z1946⟩,⟨(R u128 Z2871 128),(R Z6192 u28 28),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u72 Z332 72),Z4256,(R Z7502 u88 88),(R u72 Z332 72)⟩,⟨Z1347,Z5283,Z1347,Z1347⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5698 u56 56),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6422 u44 44),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4432,(R (R Z7644 u88 88) u104 104),(R u12 Z567 12)⟩,⟨(R u93 Z1489 93),(R (R Z5399 u56 56) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),(R Z5797 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,(R Z6578 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z967,Z4599,Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5499 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2663,(R Z5988 u28 28),Z2663,Z2663⟩,⟨Z3595,(R (R Z6832 u28 28) u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R Z7215 u88 88),(R u65 Z116 65)⟩,⟨Z1165,Z5222,Z1165,Z1165⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5624 u127 127),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2968,Z6228,Z2968,Z2968⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4300 u56 56),Z7525,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1382 u28 28),(R Z5307 u56 56),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2329,(R Z5721 u56 56),Z2329,Z2329⟩,⟨(R u128 Z3095 128),(R (R Z6458 u88 88) u99 99),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4486 u106 106),(R (R (R Z7697 u28 28) u99 99) u104 104),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),Z5428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),(R Z5816 u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3390,(R Z6616 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z995,(R Z4654 u106 106),Z995,Z995⟩,⟨Z1761,Z5519,Z1761,Z1761⟩,⟨(R u49 Z2687 49),Z6020,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3645,(R Z6864 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R (R Z6975 u44 44) u88 88),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),Z4698,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1858,(R Z5550 u127 127),Z1858,Z1858⟩,⟨Z2773,(R Z6074 u44 44),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z4194,Z7285,(R u65 Z232 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5248,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2203,Z5654,Z2203,Z2203⟩,⟨Z3007,(R Z6360 u28 28),Z3007,Z3007⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4345,(R (R Z7567 u28 28) u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨Z1412,Z5340,Z1412,Z1412⟩,⟨(R u45 Z2398 45),(R Z5748 u56 56),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),(R (R Z6508 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z894,(R Z4538 u56 56),(R Z7746 u104 104),Z894⟩,⟨(R u29 Z1566 29),(R Z5457 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),(R Z5858 u56 56),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,Z6680,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,Z7085,(R u1 Z40 1)⟩,⟨Z1105,(R Z4728 u127 127),Z1105,Z1105⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5580 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2805,(R Z6136 u99 99),Z2805,Z2805⟩⟩,⟨⟨(R Z298 u78 78),Z4235,(R (R Z7370 u44 44) u104 104),(R Z298 u78 78)⟩,⟨Z1316,Z5266,Z1316,Z1316⟩,⟨Z2276,Z5677,Z2276,Z2276⟩,⟨Z3045,Z6394,Z3045,Z3045⟩⟩,⟨⟨Z551,Z4388,(R Z7614 u44 44),Z551⟩,⟨(R u29 Z1468 29),(R Z5378 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R Z5775 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R Z3314 u127 127) 128),Z6548,(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨Z932,Z4565,(R Z7820 u44 44),Z932⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5476,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2637,Z5954,Z2637,Z2637⟩,⟨Z3547,Z6808,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R (R Z7145 u44 44) u104 104),Z88⟩,⟨(R Z1145 u88 88),Z5209,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),Z5605,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2901 49),(R Z6200 u99 99),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4266,(R Z7506 u88 88),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1353,(R (R Z5294 u56 56) u106 106),Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R Z5703 u56 56),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3083 128),Z6430,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4444 u106 106),(R (R Z7654 u88 88) u99 99),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1493 93),Z5409,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),Z5802,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,(R Z6586 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z971,(R Z4606 u56 56),Z971,Z971⟩,⟨Z1712,(R Z5503 u56 56),Z1712,Z1712⟩,⟨Z2670,(R Z5996 u99 99),Z2670,Z2670⟩,⟨Z3615,(R Z6840 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R Z7232 u88 88),(R u65 Z128 65)⟩,⟨Z1186,Z5230,Z1186,Z1186⟩,⟨Z2083,(R Z5636 u106 106),Z2083,Z2083⟩,⟨Z2979,(R Z6246 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z415 1),(R Z4310 u127 127),(R (R Z7532 u44 44) u99 99),(R u1 Z415 1)⟩,⟨Z1388,(R Z5311 u127 127),Z1388,Z1388⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5732 u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3102,(R (R Z6466 u44 44) u88 88),Z3102,Z3102⟩⟩,⟨⟨(R u80 Z756 80),(R Z4510 u127 127),(R (R Z7707 u28 28) u104 104),(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),Z5434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),(R Z5841 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,(R Z6630 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z1002,(R (R Z4660 u56 56) u106 106),Z1002,Z1002⟩,⟨(R Z1787 u39 39),Z5523,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2720 113),Z6036,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3653,(R Z6905 u88 88),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R Z6994 u44 44),(R u65 Z27 65)⟩,⟨Z1042,Z4704,Z1042,Z1042⟩,⟨(R (R Z1865 u99 99) u104 104),Z5557,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2777,Z6082,Z2777,Z2777⟩⟩,⟨⟨(R u14 Z255 14),Z4202,Z7310,(R u14 Z255 14)⟩,⟨(R u29 Z1255 29),Z5253,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2211 u44 44),(R Z5659 u56 56),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3015,(R Z6368 u99 99),Z3015,Z3015⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4352,(R Z7575 u88 88),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1444,Z5347,Z1444,Z1444⟩,⟨(R u109 Z2421 109),(R Z5752 u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3302 128),(R Z6516 u28 28),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z908,Z4543,(R (R (R Z7769 u44 44) u99 99) u104 104),Z908⟩,⟨(R u93 Z1580 93),Z5461,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),(R Z5862 u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,Z6692,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7089,(R u1 Z45 1)⟩,⟨Z1112,Z5193,Z1112,Z1112⟩,⟨Z1930,(R Z5585 u127 127),Z1930,Z1930⟩,⟨(R u103 Z2819 103),Z6164,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z321 u8 8),Z4242,Z7491,(R Z321 u8 8)⟩,⟨(R Z1333 u28 28),Z5274,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5689 u56 56) u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3049,(R Z6406 u28 28),Z3049,Z3049⟩⟩,⟨⟨Z557,Z4410,(R (R (R Z7635 u28 28) u88 88) u104 104),Z557⟩,⟨(R u29 Z1476 29),(R Z5383 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2497 49),Z5781,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3318,Z6556,Z3318,Z3318⟩⟩,⟨⟨Z941,(R Z4576 u56 56),Z7846,Z941⟩,⟨(R u80 Z1644 80),(R Z5480 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2651 u56 56),Z5968,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3564,(R Z6819 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,Z7202,(R u1 Z92 1)⟩,⟨Z1151,Z5213,Z1151,Z1151⟩,⟨Z1975,Z5612,Z1975,Z1975⟩,⟨Z2942,(R Z6208 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z343,Z4276,(R (R Z7513 u28 28) u99 99),Z343⟩,⟨Z1357,(R Z5299 u56 56),Z1357,Z1357⟩,⟨(R u109 Z2320 109),Z5712,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3087,Z6438,Z3087,Z3087⟩⟩,⟨⟨(R u14 Z688 14),Z4452,(R (R Z7667 u44 44) u88 88),(R u14 Z688 14)⟩,⟨(R u93 Z1497 93),(R Z5413 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),(R Z5807 u56 56),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3353,(R Z6594 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z984,Z4612,Z984,Z984⟩,⟨Z1736,(R Z5507 u127 127),Z1736,Z1736⟩,⟨Z2674,(R Z6004 u44 44),Z2674,Z2674⟩,⟨Z3620,(R (R Z6848 u99 99) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3879,(R (R Z7240 u28 28) u104 104),(R u12 Z161 12)⟩,⟨Z1193,(R Z5234 u127 127),Z1193,Z1193⟩,⟨Z2107,Z5640,Z2107,Z2107⟩,⟨Z2990,(R Z6258 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R (R Z7539 u44 44) u104 104),(R u65 Z441 65)⟩,⟨Z1394,Z5322,Z1394,Z1394⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5736 u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6474 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4517,(R Z7724 u28 28),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1530 93),(R Z5439 u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),(R Z5845 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,(R Z6638 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z1017,(R (R Z4670 u106 106) u127 127),Z1017,Z1017⟩,⟨Z1818,(R Z5528 u56 56),Z1818,Z1818⟩,⟨Z2743,Z6050,Z2743,Z2743⟩,⟨Z3690,Z6918,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,Z6949,(R u1 Z4 1)⟩,⟨Z1025,Z4684,Z1025,Z1025⟩,⟨Z1825,(R Z5535 u106 106),Z1825,Z1825⟩,⟨(R Z2757 u56 56),(R Z6060 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z180 72),Z3885,(R (R Z7258 u44 44) u99 99),(R u72 Z180 72)⟩,⟨(R Z1199 u88 88),Z5241,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2146,Z5645,Z2146,Z2146⟩,⟨(R Z2997 u106 106),Z6280,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4330,(R Z7544 u104 104),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1404,Z5329,Z1404,Z1404⟩,⟨(R (R Z2381 u78 78) u106 106),Z5741,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3183,(R Z6486 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4528 u106 106),(R Z7736 u99 99),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R (R Z5851 u106 106) u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z6660,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7039,(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R Z4714 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),(R (R Z5571 u106 106) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2782,Z6092,Z2782,Z2782⟩⟩,⟨⟨(R Z270 u8 8),Z4214,(R Z7320 u88 88),(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),Z5258,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u99 99),Z5667,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3023,Z6379,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z517 12),(R Z4368 u127 127),(R Z7583 u28 28),(R u12 Z517 12)⟩,⟨Z1454,(R Z5362 u127 127),Z1454,Z1454⟩,⟨(R (R Z2459 u16 16) u64 64),Z5759,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3307 128),(R Z6534 u99 99),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z924,(R Z4550 u127 127),(R Z7785 u99 99),Z924⟩,⟨(R u93 Z1593 93),Z5467,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),(R Z5867 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3527,(R Z6794 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R (R Z7107 u28 28) u88 88),(R u65 Z66 65)⟩,⟨Z1127,Z5198,Z1127,Z1127⟩,⟨Z1940,Z5596,Z1940,Z1940⟩,⟨(R Z2835 u127 127),(R Z6186 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4251 u127 127),Z7496,(R u72 Z329 72)⟩,⟨Z1344,Z5280,Z1344,Z1344⟩,⟨(R u45 Z2299 45),Z5695,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6416 u99 99),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4422,(R (R Z7640 u28 28) u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),Z5388,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),(R Z5787 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R (R Z6572 u99 99) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z959,(R Z4594 u106 106),Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5496,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2660,(R Z5982 u88 88),Z2660,Z2660⟩,⟨Z3589,(R Z6829 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R Z7207 u104 104),(R u1 Z103 1)⟩,⟨Z1160,Z5219,Z1160,Z1160⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5620,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2959,Z6218,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4294,(R Z7522 u99 99),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1376,Z5304,Z1376,Z1376⟩,⟨(R u109 Z2325 109),(R Z5718 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3092,(R (R Z6452 u28 28) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4470,(R (R Z7688 u28 28) u99 99),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1502 29),Z5420,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R (R Z5813 u56 56) u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,(R Z6608 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z990,(R Z4650 u106 106),Z990,Z990⟩,⟨Z1757,Z5516,Z1757,Z1757⟩,⟨Z2679,Z6014,Z2679,Z2679⟩,⟨Z3641,(R (R Z6856 u44 44) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z6953,(R u65 Z19 65)⟩,⟨Z1035,(R Z4694 u56 56),Z1035,Z1035⟩,⟨Z1834,Z5540,Z1834,Z1834⟩,⟨Z2769,(R Z6068 u99 99),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z201 1),(R Z3958 u56 56),(R Z7275 u44 44),(R u1 Z201 1)⟩,⟨Z1206,Z5245,Z1206,Z1206⟩,⟨(R Z2159 u44 44),(R Z5651 u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3004,(R Z6354 u88 88),Z3004,Z3004⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4336,(R Z7550 u44 44),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1409,Z5337,Z1409,Z1409⟩,⟨(R u45 Z2386 45),Z5745,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,(R (R Z6498 u28 28) u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4534,(R Z7743 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),Z5452,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2575,Z5855,Z2575,Z2575⟩,⟨Z3488,Z6668,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z7082,(R u1 Z37 1)⟩,⟨Z1095,Z4723,Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R Z5577 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2786,(R Z6128 u28 28),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z286 72),(R Z4227 u106 106),(R (R Z7345 u28 28) u104 104),(R u72 Z286 72)⟩,⟨(R u93 Z1299 93),Z5263,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2241 u99 99),Z5674,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3034,Z6386,Z3034,Z3034⟩⟩,⟨⟨(R u12 Z522 12),Z4378,(R (R Z7605 u44 44) u104 104),(R u12 Z522 12)⟩,⟨(R Z1463 u76 76),(R Z5375 u106 106),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5772 u106 106),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 (R Z3311 u127 127) 128),(R Z6542 u44 44),(R u128 (R Z3311 u127 127) 128),(R u128 (R Z3311 u127 127) 128)⟩⟩,⟨⟨Z928,Z4556,(R (R Z7799 u44 44) u104 104),Z928⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5472 u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z5871 u56 56) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3540,(R Z6799 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R (R Z7121 u28 28) u44 44),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),Z5206,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,Z5602,Z1956,Z1956⟩,⟨(R u128 Z2877 128),Z6194,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4258,(R (R Z7503 u88 88) u99 99),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1348,(R Z5284 u127 127),Z1348,Z1348⟩,⟨(R u109 Z2313 109),Z5699,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3079 128),(R Z6424 u44 44),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4434,(R (R Z7645 u44 44) u88 88),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z5403,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R (R Z5798 u56 56) u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3331,(R Z6580 u99 99),Z3331,Z3331⟩⟩,⟨⟨Z968,Z4600,Z968,Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5500,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,Z5990,Z2664,Z2664⟩,⟨Z3596,(R Z6833 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,Z7224,(R u65 Z117 65)⟩,⟨Z1167,Z5223,Z1167,Z1167⟩,⟨Z2041,(R Z5632 u106 106),Z2041,Z2041⟩,⟨Z2970,Z6238,Z2970,Z2970⟩⟩,⟨⟨Z406,Z4304,Z7527,Z406⟩,⟨(R Z1383 u28 28),(R Z5308 u56 56),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2330 45),Z5722,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3096 128),(R (R Z6460 u88 88) u99 99),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4494,(R (R (R Z7698 u28 28) u44 44) u99 99),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5429,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2528 49),(R Z5838 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3432,(R Z6618 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z996,(R Z4655 u106 106),Z996,Z996⟩,⟨(R Z1762 u106 106),(R Z5520 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2708 113),Z6024,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3647,(R Z6867 u44 44),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R Z6987 u28 28),(R u65 Z24 65)⟩,⟨Z1039,Z4700,Z1039,Z1039⟩,⟨Z1859,Z5554,Z1859,Z1859⟩,⟨Z2774,(R Z6076 u44 44),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),Z4196,Z7307,(R u65 Z233 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5249,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2206,(R Z5656 u106 106),Z2206,Z2206⟩,⟨Z3009,Z6362,Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4346,(R (R Z7570 u88 88) u104 104),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1440,Z5342,Z1440,Z1440⟩,⟨(R u109 Z2409 109),(R (R Z5749 u56 56) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),(R Z6510 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z900,(R Z4539 u56 56),(R Z7748 u44 44),Z900⟩,⟨(R u29 Z1567 29),Z5458,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),(R (R Z5859 u56 56) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,Z6682,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R Z7086 u99 99),(R u1 Z41 1)⟩,⟨Z1107,(R Z4730 u127 127),Z1107,Z1107⟩,⟨(R u109 Z1917 109),(R Z5582 u56 56),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6140 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z300,Z4236,Z7390,Z300⟩,⟨Z1327,(R Z5267 u127 127),Z1327,Z1327⟩,⟨Z2285,Z5678,Z2285,Z2285⟩,⟨(R Z3046 u127 127),Z6396,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z554,Z4398,Z7625,Z554⟩,⟨(R u29 Z1469 29),Z5379,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2491 49),Z5776,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R Z3315 u127 127) 128),Z6550,(R u128 (R Z3315 u127 127) 128),(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨Z933,Z4568,(R Z7825 u44 44),Z933⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5477 u56 56),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2648,Z5956,Z2648,Z2648⟩,⟨Z3550,(R Z6810 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R Z7148 u104 104),(R u1 Z89 1)⟩,⟨Z1146,Z5210,Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z5606,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2902 49),(R Z6202 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z340,Z4270,(R Z7509 u88 88),Z340⟩,⟨Z1354,(R Z5295 u106 106),Z1354,Z1354⟩,⟨(R u109 Z2317 109),(R (R Z5704 u56 56) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3084 128),Z6432,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4445,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5410,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z5804,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3341,(R Z6588 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z979,(R Z4608 u56 56),Z979,Z979⟩,⟨Z1723,(R Z5504 u56 56),Z1723,Z1723⟩,⟨Z2671,(R Z5998 u104 104),Z2671,Z2671⟩,⟨Z3616,(R Z6841 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3875,(R Z7233 u88 88),(R Z139 u99 99)⟩,⟨Z1187,(R Z5231 u56 56),Z1187,Z1187⟩,⟨(R u45 Z2084 45),(R (R Z5637 u106 106) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2983,(R Z6252 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z420 1),(R Z4312 u127 127),(R Z7533 u99 99),(R u1 Z420 1)⟩,⟨Z1390,(R Z5312 u127 127),Z1390,Z1390⟩,⟨(R u45 Z2335 45),(R Z5733 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6468 u44 44) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z757 80),Z4514,(R (R Z7712 u28 28) u44 44),(R u80 Z757 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5436 u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2532 49),(R (R Z5842 u106 106) u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,(R Z6632 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z1005,(R Z4662 u106 106),Z1005,Z1005⟩,⟨(R Z1788 u39 39),(R Z5525 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2731,Z6038,Z2731,Z2731⟩,⟨Z3663,(R Z6906 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R Z7003 u99 99),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R Z4706 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5558 u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2778,Z6084,Z2778,Z2778⟩⟩,⟨⟨(R u14 Z256 14),Z4206,(R Z7311 u99 99),(R u14 Z256 14)⟩,⟨(R u29 Z1260 29),(R Z5254 u56 56),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2212 u44 44),Z5660,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3016,(R Z6370 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z512,(R Z4354 u56 56),(R Z7578 u28 28),Z512⟩,⟨Z1446,Z5350,Z1446,Z1446⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5754 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u128 Z3303 128),(R Z6518 u28 28),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z920,Z4544,(R (R Z7770 u99 99) u104 104),Z920⟩,⟨(R u93 Z1581 93),Z5462,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),(R Z5863 u56 56),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,Z6696,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,Z7090,(R u65 Z62 65)⟩,⟨Z1114,Z5194,Z1114,Z1114⟩,⟨Z1931,(R Z5586 u127 127),Z1931,Z1931⟩,⟨Z2820,Z6178,Z2820,Z2820⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4244,(R Z7492 u99 99),(R (R Z322 u8 8) u39 39)⟩,⟨Z1335,Z5275,Z1335,Z1335⟩,⟨(R Z2293 u76 76),(R Z5690 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3050 u127 127),(R Z6408 u28 28),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z558,Z4414,(R (R (R Z7636 u28 28) u44 44) u88 88),Z558⟩,⟨(R u29 Z1477 29),Z5384,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),(R Z5782 u127 127),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3319,Z6560,Z3319,Z3319⟩⟩,⟨⟨Z946,Z4578,Z946,Z946⟩,⟨(R u128 Z1645 128),(R Z5489 u106 106),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2652,Z5974,Z2652,Z2652⟩,⟨Z3566,(R (R Z6820 u88 88) u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3848,(R Z7203 u88 88),(R u1 Z99 1)⟩,⟨Z1154,(R Z5215 u106 106),Z1154,Z1154⟩,⟨(R Z1976 u104 104),Z5614,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,Z6210,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z344 103),Z4278,(R (R Z7514 u28 28) u104 104),(R u103 Z344 103)⟩,⟨Z1358,Z5300,Z1358,Z1358⟩,⟨(R u109 Z2321 109),(R Z5713 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3088,Z6440,Z3088,Z3088⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4454 u56 56),(R (R Z7668 u44 44) u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5414 u56 56) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),Z5808,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,(R Z6596 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z985,Z4614,Z985,Z985⟩,⟨Z1737,(R Z5508 u127 127),Z1737,Z1737⟩,⟨Z2675,Z6006,Z2675,Z2675⟩,⟨Z3632,(R (R Z6849 u44 44) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3880,(R (R Z7241 u28 28) u44 44),(R Z164 u8 8)⟩,⟨(R Z1195 u88 88),Z5236,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z5641,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2993 u106 106),(R Z6260 u99 99),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R Z7540 u104 104),(R u65 Z446 65)⟩,⟨Z1395,(R Z5323 u56 56),Z1395,Z1395⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5737 u106 106) u127 127),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6476 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4518,(R Z7725 u28 28),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1531 93),Z5440,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R (R Z5846 u106 106) u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,(R Z6644 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z1018,(R (R Z4671 u106 106) u127 127),Z1018,Z1018⟩,⟨Z1819,Z5529,Z1819,Z1819⟩,⟨Z2751,Z6052,Z2751,Z2751⟩,⟨Z3691,(R Z6921 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R Z6950 u99 99),(R u1 Z8 1)⟩,⟨Z1029,Z4687,Z1029,Z1029⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨Z2763,Z6062,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z186 72),Z3886,(R (R Z7265 u44 44) u104 104),(R u72 Z186 72)⟩,⟨Z1200,Z5242,Z1200,Z1200⟩,⟨Z2156,(R Z5646 u127 127),Z2156,Z2156⟩,⟨(R Z2998 u106 106),Z6288,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z466 14),Z4331,(R Z7546 u44 44),(R u14 Z466 14)⟩,⟨Z1406,Z5330,Z1406,Z1406⟩,⟨Z2382,(R Z5742 u127 127),Z2382,Z2382⟩,⟨(R u128 Z3195 128),(R Z6488 u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4529,(R Z7737 u99 99),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5447 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),(R (R Z5852 u106 106) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,Z6662,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R Z7042 u28 28),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R Z4718 u56 56) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z5573 u56 56),Z1871,Z1871⟩,⟨Z2783,Z6094,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z276 72),Z4216,(R (R Z7332 u28 28) u88 88),(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,(R Z5668 u56 56),Z2238,Z2238⟩,⟨Z3028,Z6380,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z518 12),Z4370,(R Z7588 u99 99),(R u12 Z518 12)⟩,⟨Z1457,Z5368,Z1457,Z1457⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5768 u106 106),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3308 128),(R Z6536 u99 99),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z925,(R Z4551 u127 127),(R Z7789 u99 99),Z925⟩,⟨(R Z1604 u127 127),(R Z5469 u56 56),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2605 113),(R Z5868 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3531,(R Z6795 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R (R Z7110 u88 88) u104 104),(R u65 Z67 65)⟩,⟨Z1128,(R Z5201 u106 106),Z1128,Z1128⟩,⟨Z1943,(R Z5597 u127 127),Z1943,Z1943⟩,⟨Z2867,(R Z6190 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4252 u127 127),Z7499,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1345,(R Z5281 u56 56),Z1345,Z1345⟩,⟨(R u45 Z2302 45),Z5696,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z6418 u104 104),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R Z563 u76 76),Z4426,(R (R Z7641 u28 28) u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5389 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),(R Z5788 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,(R (R Z6574 u44 44) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z960,(R Z4595 u106 106),Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5497,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2661,(R Z5984 u88 88),Z2661,Z2661⟩,⟨Z3591,(R (R Z6830 u28 28) u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R Z7208 u44 44),(R u1 Z104 1)⟩,⟨Z1161,Z5220,Z1161,Z1161⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5621 u56 56),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2962,Z6220,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4296,(R Z7523 u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1380,Z5305,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z5719,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3093,(R Z6454 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z724,Z4474,(R (R Z7689 u28 28) u104 104),Z724⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5425,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2525 49),Z5814,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3384,(R Z6610 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z992,(R Z4651 u106 106),Z992,Z992⟩,⟨(R Z1759 u106 106),(R Z5517 u56 56),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2680,Z6016,Z2680,Z2680⟩,⟨Z3642,(R Z6857 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z6957,(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R Z4696 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,(R Z5541 u127 127),Z1837,Z1837⟩,⟨Z2770,(R Z6070 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),Z4190,Z7280,(R u65 Z221 65)⟩,⟨Z1212,(R Z5246 u127 127),Z1212,Z1212⟩,⟨(R Z2162 u44 44),(R Z5652 u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3005,(R Z6356 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z475 12),(R Z4342 u106 106),Z7555,(R u12 Z475 12)⟩,⟨Z1410,Z5338,Z1410,Z1410⟩,⟨(R u45 Z2394 45),(R Z5746 u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3232 u64 64),(R (R Z6500 u28 28) u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4535,(R Z7744 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5453 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),(R Z5856 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,Z6676,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R Z7083 u88 88),(R u1 Z38 1)⟩,⟨Z1096,(R Z4726 u127 127),Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z5578,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6132,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z289 72),(R Z4228 u106 106),(R Z7348 u28 28),(R u72 Z289 72)⟩,⟨Z1304,(R Z5264 u56 56),Z1304,Z1304⟩,⟨Z2273,Z5675,Z2273,Z2273⟩,⟨Z3035,Z6388,Z3035,Z3035⟩⟩,⟨⟨Z531,Z4382,(R Z7608 u104 104),Z531⟩,⟨(R Z1464 u76 76),Z5376,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z5773 u106 106) u127 127),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 (R Z3312 u127 127) 128),(R Z6544 u44 44),(R u128 (R Z3312 u127 127) 128),(R u128 (R Z3312 u127 127) 128)⟩⟩,⟨⟨Z930,(R Z4561 u106 106),(R (R Z7801 u44 44) u104 104),Z930⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5474 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2626 u99 99),(R Z5872 u127 127),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3545,(R Z6806 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R Z7129 u104 104),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R Z5207 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z5603,Z1967,Z1967⟩,⟨(R (R Z2889 u88 88) u104 104),Z6196,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z334 72),Z4260,(R (R Z7504 u88 88) u104 104),(R u72 Z334 72)⟩,⟨Z1349,(R Z5292 u106 106),Z1349,Z1349⟩,⟨(R u109 Z2314 109),Z5700,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,Z6426,Z3080,Z3080⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4436,(R Z7646 u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1491 93),(R Z5407 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R Z5800 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,(R Z6582 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z969,Z4602,Z969,Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,Z5992,Z2666,Z2666⟩,⟨Z3613,(R Z6834 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R (R Z7227 u28 28) u88 88),(R u65 Z125 65)⟩,⟨Z1170,Z5224,Z1170,Z1170⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5633 u106 106),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2973,Z6242,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z408 1),Z4306,Z7529,(R u1 Z408 1)⟩,⟨(R Z1384 u28 28),(R (R Z5309 u56 56) u127 127),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2331 45),Z5723,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3097 128),(R (R Z6462 u88 88) u104 104),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4502,(R (R Z7699 u28 28) u99 99),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5430 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),(R (R Z5839 u56 56) u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3433,(R Z6620 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z999,(R Z4656 u106 106),Z999,Z999⟩,⟨(R Z1763 u106 106),Z5521,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2714 113),Z6032,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3649,Z6876,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z6992 u99 99),(R u65 Z25 65)⟩,⟨(R Z1040 u88 88),Z4701,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1860,(R Z5555 u56 56),Z1860,Z1860⟩,⟨Z2775,Z6078,Z2775,Z2775⟩⟩,⟨⟨Z244,Z4198,(R Z7308 u88 88),Z244⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5251 u106 106),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2209,Z5657,Z2209,Z2209⟩,⟨Z3011,Z6364,Z3011,Z3011⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4348,(R (R Z7571 u44 44) u88 88),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1441,Z5343,Z1441,Z1441⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5750,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3237,(R Z6512 u28 28),Z3237,Z3237⟩⟩,⟨⟨Z906,Z4541,(R Z7749 u44 44),Z906⟩,⟨(R u29 Z1568 29),Z5459,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2586 49),Z5860,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,Z6683,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R Z7087 u104 104),(R u1 Z42 1)⟩,⟨Z1108,(R Z4731 u127 127),Z1108,Z1108⟩,⟨Z1924,(R (R Z5583 u56 56) u127 127),Z1924,Z1924⟩,⟨(R u103 Z2816 103),Z6148,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z314,(R Z4238 u56 56),(R Z7489 u88 88),Z314⟩,⟨(R Z1328 u28 28),(R Z5270 u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5679 u127 127),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3047 u127 127),(R Z6402 u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z555,Z4402,(R (R Z7633 u28 28) u88 88),Z555⟩,⟨(R u29 Z1472 29),Z5380,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2494 49),(R Z5779 u56 56),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 Z3316 128),Z6552,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z934,Z4569,Z7835,Z934⟩,⟨(R u128 Z1639 128),Z5478,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R Z2649 u56 56),Z5958,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3559,(R Z6811 u44 44),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,Z7165,(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),Z5211,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5607 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2921 113),(R Z6204 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4271,(R Z7510 u88 88),(R u103 Z341 103)⟩,⟨Z1355,(R Z5296 u106 106),Z1355,Z1355⟩,⟨(R u109 Z2318 109),(R Z5707 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3085 128),Z6434,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4446,(R (R Z7661 u88 88) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5411 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),Z5805,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,(R Z6590 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z980,Z4609,Z980,Z980⟩,⟨Z1734,(R (R Z5505 u56 56) u127 127),Z1734,Z1734⟩,⟨Z2672,(R Z6000 u104 104),Z2672,Z2672⟩,⟨Z3618,Z6842,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R Z7235 u88 88),Z141⟩,⟨Z1190,Z5232,Z1190,Z1190⟩,⟨(R u45 Z2095 45),Z5638,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2985,Z6254,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R Z7536 u99 99),(R u65 Z434 65)⟩,⟨Z1391,Z5317,Z1391,Z1391⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5734 u56 56) u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6470 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z776,Z4515,(R (R Z7713 u28 28) u44 44),Z776⟩,⟨(R u93 Z1527 93),Z5437,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R (R Z5843 u56 56) u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,(R Z6634 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z1008,(R Z4666 u106 106),Z1008,Z1008⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨Z2734,Z6046,Z2734,Z2734⟩,⟨Z3675,Z6907,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7009 u44 44) u104 104),(R u65 Z29 65)⟩,⟨Z1065,(R Z4707 u127 127),Z1065,Z1065⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5567 u106 106),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2779,Z6086,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z264 14),Z4208,(R Z7312 u104 104),(R u14 Z264 14)⟩,⟨(R u29 Z1261 29),Z5255,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2221,Z5661,Z2221,Z2221⟩,⟨Z3017,(R Z6372 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z513 12),Z4358,(R (R Z7580 u28 28) u104 104),(R u12 Z513 12)⟩,⟨Z1448,Z5353,Z1448,Z1448⟩,⟨Z2435,Z5756,Z2435,Z2435⟩,⟨(R u128 Z3304 128),(R Z6520 u28 28),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z921,Z4546,(R (R Z7776 u44 44) u99 99),Z921⟩,⟨(R u93 Z1582 93),(R Z5463 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2590 49),(R Z5864 u56 56),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,Z6721,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,Z7092,(R u65 Z63 65)⟩,⟨Z1116,Z5195,Z1116,Z1116⟩,⟨Z1934,Z5587,Z1934,Z1934⟩,⟨(R u103 Z2823 103),Z6180,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4246,(R Z7493 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1337,(R Z5276 u127 127),Z1337,Z1337⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5691 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3051 u127 127),Z6410,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4417 u127 127),(R (R Z7637 u28 28) u88 88),(R Z559 u76 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5385,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2501 49),(R Z5784 u56 56),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3320,Z6562,Z3320,Z3320⟩⟩,⟨⟨Z953,Z4580,Z953,Z953⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5493 u106 106) u127 127),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R Z2653 u56 56),Z5976,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3572,(R (R Z6821 u88 88) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R Z7204 u28 28),(R u1 Z100 1)⟩,⟨Z1155,Z5216,Z1155,Z1155⟩,⟨(R u103 Z2019 103),(R Z5616 u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2947,Z6212,Z2947,Z2947⟩⟩,⟨⟨(R u103 Z345 103),Z4280,(R (R Z7515 u28 28) u44 44),(R u103 Z345 103)⟩,⟨Z1359,Z5301,Z1359,Z1359⟩,⟨(R u109 Z2322 109),Z5714,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3089 128),Z6442,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4458,(R (R Z7669 u44 44) u88 88),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1499 93),(R Z5417 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2521 113),Z5809,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,(R (R Z6602 u44 44) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z986,Z4616,Z986,Z986⟩,⟨Z1750,Z5510,Z1750,Z1750⟩,⟨Z2676,Z6008,Z2676,Z2676⟩,⟨Z3633,(R Z6850 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3881,(R Z7243 u28 28),(R u72 Z173 72)⟩,⟨(R Z1196 u88 88),Z5237,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5642 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2994,(R Z6264 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z447 65),Z4325,(R Z7541 u104 104),(R u65 Z447 65)⟩,⟨Z1396,(R Z5326 u127 127),Z1396,Z1396⟩,⟨(R u109 Z2357 109),Z5738,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,(R Z6480 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4519,(R (R Z7733 u99 99) u104 104),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),Z5441,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),(R (R Z5847 u56 56) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,Z6654,Z3456,Z3456⟩⟩,⟨⟨Z1019,(R (R Z4672 u106 106) u127 127),Z1019,Z1019⟩,⟨Z1821,Z5530,Z1821,Z1821⟩,⟨Z2752,(R Z6054 u88 88),Z2752,Z2752⟩,⟨Z3701,Z6946,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3710,(R Z6951 u104 104),(R u1 Z10 1)⟩,⟨Z1030,(R Z4691 u127 127),Z1030,Z1030⟩,⟨Z1830,(R Z5538 u56 56),Z1830,Z1830⟩,⟨Z2764,Z6064,Z2764,Z2764⟩⟩,⟨⟨(R Z191 u76 76),Z3910,(R Z7269 u104 104),(R Z191 u76 76)⟩,⟨Z1202,(R Z5243 u56 56),Z1202,Z1202⟩,⟨(R Z2157 u44 44),(R Z5648 u56 56),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2999,Z6350,Z2999,Z2999⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4332,(R Z7548 u44 44),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1407,Z5335,Z1407,Z1407⟩,⟨(R u45 Z2383 45),(R Z5743 u56 56),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3196 128),(R Z6494 u28 28),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4530,(R (R Z7741 u44 44) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5449,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),(R Z5853 u56 56),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,Z6664,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7045 u104 104),Z35⟩,⟨(R u93 Z1083 93),(R (R Z4720 u56 56) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1894 u39 39),Z5575,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2784,Z6096,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z277 72),Z4220,(R (R Z7336 u44 44) u88 88),(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),(R Z5261 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2239 u99 99),Z5670,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3029,Z6382,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z519 12),Z4373,(R Z7589 u104 104),(R u12 Z519 12)⟩,⟨(R Z1460 u76 76),(R Z5372 u127 127),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5770 u56 56) u106 106),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3309 128),(R Z6538 u104 104),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z926,Z4553,(R (R Z7797 u44 44) u104 104),Z926⟩,⟨Z1606,Z5470,Z1606,Z1606⟩,⟨(R u113 Z2612 113),(R Z5869 u56 56),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3533,(R Z6797 u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R (R Z7111 u44 44) u88 88),(R u65 Z68 65)⟩,⟨Z1138,Z5203,Z1138,Z1138⟩,⟨Z1945,Z5598,Z1945,Z1945⟩,⟨(R u128 Z2868 128),(R Z6191 u28 28),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u72 Z331 72),Z4254,(R (R Z7501 u28 28) u88 88),(R u72 Z331 72)⟩,⟨Z1346,Z5282,Z1346,Z1346⟩,⟨(R u45 Z2306 45),(R Z5697 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6420 u104 104),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z564,Z4427,(R (R Z7643 u88 88) u99 99),Z564⟩,⟨(R u93 Z1488 93),(R Z5398 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2509 113),(R Z5796 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,(R (R Z6576 u44 44) u99 99),Z3327,Z3327⟩⟩,⟨⟨Z962,(R Z4596 u106 106),Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5498 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2662,(R Z5986 u28 28),Z2662,Z2662⟩,⟨Z3594,(R (R Z6831 u28 28) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,Z7209,(R u65 Z115 65)⟩,⟨Z1164,(R Z5221 u127 127),Z1164,Z1164⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5622,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2965,Z6224,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4298 u56 56),(R Z7524 u44 44),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1381 u28 28),(R Z5306 u127 127),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2328 109),Z5720,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3094,(R Z6456 u88 88),Z3094,Z3094⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4477,(R (R Z7690 u28 28) u44 44),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),Z5426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),(R Z5815 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,(R Z6612 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z993,(R Z4652 u106 106),Z993,Z993⟩,⟨(R Z1760 u106 106),Z5518,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2682 49),Z6018,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3644,(R Z6863 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R (R Z6971 u28 28) u88 88),(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),Z4697,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1840 u44 44),Z5548,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2772,(R Z6072 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z226 65),Z4192,Z7284,(R u65 Z226 65)⟩,⟨(R Z1222 u8 8),Z5247,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2189,Z5653,Z2189,Z2189⟩,⟨Z3006,(R Z6358 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R u14 Z478 14),(R Z4344 u106 106),Z7559,(R u14 Z478 14)⟩,⟨Z1411,(R Z5339 u127 127),Z1411,Z1411⟩,⟨(R u45 Z2395 45),(R Z5747 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3233 u64 64),(R (R Z6504 u28 28) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z883,Z4536,(R Z7745 u104 104),Z883⟩,⟨(R u29 Z1565 29),Z5455,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2577 49),(R Z5857 u56 56),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,Z6678,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R Z7084 u28 28),(R u1 Z39 1)⟩,⟨Z1101,(R Z4727 u127 127),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5579,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2802,(R Z6134 u99 99),Z2802,Z2802⟩⟩,⟨⟨Z292,Z4232,Z7356,Z292⟩,⟨Z1307,Z5265,Z1307,Z1307⟩,⟨Z2274,(R Z5676 u56 56),Z2274,Z2274⟩,⟨Z3041,Z6392,Z3041,Z3041⟩⟩,⟨⟨Z550,Z4386,(R Z7612 u44 44),Z550⟩,⟨(R Z1465 u76 76),Z5377,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5774,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 (R Z3313 u127 127) 128),Z6546,(R u128 (R Z3313 u127 127) 128),(R u128 (R Z3313 u127 127) 128)⟩⟩,⟨⟨Z931,(R Z4564 u106 106),(R Z7810 u104 104),Z931⟩,⟨(R (R Z1630 u16 16) u64 64),Z5475,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2628,(R Z5907 u88 88),Z2628,Z2628⟩,⟨Z3546,(R Z6807 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3823,(R Z7139 u99 99),Z87⟩,⟨(R Z1144 u88 88),Z5208,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R Z5604 u56 56),Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R Z6198 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4262,(R (R Z7505 u44 44) u88 88),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1350,(R Z5293 u106 106),Z1350,Z1350⟩,⟨(R u109 Z2315 109),(R Z5701 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3082,Z6428,Z3082,Z3082⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4442 u106 106),(R (R (R Z7652 u88 88) u99 99) u104 104),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1492 93),(R Z5408 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),(R (R Z5801 u106 106) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,(R Z6584 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z970,Z4604,Z970,Z970⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5502 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,(R Z5994 u99 99),Z2667,Z2667⟩,⟨Z3614,(R Z6839 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R (R Z7231 u44 44) u88 88),(R u65 Z126 65)⟩,⟨Z1172,(R Z5228 u106 106),Z1172,Z1172⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z5634 u56 56) u106 106),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2976,Z6244,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),Z4308,(R (R Z7531 u99 99) u104 104),(R u1 Z414 1)⟩,⟨(R Z1385 u28 28),Z5310,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2332 45),(R Z5724 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3098,(R (R Z6464 u88 88) u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u80 Z755 80),Z4506,(R (R (R Z7705 u28 28) u44 44) u104 104),(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5432,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2530 49),(R Z5840 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,(R Z6624 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z1001,(R (R Z4658 u56 56) u106 106),Z1001,Z1001⟩,⟨(R Z1786 u39 39),Z5522,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2719 113),Z6034,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3651,Z6887,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R Z6993 u104 104),(R u65 Z26 65)⟩,⟨(R Z1041 u88 88),Z4702,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1864,Z5556,Z1864,Z1864⟩,⟨Z2776,Z6080,Z2776,Z2776⟩⟩,⟨⟨Z247,Z4200,(R Z7309 u28 28),Z247⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨(R Z2210 u44 44),Z5658,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3012,(R Z6366 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4350,(R Z7572 u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨Z1443,(R Z5345 u106 106),Z1443,Z1443⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5751 u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u128 Z3301 128),(R Z6514 u28 28),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z907,Z4542,Z7761,Z907⟩,⟨(R u29 Z1569 29),(R Z5460 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2587 49),(R Z5861 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,Z6684,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R Z7088 u44 44),(R u1 Z44 1)⟩,⟨Z1111,(R Z4732 u127 127),Z1111,Z1111⟩,⟨Z1925,Z5584,Z1925,Z1925⟩,⟨Z2817,Z6156,Z2817,Z2817⟩⟩,⟨⟨Z317,(R Z4240 u56 56),(R Z7490 u28 28),Z317⟩,⟨(R Z1330 u28 28),Z5272,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5688 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3048 u127 127),(R Z6404 u88 88),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z556,(R Z4406 u56 56),(R (R (R Z7634 u28 28) u88 88) u99 99),Z556⟩,⟨(R u29 Z1473 29),(R Z5381 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2495 49),Z5780,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3317,Z6554,Z3317,Z3317⟩⟩,⟨⟨Z936,Z4572,Z7844,Z936⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5479,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R Z2650 u56 56),Z5960,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3561,(R (R Z6818 u28 28) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R Z7181 u44 44),(R u1 Z91 1)⟩,⟨Z1148,Z5212,Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z5608,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2927 113),(R Z6206 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4273,(R Z7512 u28 28),(R u103 Z342 103)⟩,⟨Z1356,(R (R Z5297 u106 106) u127 127),Z1356,Z1356⟩,⟨(R u109 Z2319 109),(R Z5710 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3086,Z6436,Z3086,Z3086⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4450,(R (R Z7663 u88 88) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5412 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),(R Z5806 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3352,(R Z6592 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z983,Z4611,Z983,Z983⟩,⟨Z1735,Z5506,Z1735,Z1735⟩,⟨Z2673,(R Z6002 u44 44),Z2673,Z2673⟩,⟨Z3619,Z6843,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3878,(R Z7238 u28 28),(R u12 Z149 12)⟩,⟨Z1192,Z5233,Z1192,Z1192⟩,⟨(R u45 Z2096 45),(R Z5639 u56 56),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2987,Z6256,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),Z4317,(R Z7537 u99 99),(R u65 Z440 65)⟩,⟨Z1392,Z5318,Z1392,Z1392⟩,⟨(R u45 Z2337 45),(R Z5735 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6472 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4516,(R Z7718 u28 28),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R Z5844 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R Z6636 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R Z1013 u28 28),(R (R Z4669 u106 106) u127 127),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1791 u39 39),Z5527,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2742,Z6048,Z2742,Z2742⟩,⟨Z3689,(R Z6910 u44 44),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7017 u44 44),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R Z4708 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u99 99),(R Z5569 u106 106),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2780,Z6088,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z265 14),Z4210,(R Z7313 u44 44),(R u14 Z265 14)⟩,⟨Z1278,Z5256,Z1278,Z1278⟩,⟨Z2225,(R Z5662 u127 127),Z2225,Z2225⟩,⟨Z3018,(R Z6376 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z515 12),Z4360,(R (R Z7581 u28 28) u44 44),(R u12 Z515 12)⟩,⟨Z1450,Z5354,Z1450,Z1450⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5757 u56 56),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u128 Z3305 128),(R Z6524 u28 28),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z922,Z4547,(R Z7782 u99 99),Z922⟩,⟨(R u93 Z1590 93),Z5464,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R (R Z5865 u56 56) u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3514,(R Z6757 u44 44),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,Z7093,(R u65 Z64 65)⟩,⟨Z1119,Z5196,Z1119,Z1119⟩,⟨Z1936,Z5588,Z1936,Z1936⟩,⟨(R u103 Z2829 103),Z6182,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4248,(R Z7494 u44 44),(R (R Z325 u8 8) u39 39)⟩,⟨Z1341,(R Z5278 u106 106),Z1341,Z1341⟩,⟨(R u45 Z2297 45),(R (R Z5692 u106 106) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,Z6412,Z3052,Z3052⟩⟩,⟨⟨(R Z560 u76 76),(R Z4418 u127 127),(R (R Z7638 u28 28) u88 88),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5386 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),(R (R Z5785 u56 56) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3321,Z6564,Z3321,Z3321⟩⟩,⟨⟨Z954,(R Z4586 u127 127),Z954,Z954⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5494,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R Z2654 u56 56),Z5978,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3575,(R (R Z6822 u44 44) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3855,Z7205,(R u1 Z101 1)⟩,⟨Z1156,Z5217,Z1156,Z1156⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z5618 u106 106),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2957,Z6214,Z2957,Z2957⟩⟩,⟨⟨(R u103 Z346 103),(R Z4286 u106 106),(R Z7516 u28 28),(R u103 Z346 103)⟩,⟨Z1360,(R Z5302 u127 127),Z1360,Z1360⟩,⟨(R u109 Z2323 109),Z5715,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3090 128),Z6444,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4462,(R Z7675 u88 88),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1500,Z5418,Z1500,Z1500⟩,⟨Z2522,(R Z5810 u127 127),Z2522,Z2522⟩,⟨Z3372,(R (R Z6604 u44 44) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z988,(R Z4620 u127 127),Z988,Z988⟩,⟨Z1751,Z5512,Z1751,Z1751⟩,⟨Z2677,Z6010,Z2677,Z2677⟩,⟨Z3635,(R Z6851 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3882,(R Z7250 u44 44),(R u72 Z174 72)⟩,⟨(R Z1197 u88 88),Z5238,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5643 u56 56),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2995 u106 106),Z6270,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z455,Z4326,(R Z7542 u104 104),Z455⟩,⟨Z1400,Z5327,Z1400,Z1400⟩,⟨(R u109 Z2358 109),(R Z5739 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),(R Z6482 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4526 u106 106),(R (R Z7734 u44 44) u99 99),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5442 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R (R Z5848 u56 56) u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,Z6656,Z3458,Z3458⟩⟩,⟨⟨Z1023,Z4676,Z1023,Z1023⟩,⟨Z1822,(R Z5531 u127 127),Z1822,Z1822⟩,⟨Z2753,(R Z6056 u88 88),Z2753,Z2753⟩,⟨Z3703,(R Z6947 u88 88),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33747 ok33747)
