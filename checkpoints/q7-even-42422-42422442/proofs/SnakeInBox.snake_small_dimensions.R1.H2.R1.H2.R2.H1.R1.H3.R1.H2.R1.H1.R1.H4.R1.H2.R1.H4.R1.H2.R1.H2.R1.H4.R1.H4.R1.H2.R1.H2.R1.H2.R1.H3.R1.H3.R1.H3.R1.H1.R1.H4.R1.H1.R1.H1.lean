import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342691) (lf 90117) (lf 90117)) (node (lf 7046750217) (lf 98967723868206) (lf 7046750217) (lf 7046750217)) (node (lf 40136939708425) (lf 936833944576983060) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 134153707094086) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803497552822404) (lf 13690830915) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458762415) (lf 6420178589958019465240) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730827) (lf 17181925504) (lf 16040730827) (lf 16040730827)) (lf 62129856946281)) (node (node (lf 117108257235077) (lf 1144001175226966046) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 810742498443296812) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 9445624753240890982408) (lf 135804116164759) (lf 135804116164759)) (lf 7852630109)) (node (node (lf 103914386137229) (lf 963886874261880899) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 1008916275210747976) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 8560181045397803286550) (lf 8523620447) (lf 8523620447)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 891802896575283236) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8707755023276515573828) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093899) (lf 17046683715) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477613) (lf 7822338305145354944536) (lf 4362477613) (lf 4362477613)) (node (lf 1071978770662473870) (lf 1098987171132375110) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1990771)) (node (node (lf 47830836371475) (lf 107213927350316) (lf 47830836371475) (lf 47830836371475)) (node (lf 516139) (lf 900815590502498350) (lf 516139) (lf 516139)) (node (lf 6510256153) (lf 134149814779916) (lf 6510256153) (lf 6510256153)) (lf 9445881521099734106334)) (node (node (lf 999903581552459918) (lf 94568200896536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304816) (lf 1130500272620437512) (lf 106115624304816) (lf 106115624304816)) (node (lf 794719) (lf 114360215797796) (lf 794719) (lf 794719)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 12885819456) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 1130533259983028262) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 8707908146763358076998) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 89620399128600) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 7527055294175667142684) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 8559955857719852957704) (lf 16309199059) (lf 16309199059)) (lf 16443547861)) (node (node (lf 118209782210711) (lf 1008905283517022260) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 7896161325630509187124) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 9002749779680795328532) (lf 2056413) (lf 2056413)) (lf 17249067201)) (node (node (lf 1351843) (lf 100066027552796) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 1130494775330652172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 129753513033766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 13087637548) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060971) (lf 139652204838996) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 13154607172) (lf 130305886871749) (lf 130305886871749)) (lf 130307833036972)) (node (node (lf 29139004465171) (lf 774706001822973982) (lf 29139004465171) (lf 29139004465171)) (node (lf 846776247694688404) (lf 9371720695450234617886) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510330671253) (lf 107761266884616) (lf 121510330671253) (lf 121510330671253)) (lf 140204310192311)) (node (node (lf 84122774184073) (lf 1008913531800387648) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 9371846814931498893376) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 9445804903823055896596) (lf 6510321693) (lf 6510321693)) (lf 3326217)) (node (node (lf 3691372583) (lf 116558836432926) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 1153006726154289164) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 140749300564016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 112161863598126) (lf 7046832137) (lf 7046832137)) (node (lf 4899528713) (lf 16845553686) (lf 4899528713) (lf 4899528713)) (node (lf 9003074085041038983332) (lf 129756331606096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 14228676692) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 7084333434206809341976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027382927) (lf 1044942876092203076) (lf 14027382927) (lf 14027382927)) (lf 62129856913489)) (node (node (lf 117110136348821) (lf 819749701120606252) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 7822338316140471222316) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 9445669789237164769288) (lf 999917328870719638) (lf 999917328870719638)) (lf 1711438234930348092)) (node (node (lf 990895282651873428) (lf 117658683834454) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 963882477960216652) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 8707908120375079010326) (lf 8523603999) (lf 8523603999)) (lf 3457325))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 109963377180726) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 1130533259848810532) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8707800059272789360708) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 774708756306296856) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 954846691403137048) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192781) (lf 1062977065811017832) (lf 62128917192781) (lf 62128917192781)) (lf 16443662515)) (node (node (lf 100615582834835) (lf 819750800632234030) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 7822239241346715402292) (lf 1564861) (lf 1564861)) (node (lf 12691792315561036808216) (lf 8707908114877520871436) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 9408965512754617893054)) (node (node (lf 6509813789) (lf 105563317338136) (lf 6509813789) (lf 6509813789)) (node (lf 140750441922736) (lf 1130511267736879112) (lf 140750441922736) (lf 140750441922736)) (node (lf 1056865) (lf 134151425392676) (lf 1056865) (lf 1056865)) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511117) (lf 117661166649416) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710733) (lf 16845766704) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 8781713142954398154832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745353871) (lf 774708756574732316) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412517) (lf 7822230220953321111580) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 9445408580458776805384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2023543)) (node (node (lf 7896026202252887867526) (lf 1144013269854871604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 963869283820683316) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 8707655917696434176020) (lf 2056415) (lf 2056415)) (lf 3162371)) (node (node (lf 1351717) (lf 116558702215196) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 16845471756) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 9002902911963730853926) (lf 1876163) (lf 1876163)) (lf 3260743))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 15033303136) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 13959913552) (lf 130306155323533) (lf 130306155323533)) (lf 69826572574827)) (node (node (lf 29139004465157) (lf 819741998096760862) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 9371729702649489375262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 134149546344456) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249001705)) (node (node (lf 84122707067016) (lf 918844280247222339) (lf 84122707067016) (lf 84122707067016)) (node (lf 12684992669) (lf 954868681635692608) (lf 12684992669) (lf 12684992669)) (node (lf 761933) (lf 8781397859094644441110) (lf 761933) (lf 761933)) (lf 3244303)) (node (node (lf 100617059360903) (lf 139648580960286) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 10403037198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 8707800048277673082928) (lf 7047258181) (lf 7047258181)) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 3154468875) (lf 11677859886) (lf 3154468875) (lf 3154468875)) (node (lf 4899512329) (lf 1153006726825377814) (lf 4899512329) (lf 4899512329)) (node (lf 7047274535) (lf 140753058660456) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 15033172003) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 7527082313574408159256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845511) (lf 1071964473856475204) (lf 16040845511) (lf 16040845511)) (lf 70926084186193)) (node (node (lf 7822230220957885309074) (lf 918828892922937388) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107986125593821334) (lf 954857686519414828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 9003083039456151584776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023792239)) (node (node (lf 2080563215) (lf 123156241973344) (lf 2080563215) (lf 2080563215)) (node (lf 17114325167) (lf 1144030862041284692) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 8707610890496253411364) (lf 15101321375) (lf 15101321375)) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 123157516910646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044945627757707400) (lf 16845684774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 9445777908613570691140) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 819738699561877528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12886352046) (lf 1143997876692451352) (lf 12886352046) (lf 12886352046)) (node (lf 1513271053890756680) (lf 1130537662727225452) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 9224480056519836713138)) (node (node (lf 118208171548823) (lf 963865988708352046) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 7527136372163099492404) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 7305793436785970806798) (lf 761883) (lf 761883)) (lf 8658083905)) (node (node (lf 4362313753) (lf 117657945423896) (lf 4362313753) (lf 4362313753)) (node (lf 614467) (lf 1062934733338279944) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 9003074047650059616292) (lf 123709958095056) (lf 123709958095056)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 116561923440716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 936845489918836784) (lf 59928551661581) (lf 59928551661581)) (lf 7584194637)) (node (node (lf 5570224147) (lf 878307490923020316) (lf 5570224147) (lf 5570224147)) (node (lf 11363716799950764785700) (lf 7822338307344378200092) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5704818709) (lf 91268592222216) (lf 5704818709) (lf 5704818709)) (lf 16577880279)) (node (node (lf 13745439023113) (lf 1008906383028650038) (lf 13745439023113) (lf 13745439023113)) (node (lf 532541) (lf 7379562420672666271798) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 127553281785876) (lf 1728667) (lf 1728667)) (lf 3326211)) (node (node (lf 88255274414894044026257412) (lf 139648446742556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 936833944040112140) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 9003083055948826001446) (lf 1892547) (lf 1892547)) (lf 3375437))) (node (node (node (lf 1122313) (lf 13087719478) (lf 1122313) (lf 1122313)) (node (lf 91277957880799342247591950) (lf 6420169582758764707864) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 15838961772) (lf 130306960629901) (lf 130306960629901)) (lf 17114718443)) (node (node (lf 99516071190675) (lf 900806791725080606) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 918821192918990878) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (lf 17181884660)) (node (node (lf 253979) (lf 109964249923656) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 9371954901322555981888) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 129752439291926) (lf 15101305037) (lf 15101305037)) (lf 3391773)) (node (node (lf 1035923583015338118) (lf 105564659515436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 1130534357884059662) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 114362363281476) (lf 7852564549) (lf 7852564549)) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 109963242962996) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 1130500274499485732) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 134156391448686) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887652997285959254020) (lf 1335408) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62125695688749) (lf 864774698855563288) (lf 62125695688749) (lf 62125695688749)) (node (lf 999913480043151502) (lf 1044943975603830854) (lf 999913480043151502) (lf 999913480043151502)) (lf 111225898279995991999184944)) (node (node (lf 1237015) (lf 963864884029186092) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 9371765740242601426990) (lf 499763) (lf 499763)) (node (lf 6510272585) (lf 8707655913298387664908) (lf 6510272585) (lf 6510272585)) (lf 14093889002892771967038)) (node (node (lf 105014031999119) (lf 139648916504688) (lf 105014031999119) (lf 105014031999119)) (node (lf 8657575985) (lf 738675560167014408) (lf 8657575985) (lf 8657575985)) (node (lf 2089183) (lf 9002803831672416895012) (lf 2089183) (lf 2089183)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 112163071557696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12175328511995280900106) (lf 936839992360697894) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13282160193960349040712) (lf 8707800060372300988486) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1215997189164187654) (lf 918817891968114712) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12282405043) (lf 9371657643955939688476) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 6051198663690790535176) (lf 123709085556937) (lf 123709085556937)) (lf 7852433461)) (node (node (lf 100615985488019) (lf 819754099167117364) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 7822320306140008218676) (lf 2056383) (lf 2056383)) (node (lf 12765570287955020955674) (lf 8707908115977032499214) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 8657969249)) (node (node (lf 1297089473536032792) (lf 86871887822876) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1663171) (lf 698139315498287116) (lf 1663171) (lf 1663171)) (node (lf 140752589652176) (lf 9445525690541763067942) (lf 140752589652176) (lf 140752589652176)) (lf 3195205))) (node (node (node (lf 4764917767) (lf 10603749406) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 139651667968076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 1130533260654116912) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 110016382146554406048989228)) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 6420241643651337650206) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 7231916385199915925512) (lf 134704470319301) (lf 134704470319301)) (lf 17114783927)) (node (node (lf 1677893641) (lf 918839882200670272) (lf 1677893641) (lf 1677893641)) (node (lf 4094009373) (lf 7896107283534492270646) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 7674728321559367811092) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 1026919682631049378) (lf 100066161770526) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7822338331541218279556) (lf 1130533258238197772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 127555160834096) (lf 1925283) (lf 1925283)) (lf 3244369))) (node (node (node (lf 110511187370117) (lf 13423108168) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524510351) (lf 7379400274593406222360) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 16375832692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203773452463)) (node (node (lf 86321931657349) (lf 1008895937332641822) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512780695877238806) (lf 7527082324569524437036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7986667543) (lf 9445615746041636225032) (lf 7986667543) (lf 7986667543)) (lf 2089211)) (node (node (lf 1269899) (lf 963882476215304259) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 954873079682203720) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 8707745990788493377558) (lf 14832738461) (lf 14832738461)) (lf 3522845)) (node (node (lf 2617548809) (lf 117659287601196) (lf 2617548809) (lf 2617548809)) (node (lf 8486466154191170060422) (lf 16845537300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 140750642741316) (lf 15638241477) (lf 15638241477)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 3288637449) (lf 100067235512366) (lf 3288637449) (lf 3288637449)) (node (lf 5436416071) (lf 1044920335634071572) (lf 5436416071) (lf 5436416071)) (node (lf 16443547845) (lf 135253218738246) (lf 16443547845) (lf 16443547845))) (node (node (lf 109961364447366) (lf 13691805772) (lf 109961364447366) (lf 109961364447366)) (node (lf 131403519221903) (lf 6641539518842936737816) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027415695) (lf 891820488761327684) (lf 14027415695) (lf 14027415695)) (lf 70926084202605)) (node (node (lf 117110136316053) (lf 783720904101576748) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418967) (lf 7527172396562072010796) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 8560226073697495678984) (lf 135804653068487) (lf 135804653068487)) (lf 7852630077)) (node (node (lf 121506572181645) (lf 116559172206676) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 9371954905720602493000) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 9445624760937472376854) (lf 6510338079) (lf 6510338079)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 12080513076) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 1130512369127571492) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 9002902928456405270596) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 17047249022) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 918817894384107544) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 1130537660177088582) (lf 1712209) (lf 1712209)) (lf 7986913395)) (node (node (lf 47832447049751) (lf 1144008874291871788) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 9371900848231422787630) (lf 516123) (lf 516123)) (node (lf 5704851481) (lf 140746884644876) (lf 5704851481) (lf 5704851481)) (lf 9445881521099734106302)) (node (node (lf 8191210140077751713934) (lf 95667712540696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151792) (lf 10402988040) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8657838175) (lf 127554355527716) (lf 8657838175) (lf 8657838175)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 139650862661696) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1071947981182058534) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 9003056051943247773766) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 83570400452632) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 783712104586002460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 9002677715489687502856) (lf 14295916691) (lf 14295916691)) (lf 16443547829)) (node (node (lf 6715326495144419672198) (lf 98966986162228) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 8265096207105371308084) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 91269397528596) (lf 1810587) (lf 1810587)) (lf 141304358772929)) (node (node (lf 1368227) (lf 105563585773596) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 792718755963994124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 134151559610406) (lf 1892581) (lf 1892581)) (lf 3162439))) (node (node (node (lf 13355786375) (lf 11678277678) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 123159664394326) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 16845930564) (lf 112713566560397) (lf 112713566560397)) (lf 1067481769849749676)) (node (node (lf 29139004497941) (lf 783715955963707422) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 6715398556030482104350) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704470204565) (lf 108860778528776) (lf 134704470204565) (lf 134704470204565)) (lf 9372058511608756486326)) (node (node (lf 84122707067016) (lf 105564055928896) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559197) (lf 7822338327135587500096) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 90170020102166) (lf 6241820749) (lf 6241820749)) (lf 3195149)) (node (node (lf 3154436103) (lf 117658348077086) (lf 3154436103) (lf 3154436103)) (node (lf 12027736550504451858498) (lf 738675560569667598) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 7305793455477668479024) (lf 1876069) (lf 1876069)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 116559910174766) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 882790749182656534) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 134154378182736) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 14362001443) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 7527055291976643887128) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730767) (lf 1130531062973005892) (lf 16040730767) (lf 16040730767)) (lf 62129856716849)) (node (node (lf 117110136283269) (lf 864785690951942188) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 7896125292435443646508) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108007568553951382) (lf 8707908112678497615880) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1711438234393477180)) (node (node (lf 990895282651873420) (lf 117655261069379) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 1008918474234003532) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 9445777883324803252246) (lf 15101321431) (lf 15101321431)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 112162400469046) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 792724804284579878) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 9002947964452679057476) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 774702703288090648) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995961004) (lf 9371900836136794882072) (lf 105564995961004) (lf 105564995961004)) (node (lf 62128917192777) (lf 1130533264412213352) (lf 62128917192777) (lf 62128917192777)) (lf 16577880275)) (node (node (lf 118207768879251) (lf 864786796906020910) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 7896026217641687826484) (lf 1548467) (lf 1548467)) (node (lf 1549285556453179416) (lf 9445795892225754628108) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 2105473)) (node (node (lf 4362330137) (lf 109961363914776) (lf 4362330137) (lf 4362330137)) (node (lf 140750441906352) (lf 1130512367248523272) (lf 140750441906352) (lf 140750441906352)) (node (lf 141302345490641) (lf 140748495257636) (lf 141302345490641) (lf 141302345490641)) (lf 3350935))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 123158724870216) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162629) (lf 882802294390292528) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 9003074085033454960744) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 878296495806578716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412501) (lf 7527172387765978988572) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 90169080578056) (lf 1744981) (lf 1744981)) (lf 69826975260727)) (node (node (lf 7896026205551489900678) (lf 864791188510081078) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575925) (lf 1008905280094470196) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 107762072190996) (lf 1826971) (lf 1826971)) (lf 3187075)) (node (node (lf 3557138469) (lf 117658213859356) (lf 3557138469) (lf 3557138469)) (node (lf 125908377215173) (lf 882790748511567884) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 9002947947960004640806) (lf 1876131) (lf 1876131)) (lf 3293511))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 139653010145376) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 16846028880) (lf 130306960629957) (lf 130306960629957)) (lf 69826572574823)) (node (node (lf 46732801187861) (lf 864780749256523806) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319459988) (lf 7822239229252087496734) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098995421161226388) (lf 135249057988616) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248985321)) (node (node (lf 10268885128) (lf 963880277192015907) (lf 10268885128) (lf 10268885128)) (node (lf 1564735) (lf 9371900858127027437632) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 108861718052886) (lf 6241755165) (lf 6241755165)) (lf 3277077)) (node (node (lf 127005875364007) (lf 95669054717996) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 882790748645785614) (lf 14430052551) (lf 14430052551)) (node (lf 7047258149) (lf 8781713125362212110384) (lf 7047258149) (lf 7047258149)) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 139649654702126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047094345) (lf 1153059503383511062) (lf 7047094345) (lf 7047094345)) (node (lf 7986864231) (lf 134156257230956) (lf 7986864231) (lf 7986864231))) (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 7527136356769936703512) (lf 1450033) (lf 1450033)) (node (lf 14966907023) (lf 1130534361507938372) (lf 14966907023) (lf 14966907023)) (lf 70926084186161)) (node (node (lf 7822230218758660702340) (lf 918841537910636588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220062870) (lf 1008900882047959084) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510272597) (lf 8707529812508821061644) (lf 6510272597) (lf 6510272597)) (lf 14093889002893308969054)) (node (node (lf 34636696838159) (lf 123158389456992) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 1144037459111051360) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 9002758795676143108132) (lf 1827031) (lf 1827031)) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 12214730806) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044949476249747592) (lf 882796796832153638) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 8781713136357328388164) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707914) (lf 864774695835664408) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12886352044) (lf 6346391615862070296604) (lf 12886352044) (lf 12886352044)) (node (lf 14027432137) (lf 1099009161364930670) (lf 14027432137) (lf 14027432137)) (lf 2007157)) (node (node (lf 100615582834823) (lf 1008901984982138926) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 7822284277342989189172) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 8560172033800502018062) (lf 778315) (lf 778315)) (lf 70927023743073)) (node (node (lf 6509797401) (lf 123155503644696) (lf 6509797401) (lf 6509797401)) (node (lf 680003) (lf 1130533257969762312) (lf 680003) (lf 680003)) (node (lf 140752589668572) (lf 9445795905419894161444) (lf 140752589668572) (lf 140752589668572)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 10469531676) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 117661435084876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 1044931880975925296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584194605)) (node (node (lf 10134659219) (lf 900805692213452828) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950764785684) (lf 918820093407363100) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7852433429) (lf 8707610875103090622472) (lf 7852433429) (lf 7852433429)) (lf 16577880247)) (node (node (lf 1677910037) (lf 100066497790006) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 7527136373262611120182) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 129752305074196) (lf 2056395) (lf 2056395)) (lf 3350935)) (node (node (lf 99517413499013) (lf 94568603549726) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1044920335097200652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 9445804913718660546598) (lf 1892515) (lf 1892515)) (lf 3457357))) (node (node (node (lf 4899151881) (lf 12886237248) (lf 4899151881) (lf 4899151881)) (node (lf 91277957943850287122169870) (lf 6641530511643681980440) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 16846258284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773485231)) (node (node (lf 117108257235091) (lf 918821190502998046) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437260579116744491030) (lf 9371900839435329765406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6376054807) (lf 8560172030501967134728) (lf 6376054807) (lf 6376054807)) (lf 16510779624)) (node (node (lf 1286299) (lf 1144024264971190339) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 7822338331533634011208) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 135249997512726) (lf 15101304989) (lf 15101304989)) (lf 3440925)) (node (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497927) (lf 738675560972320788) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 127556503011396) (lf 6778560549) (lf 6778560549)) (lf 3473755)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 11007123492) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 140753461313646) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797112474035109892) (lf 917571) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362477615) (lf 9371810764144247308312) (lf 4362477615) (lf 4362477615)) (node (lf 1071971074081079438) (lf 1130531063107223622) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 111225898279995991998988336)) (node (node (lf 30238650343447) (lf 1008900885470511148) (lf 30238650343447) (lf 30238650343447)) (node (lf 499755) (lf 7527136368864564609070) (lf 499755) (lf 499755)) (node (lf 6510272537) (lf 107761535320076) (lf 6510272537) (lf 6510272537)) (lf 14093884494345342271550)) (node (node (lf 855771350710796430) (lf 139651063988336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601584) (lf 747682759421771784) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1826975) (lf 9445525689442251440164) (lf 1826975) (lf 1826975)) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 116561118134336) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 1044926383417786406) (lf 1679563) (lf 1679563)) (node (lf 15638257865) (lf 9002947965552190685254) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961448981879698046982) (lf 954852741401444376) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 7527046286976412385308) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 6124985639985762959368) (lf 123159329734856) (lf 123159329734856)) (lf 13724904574675183108148)) (node (node (lf 118208171532435) (lf 864790088998453300) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 900818889037381684) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 8707538824106122330132) (lf 1827037) (lf 1827037)) (lf 8657969217)) (node (node (lf 303139) (lf 94568469331996) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 738675560435449868) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 107763280150566) (lf 876647) (lf 876647)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 13087522846) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 117661971955796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 1071953478740197424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130307833233612)) (node (node (lf 14161207443) (lf 85769423708188) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 6715389548831227346974) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 7305703361494888349704) (lf 117112149942421) (lf 117112149942421)) (lf 16577781975)) (node (node (lf 204821) (lf 954868679756505152) (lf 204821) (lf 204821)) (node (lf 499757) (lf 900819988549009462) (lf 499757) (lf 499757)) (node (lf 6510321749) (lf 8560172037099036901396) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 1026915284114751620) (lf 105563719991326) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 1071941932861472780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 129754184122416) (lf 1990851) (lf 1990851)) (lf 3293521))) (node (node (node (lf 83572078723204) (lf 13422362691) (lf 83572078723204) (lf 83572078723204)) (node (lf 105015240155303) (lf 7526974227183351070744) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 16846323828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040911023)) (node (node (lf 99516339658901) (lf 1008913529518686238) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512784544503480342) (lf 7822230229749414133804) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038389123694614) (lf 8560181037701221892104) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056435)) (node (node (lf 1286173) (lf 112161125695564) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 9371900862525073948744) (lf 4228243487) (lf 4228243487)) (node (lf 1008927826794610844) (lf 9076680872263355498518) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3359007)) (node (node (lf 7046750245) (lf 123156845821996) (lf 7046750245) (lf 7046750245)) (node (lf 1646665) (lf 882786895388696596) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 114362497499206) (lf 15638241445) (lf 15638241445)) (lf 3162467))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 105564793733166) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874311) (lf 1071941933398343700) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 140750776959046) (lf 16443547813) (lf 16443547813))) (node (node (lf 109961364447364) (lf 14228414548) (lf 109961364447364) (lf 109961364447364)) (node (lf 131403384938639) (lf 711652311524687896) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966988999) (lf 1130512371275055172) (lf 14966988999) (lf 14966988999)) (lf 62129856946257)) (node (node (lf 99516339626117) (lf 878297596391964716) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 900814490990870572) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 8707800026287440527368) (lf 135804116066455) (lf 135804116066455)) (lf 1711438234930479196)) (node (node (lf 846763051944411276) (lf 116555749425219) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 1144024264971518024) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 9076734915458884042774) (lf 8523604055) (lf 8523604055)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 139650057355316) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 1044925283906158628) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 9076689904751377694788) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 734172511369134104) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 9371864807339775852568) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 1044949473161969744) (lf 53331750395977) (lf 53331750395977)) (lf 16577896691)) (node (node (lf 84023517546404981246148614) (lf 1144008871808360492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 1144009971320356910) (lf 417835) (lf 417835)) (node (lf 6510157849) (lf 9076689873965052117004) (lf 6510157849) (lf 6510157849)) (lf 9445881521099733975230)) (node (node (lf 2080612377) (lf 98966247473176) (lf 2080612377) (lf 2080612377)) (node (lf 140750441922748) (lf 16845438984) (lf 140750441922748) (lf 140750441922748)) (node (lf 8657838161) (lf 129753378816036) (lf 8657838161) (lf 8657838161)) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 112163608428616) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 1130534359494672422) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 8707908152260916215888) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 1143997876692082712) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 9371729701549977747484) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 9445399573259522048008) (lf 16309215443) (lf 16309215443)) (lf 16443416757)) (node (node (lf 7895918115861830975622) (lf 98963563241524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056347) (lf 954862084565925940) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 9002758786880050085908) (lf 1827027) (lf 1827027)) (lf 17248821441)) (node (node (lf 1400995) (lf 109961632350236) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1130500272888872972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 140748629475366) (lf 1925349) (lf 1925349)) (lf 3211591))) (node (node (node (lf 10134610055) (lf 13087653934) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 14362214486) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 13288824902) (lf 130306155323589) (lf 130306155323589)) (lf 130307430383788)) (node (node (lf 46731190542357) (lf 783713201077731358) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319574676) (lf 7527055295275178770462) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098999269653364932) (lf 127552476479496) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249001717)) (node (node (lf 84122707067016) (lf 105560633008192) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 918839884616663104) (lf 12685058221) (lf 12685058221)) (node (lf 761941) (lf 91269531746326) (lf 761941) (lf 761941)) (lf 3244301)) (node (node (lf 6912598055) (lf 123155906297886) (lf 6912598055) (lf 6912598055)) (node (lf 12027664485213765386246) (lf 747682759824424974) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 7674728336952530599984) (lf 7315726437) (lf 7315726437)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 1130511268676403222) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 140751448047696) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 14362001475) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 7822203197156533583896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13624729743) (lf 1062957274601717828) (lf 13624729743) (lf 13624729743)) (lf 70926084186217)) (node (node (lf 6641530511650192507012) (lf 900827139401121836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220161190) (lf 8265060173910305767468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108003719927611542) (lf 9445777875628221857800) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711431637323710524)) (node (node (lf 8117414155484147122316) (lf 1144031961552699459) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 1144026463994773580) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 6494001601647080685604) (lf 1843423) (lf 1843423)) (lf 3408175))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 116560447045686) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 1130500274633703462) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 9445669822222513602628) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907278172292) (lf 810737553325326360) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879694508) (lf 963853890657894424) (lf 11879694508) (lf 11879694508)) (node (lf 1513262256791060552) (lf 1130534363923857512) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16577880243)) (node (node (lf 87421443301511) (lf 900827139535339566) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 8264961099116549947444) (lf 1548459) (lf 1548459)) (node (lf 1549291054011318296) (lf 82472901722126) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 8658083953)) (node (node (lf 6509813785) (lf 112160387203096) (lf 6509813785) (lf 6509813785)) (node (lf 565315) (lf 1044920334828765192) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 8707908128071660404772) (lf 141302345474257) (lf 141302345474257)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 10201096216) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577741) (lf 13422690376) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1130511270421233712) (lf 44535388872717) (lf 44535388872717)) (lf 7584194667)) (node (node (lf 1543675923) (lf 783715955829489692) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 7822320292945868685340) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433491) (lf 8707601867903835865096) (lf 7852433491) (lf 7852433491)) (lf 69826975031351)) (node (node (lf 7896026205551422750854) (lf 900819985864613942) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 9371954894725486215220) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 108861583835156) (lf 1728715) (lf 1728715)) (lf 3260675)) (node (node (lf 3557072901) (lf 123155772080156) (lf 3557072901) (lf 3557072901)) (node (lf 117111478853765) (lf 891797947766325260) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 8707908129171172032550) (lf 1925351) (lf 1925351)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (node (lf 91276186993368266130636814) (lf 17046683760) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 15570526312) (lf 121509793800333) (lf 121509793800333)) (lf 69826572574767)) (node (node (lf 83418980840614172431630340) (lf 864777994370547742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 140746616209416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753999134952)) (node (node (lf 10268868744) (lf 963880277192015939) (lf 10268868744) (lf 10268868744)) (node (lf 4362592311) (lf 963875880890449984) (lf 4362592311) (lf 4362592311)) (node (lf 761885) (lf 114359276273686) (lf 761885) (lf 761885)) (lf 3277079)) (node (node (lf 819750800901554310) (lf 98967589650476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503794375) (lf 1044920335231418382) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 9445795912016963928112) (lf 7852630117) (lf 7852630117)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 100067638165556) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 747687708499165220) (lf 5436416009) (lf 5436416009)) (node (lf 7449927751) (lf 135255768875116) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 7822284261949826400280) (lf 3288719405) (lf 3288719405)) (node (lf 16040648847) (lf 1107993270875504708) (lf 16040648847) (lf 16040648847)) (lf 62129722499121)) (node (node (lf 7822230220957683957892) (lf 954857684640227372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 7084369475098456277038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167561) (lf 7305586270103599759372) (lf 5839167561) (lf 5839167561)) (lf 14093889002893308969022)) (node (node (lf 52228882882575) (lf 1144037461594194016) (lf 52228882882575) (lf 52228882882575)) (node (lf 9371810785588483047582) (lf 698134917183275016) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587351) (lf 96768029491236) (lf 17114587351) (lf 17114587351)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 139650191573046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249731208) (lf 1130511269750145062) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7584161895) (lf 9003074065242245660740) (lf 7584161895) (lf 7584161895))) (node (node (lf 918828892453707908) (lf 900803493190197272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 6420178592157042720796) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1108019659154571380) (lf 15101206733) (lf 15101206733)) (lf 7852679221)) (node (node (lf 118207768879239) (lf 95668451278894) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 7896071253637961613364) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 8707745986390446866446) (lf 778267) (lf 778267)) (lf 70927023743041)) (node (node (lf 6510092317) (lf 10201464856) (lf 6510092317) (lf 6510092317)) (node (lf 1614019) (lf 1071941932593037320) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 96768163708966) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 13087506460) (lf 1543626759) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 123158993305676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 1130531061630828592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722466349)) (node (node (lf 12013707411) (lf 918820090991370268) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 9371900838335818137628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327135043605) (lf 9002758780282980319240) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975)) (node (node (lf 204823) (lf 1144014371850010678) (lf 204823) (lf 204823)) (node (lf 4094074909) (lf 7822284278442500816950) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 140747421515796) (lf 1663131) (lf 1663131)) (lf 3416479)) (node (node (lf 125906229502117) (lf 95668115193886) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 1130531059214909452) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 107763951239216) (lf 1990891) (lf 1990891)) (lf 3490125))) (node (node (node (lf 9740205143286557491204) (lf 12885450816) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122137102) (lf 6715317487938654404632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 15973179502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943791)) (node (node (lf 99516339626131) (lf 954849988058832926) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578662) (lf 1144001175227334686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7986667591) (lf 8707745983091911983112) (lf 7986667591) (lf 7986667591)) (lf 17181884648)) (node (node (lf 1302683) (lf 1144024269602144328) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 918844282663174216) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 140747555733526) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 8486322024707295297670) (lf 112161729380396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 792714901499109396) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 129755526299716) (lf 15906709733) (lf 15906709733)) (lf 3490139)))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 116560312827956) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 16845668388) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 140753863966836) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 1597552) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703087) (lf 7822320290746845429784) (lf 7583703087) (lf 7583703087)) (node (lf 1071978771065159822) (lf 1130533262130511942) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 111225898279995991730552880)) (node (node (lf 47830836387863) (lf 94568939651116) (lf 47830836387863) (lf 47830836387863)) (node (lf 499739) (lf 864786793483468846) (lf 499739) (lf 499739)) (node (lf 5839069209) (lf 114358605185036) (lf 5839069209) (lf 5839069209)) (lf 141304358953199)) (node (node (lf 999886538786652302) (lf 85772107743256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744817) (lf 1130494775062216712) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587295) (lf 107763145932836) (lf 17114587295) (lf 17114587295)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 117660629778496) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 1130531060959739942) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 9076734941847163109446) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911371) (lf 954846689523949592) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 774704905331245084) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 6493920521460625080328) (lf 5839167571) (lf 5839167571)) (lf 16443662549)) (node (node (lf 100615985488007) (lf 954862087988478004) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 7822338320538517733428) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 9002686729286012026900) (lf 1810643) (lf 1810643)) (lf 8657838145)) (node (node (lf 319523) (lf 95667980976156) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 108862791794726) (lf 942183) (lf 942183)) (lf 3260741))) (node (node (node (lf 9597689991) (lf 11544059948) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1130534360165761072) (lf 114912724082885) (lf 114912724082885)) (lf 130307833233580)) (node (node (lf 7748434236364146507923) (lf 1144000075715338268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 7527046288075924013086) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319253) (lf 8707655911099364409352) (lf 134704470319253) (lf 134704470319253)) (lf 16577781943)) (node (node (lf 1677893641) (lf 963875879145463872) (lf 1677893641) (lf 1677893641)) (node (lf 499741) (lf 9371846809433940754486) (lf 499741) (lf 499741)) (node (lf 6510321741) (lf 8707908119275567382548) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 1026919682161262724) (lf 109961766567966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 1130534357749841932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 134152230699056) (lf 1990819) (lf 1990819)) (lf 3375445))) (node (node (node (lf 900803497552822404) (lf 13423370312) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 702645112269930520) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 16846340214) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718383)) (node (node (lf 117108525703317) (lf 89620801781790) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730988573316399126) (lf 7896017206044386557996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 8707754990291166740488) (lf 135804116164807) (lf 135804116164807)) (lf 2056427)) (node (node (lf 1946329101) (lf 112163273179212) (lf 1946329101) (lf 1946329101)) (node (lf 8523341871) (lf 963880278936961096) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 9445615753738217619478) (lf 1826911) (lf 1826911)) (lf 3490079)) (node (node (lf 3288653833) (lf 11543642156) (lf 3288653833) (lf 3288653833)) (node (lf 4899528773) (lf 891797948303196180) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 127556637229126) (lf 16443613413) (lf 16443613413)) (lf 3195235))))) (node (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 109962840309806) (lf 7046733833) (lf 7046733833)) (node (lf 7047028807) (lf 10403102742) (lf 7047028807) (lf 7047028807)) (node (lf 15369543845) (lf 127557308317776) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 14227767363) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 7527046284777389129752) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730823) (lf 936856485035114564) (lf 16040730823) (lf 16040730823)) (lf 62129856946225)) (node (node (lf 117108525670533) (lf 810742501865848876) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 9371846803936382615596) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 9002947931467330224136) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1711438234930479164)) (node (node (lf 990878240020267148) (lf 1144030862041055299) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 954875278705459276) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 9445669796933746163734) (lf 6376054815) (lf 6376054815)) (lf 3391789))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 105565330604086) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 1062939682415673380) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 8560226106682844512324) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 711652308504789016) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583834161) (lf 8265096191712208519192) (lf 7583834161) (lf 7583834161)) (node (lf 62127843418185) (lf 1062963871671484496) (lf 62127843418185) (lf 62127843418185)) (lf 16443662547)) (node (node (lf 87421443301523) (lf 810743601377476654) (lf 87421443301523) (lf 87421443301523)) (node (lf 11584834534455200006170) (lf 7379517383576880857140) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1549291054145634376) (lf 9445669791436188024844) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 9445881521099197104318)) (node (node (lf 4362330141) (lf 100065759117336) (lf 4362330141) (lf 4362330141)) (node (lf 1153027620231151792) (lf 882790748243132424) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 794705) (lf 130852890460196) (lf 794705) (lf 794705)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 116561655005256) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 11812429872) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 9445777915210640457808) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 878288799225069596) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 7379508363183486566428) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 82472499068936) (lf 14430134419) (lf 14430134419)) (lf 1103514964915290292)) (node (node (lf 7896026205551489900690) (lf 1144013272338382900) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9224227824150015983770) (lf 9371900851529957670964) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 7674638249566820237332) (lf 1827019) (lf 1827019)) (lf 141304291655872)) (node (node (lf 1466531) (lf 112160655638556) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 10403020812) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 9002893904764476096550) (lf 1990885) (lf 1990885)) (lf 3227975))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 139652339056726) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 16845946950) (lf 114912724033677) (lf 114912724033677)) (lf 1957999)) (node (node (lf 46732801155093) (lf 810734798842003486) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 783713204097630238) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 990909030104334484) (lf 129751499767816) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577896681)) (node (node (lf 10268885140) (lf 1144019866924638272) (lf 10268885140) (lf 10268885140)) (node (lf 12685058205) (lf 7896161332227578953792) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 8560036930209727168534) (lf 6241820701) (lf 6241820701)) (lf 3162383)) (node (node (lf 6912663591) (lf 10604118046) (lf 6912663591) (lf 6912663591)) (node (lf 12027736542807803314182) (lf 792718756098211854) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 8707746005082144538672) (lf 7852597349) (lf 7852597349)) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 7181017131) (lf 123156980039726) (lf 7181017131) (lf 7181017131)) (node (lf 7047028805) (lf 1098963531296833558) (lf 7047028805) (lf 7047028805)) (node (lf 7047274567) (lf 129757942218856) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 14362894422) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 7379508360984463310872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040681615) (lf 1130533261996294212) (lf 16040681615) (lf 16040681615)) (lf 62129722695761)) (node (node (lf 7822122132367603810436) (lf 918828887084204067) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220161174) (lf 9371864818334892130348) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108007568553853078) (lf 9003074032256896827400) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2089087)) (node (node (lf 1302559) (lf 1144031966183538774) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 963886876006727764) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 91270471270436) (lf 17114603743) (lf 17114603743)) (lf 3440943))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 117659958689846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936859236700815496) (lf 11141341222) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 8707908145663846449220) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095354028164) (lf 810731500307120152) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564995961004) (lf 9371909843336049639448) (lf 105564995961004) (lf 105564995961004)) (node (lf 1513271052884082760) (lf 1130534364192292972) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 16309182643)) (node (node (lf 100615985504407) (lf 954858789453594670) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 7379562419573154644020) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 140747018862606) (lf 761931) (lf 761931)) (lf 8658083937)) (node (node (lf 6510092319) (lf 116558433779736) (lf 6510092319) (lf 6510092319)) (node (lf 581699) (lf 1130531058946473992) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 8781695104366632828964) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408193))) (node (node (node (lf 1543577607) (lf 13087473688) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 139651399532616) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130512369932877872) (lf 59928820162573) (lf 59928820162573)) (lf 7584194661)) (node (node (lf 3422740499) (lf 864776894858919964) (lf 3422740499) (lf 3422740499)) (node (lf 11363464594523139899412) (lf 900805694897848348) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7852433477) (lf 9002749773083725561864) (lf 7852433477) (lf 7852433477)) (lf 17114783987)) (node (node (lf 1253401) (lf 954863187500105782) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 1144013269855240244) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 114359142055956) (lf 2056403) (lf 2056403)) (lf 3285391)) (node (node (lf 55528894341157) (lf 10469900316) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 1130512367516958732) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 9003074048749571244070) (lf 1990887) (lf 1990887)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 6346382606463792283672) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 16846225512) (lf 130305886822541) (lf 130305886822541)) (lf 13503521126143666995246)) (node (node (lf 86321931657363) (lf 878307491057238046) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 7822338308443889827870) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 7305793433487435923464) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140753999134952)) (node (node (lf 237595) (lf 109958679560259) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 1008911877164236864) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 127553416003606) (lf 15101305045) (lf 15101305045)) (lf 3375389)) (node (node (lf 1035927981531652258) (lf 100067101294636) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490512007) (lf 1071941932995690510) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 108864805060676) (lf 7315693637) (lf 7315693637)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 105565196386356) (lf 11611234443) (lf 11611234443)) (node (lf 7047028745) (lf 792723704772952100) (lf 7047028745) (lf 7047028745)) (node (lf 7449927719) (lf 140753327095916) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 15033983072) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622125) (lf 7896071238244798824472) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065159878) (lf 1130538759554515012) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 62129454063665)) (node (node (lf 7822230220957885309060) (lf 963864889196724268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516157) (lf 7822239238048180518958) (lf 516157) (lf 516157)) (node (lf 5839167513) (lf 9076473701182937939980) (lf 5839167513) (lf 5839167513)) (lf 14093889002893308837950)) (node (node (lf 86441664369572064459407374) (lf 1144037463741677664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 1130480481410842632) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 8707655926492527198244) (lf 14967038111) (lf 14967038111)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 109964048269376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1130512369261789222) (lf 1663051) (lf 1663051)) (node (lf 7584161865) (lf 9445795923012080205892) (lf 7584161865) (lf 7584161865))) (node (node (lf 1171471) (lf 918823944382414872) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 711654510547943452) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 5534689829625983565832) (lf 15101206729) (lf 15101206729)) (lf 7852564533)) (node (node (lf 118209782161559) (lf 1144009973803499566) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564827) (lf 864790092018352180) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 8560181040999756775438) (lf 680011) (lf 680011)) (lf 70927023611969)) (node (node (lf 6510092313) (lf 139648178307096) (lf 6510092313) (lf 6510092313)) (node (lf 1630403) (lf 1130537656016338952) (lf 1630403) (lf 1630403)) (node (lf 140752589668560) (lf 9002803832771928522790) (lf 140752589668560) (lf 140752589668560)) (lf 3178821))) (node (node (node (lf 4764852231) (lf 10940039198) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 13691125836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1062946279485440048) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315497005)) (node (node (lf 14161191059) (lf 954848888547205148) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 963856089681149980) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 96766150443016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114783959)) (node (node (lf 1677910025) (lf 900825483422752832) (lf 1677910025) (lf 1677910025)) (node (lf 499765) (lf 9371810780636921724982) (lf 499765) (lf 499765)) (node (lf 9224371956932425629850) (lf 7305793440084505690132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3482023)) (node (node (lf 810742502000967812) (lf 98966650126366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 1062934733606715404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 108863462883376) (lf 1925315) (lf 1925315)) (lf 3178833))) (node (node (node (lf 110511187370119) (lf 13087801408) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524510375) (lf 7084252369413516525592) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 16846274670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718439)) (node (node (lf 117108525670547) (lf 963857187447791646) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 7379508371979579588652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839052823) (lf 9002893888271801679880) (lf 5839052823) (lf 5839052823)) (lf 17181868264)) (node (node (lf 1269907) (lf 954875276826345539) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 9371864833728054919240) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 7305793441184017317910) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 3288653861) (lf 116559775957036) (lf 3288653861) (lf 3288653861)) (node (lf 14430036103) (lf 10403086356) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 134153572876356) (lf 16443580645) (lf 16443580645)) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 117659824472116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 882795697320525860) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 8560181070686570725444) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 17046986878) (lf 95118293049483) (lf 95118293049483)) (node (lf 62126769446959) (lf 900803495874592792) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071978771065127054) (lf 1130534361642156102) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 111225898279994892218925104)) (node (node (lf 47832447000599) (lf 94565516730412) (lf 47832447000599) (lf 47832447000599)) (node (lf 516147) (lf 9371810776238875213870) (lf 516147) (lf 516147)) (node (lf 6510256201) (lf 129751768203276) (lf 6510256201) (lf 6510256201)) (lf 141304358887615)) (node (node (lf 999903581552459926) (lf 86871619387416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728433) (lf 792718755695558664) (lf 141300197728433) (lf 141300197728433)) (node (lf 1843297) (lf 108862657576996) (lf 1843297) (lf 1843297)) (lf 3473719))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 123158187999296) (lf 130304007577771) (lf 130304007577771)) (node (lf 1925323) (lf 1062940781927301158) (lf 1925323) (lf 1925323)) (node (lf 128108541542600) (lf 9445669823322025230406) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480971) (lf 963853888912908312) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 6715398554930970476572) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 81372987424776) (lf 14430150867) (lf 14430150867)) (lf 16443662517)) (node (node (lf 118208171532423) (lf 963869282075697204) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 918833287546896436) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 9445408587055846572052) (lf 1810635) (lf 1810635)) (lf 17249067233)) (node (node (lf 352291) (lf 98966515908636) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 747682759690207244) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 127554489745446) (lf 942187) (lf 942187)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 11543273516) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 14227996756) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1130538758212337712) (lf 114912724082829) (lf 114912724082829)) (lf 1067481769849749676)) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 774706004842872862) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 9002803816279254106120) (lf 134705007206597) (lf 134705007206597)) (lf 16577650871)) (node (node (lf 204809) (lf 1008911880586788928) (lf 204809) (lf 204809)) (node (lf 12953559221) (lf 900825486107148352) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 9445795896623801139220) (lf 794717) (lf 794717)) (lf 3211529)) (node (node (lf 1368103) (lf 112160789856286) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1098963530625744908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 135251742343216) (lf 1597603) (lf 1597603)) (lf 3391829))) (node (node (node (lf 109960357789828) (lf 13691543628) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403519221927) (lf 6346391613663047041048) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415751) (lf 17181139072) (lf 14027415751) (lf 14027415751)) (lf 1144045712696983726)) (node (node (lf 99516071190661) (lf 1144003926154002462) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 8264952087519248678956) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 9002902895471056437256) (lf 118211661586583) (lf 118211661586583)) (lf 8658002029)) (node (node (lf 85837127663780156267462668) (lf 1144026463994478659) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 9371909869724328706120) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 7674737329858134196246) (lf 6510338135) (lf 6510338135)) (lf 3211553)) (node (node (lf 7046832167) (lf 139649520484396) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 1130512368053829652) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 129755660517446) (lf 15906676933) (lf 15906676933)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p30665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da43e34f9f8aee061a7c5c54d0a8e141a3dcc7b9105a016c7c54f9d8a9a141a13cc3b5008209e27cdc25d0cdd3e663208658833f067c7a54f9784fa3b82236c5d10ba6008a13cc46f07b508fe23684630aad087e30a83e6811f09e411f808f043d3e5609b816a860f014c30c430186020c1c1a34f93883618fa3fec82d0ffa17020f9c1c303e53e4620d85f91f1f188431f4f8d82be01d278ccf1900e93e2e3e28f249f1308741a34f199e321ee27c3c18102293e160158f128c330ebc30c84f507d13e0e1c9859d08b53e06124823d068d3dfe75787c49e270eb42f884cf0789143e1db841d1e25143628685450a1d3df625f850a862713441e2431186220ccc1894f7b806a3d1a3b4c8270ed13de600580070285205e00381448edb205c3b642eb8dae1b640a342e785d60cac1734f778b260fac2834f758ade3dce2c585b09d5b01bc7564f718262165c2854f6f81fa15dc2744eb787223ada0a5c03500f6004405841478296004c0a344df8db2137a7b6c1c1007e075a7b5c43b09313da6069810c9ceb15bc2d846658032028473a46618cca17143304f67846a3d9641b878990421e227b1c4db0aad3d86321867e9ebf022405641a1865e0ca42c881a09ebb02fc0114f5b8ca639727acc38906153d5e06981449eab170c2e2867e9ea71d142db4f458a921262734ce6904e51e1e7a287869ea317fc74e4f4f81a6044a7a6c10905c93d2e04480ca9e93164c2ab4f47811202c2787c3271e1e20ba7a2c83310813a2e0ba8e8b0aad3ce607b8f3883eb18b40fa4f438a7614fc24b45b9876a15bc2b883de833f166c0cf45b78b7214ec2db4f418ae63bda79fc8490f530c9c3da87a89e7b0bdc79dc8430f3b20a43ce4f398aee393a79bc73f0cfe3ae61c78eb8831705cc0c5471f8e3e3cd61c1867e9e6716442d84f31811202ba797c17902e602ba796c7c5104720b44114f2b838a085c0114f2987060e82793c0150bc13c9630d83e7875e0f9a791c3af00b60fa2412c81710493c8615c83469e3f070c31485e09e3b163424c4f1b8c5201840f84f19905a1d7a3edc7f70fb51f5e3e187d69e2f017424c4f15906a1f8641487e09e2700ec1ee4f119482273c0d389e68d57178437d86ab0aad3c3e41f87a08f0306ec3c081d09e1b0dbc1cd4f0b86a21c1a784c55f0e090f0e1d683c287c70ebc1f147c390561f0a540c1a915013c1e2a1855508e93c1602f807c9e07267c0d389a89e0326c44d38123133d3bfe1ab87068d4f1bec3534efd875a17a420683c2954f056c2688aa69df710ec23a4ef9847e0d1a77bc58d0b611a9e35385569deb034c08740b58b3a0e4c39340b38166002405a4e6b871639aa779c575079211d2778c3870df21b3c3a087248a5f0d6c32b870a88b705d40cf43ab8b1e0eaa22bc4570a5e116a5c9c5690ca239721d5c6f90e860ea61c38726822f045c5b8872d16dd045e39d873117250446088800b022d02161d583290751020e042800701053bbe02283d89ddb1224284445f811a117c0584e9785523a5a775c3910e513ba62fc83d69dcf17ec31f4ee5838607c2771c1c30c5e07c226fc38d0e45136626c84df0aad3b860e1862303e10b0616083469dbf1b143794edd85720c323f5c04502251d3e3a787eb0a553b3e0b98ece8e531be43944edb84fa07b60e181ec9dab0ed476a4ed9876a070402380229daf12fc2ab4ed587be12cc1ee4ed38bfe11ac1ef4bf18aea155a242c47f090a13fc2ab4bef97e22fbc2ab47bf8c0e011c1ed47838fee1efa3a9c7530f05024e0bc809284f709ec13b834690132024768c8170fd53b3e2ab833103193b36244848705193b2e31681f29d93070c0fa4ec781a6050a762c4b90b611dde2b987769d870da40c44ec1820e03dc0114ebf81e604040114ebd842a0a320c4c57703113aee2ba84e69d73166c0ba80c903413aa60b98ea89d6f1be42cc867d0e4d3ad60e1862f03e93ace3dd8765904e1d92758c57701fa13ba753c1731d4d1dae40b876a901f209c4074eaf905a1ee2756c62f03e53aae41987869d5315e4753c36303151e063df87f70f013a962958ea38f7220b43f44e518af23942391c6f90e453a863dc882d10093a7e14f8a069d3b190c32e469b90361a6a41ec797105220d2418c215051120763ac88388eab20c43298755103a1a7a40dc83d107e206a74dc10b07a613ba40fc69b0eaf1d5c40f4e8386b23a0a74cce55105d3a5e1b083a09d2b0cec1484e93814e062a748c1c5038e0d1a747c21504ad39f605b82909ce339f4526478586da39c23b8c8330ee11d2e73d839a84271d2c3c282129d1b030c0d04e8b81b6067a3cac8330f293a261dc83bb0aad3a1e05481d304b13a1632982349d0715b4329870a9d030ae473fc21506ca0d1a73ec2a513e539ee72c87ae9cf30d9c07d8e4e9cef26ac0d889c49ceb062c0c38367022539ce139832505ed39c615b82f69cdf15b43844e6d820605b2735c175025e067a3d9c84907361d6e3ad87b28ff71d2c3fd85c09cd3399438c4e67826605aa732c8450f2320843c8478b907e1e2a731c0d3004539860ba81a09cbf12fc2744e5d8d36396e385881d1cb320cc418477b907e1dea72bc8470efb1fe43be4e55907e20f2729c35f074139460b980ab0eef0da40c547598eb21dda0c4c17301fa0622727c1730311393632483410aad) (ReplayFast.packedGroup 6 0x42b615b87a0a157162c2d95073a0e6114a854c3530ac6025c853c0eb02fd42962b785b28f571eac41c50a3808a3f92850c5d50cb5427e1c08e52a13b010c0eb509b86fe065c38b81190d920c3a84cc5fb03b1425e2b98ea6a12b15cc0c5509387020e92848c5fb211f00e40ed4fed88463fb2846c03d022a05cc0c185569cc70194731508b81aa0b0a844c59708b50c9e1ba82730f220c9a142c0670509421e01f81daa10b18140ec5083873a0d1a7c9c5f91f2541de3039076a103165c73046a98d520b0a7c3c03d1f0d3a0630380471d0141fe021860505be077283ec04107b141ee303804707bd41e613e82aca0ef011c1ee47f988321fe283ac5f9084a1fe602087f8a0e71f4c29c44938bf24192246c48d092541c62f983c2a0df109431f506d85720c3a835d0150eb941a6043826b0171419e20f863ea0cb106c1ed506385720e2418750618a76142a747c3651d1d417e09580dca0bb17ec0ed4f49897e3d2282dc5450b6141660be89baa0af13441e2505580be20ca829c6c509d5414674c8718a09f0afc18743e989ee100c1f44e8183e63b940ee8e8103b5413630381dca0970a5c4d0504986c20e84823c33504ad4116215863ea08700ec213807ea083181c0ed503f848a076a3a7c7f109ee1d3c3e4503d8072075a81dc05f02c201ea81cc5930a0d40de031842300fd40d62cd845a906700ec214807e88fb03ec1b385791c9d11de23b853f08f90a161428832a067008c09c80caa0630e2c18747f180b21fc26b1c4f71ac540be15c82e0a05b18b4772502b843a1782814c8050c71409e2a585550931409627183dea047173432d4ea19fce11343eb48079d4218e2258c8070fb2169c2584eb38bde021c017822b013a3acc1e14ff1870a20aa77ecefd0faf3fc425744ad9e4a1f5c256409b8062021c226809aa04315c42d7501f871a0d1a80ec5a70959406e1c183a4a03315bc27350178ade155a80ac7c31e49404e2b884729fcf00bc7f350118076403e2fc83daa01b018c040500b86c6393a804c3850335401e1c5819aa00b0234057500385760372800c03500fd3ffe519812314c93ff615f80dc9ff7368c6c781ff1b293fe62bc81869fef151c2d84ff584fe3c6a7f9c4ad1fe31f643dd4fef8b2206727f6c0631041308e2ce81a2887b10f40494c219842308c2ab4feb8b3606727f4c60f0d2e0f9c3eb84b09b5f1a5c3458dae9fcf113477e46a58dee1a9437a4fe58bfe0f6a7f1c5450a9a12627eec74501093ece4208e591d053a6e2c88e609d271cfc2db4e8d8ae6061a742c05f00fd393677b858d1fa520fe13f88338c523b923b5c59b07263982002c76b000920b60a28149071620ae2cd8e6090531bac04248278c5e0fe2410c62107f1036e74480da90031bf472647ff86b63a123fcc3b51fb91fde01a807a8feb187431f47f38d0e3eca3f7c5751d351f562bc8e9283a306ec0e8417f82de05fa1e0c3ad07810f1e1d683c6832f05c40cb43e9875e0fa23dac38f1d190c4e20783128ef31ed43bc47a58ff21e923d5c7f90fa91d463d587508ec31eac3b047cb8fee1f2a3e9c8210fa51e5e41487968f4720cc3d1474d90661d323e7c83f0f9d1e6641f87988fb3209c3ec4763905a1d8a21cc82b08711d2641587488b8320042e047ed8ffe170229cc7f30a711f3e3f685388f4b1fd429c47a38fde14e221cc7cf08710c9e3d283268e9b1e8c19340058e9a00123a4c74900091d463a880049f3f05cc7cf421f80ae087a7f0c5731e650c1e20483069e37070c78d4f2580b63c92777c3b51ddd3a5e1c18e9687531be41d44ed3876a3b4a774c3b51dd13f7e3118ee68eef05cc3bb40dd82ee0372358c6fb0d611c8637c87208e4b1be439247278df21c9a0f7c1c303dd06160b98184830f05cc0c3418d82e606320eec1c103b907660e081d883b707040ed43d9876a0f621efc3b507bd192637e864887f30edc1fc42c3838e0b0a264c3bb0991075e0e081d6833b05d40ce41a382ea068a0cdc175033539be1ae8e6e87b70ed41ed43d7876a0f5a184c06b06113eee2cc8fba9f7318ac7dc408f838a023a7cbc0671f2d02d637c80b49d6b01bc75a47bf876a1efa7eec46707b53f6e19d8335061907c601185d103e13f6625f85069faf049c0114fd585b20d1a12dc4410aad095612a832d04b53f4e29f849c9d473c4c751852c9fa31a0431c47a78a720c9c3d387f4862700c41894fcf803202b27e6c53b0a7e126213cc5ff04f13a061c48e808f4f1fe43d34fcb80be01ea7e4c53d0a0d026e0be809a9f8f10ec23c4eeb8b2a3baa765c06100fd0c260e183091d953f162cd8f638876125a332c5790cc91f7e41987de86270eb42f483128fe30ebc3f840db8d4e155c06d84c88c8f006408a44e189c23d8a1e2c3ad0789023e323808e83eb01ac0e1830903e93f0e06080228fe313dc1f447e58a721f9441487f09f8302342ab4fbf8bfa3ef6321865a9f7719f477544938926155a7dcc3b700da14141fc4fb78aea13a27dac3fb0c7d127e21d85568937126c2a3849e8ecf20ac3b34fb3845617bc2288f988f4320fc3d083269f6317d4321865e9f5f1d843d587cd07cb0ebc1f24ead83863ab27d6cfa502cd3eae36f831089df058404044eb89d614f42774fa9806e01ea7d3c03701013e9601b807e9f471b7c28643dd876a0f727d0c3e70172)) (q (ReplayFast.packedGroup 6 0x150c2aa83b508f646ac8d451ad840a2f4a8d5c5430aaa0ed423d82291226194449051a98b920ed48d4822b122611440ed8c1ea353076c5dd490582ee05e448289030045469e1148bbaa34b17240ed5053838a070c14340918aee024404485570662062a085c10b20a5468e0da81b71339468609d813f0045467e25f84e6a33b0e2c2cb814108b5466e1c5812f033546662cb81310339465e2cb813108b546561c5813d033508e62a685470a1508ce11c831b046543464e181a913b52c8621d847a8b6b16d48688b20a20f1cec8834b21964228da88ec2990cda37aa72bc37f1cad16d659089dd0b6a447451b51938db20e342cc8724a2f303ec1734d91869a0a5c8bc4ccd999a36b41008d90a32317f432e918f8baa1b1a8c6c32505a9462e2c983f7094146261c8828f8dae1654392428b851e0cd414551878b2604ac285517b81fa3e7a8adc36722b53eee36b8fbaa2f3083411a45b5964228dc4ee8b210b6a45e2883d1070e1516d64ee837122fa15cc2da8a1913e60d2c7a0858d096a16cc522917b1ce21cac2b49118a30b0e241888fdb0522460e08c80b7032d460607e84e6a2ff04d40b5517d8ae639e28bdca4d0caa29128bcc9c5034e28da8bbc3870e8645428bac7990f252c865908a4ca2e71e2c13651718c5a07ba8b5c6b905a543ce26380dc96432c844ee85b522d643cc52589f30e72157c329835b0e1620dc3c49171140e44dc04a8ea90976198452284a91c1145c6525855f13e60d6c32987390e1620dc3c4882f1caa43cc1b18383074a0e843a08293149e457c3339171047202540c28ea901f203ec25d8a4503ae12a46d0517193e6072c50c80fb030a393c29d853f0af212ec0b68f7b093945ae2da89f322d60e1c3a1913f22a2163c85291330ae227145238a190ef229128b5d16b149d45be1c09166a2db1d14855516b8b6a27cc329872d22d643628b4c38322d145ae2b98571016619844e28a450e8a025c695516986c6459e3a283a4a28f16241bf86cd228d44fe2b9913ea2cb019c0f651639f72209c18651618cda457e1bf85890e3145762208092a2b703ec0c251598ca244d6254869aa15318040ed477986b242a435c8779107644d28abc5690e15455614c90e2a2a30d7c1d2514f9e761c6a8a3c1230e36395e72b8196964327745908745135606b45254b83812a44ea590c5b5228e27cc1b18b8305260a5415183a707062c825c1ca4d13ba26ac0d6914706c6424c8a78a2906c6062c329809502362e0c80d8a0697070ddc10681e122a209bc333866d17060eac5274b839706454e2cc83a8a2a31e343c78eab0f3a44dc18c82f2a29f06b42b98a4aa29b02141d283830559452e30081d8a28f451c4ee51498db21c928a3c9ab034a2712163c2c702fd20f641e82d0903b44d440e817ea28b15bc85551438e823ada8a0c2a3039608c419282d0a27f1d0c89ec58f0b6544ee06f8184a2730d8c1d25137841a0a6411a51358cae15a438651338b1e1cfc2d9452f8ad214ba898c43b08e544be15b912d8d72440a7acc1e91eb144ae3598e6ea2530dcc38b512787020e82892c05d0101448e1ab86b90e1116d62da89dca23f19b45c9487982ce00d474245b58b6a28dc0d388791389446e153839aa22f19b438c511585720b92883c7a5107121e60d38369223a15cc8688e4f223603ec88a887914520adc88b4879834e4474868911b06d215cc72780fb1d86291c88a8e5110f221f48838371223e0ad48688133148a158c1a5816b00c23d641858a07071a0a6c527873122431d2c384511fa22a445a88ec1af1495446e1b485731c9e03ec50c5119873639ec3855117938a28641b48e511d8615cc7278a45148e037c2b191030e561cc42d9858f149d44564e28a191d861ae452351138f56114a888c2f7221f3cec38b510d820613a2885c573220d44263288452a20f1ddc727803d013e03bc0115105856e440e1ab90c90e11440630183daa1ff18a40f750fd9caa1c6287dc4c301b943ae87a82508b6b16d487550f78ae6435a875ca4f15970e1c3a0881f86c20e922dac5b521d6293474b8acb0526207a879ca4b0352271240fca4b0b120dfc0d48733140e27143368e510e32291442284a90ca2207a565ce97140e0214395858906fe19b438c88411cb2292c0d490f3159643dc87cc651148943de525836107420ccc042872b0abe3c2438586b306ae43c450c50f58c020772565c66d159612a4328829d0d3543ce0d48e51138943c607d82e4a1730d8415490b8a1df12fc28450ed83c20bd2875ca4d0e8a436c0428e970526281c4e2866d0b6e128c396835d172643a625a8a44a1cf040c17250e585e6064413a50e38cda1a6a870c06b02d5437e1fb81350a194376264908ca143171c85050db8ae643663a290d78b1a16ca86ac7910f3d16d62da89aaa1a701b476345b5835a06940d589c5149628dc72885730b1a291486982930552293450385b5149e1d0c2d945b586f615cc2c4866d0e8a16d4251872d0ca21a6e34d8718a1a706b452581ab1fba28da868c9dd035626aa867c5911cd543367b28230a1971e4413750bb8d9a0adc85d50c9907a0b4a863c4bf09c9431619a8252a1873a6473750c18212393a85fce990e1142f63d28846a1773cfc38d50b987060e9a85bc383051942d62b9900aa1671b3438b50b18e8a4292857c2c90f41) (ReplayFast.packedGroup 6 0x2f8634584010aaa152c24b832f068207241288267122231b42fa8e9c97bf1004623868b03fa2f7a3c1cc910f062faa5efc5550a96125c24c8285185d1e0e1428c328d17244463687830802099c34588018bea190c31785550a863e4c23a865a8d17311c20085550a86200423a854b17be16bc5e38c6918ea318463f844d0d1616945c54bdf978e100463484010aaa150c400847518c211346238bdf0d1631d25efc5430aa21bac2728b87099e31e25edc6df061d20063c1862f1f251e0e5d186159002311a200c91118da2e8c30a84010aaa152c3c1862109411e0e30a840104ce17d48338bbe8c2b0cbc1a0878304a2100419b861507f63f7c1448bc297af17d4811863e8c2b12240bc8177065e0d043c182511db22f5c200833717860a245ed861500a6319230acf8d0eba1f0c5ef8c911906185430c87f1192a0c246054bdf9f1a1d743e1875f1d5e3e146508f850c3232cc65a861506121fc46074bdb8c4607cc0bb854b066e0cf42a881750dce41fc187850702da05125ebc02700562f2a5dfc5550a9612825dccbb9177e27c414c8a40977f0a5c14f89fc977327ac50882a514092e9e1018c1a8f07099c2fa86610cba17343c1440184ce190c2008ba7176b17d432e4ba7922231b2200c26712220d041978251174e1804200817902ee3b640ba8487086216d25d8c0871f412eb6447851311112e9e30e82670c860cbc1a082510c021e0c32d440182f205dc76c83fb090e10043fa8bac88030fec5d384010fea32625d3c3fb0fea32225cac5550a96125a580c0451ed1244662382091745243e60b81fb185524162ff881388ca0f6a408c5f50cb511b60bb817908d91fce0ae80748f0712cc31f47818bea18fa349c6230c7d099e1338c468d0f1e041e142e9889a27d2133cc7104ce0cbc1a082570aaa150c343878305d208ac3f9803b08f61a4c4098ba7102210ac1028c88902708ac48846938a8600ec01b855508f60ba4115881308a22c0c26a869308162ff42438c00902700ec6304811982a27d23f9c78317451a4e2aa8543077a0ff423d8b0289ab05cc5d842e98aaa150c5ca803b007200dc23d8bd7177608145e982e909aa30545dc8bcb0a86154427384d1161113565dc8bcb0a8615442158487179a1bac5f084e70d260ff42688b7885d32ee45dd8bcb065e150c19e855117be0ba427684d48f072f1c34382670fe6204440987830412122c5f6478384121e0c6448047040630923c1c4010f05204e2438209193120462aa854308f21fcc115832f0682095c4fa844f041232923f9c2030fe520363288b008fe71fcc400c1fd185d1fce343817702f20a1460d8ed91fbe0fec5f48c610f0711447594687978e31d42a1855504ce152c2a8880106820cdc48282890d0e080c104881308f60a34012800d001e0cbc12b87830fe611445df47f3845627d23c1c80d191217bc3f98451080220443c183c2901b18541d7822b0c82188c60d8c610bf617bc3f984510bc2203448786a10ff5204e0238c1a8d0f2e8c133803b065e0d0412b8bb518c20d04133803917ae150c2aa803b08f600dc012832f04ae1a1c4888bba8d0f1a1c4098451178d135626a82cd15f5204e2f7864102e62aec32c881110261e0c3a983c703a203ac5fb4bb58aaa05cc2a18bdb176a08ac01d803708f63244602845117612e9e5d3804700762e625d3cba70072307a5dfcc8309123052482c905177e2f945cc8b9b04123b943118c2497cb2efc4828b9b04060814772862317592efe4828be5177608140fb8bd31dc22efa5f2c5430aaa099c01d847b065e0d0412b890517ae00ec5f28911183d2f9601d820503ee27d42288c891dc230ca5d8c17d157524162a1855502f205dc76c847b04ce00e4197834104ae24145ca81fd177e3b94311820917a524161158905122311444fa4905974e07f46198ee50c4608246444267865e0d0412b8c8717620cbc1a0825702ee0cdc0bc891104ce0a240e1802317ae2182133cbd704cd07c60e181f084cf24145e1855502ee152c0bc82670386008c1db84a097af2f948d38bd697cb089c1158c2684cf2f94133826318852f962aa854b0a8615445f2826517dd2f0e0bc8175019524465d8832f0682095c2aa8177066e150c0bc817518ae2f0c62d8c17122208b423d83b50046070c1448c2b120a09ac0658be697630cbc1a082570aaa05dc2a181791762315c5e18c39182e244423c847b076a008c0e18c2b0ba6172c0fd906f18a5244660b822d02ee05e4488844f08a2314462583b50046070c2e58c2b07b6109c5cfc1f9173d30e6197834104ae321a5d8c32f0682095c61f8c39066e2ec41438bb102ee05e4646822b120a0a74490891d0045321e0bb8179190d30e661f832f0682095c5d885550a86122c23c8c39191b2efc0fb81ff177641745e94c3982ee05e41158911182a113c76c8c3903ee3682643c1db03821724011491182ee05e448889130045305660a844f08962f2a60acbd108a2321a5cdcc1503ee080c5cd4c15982a07f45cc4c3b987608140ff8c14987730940fb8c3a987f0cbc1a08257176205dc0bc8c3f194e008c0e08c8c994f0cbc1a08257176230fc8d28c8d83ee309a5d8c55502ee150c0bc81c300460ed42e4847b23522f5c5d881db184d2ec61da8c8d0b9218a41138913089a329c1028ca9040618fc2158bb0a353))) (q (q (ReplayFast.packedGroup 6 0x23be5e185550a96199c25048d980860652345c0470329135604c8ba2804b00946384469849a11a40594025813200943458ba2804b026426a8195048e010c012804720f22e8c5f48c6d009a105c5fb8c6102ba3c6418944d589aa2e8a3d3cba3185e07e460d468b98da081c60d44d598da0804617446d826e059a200c6230f01026620084d502ea1a2c23680990b6911b6636806103862ff42078c60813301840e18bfd18c2152c2a18099076e2f8c2108bbb0b6231a401b80790b4e2fdc8cf8aa681330fec7fa85550a96319404c827d094102665f08c1b00c2070c5fe8c6100663fd463a817902ea3b9406582ad08da2fa4110824d006e087c5e38bf70f8a021c0be876301311a2e7fa85550a9617d43118f970c7e10ac24e44d588022f842aa854b02f205d45f68c6d09aa2fa402e80cb050620cc630868b0856108c24b468b82ea2f7c63283fd0b6913562008be117da31b4617834102ee05cc19b8179016e1a2c02f87a7049a2f1c26a829118ea09ac43289bd10c605f4011803717ed13562fa87f5085613523d3c5f506820cdc1568e9d052113562fa85550a9613543fa468b980e064419e8337061602dc2008be117da31b42fa8c2f0aaa0d042a5833702ea27640f089d505221fd421584d588461262200c341066e05d420084d500ba01841438c07188e2fa4617819104c62752127c601049e076a26ac09b006a244419b832f074205dc0bc868b0046070c26a87a68d170cdc19783a10d15234646881a7035e2362468c8d103522582200c17702f2017c04d8035122223bc3d381c317fa008c1db840117ca10b2477c05f013600d419b832f0742135626a807e918f23bc46381b511f513562a58543085616c426a4bed983607ec6174be7885a01fa5f2c4691e5d10060ba807f0b6a00ec2004911849e24425f1cff50aaa152c771882704fa108424e4be1807206525efc5f51f1d243e781899c85d305dc0bc82e88f4f30ec4878c528b9b173432e4195848e42a20c9c193032a1e9a5e1c06704fa2f0a5e9c7f509412f461a0832f02e605e405780b3007e094a5e6c29105592eee0bb8179038601bc0114bb18aaa152c0bc817501960a0c24b478382ee05e45ef44d582e605d43c1817302ea13525ccc9e5034a27325cac56d06ba1c2a409c06f1dc51ec63c487b0900310147f447838f0626e40d789cc8f0706d40d389e481db17d43fa4005800a03b23b2c643066e0cf42fa8f1f0da60c3a34bc6d70a0d1a2e0b9817510aa216c0d3887689ab434451f440189aa103c20044d59906101c644440187fa3262174c5c90b96008a133c5ff0076109c409409b84ce311c26a84010d1600dc01c809b188e08145dd8bf302fa0ba2345c267188e05dc0bc802302ea216c0b988550b92069c43b846d065e0cdc729912703ba07cc61d409b8136099c62384d58382070c61d42e98802311c1a08177065e05cc0bc89cf10aa0a8c01189bb0072094204dc09b080205dc0b9817902ea0ba4011807f096e103642a885b0352225a174c40104ce2f4c6238341065e00e401b8251184a300c113817320b1099e04d840104ce15541a0854b066e17d4215863f0c3a188c31082891786128204dcc6908022e640e18bfd09aa026c1748405081a320a174c09b09aa2e6417486291dca097434586670802070c5fe81df0d2e320c3c1860f00ae2ec234bc17902ee2e640e1869700461a2c2aa854308022ff423a8be08d2f311c26a869704ce2e6420081c317fa0ba4400868b1d422e5204dcc4709aa099c5cc840103862ff41748801050a1a2c0bb8179076e008c01c8037172a3f9c3dd8765040a2f8c04d8bf2972b00e45e844d584ce2e642aa85430802070c5fe847505d220041428c470d160d040bb832f02f232242269027076e008c01c803704a23094601822709a9200614285550a962002345cb9905d2099c2aa854b050a1a2c5e9880190021262345cc4717320ba41428401038615540bb854b02f21a2c01c8023076e1262345c20517750ba65f284011732070c623817702f20ba46528b95076e008c01c82051b410ba62008b99038615540bb854b02f20ba401c8bcc85d3311c2008b9917ca1a2c2aa854303862ff423a8341065e09445f382e917a332241028c1e979b008c5e5c3b7092d1a2e110891117a2070c5fe8bcb0d1610345e9822718491a2e0e18bfd179605dc0bc868b179a0edc011802517ce089c2268c251b5e3bf25f3d1ad17752f962aa84011732152c31181f317ca125a5e8cbd1044e36825e5cbe717952f9619b833d1fda108c0418bdb826e2f6a5dac03702cd2e661a0833702f205d45f78b990512032a5cccbef17da0cbc1a08be504a231a46238b99179a27f45da869719312f362aa854b0a8615445e6822718412fbe1a0832f17ca09441338bef0b96176432e4bef88022fbc5fec17702f20ed401d802297df311c1a0832f17ca094413385550a96150c23a8c3b1f6212725f6c3e117ca311c5ca8bb518752fae52289c5012e27ca5dac2670c860cbc1a08be504a22ed25f3c227183d2f96634817902ee3b642aa854308ea10045e3817902ee070401c80231db231845f0c44d11052f7e0e0803900452e661a0833702f205d406584950511244601c8c868d170f845ca440184ce2444200868b18da17d42aa81770a8605e45ef8be117323b6423a8fbd1729) (ReplayFast.packedGroup 6 0x19b41395207870a3982902c57508e5480e2cd8e6a905702dc41552018a9e150427351ff9e96001c79851fd9d5a1282096c12d1fd53d660998f58a18b43141d151fb870a0e928fcc6290cfd47de2a391f5813e024a8f9c20903fa36fa8f8c6c51da947be7ae8fea8d63131436886bf0d61331615c830a82a7054c66251ed8b3647ae22d80651cc147a61b28105014a06128f3c07b0fee00dc0c251e5905e395460151e39e2a1c128f0c53b0a7e12828efc43b0941477602f8142a3b70fac8ecc593092d475e01a807ca3ab210460151d380ba01fc00480ca9f973de47e551d18992155a002c4d3000911ae2cc86d508d61c9a8e7c6ff19d1473616b8346a22f166c22d91171cc1472e0f08cd0a3930ae436c830ca38f017c0a442f98f3a0be28e2c3870749470e39583a4a383002c0a451bf851a0a1c31491bd80c207ca8ddc6c90cce1c528dcc6d9178d46de2678df8a36b16145fb51b382360bda648c57719212eee25f8bba9fc73f8c28451b1a2e23ad40f6806b0a1946be08f86cd05f146b639d8990a357052415d80d305c139ce2ce80b5178e116c73086670d92046405b8e72a3530d4438451a78dc21ca28d2c3330576467e7ae8e60a30f04c40b351578d8a0b9a8aac6c502060b9a891c6250dc5315e1b28c5705c1445e0938f5c990f10ec23d8c8720ed443610e8648a2170fac21750f18d66401a860c33504b142ce02084e6a15301740328164a0f304d41f9850ca0e30efc22b506f82620b62833c4511be1419618888131f45086637e8219068d07561b281d50d860b8a29ac53504dd3f5e0968fd6a0bb072435982e6a0b3017403f50578ca608341184ee381563b8a820c1d50d860b9a81fc6d919293d760628f5c9d0b05b47428166a0631acc815c4bf1edd409672c870a9f87031c7e14e7f82ee0aec73f501184da0c9417e4f078c7a1b0c37940c381863c1a803c1d301fe0b9a7f4c1c905c13f467a580071e8d3ec66ed8de10dfe37727d0c59d1cd53e4e07a810500453e3609782d8993315d464c4f85812a36427a6c62900d63b92797c20b068d3c9e0f08db486830cec19683411d413c6619d832d05c53c1e05e80229e07172c2e4833b065a086c17282e3008603c40114eff88b63a2c0a446b1857a1ac24c9c2e305ca010c0ed49919322264c2f04b0d8ca62c32775c6d71dd5192621f86489dfb0aec01146ef8d861bba634c575079231a42724ee38af20632770c10318b53ace07a80229967393c659818a9d433a4481583469b5f00fc82e4cb580ce07ca659c03d016132a60c58e4f007a3d1a653c2bd068d20663ed881897970ee45e54ca580320522650c06103d932661e48472992b16741c98728992304240c64c8d8cf21782607c577181d32262598ef2990f12cc7e34c8387160d1a63cc7891b2131b601f903e984f0d9c6134c698a9a11ca632c65122ad318608184ea98b70f2427543ef87de126a0f5c5e10da607ac1864c5786760962629c25504b2085415846d38da61b742f04c51857240c2625c3671c9d311e2c9849c98870fac2864c3f86fa4552403c417100d02460b980908ccb00243324c078d8a301a5fbc37d222d2eee2bb8bf6920b183448248fb977623ea61dc4c7230d0fa625f918084270d9c878405980b20fa2018c03120ad06fe0df821288730ec421c4c058b123012601c379180530e62c68be28dab166436a4ba38ae22e8a4b0c06312c130ce0199070985f15948914c2b88223e12613c577218130961c28e9a98471d2c77f47d582e61f523dac1750f6930861b1818885b3166c5fe40d585b20352488c60312212eee1db8bba983f011c8204c1b88524042413c06f104d305e1c29196982b16442d94c0f9c9e062c0448ec09817041c0c64c0785723d32602c37f0e2d300e2c290b29803163c1c6872497fb0e3c06481a297ef04245f9c6c509d12fbe1b4910a97db0e2c15c812f17d31b641874be58282401a5f1c57117c312d42d745359caa1c6438a853505de1e82016c49d0a7e16ba002c087005a00125e3c59d07261c925e1c53b0a8a2efe362910c974f39842da46d58cee1b543904ba3887612d423c4b9f8dae1bc25cdc6d70e4111ae33885e088c30e4c61142fb88c211ac2ab42f985f60c7c17c4aa7863a14e206ac0d50d51201e2f488071f09258621090009223011481249058bca3f4224fcfed0b26108c2fc850f202215d425f849e8be700cc2f983c491f717e420d906500de0f7441088ef8aea10ec7a447a7834a06b44e6476589663daa30ac065029915560a681668a97005c79344d5884a2412232c465134a03944df446581d6039c4ce41ef8832241204cc4650f7d0096638802509aa02646368209188d026604c85550a9617d43b2824f01362e8c0f7861f0c2a01bc03387a70c861e0432d84b309311e9e3b2824f013602645d1861500ce01bc5df41ef83de02643b2824f1746026c035861483df07bc04c8ba30c4618520f7c5f50eca093c04d800703ba005c04c8ba303820d0419b833d0aa20c3c30a806703de0a3432185e10d7e1ac2127c03f049d1d9604c8ba30eca2e9c60b47658406311a0cacb9b18562e7c60b402598e200943b2819501321e9a0cac5f5048e173412381950d1600fc3c0866109663c1a3b2c8ef18ea188c41f827f002e01ac3b281ee91df152c333840117861554477841f0939)) (q (ReplayFast.packedGroup 6 0x4c3e4cf852113c147ce8f9930f03fe3342987d1f319c9474615d833f057a4742986c57908e507d60fa8506a617195c1069218a11f1804847505f8576417a40cc819095d4c264e982a113b50b7e60f84e705be1392833ca37036a27125e8d0671c11026e5e8809aa60f018c01c807ea60b00e482c501f8df20ae480f5303a6064c140fd820719a14c1666582011b1d4c0e6d18dbf03f23392980c0ff01e23d728d1d1a3138606cc4d452ff9b6a335c1008dd8a5fb03c407f8fc2a5f704c42844cc580ca019c66250d1a1a206d40d789b8a5f3282414b89f4a5ef12fc7a4847f0a114a9695284e69dfb3a4477e8346a1db0dd487652f5a5ea06b40db89daa5eb267c0d789a8a5e70a6c1508ad8a5e315342504a478a42291a652c01119494bbe0098007022949962c38123032d1af635e9264a5d312742ab84c124511e1e89b878717ed1e7e194872484eb09d475b85990f3d452614a92e88f3f29a4507829d14420e1c39286c90752199c8a48a31056e0dd40f090ed0f3e1e44137820d103e27ea06cc17501b2068a91cd23910894bb63968bf6a5d70d5c97252e9841a09ba957c78b0f3243928d8cebf02d93a760e582a31b350e8e32a8097046509d65108a6914d609d41d18a31056e3a745188a6914d6283c14e866d03c23cec53191b11b690e8e13a8a6914d60e8c74ed0b9255d0e8e1d183611d3909d65358a6925d24bac5358a69141e09d451852e994d229ac97492eb85524abe51089fb03961cb432992aea5d34acc15652e797ee4b9674c8c64a5c73a643854e9d94d6283c53489fb0ca63a72970c5fd231f463c32d52df856e4a8296ec13303d20c4296dcf6d213a06121f4c57707d1488e2bb818aa38b0d8c8e2454ba446152c2f040d981b20d1a30ad2cf0c2948469679210a5b300d40b652d78aee139a96ac0a501f206128dcc39323720a3c0a440d986060362969c36323f5330e35c80eb1985471e93391c6a5a300e403d52cf8032004c065454b8a96007406552cd8b32121c1d440d981b21ab635682c2a5974a0c042522d841a0c9a79dc3790d9a48b479d90eca14f0d5485352c99d720aba853c567214d4b1e0758d60a58b17f436352c38d72037c88152a98af203e495447b38f66300a960c351185e4afe73d8f0c9ccb399413850ff8d8a439a13ac1e10e5a09d487f8dc4a4f7083493d52bd824603a274ec72d04ea3a7470b52bb826a01740b552b9806a058a771c3691dc54ade75c82ac981715dc1b480a518154ad61c29034a5670d8484952b18b2e3df2957ce17229636aa1d1c38107454ab623784eaa5570d2c16952a9814e061a953c3510e154a960208f46a193432492d44c58da2131428352a38aee3d22096cf5d025a008a355c62b0d554a8610683530e9946ce15b91b2a4b70d5c3864c478b26496c62352879cb23192164ceab0e9a0b241184e9d9d3a190c94352478dbe1bc2589c6a70d8d2c36589865116192c4e9238b12a53f166c0b98e910af21f5421d8e8b233d4a76245876aa537180432d522380360054065426d864a0ad4911826ca5331b6439444ed8aea155c23184eca15b0dd4856529782660c2a94ac03d02191abe35784c705850b4615b82d09fa714ec7e9514f86f2453c17e5053871e032482952938032002c05752918d7215940739102a45b1614916521da43a39ba938d2711cdd4a3e1ab8c64a51b1b7c37a528b870a0e82944c035015d4a1e2e1867ea50b047c0744f2f9e5e1e82910c6cd0f09477e21d827f23be488424e5283816a0a0c3b551a7871a469a7e7c6210bc12fd65fa874c9f0f00f47e78f86a5030e3436c927f8e821c92143c1df016e0a1a93ec283055d088e11187a0a4f70dd4336858521753cf60ef82f281d30de43668f3d1805038607080e90ea149d6128860124e949e601f92778bf607727edc2771fb549c63649270a4eb00e40ee42758e5a19b470d427184ea0c8413850658dbe04dc83252738bf60952938c6b30de145ae075916aa4df1b0435e8c8ca4db1b0437b512d8ada03ac896526b824e0b0a934c61f0dc54136023904ca4cf002c009807aa4cb1b042f0526388421422930c3bb076a139292fc03f007a0b8292ec34d046132363398c8ca383494c8e080b0a4b712841f584baa4b30d3411a52578c8a1282087c007021d4956172804305c5494e00880070161494600e800f0159493e01a8ecaa49b0d9c843524ba46600e4170508781f6421c8ad47ab88ae1eac29751fda3fa0a42924c2911d5a477a923c6571715491610d80a1087908961128706a48717ec2fb82e6a4830fac7f1c5931fc53aee1e48ebaa47f17f432e523d80d60a2a91dc21b22b948e63ab8698a46f10fc7a452359eca1c1a919c2e1243e076a918cf65046d48be300865ca45b1b3438d522b85721b0c35f81ea9f131bf47c452298cea19ec2f05227897e15d41e484e4a44b04f409c8022994f1bec6534ed78aea3b5a8cfc59b1d12467a911c1df0615488625988269d67309c1b381730af211f43ea86651d66312a843d21f210e0b828a4c38d2291487e170860505c9487635986f6a34b166c8d2521b86ce0414173803f030948661ad8235242f3d943864c838572320a90ac2e3068e07241058230a42715a4328870ca2e745cc417453586fa1e2c29a521180ca050a907c741237148361ba87a0a4171d048a8520986fa) (ReplayFast.packedGroup 6 0x1ba430f86e70b8e171431e85fb0bea17e401481d100e62a1c5348dcb1c392a1e67f8083150e2c867c38b211fb933fe68884cf19fe372470e8dc71b97144c3978b7c9b93147c6e3cc3914d133fe68884cf150e148c1df83fd08222a8c67f8fb902d534466fc86ff1bed2a1e5ba86571a222c12039c1d1005217e431e86e70dd22a1c0394b898dae2e22039ca5f00e629325becb850dae2df2039c07302d63ee45c58db3882210246f74b8ba39e33b2039cb8b00e636cc8e7935e9b672a7c5be851b26ae29a2683c6d916b501ce4da807314992e2e25f84e50ade29a4526852513692d3e1b19222961f153429f84e496172c4432b8b86950f00a452f863d0106074401485f90bea1b9c5858361161e295c32b89fc8b4b47ec04283610559074601485a506c207445858a8714bd2c8615483611872459c7a9838726b214fc2b991fe961718f404185f90b8e1b9c30f86e909d604040b09037161643bc25f853b09c92a1e37385f50bf22a1c9b38e3496170e9484983870dc52a1e37486e70bf64d6c35c8a868d232d3c35c8b9083a31ba42fd85f5010a1694154836103a2424c8b845a58b4a1b9c2fd86e926b5129652684a514ad169637486e70bea00a40428a870b4a1a423a9d2ef1f491a4670986b914bd16962fc86e70dd24d5c2fc86e709d60ab41c185f50bf618f42e585c90dd21a4453485a50aea2c84272803d0a8a130c25f8fc323be07422d2c4bb13fa072c2d28db28d2317e437385f50c7a1ba40419139161e1d4c25d8690950f00a45114753a66640022d2c5a51b411a466fa8e171c12347c2d2844d171507466738da503f23702025c15f19cd00a637486e70bf617d4025935b005230e49ae404b805217e42fa85fb0c7a17142e386e70c3e1ba45438b0b218a0aa461c804b0e721cb437f86830d22292c5078a6b0db228c48b881e11b8e372c6e883fd090e3722025c6e90bf617d430f86e70b8e18f42fc80290b8a2a1c58590c50552053c2218d0703a24d7c6d58ced006630cc0fc87c11b8a1d84772804b00e9074601486e90c3e1b9c2f185c70b8a18f42fd85f50bf22a1c3298b0b218a341c15483610c9a110c7fa83ad1b5638746e281bb0066133c1e387b70f821d4c0e886b50ff6079c0f29093140534461b08cf69a0f17e43748df899ef47ec2da4b0b8ca63e1c4f9865313f6146428f8b0a961f15d42758c2102022c84999807e961727dc9aa89f8960715d42724a878ca6020c5438b0313424d7c03991ce9607194c4f94a87a18a2a1c61c8a4b148e4d5498b4a878552020c5818c3926be1ce44d940298bf217d42fd863d0b8a1b9c30f86e9005219443298e5b01062a1c87c90c50552020c32889ad16074d7c03986ff0d061a446888cf71a0e19fc1fe92cd19fd2a1e5818a870a3a4d7c585872d0dae2c3a72dc6530ca2396c25d8a550e7238349b1c4ab1489396e9ab935b1fba435c29e853b0a7e15042b98e5b1ea63f7415691ff06c205b40b5916701a60cd484682589cb70aa44fa40298bf217d42fd863d0b8a1b9c30f86e90c6600a46739363094612ec2c68fdd052616cc29f85590ae647fc1c1916706924d943968e5b0d3d4d962c686e9214a1b9c2fa85f926ca37d49b3c4cf1c2547fe7ee858d055a0d848b38335070e0e1412c867f23fe258425053659d6e29829b1c6e90dce17ec2fa935b1ea64d7670b873904e900a66d281f9005237d47098e171b82104439c83091d46055c6b84ea3899e3a8a7fac61f00c207cc36f8fed0bf217d431e8f971fea493c8f08b20976b2ed4765410f8026043a7c3c5711fba0ab49ab935b215616cc1c1935d0a8e44e423d93331f0e4d86800816ca18b0d84862535987024d629afcced082237e29aed13321261b8a9add32b22a14d5e2b79356a6b342ac371535789ca15142d953558aea431a611c34b054a194c61153538ade397a9a8c009000e01e48d8534f856e4a129a6c4b71ded439e15c90e6a6970e3c2ce876b08b6049c0615349854a0e6a9a3c59b1cd62702932ceb921a13cfe1068f3f17ed46061bf819683b3075c0ec80070b8607ca400c5772301015e02b88008ccb05cc332523b86ee4992603c367180d4436060923a8ceb19d4886419382e2064a84dc5892135441e1a89106a1770de485d514186a64502819c0652065458e0369162a68b0de458a53438dbe141a58cc37306de0db458c534186b61c227d1c1371f45417e078905ea67f180c1ef533d8b02160c4f4533b80d63d5a99cc5490aa6127299bc5930a114bc62a292f0a66b01b41fc53338022001c05653318c5e178298dc04107b54c5e98b89ab0a362922523d31b148d4cbe1848506a65b1ebc1cd532b86660ca41714f9d9f3a128200cc019001602c298ec1c126394ca642781b710ed4c9e868847d25e94c7e98f8c48a62f149498b53258a92154c24b4f2986be3ca2648c36719211e9e2cf87a6a64706cc42a4c8382ea320a523ca4713554c860db884ea63f2e941048c6ea5ff3e4c72751f3a3e64bfa98ec1c504a54c6e292851f135d1c163598704a63326a42908a3aa62f14644d8505f898e417a98ac52f13a5443e3df83d71dde180c1734b678bee17ec1714a978bf20f7217ec379221e0bf254aca97152a146c5b34a978a42144c54b531393fe284c14b8a428f4f1e9c4cf81b313711e9e3d381a913394c464f481ad136d)))) (q (q (q (ReplayFast.packedGroup 6 0x38746fc85f1155a1a5422583c10f761ef4407882501a219642df86bb058a016493b8daa80b31ba43738aad1c3a37e42f880bb019e383422583c10f76203c34a80d10cb216ec3db87c30c3e07dc6e28309237a35d436f8059047903461108229212236aa067c0290c3e411205dc0290c3e3ed202ac14f010500a606c81090bf217d437386e91a22104410f80550e7600a202ac0d90dd21b9c2fa85f91a220ff420583ad021217ec31e85e3155a38347028dab1c2e38742448fb91fda25840dd80330ca2193432987030e0234bc6ba84870dbe348c1e38055010e386c75687b70e9237143b3843901a2033c13580bb037e064a014c6e90dce17d42fc810901b23444208821f07fa102c01487390e5a09240128e131bfe31cc70484cf1fda1b5c27e850308fe2dac80b8b7084931bfc3418e0b1c32121c700421f9716339a0f3c155198d042e6d484cf1b39036608480290bf217d42fd863d0bc61b9c3748a370e760bdc37486e70c7a17ec2fa85f90052042451b83510e76178c36480d91a22387470b8dab06e60eb435a86510c9a06ec88d8c330f5a1edc72a87fb0cd61c5206cc0d902121ba430f86e70c7a17ec2fa85f9005228dc39d85e3054e3ec46888e1d1c2e36ac1d686b50ca219340dd8c330f6e1f0c3fd821f1b8a079c12484f10215087e65a8ead22e234bc702827f043e386a124c1f90c3633b411ecfed1c09036608486e90dce18f42fd85f50bf200a43438a370e76172c2e485e30db21a441c584f312d60a9c7d88e1d1c2e32046d58aad0ca2194c1668b7b16ee2c1c6aa8b0f0aea11ec272803d047a0924158854501ae030c06c496b8d921ba437385e30c7a17ec2fa85f9021200a451b86df09e60d4439d8373150e25ac4b6911b1a22387470b8dab0f5a1ad4328864d1caa30cc38a87b70cd61fea543c63d0052042451b83730d920d4439d8585225221243c2c75b22351a4631e85b48d0f28dc16285e309e71cec17b43c5908239645ca42f79a22385c6d586510ca600cc343410b82161b7c36c8b7e82172d6436b8b5c82130f1437486e70c7a17ec2fa85f900523444084878507fa104417b8b6922aa042c6e386910dfe339c8068dfe85ef34441df8b6f16c9042637486e70bea17e431e85fb005234441e286c916be04245bc8aad1b961cc45c08b7d170a341c28b8a9f22f22b3c1b68aad0e622e142c784bd0aca0d4417380df099e384c17b8be316e90bde0b78657088a1144582817f03aa1dbc15a87990f9e13cc17b47858dd21b9c2fc8785150e2ab68db8e1c950f1b9c2fa85fb0bf21e1428a8109078a0b9c3988dd11bee336c66c8b8916411e161e286e70bf60b9c374863d0bf217d4084878501fe2a1c6e88df719b633645c34a879bf20ff42088e05206e33b23c2c785155214745c786d717221cc46fc935f006e1a423c2c5150a462ab436f86d7150e2ac42e28731006e1a446fc41098bf20f1408586e70bf60b9c08491550c7a2cec6fb878507fa1044700900d19d12cee2fc83c502161b9c2fd82e70212455437485f50c7a348459d8dd10f092cee3488785953e06c4567469187fa1044702900d19d90f1634886e70bf21e1458784eb0c7a0f1459d86e90bea34846e8840b07fa104470b8e0d1c0a33fc6768961167e2cde2ba847a8f0b0f1437485f50bf22d1434884cf1a411a4631e83c5167600a459b85f90bea1b9c66d8df719b22cfa1e2c6e90dce18f42fd85f50bf200a42f186c906ae1a445af83c516f21ae46fb8da91c3a13443988b8516fa1b6436b8b5b06da0adc16987930f321e1417a84f703f238047f685c4878b0d5c36484cb09d6037c5c68df71b5238740e6873d0e620f145c28b7d0f7a1b647688b5b0a5a0adc08f82d322ea1e125c6c4cb1a4236cc37f8dab039a3c4c3de8ed1171a149c0db852a971b13ac5c6851b153e03f40da8ace9b67385c39e8b8da6ae2e02348c6e90dce18f42fa85f900521a442758b8d1b8e34846e486e90bf617d42fc863d1b6634826e3cb0f19b637dc5b283fd082215d49028e0119d2258423d4b8d8dd21b9c2fa85f91b8e336c6fb8e1d19b20ff420887311c0233a45c686d71fd9371e37486e70c7a17e42758dd11bf20ff42088e051b8e33b26e8c5f50c7a17e437f8df51b930ff42088dff19ce371e0318fa49b670ff42088db299b30ff42088dc68d23336437480290d222da45b7c51f18722dba348c6e90dce17d42fc863d0bf6344466c83fd0822371c6d98e171bfe339c3988fed0dae1a426e3c6e90dce00a470e8e0119d21cf47f686d71872045a6d9c6ff19da36ac70282cd00c63e946aa4d119a4237da66cc6e90dce17d42fc802919b22da45c38cdb1a2234866fc86ff1be9344637385f50bf2336c374840b07fa104467f8e171bfe339c3988fed0dae2c8267fc6ff08a233b47068e0512c2348a66dce131bee102c1fe841108a2382c7008ce912c2348266cc6b91c3a33641df8b650e622c8428a8b8899b31ae46fb4b21971a0efc5c84a879b6610447568d9d03f236ea2e2cce1099e33a20e8ccd907fa336a039cce107fa338a014ca870dd2187c37385c70b8a18f42fd85f50bf200a40e8807319fe020c688851f164229a2688c073150e1b9c2fc80291a2237dc1df8a569a231ba437385fb005201cc9ad86b914452a1e37486e70c7a17ec0148073150e4d6c35c8b3a950f) (ReplayFast.packedGroup 6 0x3abc3e188050fe218e41e184fd0dca30c464081ff0d1a14ac62443c3878631f223ac02b18de31ec23a85030a4e107c30787f10f96202c2a783e10a92046428486fb06721be419f830b0dc6189461881ff18ee3124482852b849231ca293c4750a9e15042728527181230c402f80390aa60cc42a0833f03fe318c624824918e601ec0b082e517f2393c0eb824508f62f24228817d15a1149e2678c6288eb11d4281c02b0de511d6307841f09fa318c267847489fb0c24604447582aa1d3a02cc6fd0df209fc8fc4031976609245d0402b805600c42fd86fd0df6070431d85e10a920f842a786c90a0e13d4447403180b200ac23a85fb083e1bf437d81c10c761784007927718c60b1463e86e700620c2462484f383fa30c2018cc7b181217c426781570061016602c8249005617ec37e86fb038218ec2f0889d18e60f9e3288882805717ec1f0841f0aa615243fa802b07ce016425084bb06620ce427980c90b6913ce8b382b087cf17ec3fa841f06860ce47ef8289140e1be4527866d149900ae23a85fb0fea324c0158053083e07042da84f318ba09247738caf0c1617bc75c83e7055a1f141228eaf04d62f72279c6fd0df621f40fe85e10c46311223acba50bf60f842a9854908561fd498284a088731bf432d441f8872107c6338409174901662a985410492016423d44738aa6150423a824f08e512b62a0854f17e5127e3d38b991365124e97a89b3147e06ac4f24491a34626cc51f81b1139911be21787be88c730d40ff8c4c887310e402e8549002e107c37e85530df607042378491193617ec23185e088df101c2374491883e087a237cc6f0872017420f83fb0aa615242fd8bd288c71874250443980720fec03f441f87f6107c9838ba4885f154c2a0868b01a211e220fc41708370f8c63743e5973a07fc5d043e3838217ec17b43c78dfa1bec1db9330878713d41f142fb8b12395a17bc6fd0df60edc7e742d7807e09147a3426b88a20f0a124c6fd048e48ba11ec2f11811087e2038c6683df43444f28a3f034e27320c9c6db0a0d049637e86fb03820ed430385e081b31cdc89440b98ca6195c52b409d86c60612043c2d7211501d622d85b480cf0e4c9054055870e49fa028c591070a116a027c43b17e100c63a784f70b7a14ac35d88230fd1009e02f803709dd000e014861f0c7d0006014861f1f6a1ba4640803118fe0004676849f1c0a00a43738e1d0852036401d8ecb1b8a186c0018d7500aa1d3a001c0310dd2000482a8cec80031ba40288d7502ae013c0008d23004e01d437480511aea021c70284f7009e3eba000c6e900a235d40438e0509ee013c0ab803100ce34bc1f287c70f921f343b4876d0ec201d400080030172049404e825d05da45c46e240678dd200c463f8c810c3e02746e28f9700ce3a046f082031b5502760fc8dab03fa03446f040878dd2320401886e700e201446ba81570836064c47d8dc50926110c02780290c3e087c70687f903de12246918e171a5e009c04380750ebe1d8c04e822d1dce36aa10fc6e90c3e1b9c014803100a2106c0388d7502ae064c24984a3043e110c1ee8c7f190208f423784631c2e138428183f900d212446978e1b0c2e1a14320826b103219ba11ec0310052106c37486e700e201446ba815703260f7430f8493043e136c2ba804f18fe32046918fc7004e0bec03a85030eba0fe43b38069092234bc8348e1a843f01c46ba815702d226aa0c9ce1d008a011c17381691aaa36ac1668a8e81b3132c26983dd008a3552028c0310dd20144702841b1f71014601886e70dd2387401483091b8a014426584d31aaa01141ef83dd0886109406c41098dbe050a06cce0d0b4e12b2028c6e90612371402890150fcd014637483091b8a00c4374906b00a60142068c245183d01460af852d0b4e383483a8d23004e01d2018c6e900a237846fc86e71c3a00c46768c2b0f821d8401580bb03fa3714068804f021103460c9807480a31ba46fc86e71c3a00c46768c2b0f821d8401580bb00a235d40ab804f00e901661228dae80a31ba40688df90dce38740188ced18561f043b087b70f8600ac05d80290c3e016421783b700da0c246e2805101b2386c24a807503f205746d58d550382010c06981db0046091411d915c81b301446fc8e1d18561f043b087bd104a00ac2f88aad18fe199c0fc8dab0382036416286bb0d4217843f98d5511b2010c16d82d70c92076c19a8218837f1f9427d40d99c1a2ab46fc9277213249e402182471a4611dc2758e17089a1a145c340599f72016470240d18052187c31f86e91bf21b9c70e803119da30ac3de8ed10f6e1f0c05d8aad083e381406c80d10a5637140c9c15702130c246ba40d999da30ac3db87c309ee35d402cc3091e4a3712019c38322a100c605d86e90dce2ab46fc8e1d0052187c02c8de10062411470640318be203642788fed1c0a13dc6ba83091b8a04243e28eaf07823c4c018844b0066355470b88d91b5504267f68f251c09036606c85a70a4d03662f887e91d5e0f04789844b089a00cc70b8d23049e36aa02cc6e9019e38342d3805881a3186c79140598dd21b9c5568e1d1bf217c405d80cf1c1a0164691844d1fe60f0202cc6e9019e383405d86e71bf200d402c8e171c3a093c6d5803303ee37141848d750b4e055475140598dd2033c70680bb0dce)) (q (ReplayFast.packedGroup 6 0x101c31f8cf284930edc1dd903881a316540684247881e33ea104c40f0c7e33ea0ffc89d0ca621820dec58d179504962b69113172903461db83bb0d2d02660d681a914f901c61ad86530abe1c2a02cc363181d011e46888c6806310a42fc87f4805f0a74871402b806231ac015904d005e181c02391f0805f00ac0178053808e181c76a402f8056049482682c5083e132c02c8427084a10645d28c6f18f6319c2f3805300e200bc63e405980564134092805906620cfc1728103010631bc5d28edf005f18b4017405980564134198833f05ca040c04c8083024a182c1f1861d0c3e188c5d28c6718e631dc63e8c31075e190418381bd0f8a31ec2f686a30ff900c60158125006218ac2518208806300c402c863300563b7c82640318062128c0158607076a1bf437d850f04d603420a5cc4f09ea317a068c02b094641ec2178059189207fc61840718d46186479686ba80b300c40158059085231ba02cc031048e00ac826804720ee128c2a98549095a040c78b8080806300c40158607038201c402c8bab07c60922018c031005603443458c7281a30f8425186fd00560ed437d860704d63124015812501a213cc1f084a306122eba068c63302960f92018c4a30056049430385530a92070402c807101a200c45d78ba10492125c314841a84932e845d783c7083500c60158c1f0c960d0c198807104ae128c0188247005604948268047076a154c2a4833f0a9e070424c867b00ba0224065807b1db24c047eb80dc806300c4123c02b083a4c1a068c02b094603440924071894600ac092807101a30f8c1844071894615242a085b100e200ac82680d1094610bc83d8c9108de0494198854906720cfc21990ff1dbe1b7436d92d1238e01740d1849e8413189499240718056128c217907b209a181c1da86fd0aa60d142a4854103821aac76f4059805601640928c6f07c61874018405980e2128c3198059005611bc98f40598c6601c4251802b024a0fb4219403189464c92015c0310946082402c881300de0b7c10483e30056052e038931e80b308241f18c6f005600be1008c30805700c425184730056070402c85fb07c632140178265193a112c99286fd0df6052a017c02b00b20f8c0178c4f0062128c23986950b7e3272017c05900560f8c5d59091044232142fd8031094611cc20f86fd0aa6152437c81c1048e31b464e8bcf0bde112c01787bb101e092434285bd193d092637e86fb1f32327c0a5c61d12fa178202cc0310056107c1248c851756326c1328c9d08961a3c02c8bcf0fae3f9a02cc059007200c425184730a82052a02cc02b1936313c02c803109464c9401884a30785099601884a308e616fa124c2490782099220dc1ff17390f061e08c73076e00c425184730dfa1bec0e08601048e0f1c2f0862718ba07fc62243c18062128c23981c10782323c3008247078e118a1e0c41f0c1a00c434485e9096218e2132c249076e00c425184730dfa0d0c37d8339038232ac645824f0c02091c5ea83c70bc231542268c3d0c4e32b41448265141109261248c6285bf20fc13e9338849300c42258031094611cc2a485410b62169c52a40318412106c104803118d6121c63b403198d618cc12482df263e31ac124820905be18340188681078211d475784af18c631ec189907f17f112be635803104920824340860d05be0f0423a8eaf1856318a23ac60d0d02190440a820108ea30c21e0c0310bca107c8148ba90062179420f85410a9e3abc0178b97048a31b43028bb7099e13941e044759f36204a16fc0310d021794015841f0a82153c21c8c85189e24144028eaf005e0c4c5e78bff048a41fc7b682df1946133c1e0c3c10cae2c42124cc6b041210e41498633263d08260158c66806300ac0188c6680b307fc61b403183820f8c0188cab0c0209241e38c55187a07f421c8bae806314ac1a1833900b208246168201087200c2104c1ff04122e7421cc421260d01667668812805701640158c6a80b3318c01584730dfa1bec0e0852d00b217ec30e85e1087231cc225888280b314b4631805908961134015847307c2154c2a485bf19562f642f8860e80b314b4631802b08e60f8420f85bf08ea32ac02c8c550d2a12ba02cc5bf195617bc20f8059187a149c16b85e317a911d6015847307c2107c23a84af885a2dd223ac52d08ea016401584730b7e0f842a985490d1e31041008bb309fa126223ac02b08e616fc2968c6307c2107c281828508ea3f9c3db87bb0f861f6479284af0d1e3102307c02b07c2154c2a4849908eb00ac1f082850c1e00fc30b8c2d041211d45ce4617807e00ac1f0820103fe11d45d0460f978a07fc5e045f1807e09147a384988bc71ee401743c38aa615241e1414b848a052c0eb8e79016516fe37e929a8b7b18742ddc67f05061262296c3e100564c92293c3e10a07154c7a242478dfa1804123866289fb00e423ac05d17cd0f0e142849886131874992426b9e3e4c920a5c245029500be017826a805700ac637860f0786107c23a8ba90402082461a8c4d00b209246498c8f120a200c3e183070fe2325c1848c0c88eb183c01583e1078610c498f8ba5049208046398c3108ea31ec403868100b231da23ac41f0aa61504302907f18da48045fc847b179213442288b72878711d483f8c6317f2107c015847518de183c2f483130f6e) (ReplayFast.packedGroup 6 0x2cfa113cba518de052c0158c1d044e17e431f862303f230c2113c549067207e41138c311f2e2e9a0a5c14b18922e9401582031839089e63184111749052e6378c8100560cc419f814b0dd60b8a0a5cc8118de052c02f86eb0a82153c11385f900760f7427784e8844f0ce419883a10dd608a437c87470a9e15042728c4918c631ec19c83310742133c59c893d07fa319c2a085490b6200ac1a183310672122424382f7051a17d41298bb882973204375822906720cc41d085490a821be42a786e90a161d1c2d8822709ca31240a58b2f166a1454599414b9fda052c5a4802b06860cc425a82a5045a094c57e414b8a9e1bac2a084e500560d0c198814b096a08b4129826b054a288a135caf70a2a2bea116c6fd1021089e83a827904ce089c4f642298dd608ac01b86e904d60ce419f830f0452153c2a4850b067e0ce41878c09186231f417884f9145d08ae0158c1d18f60b345fc42278056089c60c8bc5045a3162114c6232379089e0158227045630a2113c229044e2f6213cc02b06860cc41288279077508ae1158bbc84d7017c27740d781ae3a2c1948e4e84af0d7404b881c84930cec19682e083e300a431f41bd839608ca065c00b102d011e0238ab3036629fa023c1a9035a29ba010c34b2235003e0de88970196011c00785e50042143c5d640cb801e06f444b860110a9011e28180218c2e4ca4007c1bd112e003c02388a2801f008400780cb10ca22741f381bd112e095c0f882098b0203461be802e81973a5c065400f8042227406581bd112e092472888550c1e011c0078c171146034432f873310ca2fdc4208e59175a15d48959260804306f444b85ed0042032c2bc80ab0c55008642d80cb037a225c12485d70ba217241dc85db0042118c761800f01a2152c6238bac83e306f444b8249076e128c7e285ee804306f4206401d870241b200bc58117ed003e0658e970042005c007801d03e103461c182a91061032e06580d1037a11ba0ffc72f0a5d032e06583ed037a225c023889704ae082431440cb837a225c06880cb055a3ae42df40cb86c619bc0ff836301a2008400b800f003a189404e81131e520e841c280ca84af011c12b41ff8aee05cc06881bd112e16fc13585df0042003c29641db9ff6186c10281f71b7d03460ed80d107da128c0de88970bae17240ff850324a2095c32e83b51d7219620ffc1bd112e076c60b8bac83b706f444b85ed0b7a06f444b85ed184221842e485db0d8e003c0ed85d7111221ac0e586b90cba07fc6d845bd801e00742de466f84920edc00e91e11965198e1be8f3e8cbf16042bf898e8be30e1c39143ed8be20fb2313c363224d0fb62eb85c90cbe189c1f68e088cb3220c4518861113a21942c086418caa30fa315c1bd112e3a9c2f64627837a17bc44b426b84920edc99286f9037a09ac10488970c4e18a625184b3121a25d44b885810ca630fc2da8eb91259189e2eb85c90cba0fb46394625801e007405843bb86860eea30fc37321f907f66c78d9503fa332a30dcdb503f6376230bc1bd112d183e991884e8c1b0d84945460ba5c6457a1dac3b9076a2cda300c1b510ed17c62eb85c907720ed43058600877700ac1294249837a034413580d1114617442eb80d10cfe06f444b8eb90be216fc1dd83b5100209245d645e58bca21da124c1bd112e160433385d70ba2034412486c90e26210472c867f1d72179444e887700e23a5c430460b8cba4c32300c5d70b920ed4928865d08ed17c606881bd112e175c2e8867f1d7217b22f7c5ef113917b642a81a910b517a61b183a081a306f444b80478042005c06880470b3a0e4c2f687410bd117b62f688768bdf12a444145ed81a24c822dfc85b08c706b442740d181a2011e2f28047078e21da068c89d0b3a39ac37c80d10e561d0443b81b510e22154153836d06a216fc1cd8883250e1eba068c0d108c621dc0da88550a062eb2231c085250616921e3c3870bd9011e387859f078e011c3a0846310b5129625284a926c517b63a0913888c706a423188768bd346e422d45e78e7a46a22f2c1af10b5178e1c9828e8b7f05cc2bc8e888b7b11f4058915a8a5b0e148cf452b86b6194c3368e5c8a4f1b14630450381fa140a287c3b7077611ca281c3b507764b5a27ec35f222913ce1c991968963319432888370fa6115a257c2b9071a2fa2256cd991b2607f4667449786a2448223ac3570e9630ba239c59725f5114671684511a4d0c2e15c8381061511be42a88970366213a231c855238a228a217ce59185d10961c691c881b3160406c41bd841206f443e42558ae212d477b41bd8b1a175c2e483b7002e003c1dc801d096e4d3424c81bd0b6e15cc2b886670e56196c057842501960a0c33e8255085e220a12ac5c9001e095474781dc885f0fb4217882f1caa216c8af88a2885f2e5429788ca884b175c25b85b7037a174479b441f891616da20dc6c70ded0fb61f6897d0cae24821f6c6510ca6244a1f2c58b0a110f8e1c29080878f21540d3885a878716441e0c5730b650c2637280b484cb14ec727420984120fec00b800f00fd08261da83b704120c1c1fd8264860f102420b84111c3d0b7e1fe840719e509ae2eb85d10b92176c12b89910e5a265a132c5c90ba218fa12bc7390e5e266a104c5c90ba20fec1db825707fa082212bc3b5076e0fec2e885c919de))) (q (q (ReplayFast.packedGroup 6 0xe8200fc85d003e0e841b187c50382070c0ed864b0ba6172c006801b0c7e10a42158195015a11da0cac6570ca625ea086c65312a5007e04287c5038607140e381c1003e06541a3401f86c60d7c39581c3038e07040ed80810e821ba4186801f02d6046408689071192242448d892303520adc46f80e9182e245a086c1c30382194c4a181cb03f9007e006801f021a1f1c3dd86bc81db12b40768db703f2337a3e3c8c9123606cc45447c58bb2172c0e181c10cba36946e081f71bb51ee666b81f91b691d9639a80e881db080c0fb8cd4810303b43b285cb0bba1ee436387c5001a007c0898081115a22ec35c81c303821f1c2b8900b114a330c0758d4103f235123e3c8c10bb2172c0e181c10cb622dc3288dcf1b6207e468747c5801a005403d408181da1d943dc800d003e044c3de85d30b96003400a863f0102070c0e087c182b6057c65c8cc103f632ea3dec4b71ea51eee0ad815f197d1ee63b287838b1a42c23b3c15b02be055465b407382be01ca3b2c7630eca21cc0d587668edb20dc41d87890eb64964190839a8ed30efc25847678ae644cc144c8990e76227c42b837305111d963b18873036221423b1c0ed10951d862b9934c8ebf0464074475d8bb2172c72883690cb64c723a7c66d0ca637aa3a4c4851f3904562c690a481db03b42ec85d30b96003400a85dd10e61d147a9811500fe411425c86f7113221fc32d86a10ca2163c70b872d113d04562e985cb038607040b69303022a4d3431f4115801a007c2b78573022903b6076873b113103b60768857219e21b41b6828991320d44144839b05260a7c829886281db1d241cb88670e0615cc89980ed113d0a261a887af1cb2319412a887e81db22642c4837106a2070c00681c5038e006c153911b08ea1eb44428e55031245ec8af8bf706520cc407686670512218a3a4c3970e561cc4381824d113d1c8e2b791328e432474297897a8e271cfc2f1470390e6069c42847018b1a12dc2d746e38a0e1424364811922211b4e32989428d7b194c46046bb817227d432889fc8d570b7c67740af8022001c05746a78b260fac3b246a38a4e1efc8aa46a1a1621b1a34bc5650f45197e1c78e9a8c4b1cfc2c786d70c4a44cc2db853d0cbd1a561c7861c8d2315cc899468d852e3c32345c58d17c11a1e39590f68cef0d8c2b990950cee393a342c59b0d0739848f583b48d03131c09d850a8cef014430d8c248cdf0fac99b40c1842a027c060915c8cbf121c283462b8b1e1d0c1c3872489cb13a458084e48c530efc22946258b2a1c8230ec5911d36003c22d45bb896e16da228c573215509362b9913c849719dc338822a81db0cbc7c082b306c602b2018c61d0bb218ac2e59045001a40dc0e28015038e18a401883470df215242a985ba806318742e5904500620d8415883690b6e3ae40f74031801a18742e59045206e006c0768031055a0acc141836306be3d4c7e680ad04ea44c443f85a90b4e114470b40ed806218742fa80ed0c864114211862b0c4a005412686291d22092c32e46299762409a126c54104991896321822b0c52189415846298c8618a432cc5991de118ae14082b1070e19fa314c67f0c4b09341418fcc8c4701e403b8022849b196c32e824d1df5186e044803d001d185e73083290315183e36c8c008c031a9c26c86c68bdf12d47f045ed867e0cc401582e10d8d17962c58fd8801f003c7314059801e01622f0c00f2695177e00793508bb7003c97f45d7801e4c022e8c00f25f9172600791b08b7f003c77e45bd801e3e4a2a5c00f25d114b600786bc8a1f003c912412d801e04b2281c00f1fad13be00791ee89ab003c915446f801e48a2235c00f1919118e007926e881b003c7594401801e11aa1f6c00f222d0f9e00791a48777003c7e143b9801e3d72061c00f01850ede0078ea08683003c1a043b5801e303a187c00f17dd07ae00781ea85e3003c3694279801e1e0a135c00f2341099e0078ebe84a7003c760423d801e40ca116c00f1e5508ae00785e08047003c01142278b2a2e6a102ce77146d052e01d83d8815740b418781ec80eb052c0558075043e152419c8205040e31245d28061010616d45d38e6b1db5087e0158c1c829701d4055821f0296209c7568083026e2ed2055c0ab00e9052e20b8ba4815700ac60e81fb186101d664085490672153c637814b044e1bac374822d015608ac013850b1fda319c03a840307fa318c635826704d502ae637814b1902089c37586e9045a00ac19f833105c615042a780ab0bf200ec7c883dd09d2009c129823d04d700ec018802b06860cc419c907520b209645e6423d8a920ce42a78507067e0c342a0823c84a7152419c85410dd6153c2fc803b07ba13a401386e91f22141c19f822d061a00ac19882e309aa08f62d8823d165a2c9c28c8b2a847b30c411e8c7c81570cfc6378c81044e1ba419c86eb045a0c34015833105c615242a086f90a9e13941298b47165202ac5ef850716821b3463e40ab8a9e1504272802b067e0cc41718553015631ca129cc63099e31ea055cb450ca2194c59e8afb08f6020c80080ab0ea6017c0b3422d80560cfc19882e30686154c2a483390a82153c311924f237a100431f8259061e17e401384e508f608ac7678229191e2f6411684cf196108b657d8ac9012e2cf2114c229101a2be2114c6570ca6) (ReplayFast.packedGroup 6 0x340074059801a0162296c00d0bc1143e00685de85ef003417b4503801a176a277c00d0bad135600685d088e300342e4446f801a16f2235c00d0a95118e006852c881b0034287412d801a04b2200c00d0a050fb600684ee8777003426a43b9801a11ba1dbc00d08d50ed60068462861f003420642f1801a1002135c00d07d9099e00683ba84a700341dc40c3801a030a11ec00d076907ae00681ea8457003417841f7801a09aa0e1c00d04cd07060068252810300341874023801a08f200fc00d0455006e0068022802b28e44e381a713bd0036040872b003e11c400d81c30382076c00680150dd607dc6ca8db51bba40dc419807f0be237541fd805b099e17cc3db87c30c321ba46ef401f876e21cc00d875d003d0ede00d865d10e60d847ee928b076d197600d801f10e5174e0c281870652172e29d845a88e30a84238408180360214439808105420e6423840818036070c0e081db1bc2174c2e580810b7618fa2f8c01b1bad177636b8c948bb30df473443b78ec6224a144cccd051237340fc8d0a8513081c0fd8cd2843f083490440818bb2174c2e585dd010246b44af41fd9caa45820e3cdc51b5607e467641c58cae3d9c29740818e7a1ce44b14031856e1d3200dc01b056600c41b487028063006c01882b1113221cc39d8081038a07f410f8e90838b07046d54081803600c4158889910e61cec2e985cb0bba071c0e28c810101071600d82b1006221cc0e281f9001a00540fe8e910df22e943a387030f8e01ea0fec38f10ae1b4c0d581fd051107162e985cb038617740e38c3101030edc381838f0d7900c60ba81730d15006e44c8031073e0e7400d886701020aa443181c50e82227a0e2c5d90ba61c3c33f866d18ee31d47484081913217642e5865d10ba194c0e58c7110063a4200dc39d073e22642ec85cb001a071400a801b0102197442e865318e231cc2df4081873a0e7c44c85d90ba600340e2801500360aa44318741113e19fc3368c7518ee16fa018c899038600c41af83a50e9e0e041c3838310da227c431872d0cda07846e9403190ce22640e181c10102224c39c8dc51b5607ec0fc81cb1c2233b442e803100020aa470d85f110c619b444f476390ae06a442846bd90e6215c35e81ab03fb1d8c8be884a83ef070c0e081fd03ee1ee21eac52d10510ba627083d505d120c625f859307ea064a414c57704a6397a412cead265d0c1618282ff068d0996132845a8bf717ec31084230c7d208e01d8063083a01fa40ec4c1009d2066014926c8f57195c3d5423f82e6165425f823f07d1205e37880bb0ded05260058007029107de14981f68bdb1bec2f642578ad6095a40ac35f23f50b7e20482de8fb30a643ec42618ade098200bc733002d203e2b78700901b00dc81d46818b2e1a02405c3811db9201e2b790c6900b16248c04341866a0d02307c73f0c1d200e0158c2880e31ce403847fb86ea39ca3fcc37b255d0b261a982c8863f47ac77f426d863e09b23f9c375202107ae1c481ea8fe30d4c93d47e9994a470226ac38909a91f9e2c290ba8bb70d9c2ed433d867a47423f2c35d22d51f661ad905686ef0ddc8d943e7838e0f9a1a0c34306811f5e25f866e8f9b046433747cb870e1d0414747c9a2aa307c29347038e0621ca3e3d17d010111c6238885d05261d743e38e9710c51f1e3e390530d151f1e466892b036a0a24499447188e22172381c851036a0a24449447188e20a6c439468b8d7a1c0c14488ea88e30d84149931d0c9600943e381c5038209442ec85cb0cb61d742388851172a20bc72a8899113e005c44987450d151f1e0e281c70df20e1c1a347c587220d1a3a7c5d90ba60e1c79a4721a11a05b2101c2b7257907de0e181c103fa07dc1018cd08e3f0adc95546d3873a1af642b8893035e21ca2f3d23922bd16be3978c028513214414481a710ad0a2614484ad8e7e02d420f876a851321440d38288866f0adc94842958abe179a130c58b0b5d06562c08718821b08343368534803f007c08683290386071c0e082e31052076a086c10d003e0e0c1c3838506d6020435e81951246241c46f890312360d5c15b81710b12157c39781e10e1212b44178e550f42098438c41958d7a007c1c18387052a251c0ca8936852b0d6c35e8081021a007c1c18295124e24cc15b81cb107a0cda14ac6bd010207840ca89410e5e0a54256c10d038636e46db81c3038212b235ec081021a007c1c18381070e070c0e0890912aa24e44948951052a072c3978d9b1b3212b637581da866f157c3979340832b070c0e0829503c2072c6c6410d810a007c1c18387070a17642e985cb0e3e197408688df11fa23fc47182990e9d043642e85d90b9619742e9801f0e3e06541c18387021a251c49386d3223a250a086c35b0b0605c439586b3003e0e0c1c0838706d61ae419b810d125e253c4c182b70cc50cde1ad8955133224dc15b8071041a3c3a086c5d90b9619742e9801f0e3e0e0c1c0833712a6043488e8928866f160c0b8801f0e560e0c1b585d30b960cdc49a8071105e395438b8c030d9224c425f8f770c7e1bca19bc2b706b60dac19c8337041a4a8433187a1108220bc601872111de26220cac081003e0e0c1c08387070a17642e985cb0bba246c4ca88f912a224cc4a081710b120adc1ab80850e56198c4c840ad83c20bca00fc01f0662)) (q (ReplayFast.packedGroup 6 0x221c28f83f30262465c1b588710f460fac43d47a38e5e160428686c90e2e210472c86e3985e21a2300c08902ca42a401a801a87e716042af83ad07660ec41f9847d22b6025442c81710f9e169c3e8845511010fce39785810abe0ecc1d88869185e20bc3e7832382e2216207bc84d0a4a03dc2908886862f1c5c38c86c90cce20a207bc72f0b02157c1d983b101ee05c41bf87a310820fca07bc5770e5e16042af83b3076203dc18b832306f20dcc1be87cf105e1c24359860111e223b447292271d4e23cc04a8e970f7118068ce808d129903de07b87e3184e12fc397858111ce23c42c983eb087e1b7c47482b70dc50fce441871681ef222404681b712ad02362cb8c27097e15dc0b980f71cbe393c27381870d820ca419883cd0c02116c04681f681ef165c25f80f7020e223c04881f700360fcc3a7488f8b2e12fc2bb8173033a398430b81f706723f02444c1b711d9214632b885081af02fc06b4885836e256a441c6c9087d21fe24a851090fb176c22d4877a3d2094a439c09108e5200e254880290e304c442bc0fb02cd20fe2978297257d1f8e2cb841e8f6f131c09d80f520051e961d683b111da2384479873d107d1d0e1c2826a83370e3c061819a8d2b10047c1457d835e229a2acc72f114114e62ce841e88e707047cf441f86c60e142de4125912a014620f805110e2049423987a50a2a25cc12688d2883f014443887b7024a14e420f898d0b1e0e1c2d9917722ce15c449f836112f21de448c441f883e063c092847309f714542da441f80a221c43db84730afa25cc47883ab083e3092028c1250f4a15640b785670e8614542c286950fc61edc092847311e2014408c84fb0a2e253486788b48e8711cc0c785b50f4a15f628a81248ab321c461c87a5024a11cc2ac851512d115663d287b7024a11cc2ac81710afa152c28a88f08afb0494239851511a515662ac87a50b0a1d0c3db83ad076215f443987d108aa025484b88da8ab321c42ac90d68f4b14e444647438f6e1d1425185b68afb0ecc1d885850f9d04962be8857024a259c391895a8afb1e0c092898721b6235c3a183ab0b1e05bc29c89811ea6128c2d98571130a25dc439858711ea122c61241258afa215c3d2895b119e215c09288ed0b1a05c429c885712ba161473a84a312ca21cc25a8958824b215c613893b0b220f0c7f0872b0946259443b88b3031245ec0928329034202244ac845b2552100243bcfe109460f0c39585910a72215c4ae934f12960e2c22d8e9b1096242c329885110ed1e963a290f70afa1e0c46b457d8a721edc3d2857d0b0a42c44c047a590fa1edc3c188f506fe1d143d2872d13091e960b783b3076215b43d187a5108220e4938871690fb1edc2c890b1110d21ce1d683b3076215a4439487784aa2562092c651024a21444678ec3121514e62c585390ae616cc438c7450f6d21461d683b10ad2444c297453990ae21d429c87cb114114e629c889a8f6f215c43a453984aa1edc42b887110ea14e42c58859182e2134239887b2162148c443453984aa11cc1d683b30762162429c87d31102214488448738ca241ca438c16f10a505de21d8f49097e05e40bb8871026a0fdc87748718386006c1e984e690db07dc7f7486580ea155a42bc85710c921ae9548867872609aa432c2551101218e2518ef690c3466409884bf1dd921761b48777013e393c05285d090af215c44d4803875a0ec4401485b81de04b242bc473075a0ec4328873b0ad20d4463288370fa62144229485587660ec42c290bd18052146253887a824b0eb41d8812488e712dc239480386a215a4328873b1005212e2b983690eee176c7274803a226319238ec53d266d11ce38e88591fc2214c425847303622132239c71d10b23f84429816f1d2622842c8884b1e661f1c29e88030b0a22341f58472909f14f4337484b8f7a21d241fc52f0cae20dc3e9845890671acc385864b18d113ee1d983af0d9a13ea414c3eb1f16476a401c3b30762200a3e1c6d71eed1c763e182550e391ee61d683b3076215a43e787d1105e11642978651123d1c763dc84b7269a16dc29e853f0ab215cc41485890b0e228425b87430e3a2572414c17107660ec43e7882f1052214c1ae8c65113520a67a989589007226c44085690ca2441a3e3c5711d891c768ed871d1eed1f0e0d384b702e20ecc1d8934d04aa16dc2ac857311aa1cfc46d88dd0ca2162488347b9896e1cac2db47b78ada15a446a47638ca22e52092c65102491d762b7934c8e9f165c877470386be3c82369c2b9243e08ac83646bd8d664d02058c24101610036418857702e60fac006443f9062164c2bb8173097e141c7bb800d87ee01d47a4843f0882003234ac3b107661e8a30cc69d1036457a2f9c0691041016e02d83fd0c323dfc2f9468b8b22103422d4685869a4d22341c5810b062bca06bc59b087615e412980d706720cc422d800f1c9d035e0b980d70aad19fe27c84f51ad519de1b4818a8cbb0ccc74a464583a601fa321ceb90b69188e2c684b51ec518766b584f51ae5186e30d861d14f203ac54e461d81c6039c566461b958e2a3c0728b388be3190c92b45e1806a0174798808123ad0f562fe8645003d003600683d48bbf003434245db801a186a2ebc00d0c45092e006824a8ba3003434a45c9801a18722dec00d0d05152e0068676801f) (q (ReplayFast.packedGroup 6 0x183218fc803147a18344d881ab0362278c4e581750b2215cc2e886f907263e0c3b591eb109627e44008a2f063e0524652836d14ca15342e485030e760a947468a1f184611d47a386b309da296a400c60d0c1e1742345c573212a393c01e868a8ba3200c51e8a670e6218344d881b1139615cc0d589e30b22213450f885313f239441b4877714a6393c01e809f0d1617445178a0d056e4a4452d88011ce9214e4018a3d0e620dcc0d889cb0356278c3068a650d0a1ebc72c852f0bde294a426c803147a1cc430689b10362272c2b981ab13c60d441b38c4b212a04144268e51013e294c2e88a0d14ca0a7c95f8c64909b17bc42648518ca61e1a426c367212a15cc62581050d1632a43f48fee8d170e2c34580891d35200e7ee860d94c618344268a3d038b06bc4f181b713623ae450681b513961cf41a8880313f2083414b81c5143e4b0452d8f0d22f621ac3d7809514a63aac32b8d9090073ae45068f830ed63b0c52d880323d2456c0448400909b18343a080848c1b298c3068a0d10a228f40d7884c90a318345068a63070617a44e581a9109b3ae44f1460d94c6299c1be860d147a1cdc0d781b5036e278c4e589b10abe0d4441489f9041a0a5c0e28a1f240628bc96082b714b63c3424b917b01fa1ebc04a8eab17ea0b3411741c5a2b611f404a81c514a520a60db89b1036a272c0d789e30e6e3b0c52d85cb1007287c392c29b2581172e8f48e7922b603ec29e809f0802172c19980dd02591836533837d14c6160430689cb14ca1ccc00b88411cb201c44fc8e5114a600be32884a9005d18362c0816f036606a44d889e3070a394c50f835514ca1ccc392860d13f11c96336820d0532198c2ec82b7016e466c51746cf8b321c9436782f09003128c532866d08c11f763a28c388fa3005c3d147a5814210023d1ceb914191d3e39f8eb68dc730e452945a385523ca22acc60f14cd11861a8873b053e2e4a0dfc7af1cb2319412a8a52824b180c1eb405180a204940d981b5035221d44268859182e22342bf84610e823e0c5e38119037d1186028816f024a15840da8875035221640d9884d182e223423088a110aa480c43741bf8d9206fa230c1250ab2014409281a910b23e0c08c872b178e1b240928051036a06a423085a3024a1ce40df898a8da31b1427e46598b32196417888190e4911863e585e311d90ece36d86d1003d0ec621d8c88875f325425f859d10fe11820dfc0510ada05bc1d983af076206fa0bbc57502ed1a561f5843b096647622bec59307ea064c286918325e114e61c2859710fa0f8a261c133063910660c08107111e176c11e80690e9d068e27c8e2481ef165c0fb81a280a3014407b889487e712cc64c43ad870a143c1354323897e1a9c21d8ebb0bb63bca07bc0f710a50c7605080a7003508fe1fb933681ef03dc11f831d06460eb4290851b130e1f2c4c043ad918a22f43e58513117d0c8e18e8323118a22cc45e8513117e15f42ca873d072646748f588b111860db440188b91ca20c3c45588af054a11d2191c52111090c762d4832306c60eb41d785a7063a23143e58741117e4b4c84985190b6a229c4588147024635f46c184191b0d0c76292851b035a0c7447b87cb12010c7629c831c86472134292851b036e06b44ab895d011a23b218ec973011a263211fc0f70abe0ecc1d885a107e620bc3e7823f110e144c446832309e6228211fc0f7063a053c0c4917b11422204198823f111a146426143f387e603f42af85a903120d2438486b320560c74414888100e2316c3d1888c87e70c742d483f3035e1a5423e8887185e25242898c2f127e13cc473469592fe23cc4bb84f30a2625e218ec5a70b5216842af83ad07660ec43d286510fba0c743e787d108aa02548bd915b10bd0c7637185a10b52169c3ee855f0f4a19443258851088605c4414886910f605c4414907b0b522004020809f063a1a5447a431d8abe16a418e87090d6630bc8bc894490d3245449288e10a2613cc48c46e38b4216a42d387dd0abe1e9432883ad07660ec4371809508aa1f443e987cf154e1c243598eb110d121ee4c389010a2630bc4c68871129121a61d6885f01f62fec269898490bf261461789448dc716842d485a70fba456c371917b110d1f762af87a50ca221441d683b1106e1f4c22a809522f6456c4c2855f128a1f7406f818506d2247a400d17b20f6456c0b8855f1002217c47088e706d244ec3ee485f8a260e4c8cb898a900345ec48a88f506d209647c18185042e03e420047dd875a0ecc35c8c2f0f3f3c5426b43f387e62004279879f0b061f2c476479f89e616542af83ad07660ec43e5895b12b223b42bc8e5108fa05c4485893b0f9e1b5c1ad86b90fba20bc26b870901be1cac3cf8e4e90030fcc4bf8967130e15e49548ea90a3e402c050897301de1f8e2eb917f00350fce1f983c7131a144c4c347a38a3225ba07bc0f7111a1f8c400872f0b4e220442887a310533b0c42f48018a3621323f1c88d0a32146c261c7a3109a21ec1e48c2103124aa48bd880110ea0ca40508545098606bc00d91eb10b11ee635c84d68f4b0eb41d983b108a61f4c41b8aa70e151e8e4468513110d0fce4ae851312b503de07b872f0b02157c0b983b307620fcc61081891d8645ec815832906920cc404a86b3232e1c2441787cf02e223bc3d243f381ee) (ReplayFast.packedGroup 6 0x165c730819d111e0cd409d813f135e1ea400d80a523d206144d286b901be4412452c877134a228c4d78e51135a157445048a386d215dc33b84198832393a450d19d134e0adc1b485970d72440c06f8e4f030a14f404f80a504a607dc06e833308b508f64d4823d233a289c2cb8e61033a223c19a8a3b0f5207dc8f48337142d08f68ce8a2713520da40628877047a285c19b8a3a911f302c447489f8f6e47a41f68253027e07dc11687a890ef1edc43b489d8e7a1cbc5214681912a21ec44c406990f64664098850d0d023dc4034853d0036226e04486769133465c1999199026202fc096885b21e5225675c8895234646748cc80b709e6225c44a91a3233202dc279919d036a289c5028a4303c2224c5204895a33a305c1f180b70f96225c0d989b7134e268c44a89b4912f26f44e089d1139e22560f08893853a19b47328016911b199c978488b814a006a444c38f042a0da443d82650336030c20091f71cc1099609380ef04c9221e1af916685f30be442142f18d820bc43d1c24b0f4512e62b885ab09722192442c6f100061bda441c66d041a14d44174881984a122c7a9487f8ae621ec1b480811c9e004442d487d833615140778ffc90f70da496a48759eca1ffa437c31d1d5121ae00b88699d3230ba42fc09f0a7a04b420080dc8f4b166c954857901ae3fac3d286168da70d940ba82b9025e0e2c8cd821909de1b4a42ec7410b49090e11d8243068d216629d8ca890a703e4052809c8e4f16441c9929d0e4d0b0637d82c081c315cc42e405180a20382002c05100091d4602887508fdb01443f645c180a21702426c217081920ce1b4868a9053159435c925a903f41f47778e8c90070d9c34542c99cb24a9c1648f0a8ffb0da42ef42c98a620b223e8c0c324891ea622091f48f471b9464a477f8e7a2db23a5c2b721d91b2e1be92de8c2747b4187431f90661c220e2c3870e820e920dfc0df18b506e60dc81c514c606fc2568a66837f184c51e8351063e0a4c398837307360714531861314ca28f43988351037d083e3a58c64838b184c51e820f0372071453388290f45184e10781b90c260d841c291668c27184c365874114cd1b2e18f8a63041e299439c82a9141a06e414980170cda0df44208843108a156472c879d0f22294c72889cb036639bc4d886b30d96287c9018a2f03c20adc13882f3016e1b8e08c90088d9706e41c2900704d5184e107836123f606e22acc5810e724562107c1b9063e4b244fc81b9041e298c2c8854b0e8a42c44e5881514b6287c3bc86e2841f27e41ad81b9063e15644e5816f036626c45328071105e39541078a671f421d040338a2f2506287c15b8a0d041a48322acc9f903722994038882f1caa083c533824d8e824b4a107c7d10371073e8b281ed00d640220dcc55913c60c7c149824d039e06e451e81af034e0dc453189cb22fa3b0c1078a1e8373073c0dc8a6713c60d842768a630352184a276c38722cd073e0dc8a6713c6073c51e81af034e298c34889ca839f27e40dc8a67070e278c1e38741139645440d481cf143d09360dc8a670e56093451e8387103e13b2126c72b0372299c4f181af034e298c12689ca89db27e40dc8a6709da184e1e389ca89db1cac0dc8a67070e454450f89e30352073e531858f216244cc52d85710ef2294a0dcc55913c60c7c149837f100613b40dc8a3d035e298c8be8a1f039e3b0c107c47514b5073e0dc82b3063d06e627688030ab2278c18f8c2114b6214c531917d143e30bc4178e55037227e4154884d14c906e602889e309da15644018c2114b6214c531917d143e30bc4178e5522be301430988350f2e20ec35c8357216a037c0bd814f072e06e43bf836306fe05c4445916f145e0adc36587a905aa083c0e787fc90a713b440189e306fe162418f829310a60aa47288a65141a294c42ac66d22b1214e4fc88530ab2200c6108a5b09da278c53280710ca620bc41a88371caa1e5c3c4801722be28343338855143e1ae48a0485587060d8c73c847d01f6456c843853b0a7e05b419d8f7b23f9214e532855906b6200c6108a5b09da278c18f829300e2194c4178835106e39543cb8789002e301450686c91fb6214c50f81cb0d7206f41188095064a027406f82d490a70e040b98e790a821c0a426d1611419200e4f189cb034e28f40d48a6309da0d7418f82931ea6128c4018e9714ca28343368619172618dc52984b91491200e4f189cb034e28f40d48a631ea6128c276831f052627e45328e830ca620dc3ab84b70d3e18dc2da460d803a4cec40545598ab2278c4d881ab147a06944e58363035a298c3a29093145e051c08d87451ae915664f189b1034a272c0d68a630e562134276c72d14c90c7e429831f0c1a13b48be8a1f0ae6156451782b710be183442c8a67100628f425689e306e221522acc60d0ab221664018a3d06e6216242fce5106d23b0c5298e4f14b615a4961485994ca0c7c306885309da45f450f8803147a21547618a5b054e11d242aca65063e183442984ed22fa287c4018a3d13f20a943298c2308ea376c3598a5b0cc245ec07e92ac90a713b44018a3d0c1a1cac398884d849a299a400c38f0cbe116c09380c28ba33a0c73d868489db272c4018a3d034e278c3068803147a12b4533873114ca0dcc1a884ed14a6319441d875b07360a7c3d144ed84aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2364d491a30a4a4c640468a36801b467400685e2922b0d9c0828184922732a462348a994ae29643368a088c2f0aac99543cf9cc20cd4454861685571ac4361801e801b164c00682ab098a167c3a386d70f86310c26383cf0ed64bd2155c2ab005e167c25d84a5122500361f5872b148e00348d149138cc22ee4486c6bb1bd10aae01782aa875f050437083ae83eb3ad40fa933692130de4486463b80760f7a1f8c3f10c762422486c37d140522ae35688aa83eb3ad40fa490b8dfa48da484c6db0c61241e53684a914b12416095866e92070e0416049018d92141a47fc5f524e523f62ca91a680fb12fc47c88f700f923e601d803709cd23de02f806321dd23d61f58fcc91e71b9427448f18b26116c357c13b04a517161a386af0d5a142a0c9c53d0a76064a0fcc16d122210c2085c10b11e207e42e248f19b86133c6dd41f18db607c2476c03b267d23ae2e190228aa3154435745cf8b9e18fa474cf8f0a19239e7aa87f488371a9420d48e58902155a1e5c3cb0861238e7a58065111d2386031850891bf0fd431f46af8a9e1abc1a348dd8036222c04947a9842e1ea246dc3b30d5a086211dc02b06c208ec84147f383c21fca41ec83d24b50b4e15b80e305a5235e20b840f19e123565aa8b53077e2d42219c42d007610ca469c3651d0d2346098919909de059a467c36d06de280a466c4bf0a0e01b47be48cb86e60db457648b5a5621b6c45a48b380763f92304c0390c1119c645980a300350f3e9088c9504a6122c338824b079e18f4216446588ca27244d780e314391f1637c82150f890c561b4888b045a03e40c64285850a0c52464c9dd0a4a267a463c9dd0a3e2782462c3eb1f45230e4db852114c122fe45f83e8918314f483048bfa20240aa45ec4bf266d0c5615c8314916722cc00d48bb8056473245cc37306fa4d12458c09f116118f631d863d003d22de374850c916b12fc23183b307a22c0a459c22d087922c605281f6915f153c28348a98a7e024a453c3f71fc5229604f812a912f04dc831412b826a04aa445c09f111512ae09a850900c6059209fcb63185e2cc2061c597071e398422d813b018500be2cf813f005e07bc25587cb0cee06a4435c9d10e66273a255c13f0b3e00bc0f787cb0b3e04fc01781ef1d2e04fc01784ab035221ac4df81a913a226f44e7866d06fe167c24f9065112e02dc14e8559138e05dc35388ad139121ae25581a9005e26f44e8813f0b3e127c4e7916110861e740d489bd13a20dfc832889713820644266c2b7015912ae09f859f005e07bc3e5813f13d2167c01781ef093e26e44f38e9713aa005c4228757108239643b8866d06ba39bc5ca8c650d66192c4ef84ab13c221ac82f900713d2275400b8841137221143c8866d06fa167c24f933d0abe41944ec829d03c2224c13780b704163964737835d0ee205bc28f84cd09a616d434b817f0fc610dc04a8092895704fc2cf802f03de26e44f3855f097e489c7db85b501be12ac0bf809520920a4c34ec6370d3906760f08dc482ef12fc2ba8bbe81b3164c0bb402f827e03640178e9725e9036601780d90e5642e439e819d2312290a06cc02f1d2e0da40c4887b005e229406c81af1476285c617882f0a3e395451b88a71f76290a453c8a71809036609f89db027e22944eb8369031227840178c2f1f7620bc72a8369031204fc4f0887b005e27a428f80d90b6a229e36480c1187622a2447c3f70a1904ae095801a84a3027c128402f805e229c3e588768cef1cbc39c8af4805f229c09f86771142223c09f8c271ca2226c3e5933d26220df498781ad005e26d244ac9e7035a26d2447c13f0cee228444a8e511136229c3e59311115e06b444789b4915f223c4f348a193aa06b44d1489b935a06b44ef4895934a06b44eb4677914e214c44a88a7184239443e586771142298233bc13f114e30843e5886b267a226c5008a13185e0dfc33b88389137229c09f8c210f9621ac99e885306f6226c33b8847107245846178a248cef1f344538853027e1df428f85b50cee027c3f147cd825603bc0b3467790a6027433b80ef0a7a14fc3f18217012602dc3e6819691370dec09f933d144629b4617882f1caa301438c86c90cce30ec44d88ad8a3e16d244dcf7707d61f8c29e889b25e121ae4f089d513ae27a443589e6915708b41a348a7914e1cf445387391481229e09f92f510f622541b4813f25ea062445381af13c227544eb89e7053e4b02453c13f06d24bd40c48a3b114e1b5c43d851f146e41e43e18c3b0a7a006c04f8676914f04fc72888a7035e277c4f489d513ae279c1a5829f0952447a454d0790035229e09f92f506d206245028a3b142e276c5218a4110d24582452c87b112b39e482f915b0a7a027c00d8681826a08fa09fc1750b2e467444a83691ca204fc1c782151cc2116c05e81f7014a47a40c286770086150412c83472142422a09fc895027e1a0439592d290ef1cbc39c8a6c8d03305c2cb841f0d0222941f1919d0f96298451a833710ee2892452c24d136d1a06340859707c6394420f88770a4222865058a51143a297c447c35725ca005a340c3e30b2e107c2af8c17135e21dc45089a4847b1cbc39c8ab0827f1a0409f872b047a06dc39b85e3136d08f6395819d0bc6290a0cec70f113904fe34088951ca208f40db89ad0aba22948ce89a706d2) (ReplayFast.packedGroup 6 0x219a4c1ca61180628b2394cf7b02d918d64c181b70c6a268c0db83972346309c4d7872913422616017866a8e530d9c0388653105e20dc72a8789002e36444db80951f061dac48a818501a6094a36cc6d90e51260e0db89b48cd7144c0dc4635836e26920fcc1f90de5179e31a866b0bcd26061a9820d06f642bc3ec42fd8b12048c36682fc858f15b41a98097130214bc41788390f421d641634225856e0d4c3d782250f2a0b424c0c657012e48c429742258f5a1ebc3d08e59044925fe90b823092fb0d541068e830396194c866497b8252413a4bcd23504610b2616487ae81bb0cac06e497799ce05646a9495b9c1e36940fd8dc0840f369467382071c1d235e4bb88d712b525de2058413082a33ca100ce0f19ce08046e04975808a0f6a15fc06d028903ce15f80f321f50dde60288430f3a0dda4b9c6cb108125c6865884481ef110407b4629894e18a23d8c34d0f6125b61a882c926591ece1b987b2871b0e3494c43998732376a4b5c2b92499220604a915a8e530e3476e906d1e9a1ca2315c4a720e1114e07880ff00350bae4d9845312d60bac4408aa30c562a942a58a7b184a162c75c8a8b0cda1cb43a290b1102a16dc5508a910222122c963488185d625ac4408c25233a152c75c858b136a267448489a30ca215ac1ae872d0cda1c2c4178e550e2a1b243a290ab0b6e14f4244850692cf12dc4b3496b935a26d44b8872d12e2267c2c4896d0e8a26d4328896a92e30bac3e589b692df15cc8b6496d8ae645b4175c9ad0f0626d40dc82eb0b0a1d1486d86510e5a25ae4b590b9133a24c44d142eb85d622064db862b91020eaa175c74521b626dc1c3858f0c564a0448e865105d626bc36781111e0226942328d3b0d7217f469e496b8cc202cc4aa8d2a8fcf08343f349699d324bb24b3c3eb12cb3d0c7b9495986ae0d74539494d83a6006a487c6670c15197e25f856f0b221ed432f80bd0186070485984729177195c45d852e9203479429748bb98f220da229c9ad135226cc4da84531d72268c22984ad0b220dbc4a6890f0cda0d442b488dd117611842c2882f12b206e472a934d07d61c5429e8900921f12b44db47fb9e1a1eb43c587990ff5114e4d489ad133e243c2b989b506e20d4439d865118ca20ec3ad934d0b6a256422989af184e00844d247b98e7e02d23d8c7b1226d114e2b488bb106e1f4c41a87e10e760d442b983bf08a612c429b809503163a341b380df0f7226924b1c66d0c151ec63d8868c92c3162446e449d8be612724afc5912161086e196821b1965257615289a092b7389c2088d0292b3129c4d546ab860e1aaa4abc9a3053e26a24aac99d012e2682018c3570061254e1b485bc92a312dc18b494f91161dda4a6c94d15361cec558494d8e5a1cc454c494b8ad222ea10fd0d5043d25262ce83931f0647ac8d54947812a251632980711eca244a4a1c0950379250674c8070909b145c52844af8d660862115c35f212508661b2817507160ae488a925505c608640ea82db04562132212c6d9095e10947a68c94927f0da449f411f823e04744ec40ad86ea02b249fc3930b3a16f249ec21b0a4924ee1168c8292730cec19682e4909b213462842a186960a840e5925d064a0b3a3fec38b0ff924de0d989d09017146c0dc401d803a202c065806b1eae48ca49ac51b001a06e2489c2a3037923263338fd291873cf414845e3839608c211ec72b0bc6045a084c34d069627b2006c00d1d7208f4084899e8e673ddc978853d19510a3e4188462847b042400681af11861cac11e8a990e66462454d423d801a0e0c395828f0479230e0068fbb25ea04242cf802f13421e9c4da931106c601c44178e5522be301433386c9087e291c7bb853d0a9a244a457c2a30396365a337c65715bd042601781ad25ea1e9c1b1930f119212fc5a78f391eee19bc92981088a4b0e2479042099372025c4e9400d801a1f2c104421f86ea087a104c209115e149450448af84122962292c209001a226c1f180b70b02245c106872f14ae22a4290c2990bb1087e0f091488413082400688a11346165c496841f0a42282a104c00d041214941f180b7136e00bc4da8017108a1e4410f89a0886f10dc4574525a6221cbc2c08209005e26844978894841300341048525126a165c20f88c2926b1cbc2c08597083e00bc35d89350952034249ac52114bd1496988872f035a00bc44a852513a524ce05b8804841308244db8581005e26841ad88dd136924c61ae88dc925f12a43204209836608248ce89c1005e273c4dd89d106ea19b414c85588a4b12a43368524841306b40d98ab7157212a43288733041124b60d989bc9257025404e492994e606a454149278e5e1ce459249258a5e27f2491c52f15bd24864e8809713fd247e25489b491bb1cb497348db845a237225cc72b0971174639d85d08bc317847bd485b81f2216a45dc73b11b522be0b992a285a70d5416942db85b622ea40ec549115d087e14c821e8e070e0438146fb8df6207208bc89d022d232e1b888ca923b0d7c0e247498b261d223fdc3930ff5246e2c992f68edb0d343b649198e76308a016c58d0059245e01789f491b71944953408d8dbe236a006d2f5011a06dc4d1808d036e00bc4d089ad0e7a14bc417800d1caa26dc00b89b48d1b0d34346483f86a220fa046c08d25e914961ad82991725)) (q (ReplayFast.packedGroup 6 0x220419e46278fae2742309c177031a12bc033802f001a167c0d6849f136a184c4d04177831a12bc03381770c4d18c63aa807082ef277c3e581770483279c33b88c7005e1a9c34a80b70cce274c99e824113d1189e0c684af00ce00342cf802f093e279c4e986139d52025419e45bf950a06cc55b433d841a0a6443a8070846f20bc41b87a10f120ad47f48236844f06bc4ef418d831a1ce43bf872b0d622274113833d173d06360dc8067031a29040d789e6831b12bc03385bf264e06bc868800d053e167c5dd80fb005e0abc3308613031a1d1c4c446138cc2167c25d84a5221e37a46a38de50ca21344577418d8dae0d9c35887c31e0e14f42a6824b031a3f4462345bf80ce16fc006802f21a227c451c86bb055e2ee43308bbb22b603ec2548d491476025426887aa8b7f019c99345218ca60d6c4b144af940208be1178067095e02c46108a0b130a12bc05880fb013a27546108a0b08fa2474509872f1cf2157c4f586bb1fa20d6c305851f0cce144c2da91e107d606e2257c9d5035e2812247c0b711910c3e73c854101f605cc1af83810572189c121902e816327540d489bc8117497c04580b0845f019c45041d3835a06cc55a40ab81560c2a033c30f03a608bc5008521140a305c0dc8067095e1b4c2df8a111426280c50485af1d32123a2dfc3e7095e1b4c033838522a21cac60b81b915822b0c55f8ac50ca216bc4208e591e1243c43a14521940a305c0dc86130e790c3e0e98a010a42074c2df830f126a268a187c9a3124e284418789eb1ca224b2187ca1300e220bc72a892d06be14e418781b90bdb300c50145bf923a1482187c893061d14860e9822f1409123e39c876284e719b4120c20d0a41074e0e9822f04e6285c1b083a903a60904139822f142e00bc0dc8a251446123c14e8843108a1e743c883850b36480c22d8e61142a046405b86cd0fe510961b083a98e8247ea139c1d304e61ce451142738482074c1178a1713da083451185bf084a16747d0876b142a02dc1ba8071105e1e2c13986670e820ea2212c1d3144616fc120822f142e305c0dc857f070a27b41068a250cda20ac2ec424183a608bc50b8241091a10922dfc29913d9123e5128017144512362cd83630faa035c903446f83b640f48f9443d870a17a2212c9a5036626fa120c9351349074e21281d30d9e0902212c1d300ce09040e9822f17722fb43b580b713e2289c520820d06ea07848b9807087ab03ec8ad92d910cd0cf6361824a85af0a7434e424183a624740e9859d07261be40ba91a30ed63e0c8f58367253e02fc006846f030a0b5c21291e90b7e09044a442d78b3a1b643f442bd84e20c9405b86e3229d0a1614c828483a708bc16b81d3057a305c0dc833d095e1d0c80386c50a26298219ec38522a2305c0dc872b095e1d0c80386b30d8a0cf48618016867b144c52f42bd85ae08bc521833d005e06e41b2859f0e8e0af418d433d913a074c4f88a411f66005a18dc5131475074e18d8385182e06e472983e703a60ab43a190070d8a144c56a41d387ce0e148a88c1706be05d42cf84af0da6073c21e87430b36002400580ff200e074c73090410d7e1b1437286eb05c205b42f684c90af64a2419e848d18ae123c31883d4887b305c1c291510e561b4c21e88411cb21d0c07f900703a602a43598c570c963c22309c38502061b145e18e6d18b61fbc8f5807e895f0e141568e5287cf39e423e80fb22b6172c29d8729240d0c6e4e180fb22b60c6c96c83e686370d9c2e5908685af1b8411782d70e56205411786e1113a0b5e16b89a905ae0c6c8d189351482005c4208e591ca201c44f8431b94860b5e1af831b133a14e447783850bd20d7c2cd920708b647ac05f846f013a0b5c81791aa86370e1449a861311fa166c2af835f070a1f5c4e7866d002e21044228e590f220e847308293016e4824138831b03c21c2425789c091fb24d41c2861313a123be1c286128a7314e40064893870a33148ca47d7939e26ec4a080168f47273c03889ba8a7315e4805853903151b860bd859b0366468c4db89b5070a0d7c730845b016e02fc44981e103be269c15c8edd00460e943729254864723bc03a84b306461f5a142c5810cda195489a414187262f9447e86e102820a1221ec0171466300c56b4217842e10f231ac0351ebd08be0da8635045e28044de8871184e06e439ec513141508be0da8635045e00bc0dc87a3137e21ec39e886714491cf61a8873d2406261c50a47a3836a172c4c689d10d9f1dac1c986cf04d613bc80390410d7e1e8a4c6c1b506a21cf436989c1005e06e44c3c29b0f6508be0da8635045e27b44df873d0f4a20fc50d473794362374511422f8c6a0e5c117873708fa03ec8ad8e790abe14ec4c3898b8e5239824c3d15b012a11f41998393042627fc9898a590d664c2a39bc35106de06d44dd82970e7a06d44dd855f139e0a563299118845f18d44c388d103721cdc07d915b1cf2025429d8e6b052a08ba4c4c6bb1bd90a568ad809506ce06240dc855f052a1acc28989f70cae083414b9218852b084c90d83e6845f0d4497c89f5145608342d788411d563964117905d05291cde0da88d103720d444dd82970e6d261e1a881b508fa26ec14b88d103721cde39b81b50b3639ac3d989c0857b1b1487f90e70dee1bc415e92688d9f0e4c367904101fe) (ReplayFast.packedGroup 6 0xeb42aa45a193ea22a450487e71455156653689ff058e0cf4509440193a2273c4dd89c7125e26f2163c92114b109ce3d282c70afe10041c2859b1d72480c7308a35016e27bc5198273140515562bf8c3f0a32281a200c401058e166c73581b5144d10069a382c79d72019c16382ed016a007420081b502de07e452089f10fe228121d3c2ad074d140e6c284f71c790b1e17680b5003a3ae416384018e86099415685a5039e0fbe375846e858f0fbc0fc426582020f4c275419b841a05bc163418786961eca05ac0b503361e940c38eb9049a282c52889f7107e28ea0cdc5551d72019c0c38a6113ee2944505858106a6237452f41878a2606e405a800ba33204c444c800b01f218042e941279cd604bc281853b01f24ae40c340dda552037409387d1080103761c7819b08b603bc132854501b915563d280b48a0739ac097887c85bf1d0496540b5816a15547d082df13ee3ae4033855902de29445168503141515664e482df85be155600e855913ee27240b781b5143a28ec60b81b91d7215522acc5590b42144c4e18c170371168600e89bf13763ae44de82972581140e1068375058d065614b87b2816b00740ca816f036a140c7d085a113ee287451d8a2d06b20adc7d08a2d0ed602dc3a08085016a0a4c9418667245a282a2d0c2df0a0706540da855913ee28ec530801d143a05bc28145598b4206d40b7801d0a2606e48ce8c1720de289c0fc89f1142e281415b83590cc629022aaca0b2406298451689731305140e52f8c1703723ae49018a0b0fe228b20cac9c9032a0b7e279866a832b27240ca920313a23ae40338c17037230bc4178e55180627020cac2df0372465c1b581f90f4620bc72a81950cce1a5428f906685bf07e490182df1806210472c8eb9185e019a1f7cc03108239643d142ab8d964752068c9af035a278200ec55f058a007406882aa85f30b14155c1771d724bd2068c0d1058a08da068c2f908fa0b1415580d122b6494c00c80fb12d613c42aa42ab85f20fc407d81670a4a456c23e801902da3dec73c853f003a167c3308c470cea19ec15586aa860f03fc03c816c85f30074162823721a10b7e51381b5138107e64e881b51485007616281f902ee3ae400e422f85f2300a0ffc937136d007616281f902ee0e0c1af81ff13a61e9c0b9891d1e520e944f489e705260d6c3298071105e20dc72a8789045e06e42d789d9003a0ae437282df242908be03888370f1220bc72a87a7001a3aa404a87ff064206543338c27058a05dc00685030876031c8c541f9858a08dc0ff82c503f203ec04e8095060e184c117430783f2247423e80fb013a494c73c853b0a7a0d7c0ff83831e520fc433c9087052605b40b3833b1ef600d403f88250522199c18386e106822bd451986d90b020de4828434186b63d6a183cae115b62b7c56e83790ab107e60ff891d267a274c16289e700e220bc72a81f9045e4bb44f441f983fe274c4f38071105e3954329891d06b60d7c1c18f290f920a4c01283070b4e18c472e86330c6e199c2da81f90372144c5798c0315d507e699e905f13d227641bc87170d2a0fac35386c903f10c1e15c8f591f120eec4c98f03060d08de75c806683ff063c0d481ad035e08dc0ff8a77264e309c0068a9483ff08dc0d78341184e28ec1a0818f03fe39e429e80fb0a3e16d43e1816712d614921a0c341046f24740ffc1af035a08dc4d483ef046e1b4c73c853d184e063c99381af147628e44f881ff105e3954602851f0d9216d42898f7703711b4e0d78a4287df08dc1a0c18f21a108de0d6818f058a08dc613834102ee225498889a1135e0d6c329851f0c1616d433386bd0a0612cc06383ee8d7b00343354341846e063c162834101a21ac62788678868308dc07d809d08fa1aec04a8e790a7614f41af818f07063ca41f88679210e0a4c0b6816706763dec41282910cce0d041bf915f10823aac72c86b10466072435e82e68d63245c2ac89fc868329b44ff890714b20d6c5c94237831e1e9c0d48583031e0b144e887a30c4e26ec4e7837f06b620bc11786530ef63954794860b180a1f2433386c91392147c2da8f070cd61ac43698283188609f42be8661046e0d0432446e1894623d236cc92315e10fc607d836702e60ae41c483f1222919e607d809d08fa494c00c896b029a215a339c6b10dae3bac33c8673076e0aac92186f28da71b7c44b46a780f2175c88682670d4e02ca355c6ab01f60d9c925917912720ccc01c8267056646fa355c0fb06ce0ae4925469d85c600ac33b431f89660c7a13ec5931d5a09f497888248cef0ae47ac864108a51996032923c8c8305e449e4525a2b611f400c925302990b7616e8fd4803b0ae41af801c87e710ec1f9451b854e0a8c4f845038af2199428142838d4e0a0c34a43078572149416fc02b05c5091e355830705be091a1f8cf89077508de35883f1003d063648f89ac82ef0344033851b0f4e309c28989ae81a306e40c684af00ce05dc32081a906f605c4221800d06be00bc3e5867701f6456c43b809501a208dc4fe40d190ee00bc22186bb0b0612a419e80d113fd19de43589cf13760a144e84237841a08da320c02f0f9619dc4f384a9267a274c32089e8846f14bc1ad8657046d184e4e9833d13cd05de0c684af02ee184c0d487cb0d3a11f40d4802f0c4d1a7652b89c7122e))) (q (q (ReplayFast.packedGroup 6 0x29ca1dac3b5224d158e0bb80671505157672c877106ba2e540bf864b012a41222adc41b0b9e1b1a29ccae712962b92297c36521fd0dd645c8b1f06ea2d5a290c4c71209147e3289118895339644a54317856e3cea117c6cd045d0b463968520813302642df42ad8ac618a2146c565225d0a0e2cb886084e70d2c2d2418d831a0baa121c3630a71085e0158242837f16444a94177858a05da051c0a3042d06f60a7893481431b6c2be4049837e02840de804918420c5c4e941bf837e06a40de80a104e60e1c3a0865884e702840de8c210f4620bc72a89cf003a26fc13981bf0c4e27444de8c050d920a0c059910d0a1e02d44e08c03037212fc4824283928e0ec2139c0490b6a06f40508c2100920a841518272837f06f40508c2100920a8403888370f120a0c1a9865303960a8c11883250fb2007414688350f2e0ab428781bf13b203cc22c82d113a911662eb8e6700350b4602481bd014230841418459012a44320dfc2d11b4a0b3c35981bf0cc10ab615082a30b6a09ce2d382728507007402481bd014230840eb40a1814227dc05089fd01420ab425481bd078e14bc4ff837f06c6160c00e8c2f105e1dec72a92ed180a457c4f586c90cce0e0c2f492db0a3e144c4f981b90506164c1f5857d20f2198435d8fa3098a07cc33a863d12b514be00e89ec89530ab40508316876b0cb485b4317835226ea156c0a10092274a050c049014206f415683c70d0600744f08a1d0abe297c1e38a6106fe0d4c1b1865300e21484305882f106e282c3338e550f120e0c38b85e90d920a4c0e58945046202541058ea7030a443429d853f01de03e413380b523f90ab6050804913c206a44e4424189663682050c31704820ed40de8363003a14bc35c8c2f106a1e5c050851303724b6c0e582271466169c7ca8fa308423682050c1bd0a2606e43e680a10cc206f4297851303721f340508653185e20d43cb86b906c6007496d855b0952157415688ae8abb1f341c185e9052618c43198653128a081c04a910d0bad156e11388c5145514be1ad81bd078e0d8c2ad801d14462894329852100e2182c257882f0cce0e0c72a85e9180a1b2428981b907d60a0c3994437812a0cf44ea43178482174c0248317037902869548ea901421f8a18bc3c706c6279c99e89e90d7230bc329882f106a39543cb8bf713aa10dc06f892b128909060de82410f9619aa120c01d00920ed412081d706a6160c2ad859f054206a4617865313a220bc1bf860b0ef639543338c050d9214bc330857b18e219ac1f583171886207408c89330e9114be150865306a6156c30586670d2a19aa120c1bd009200741204459928a0a82120c55b13ce26e44eb86b90ef2194c03880eb13be20d4289879703721f2c12089d5070610dc1958bdb220a276221bc38306b60e8414981cb231a25e21dac04911590a864f381a9139d075e0eb89d6851b427481e816c83af06a44df41bd837a27c4146855d037a0ed42978657106e1f4c15081d7147603f41f481891f3e0ef41988095086e11620ebc049076a075c0de828d0a5e0a8430088350f2e007450b86b907d63e8c1138a268c0316d41a4851f14750a860de83b5003a19ac51d80fd1f3e025450b894514810a360de81d71471089e1a981cb05a106f60de8049051906f60d781bd044e174c02493150cae20d441b883b0f2e1e243ad834d2612169415089d901be11b22e9c049003a275a1a4c0fd097e0d247cf422783ae012411345a586da0e6a0dec5a5076a03f40eb8049003a06bc7cf89df13ae4c5404a8657106e1e2498481bc8b4b06e402484a5835e0f3628989e0852b0c741d841d78092075c4f8828d835e274a0ebc01d052a0f340b88a41142e01c4329882f106a20dc3cb878903ae28144c0914083af0a545208071106e1e24329801d142e0ed42cf92a90566075c74e89130e8e025433e828c879b0a5402489da851b4aa42bc8ff9031603bc194832d04ce0acc1464295809206bc1a689e7054a0f344ea836f0abe0a521e6c049035e279c00e89d7076a01c432988370f120f344f084a522f50f3603888370f12194c024801d035e275c1da86b9079a129604a8912879b20d43cb92a90af23fe40c5910d01be03bc195871f00363d644ec43b580924342139c6370c6103ce09480f2816b4b741c4897b003501260248eb910ba09ca024c5a504e602d402480fd0ed61ca48bd40498b4a02cc05a83b5094a007413983930ed6031405f81c304d601e402443b5816a09cc2d28eb9055e2ee41da4049879a13ac8428048876b19842cf890d072609ac28784ba86130c241da8c948b4b02d413982f182ea167437d839305e20e4c132826a86130ed418445a1825e49aa2bbc2650a5909ce05a8273037212fc098823f233202fc0e181668ab30adc07444e7856e1d7a1a4c0fd0aee3dbc27386c126350aae9018a26850b3ae44de4273850a02d48bd8095184209cc155834914ae27f452088bb0aab3ae45084349816a06241a4857f0aaa27d446e8eb913d5155605a86bb22f602540c48349184215fc3c38eb924062ee450287b31405100675c8a08855702d48bd809514da27fc19e8eb914250a162cd82730afe3ae47358067080205bc1aa85590b420a144fe8a11055628ca142ceb900ce0d542bf80b5050a23744f5428589523ae42cd8e6b12120a1432a81b5140a) (ReplayFast.packedGroup 6 0x34017919d1342269c10690ad105e30bc23189ae802f007402a81b30b5205ec28989af134605dc02381ff0b020d742b089b50612005c28c884100e226aa02ac0551d7201542d48049005e06e403382c50a2602641b0928b01a202c40548a0a8163015404c85a901a201241b0928b005e06e40338513058a02c40548a5e8163015404c85a901a202c40248361251600bc0dc80670a260b14336810101520c5c5164101a4060152068c0990b52012402a802f0372144c0688a0b0a320eb450340d1816201542d4804900ce00bc0dc80d124060c6c51940d18162026402a85a90092007401781b90a2615fc1ae88dd0a3229441d68a448163011c2d48049005e06e402a851314c2026428c83ad149d02662d4801d009200bc0dc85130afe0d742b0817b008e07e45028a411476005c46e8519108228e483380719cb20c7a02ac5a9009200740bd859f03de015474b80b080ab00740bd85a90542011c0d489e9009200bc0dc857f06ba19b400b88dd1082277c72c8e6f0d6614642da805513b201c40eb8ee1079901c62d4801d008e06a44f48049005e0c5c0dc4055803a16a40d4817b0542012401781b9008e27a428c85b50b3e07bc00b88411cb239bc3598b950c9615fc1ae88dd13be0d84893909307e6278461781d7200e09e415c80f105c611640bc823a803b090c00e80551d721e9a02ac99d137a011c313802f10150076121805500e23ae42d48895013206f40d68e511d52274c00e8095128a275a04cc895020203447288ea9128e0262080c1d30b462692068c895001a06e428980d1169e02544a28e97013101c602a8eb904c5015617e824300aa040402a848d00aa08dc0dc806706ae0e141b1851300e20c742ef8a8c863b08dc0dc857f070a0d8c2ef831c861326d418489ac863b2a8446e8aa880e3011c2ef8aaa80ab225402a81bd035a3944754843713a5015644a8177008e268c02a802f1ca2160c44d8071061323741ab89a485fb169c502826300ce0d5c17e83091ca22ee42af85a9148214ac4f843098b02090c0de8a931512237454c42fd808e290a131d2f504870c2412182631d720bf218dc31b0b5d0bf6184824304c6019c1ab82c50b5201241b0855f05fa210472c8c2f0e16272494589cf0ca202a44e342fd8b52011c4e88263009200bc0dc85af268d098e2d480491d2e098c058427985720d848499127205e059c0b6823b026609e2131c5a9008e274413189c7009200bc0dc857f0abe0a8497688411cb2144c28c89c9138a0f2429389bf06ae0c7a131c5a900920d8401781b9008e27441319127138216bc2898841139239642d4804906c20e841508333251e14bc0eb426386fa00bc0dc857f0b520a4c42a82a084870e9c18482430b4e16a40248e511d8600bc0dc82630a262942131c5a900923b0c184802f037215fc023831d095e0d0452f8a6113c2287432888dd0cda0df418790e3063228b417e8263228d0d062d4898500910c762d48049005e06e42bf804706ae144c52f8a6111ba282a184c30913850c6e36688430f3a1d2a184c5a900923b0c017831b03710a5605e9244848716a474b8048815310ec0544237982e090a080c48d037902a62ba8361070a05d42cd87430df6116c08080a907a6168423d92011df101c60de89b7008f01c42d48237003a0d94023859f005e07bc1d881b9094a167c0f785a9003a00bc0dc836507620c6a11bc29500e301c411b429580e2011c50b81af13ad07764a58a2a81af0d943208677057240bc7ac894c80e301c402391a303ba16a402380d71f4201c40da89c106da273c2af835724ca26f414f92c12232272432882f1138d077602380d709e606e4038851314760e4c13585190a1e419a0c6c3090aed035e038804721a101c606b85a9063a16741c983a7036e3e0c8f589b50abe16544d785bd06d226840ee807110761d6c13989a7207e0ebc09c81b90cce14641a089ab052a06322cac5a9185e20ec3ad8513037200bc8ce81dd04e6269a18ec0470b520c7497a8ec300910ec60c492f4863b011c2d4831d005e012497a431d8372129406bc0470b52035c2ca802f001a01242bc92f507263e0c3b591eb0bba04ec18e8ff9076212fc43943b18b52012416287eb09163bea06bc047037216641d88393074e1dac8f580bf0b7e11cc2e780a701ad173e0de89a88b7f011c0dc83b1074e2a521d8c0470b524bd40248ec306350e9e2d485a500910cf652f82a513ed07764ae89b4801b16a4006802f0091011e8a1804683a716a4024801d134902662d480491341011e02387cb1015011e5658047049a16a402489a3008e019c04c85a9009200744ac89a1067a255419e809500e220bc106899d135a05bc85689a7233a06e42898519135e0ec44d540998b5201244da40558b5201244d08895067a02547548b4f0d7a0342023c741070e16648a9919300aa199c364804706c60e9a023c5a900920074494804701320774151897d03a5149629281668b4b16fc077885b0b4a004444545bf90f609ac1998369030a217c72745a58b3603e4077885b04a60f3a2c1c57f0b022aba231c1750aea242c41884bf116a118c272421f80be05120eeca6f14ea29c410f874a810f0da40b98245042e07740c285c7010d13361a984cc83a7074c54044cd8d72195c41e437b86f613322bec53b031515ee0bb85630352)) (q (ReplayFast.packedGroup 6 0x30bc52f412782ee2122068c56914a1031e023872b002e1d8412a807501ba031c07e8ec301a1031e00b804701ba09542b98ef70b1a1d8427880c7024d03767469095221a03e407780dc824f011c2b9801704360e2427881730032494c800816d01f2060422f82c121b9031e2c683890ae605cc1b4821501020b041a3801303d2031c26488e50cb9037600d832b1eb1011e0068a21002e011c1c18c21024e44e42f4829301b9049e00b8e97008d0376006872b06c629a452e89fb03960d4c35c8565185e194c4bf8835106e0c943cb878905aa2e0c1194047801a00bc02387310e56005c75b8a6a808f049c017800d14620db415b8357002e29a40d48a5501ba15e44f28047024629ac1c88e5113f60a9432989190d0a11d44b686b30f5a2974105877b0f3203f491d82f309d613a405b81df07a213041db8290835300341b680170ad219444a59119105e0a4c152877b1caa1e644fd8c03042a222453589e50722048c91d828705e5049e0178127033f1cec0cac00d14d1049e0178195001a005c5348e5113f6049c35986b914ba03f462d84eb1f6e292c1e885450982205c3a383b70719049e006812713ca0dc448c4195805e003400b812714d229544f2894b06e220ec0bbc75b004102661ab839b092e14c4112408b887615e49868efb0c96250a023c00d13ca28c453482b702461d9200bc04722fa005c500804721b6022c2c2804722fa005c50b835104aa1cda045c0470d2245f400b8a24808f0034507800d002e011c0458c21078e026496983e70e562cb45a18b4d169616942b28c0315fe21041ad8653204902661e3803f08fa00344f28a3114d62954534858702461b3446e866d063207848a7408b8116026423e915b0b9602541ea80b081b7479438440b1801a28fc5358a5513f61cc445d4099801a005c510408b801a005c023803f01f613c451f88cf0a4a003451f8e5114aa29a42b483510e760a7c28f4047802e011c01f8055861e25aa023d203002e00fc1b380fb180e44543598047001a279451f8a6b14ba161c1a887310aca1c244178e5525da29a2023c36701f60ae48178173203e456c23e808a807f00345104017802e02642a5887f0ae62ee460a872b0d22011c01f90cf0f4a0154058818922f6068492980891ef611c2058cb23030e2c5a02acb1d00aa4bac58d4055962a300c58f4047813202c401fc099002e1a4402a803f0f4a1d8406d835714c2161402340ed9616194c3288b08807f00fc02a8017013215cc2a58c150e562ee4960403f80aa005c04c803f0a961e943b08a3b01b703f48bd80d1a4a64d8201fc0990ae6005c60a872b185e20d43f0882f1caa159435c84bd0996015427886910a96433c3d28761007e037c26b851511aa300c5b0403f8ae63054395876100ea1e942a582af1fc2433c2c881731d1a393c92983290342067c13585e1090600fc06d916501d902660068a0f002e034404c4101985e2972068c7a5014f00341b7835714d2295439d829f041d026604c800d14d228fc535872d236a3084420842f14b9026600683c7147d01562d28017814e005c02a80fd01521a447468ec301a20254979810115d22b9c56c81870ca62b8c04c876d0a71040607e8e8d012a1a440688ec306ae27a44f389d30b0a214202ac0a700aa2752068c73b0e622bd202ac0a701521a444f489e10d0e01544f340a9801a2792053c017072e029c0808ec3055e2ee434880a914261cc40c38a0301320342080c00d141e02a6053801701523b0c1cb82af17720954068409981fa026474640d18cc21aec6ed40a9801a29a4006873b1d8645ec4fd80950ca61ec2053c0a9014e282c058c7610a2a281a053c0a9014e161c1ab80b104aa011a058c76109f502a600680a7002e29745078a6b0e621c92053c00d002e1a4452e8a0f0e4a1cec534409981e6130c0b340718aca1ae422384490f3e20a2033c5650d721f7c72c869709ae111441440498a2a1d845b040178092005c4ed89d513ce308489f89e113d21614976872d10d1005e0248017142228141b18c21227e282c509872d185e1d1441790931caa17b200bc5870092436c00b404794be298446e8a50802f01241ab8017148223740238a3880ab30bc2c28968809300341ab8a3f141e27945348c210b0e0f1c52e8a6b0d721594976872d217d011e12a802f801a28fa011c00d04e900760068a6a802f1a44521400d803a005c0db81af072e16a48d1899f004606e4006919d0b2e0be44d389a5005e268c06182950f6a029c7fc847301be0a344d7402f802e06dc00e85a9072e008c0dc82f9035e267c8ce89a7005e04244d08047136e412c34687ad021a26d2011c017003a06dc0d7899f1d72005c00e81b7008e26dc0d785a90ac6268c1a58049134206544d38513135e005c0db81af003a267c1c589a3072e468c2d4859b1cc247ac22d80bf08e6008c04a80a7117626b2024c017072e00748d18369036e06bc2b18047136e267c2d48513135e302c79c87fd07da139c4d3401d802e01c400e839724c9007603885a9002e06d402a8049005e06e400e8067137a0d2c2cd8e6b130e2702038c3a70039015600e85a90092005c0da80470b4a274200ec0170b52012401781b9035e0e5c2cf81ef1d860f3200bc055003a05ec3d38eb9003a05ec02a87a706ba06cc0b785a902ee15ec4d180170372) (q (ReplayFast.packedGroup 6 0x22c40c280df032a0164085c7cb00390166396889f0119010e6a4815919b9003e0dc801700864ad4652800f00b20d8c246859b0fd2084c0c2400f808606e400b838506c6003c0a480a50afa116a007c1b9002e39440068eb900860e142a58363074a1cac0e792b5194a471c08c81dd03ae472c0f0822f003a05643b5800f1a85023e28b81b680b3010c0dc8017070a0d8c0a487d52012216422d404b835e077401f934f0039010e1c290350372005c09c813d105a06e400b8139027a21bc006854b008602744458f7b03f219844bb404386c60e141d085db0316150409e80590372005c09c854b02e6086c7d482251e9e1fac021804b011e240c18292c5021606da025c54b027204f44378223009508960c58541027a04e448a893a8447065432881d2809706e400b813d1f5204e4437804b0019086e2a581b9027204f4437824d032a00740da81d30b0a0d6c46e80c903ad084e1c29207001e116a107ce51093d067e0cf802e840710a401d83dc83ff103c752831282030cd493a8100801b003417541f9801a2c3202bc00d00ad07a6006889083bb003451841d7801a283a0e9c00d14a906f60068528836f003452e41b5801a27ea0d9c00d139906be00689b28303003452540c7818e397a0bbc177030207ec6b784f71bf906a61ae8357137d06066de84f71ac905de6b18d9e829b02f4206413f96be1cc45c2408981124a22093c0af2001048e008844105d102462c88e9b01221722084c58912610406194904681fb018c1fc40f98ae6312a068c56d02de03ac25e8c2f105e20e43e7875900e2429a060c017037203742c585730b661cac77b84a30d2201a408482550ec2002c1a4881f01fa030450d8a1d144628944eb8a190ad231941df858905a220bc2588a011caa02548948e8d221a1f3436480f901d1030633080b9021203041b980d114ae28cc4f38a5f0ad2249415b8171105e11d411184cc81a30a9423a80d1223103f600b81b90ec21b7c7ca846d21be03e403f40c194b205dc4f48a61149e04dc7d183bf1af2122406040dd801a01a400b81b9144227ec00589e506e229a4006801703721cec1528475123240c452e40c792160a3a060c1911a6902360068a2114ba0a34518408788ce41f2040c00d147e27ec14b8a0e80d3005c0dc801912de003400c8275002e06e400c8e9720ca1f344298e5106d205cc3958069073a021c040807509760304753853d0a76023409a88e102d5023611688ab068e096428386a917be1bca040c0170372006474b90650f9a214c3f18011013e03747538f770a820202034c019002e06e44298e5106d217a419a808d097601a4060c7cd013e222c09592bb114d02363e688530fc6023404f90f52091023642983690f9a17a43f1833504a102061b481730f9a1f8c00888aa80d343ac824401981fa020400b81b9026a162c2b985b310f6006477b8e510022004c3f180c100d2199c364817306d20854046872b00ea17141b58e4f01be1ddc04a84a30d22062408080c70302049c38a4101942e28ec51c8a41146e0d5c3b440fd8032005c0dc80fd0dae0da40c488890d9200345108a3f14d6279452e873110d2301207ec0170372006443d80c081df21ec1b48e4f030a229446040c1818230ec074c12b111e006a046c87b06d21b7c09b80b51182027c0c540198b4a005c0dc80190dbe1b5c1ca80170372006436b8e5106d205cc0748081002602347aa8069826a164c1fb823f0a9a4aec2504019802e06e4034801911c61ddc72880e88033005c0dc887b06d21ea4095850d0472230472783f7003103a60068a21141e029c51f40dd86d214f426383150aa1012600681011441006607c80ef11b5005e00b801901f601241c1847d1cf2168c04e853b1316005c00c80490b461ac2024c0171d72012400c801707e203ec27885248093003400c80fb1dc6005c44483f122fa28fc4f28a5514620d442b48123009229ac39880db0d66084c15a80e88093003400c917d002e28fc1f88a3101f63b8c52a835106ce05cc3e28a69056a1cec0d440478e62300a00cc017008e45a402382550092006407e8229008e1a442b98017144a286c51189ed0e620a944a58901106e28543ab87611dee037450c84a3012a1eac207869e81fb011c00c80c78eee02547618a1b144628744a58651106e1f4c3b0862b1431012650b8019808e005c8b4804721ee011c12a80470e56031c00b84f1009206bc75c80fd029a04fc00c80df0365006600c8e8c836706cc0c3828d067906ce5168515145104fe09f882f1caa300c5a8851516a903f607e917b0033494c00c414d808e0124063869102ee290a00cce8d02ce00640a641ad8b2220020bbca3514da29844ff836d0d722462024c0470e56031c3488573002e03841b480811d86393c06f817700c2017402488cb030206cc333828b052606b20d9c585024e1c620bbc0471d8606bc2b983691c9e037c3bb80950102005c070872b018e1a440b58049119605dc1498181035b061c0d64177919604642b986650cce05dc2c287191082210c72c879d24420774519417790c606ca024c047002e038439580c70d2205dc02441b38696293c52c8a6d0ed2298209fc13f185e4a3c5b441af8ec2011a0d6c4751459060651a828d14c105de513820313b50126761804916d5031e02380c721ed049e42081271cb2) (ReplayFast.packedGroup 6 0x279c2aa819500ce279c0498a41017a273c0d889b5219e28cc04c81b906a2261c14d8a6d0e7e1fea05ec0990372024c520819500ce279c2c88017136a030c511851714be03d4536934f14660e2c0df8e9b23d6116c4fe80bd142220fc2f78a56817b02f40a68473038200d43dd40c3813206e400b89b5184e145c52f40998132030c4e740998132288c03389e7012629040d888d11369030e04c8a23032a019c4f3809314820d9c07c9095020a02540618a110292295c44f88bb13f9026603389e7233a28cc15b809914be0cdc89689b50016273a04cc1950126290403389e70b2239d404c88a3139e06c414189b48133024c5208163177202620b1c06713ce065432f906f139e06c44da409993fa12fc0ca806713ce164473a90a5012629048ce8a330e2629b41b9817504e602643d786b31cb2201c4928a5708ba12e20a4c19500ce17bc4f340ffa33a037a049c06713ce06541c28093110e288a049c06713ce003c4e78385032a1d148b3895f182a0d8452f857113fa1de452b4067832a03fc4da814900ce273c00b896f0371019e0ca8149012605c40c781b90b0e07140b185710ade295c52f80eb097a1de403389fd0f360d8485c9093142228cc7ff837a838b05243a28194831f06540a4858b031e1d142d9418f82920654049856f14be15c452b877913fa0d8407587451fba1f2c85c9093052629b45088a3303c20adc14687e50f261e643fc871121d9058e0ca90d90293063c7888a4101fe26d404982c500d203044fe40ff81fe06540b18a6d227e05220b1c14902c606e40498195038a1cac28b811514bd07160ca934f1466065e1b1916e82c706540d58a410e8a058a089c4bf098e044a0b1c1950b160f040a4c1a5139d024e511818f032a024c0a4917d1e2105264da809301ff06ac5204093832a1d1404989b5034a273c2b98c272156297c06fc5170371024e0ca874506be037c1d28335066602148be8f5321fe05ac0b3803701e203fc2c590ab0a7a14fc46085090db6122421c848700c6185c00d864908d2024a07fca5f01fe065206fc1950e8a0d7c0a491511ea60ccc87f8a5f01be03fe0dc84b70a2a293206fc1950e8a05248a883331ea60d7c06f816d05c200e425b8e8481bf06543a28149215615c452b835f212645441c1858b0a7a07d409a833321fe297c8be89cf0ada0d748bb8a6d0b123d4c251836b066a3f7408c80df01fe0584229816302fe1dbc3ba87730ef61f4c3f08197016e12dc8ae8a4d01660efc122845508ae071c29b86ff09ad058e0ca8745215615c452b853f0a7a162c1af9151066643fc8be89cf066a3d4c04a8097012627f424481d5096e3b542838003048e29320a4c1950e8a063c4da81a50456273c22881468257074420884091bc5040e329835b06da0a9488c40f58e7e429204ec72b2155022e3a2881480670ae434e91148057075c019802b073e008a015c12b00560aa40da8033007e072c6d28353032a0a4c330821b20361cac3a0801d1d7202a42c485e706fe02746d3860b0e321a6c7a8856d1082128c0d98eab0115027601f81e9032a19a404e8da30c6e1a241208180813b110c37587811b520fec25986b70d6a36843f687db203900ce1af8383074a0aa40da835b005600cc17386b3070604ac012835f0492329c817809d035e1cac383882f0ef639540e2872b03ba007460186c30372059c1dc906f023209f40548e7d100900ce04e81af055200ac095835f029206d40ca838301be03ec0818677036606dc1ac856701ea3c64019872b1d0620bc41c8e550eb205fc0e28097003a074c07d81b3020606dc2b381dd180606e4837859309aa02a4487924881eb0d7c154802b02560524012838305ba09dc10e923f12b61bac1d2409d855200ac095835f0292027407a4149867e1bf4639923f05c503d607a801d0e8200ca07ac35f07060e94015835f05c20aec15a82e7205e077439592850372053c37287bb01063ae48ee8c42813b0d7c0958025005600cc3958741003a02740ee82b90e060b8c3728fda813b053c04e8379055206d41ad835f07060a4c0078c2701ea041405481b702e2046c2b2870b0c1620bc41b86671caa1e643c48c0504ce052411a87a1012a0ad41778ea904f619846e0414984160c94461412b855204aa04eceb9093d00ae154809d207a42648a5819502560804015827f03b21cac39684df003904ae0a481b480570274154903d213a42648a5802b0402076413b8e1718e20e7c4bb830502c606ba04ec1c905520e0c149812b032a06d4329835b18e208940d98227184e06dc2b2870b106e1e241198231012a082c16d809c844f0d7c1c191c2844b065415481b502560d7c60f81c907060a4c8e18653172a20dc3c4875704660e8c04a81d308ee128c34f863709660602095c2a906be236412781851d72423c0b6849e813f027c09581668437170c2e642138ae244c20a8cd711aa6054467341f98ca62aea0e7c6510ca62b720c5c66f15e1062655e865715a5056600e87350329042e0ee803f06c6042c0d78069031206d40db86b9027a20a40a4c653032904f641a8797044d042e00780a903ba00fc08581b7032a04e400e872d06ee4d3c364843f037104e63a080228217039c146851703720654396810a80b30adc35c90c8801f003c95b843c801f003c1c2859708b6107c8ce854b06c6))))) (q (q (q (ReplayFast.packedGroup 6 0x740e980a91d2e075c084806681b3019c01f835512c1014602880a3814624740f740a3827207ba028c0a9003a127c0d981ef0ada0d74028825d07063a5c01581b5010a3ca41d0872b007e019c195832d06623a0c329882f0c161dec72a8667216e02dc84d81dd056e300c0dc912d01b206da028c1b30152127c0f7801d0b120dfc0eb813b00ce058c3368841108621143ce879101e20c9402881dd053a078487240518366127c00e80a906fe16240f781d70276019c0b18841108a1e44078820b0e5a396473786b30cda0d742b6860b0c960d841c0912700a2012415c84fd05c60b6c1228543190d01460d980a9093e00740f7813b20ca06e41b091270526075c1bf858900ce058c42088450f2203c410883250e5a396473786b3108e1df43ca866d06ba15b4305864d0c9e07a4873826501e600fc35a80a304e220140f281e3024217043a88051039a0b3a051c1d7003a19b405b819104d2028c3388459026606040b5863700c2359c4738d6881e3019c3968e591cde1acc336835d0ada05bc3a682b501e200fc02482b7059609940ee855d070203cc14985d904de02dc0ef92970ce103c63368361200e0b94078829d0bb209bc05b81df03c219c40ee8133061504ee0eb856d036a0b44033412b83ae04160158f2881ef15cc7468e4f23ae01740d040ed8f6602c206acf8300ca1daa05fc585016102ee12e829b03da3c9a058c023037101ce07d846c807b00f40064043a14a044201ec1110f75007e011803d093612dc8f085970942010c004801f06520ccc0058623001a3fac03990ab1f161b9405f925502220412039d095116232ca01ec03d0046007c4b381990016188c00680830ecd00f6011801f12ce06640218385065200dc022803d212a143409580bb048d010e02180230b2e1284220886c8087007c0cc8253098e4cda00fc01f11e2007c2cb80f70941007e0118965233a001c75c80ed1d92008c039859708b63a6c4b380d50016188c00f80b102760d9c42583c3055e19841f780428277008c4b3812b80160812058c00f06be0d84088861b0cc202cc35d8beb1a25007e8ce80071d7203b4764802300e6165c4b380d5065a002c311800d0256003c1af836102221984324801f0f7e3ba401d87c0803f1984088800d016213143a2801f014e00a430482468163131435085f7016104ae095800b0046259c041412b8046165c4b3800b0c4604ac0e280a68257008c0058623001a04ac37587bb008a091a095ceb901da05d401180730662165c22d8e9b0906259c06a8623001616b42ab850102560f5c31f8246825700343dd86f3008a176c15888ff177204aa076c02300e6165c22d8e9b12ce3ae406a80070016188c00685c307ae04ec0c981410e8a23ac0218083056204ac5dc87bb06ca0da40884043801a08141b3884b17720abc0218fa701da057c66e40ed845203b435c815f19bd010e74685e1008608a40ac80e701d905660af8cbc8277064c06a802312ce188c2e1817500e60cc42cb8e9b09060cb4005800d16260b7408240d580e60cc4011817502b63a6c2418f74817f201c022935280e7008c74d802302b212dc844813b00e6188c0058597017e094c06a8183014e020c0cd81c5838201140f8824683831eec006419b80160e94102419580ce061639d872d1485060e0ba80230686120c0ad8623017e035409d825300161d1425b8623030612dc04141838676081400687bb008a044412386eb24a9056e2b78f4882b32594011407380e64c9401184b700ea150404e40738046188c2cb8e9b08b602fc06a807312ca008c0ac85ad074905663a281418046165c2d940d58ae6212c659407380462594011859712ce47ac8ce800b0c46003406a85e50a0e15448878205020a3e9c039410581061eea06ac1750046165c22d8e9b0906259c8ce83470016188c00685010aae16b404187bb01aa2212058c15b1a9a101c6a840a79f9216ca011c023005e002c0d780b1007e05d475c919d03ae0774053823d06460cdc0db4023816204143958022820b003c0d9856d001606bc058803f01c605bc1c283570b2e05d48ce81dd056e441404686b3097e118c3e581d3003a0de41f18eb908b6075c09d84e50a82066c0da836100ce19b463281051e5e20ba082c22300ce074c16186ad0b8e17542628f77091212540c0865b094e3922058c0b10f960412098ceb903ad041609880b1028205d4017823d1f76077403381b503ae040c41f8565020a074a098c89f0162002c3e58490816302c41c28597003a0f8c75c919d08b602dc47881d7121204640ee800f036600741c28e5305260d7c03381e10e5a19b4138878d0f1e39643ce8e6f05e61acc15a9254825b194c39688830e15041619181b681633ae40058491020a075c1b38c4b113e06142bc809501610416017801d02b2075c017800b0b2e05d4248919d0f6e041444f81dd07da094c0fb8081036a398422083cf069a0834346833903061eb42ab853509fe2232062c4d103fd002e8cc813102d6059c01b80bf025a148427780c50386002c3a9418f86de0834164868c82e30a8c2f141638b124bb20a6c53d20b5052633f8e0281f30ca486040f59bea38242268d1e818714fc7fb40bd91823bda04cc3991c2d024e0d5800c80cf065404c872b0b6e065403389e70126290404c873114da1cac393409980ce) (ReplayFast.packedGroup 6 0x1c64a588370fa620bc72a86510192267c12a873b1372132c31582ad077e02540be80e30a6614dc88680ab00e244a435989d70d92401c82f80e8817f276c4f483730e7607bc2c680c9133e26e43e3934d096e005429e853f129620bc72a80bf03723ddc8dd91da817f252c4178e55269a15bc4f084b706e61cec2c291b518060344894871913aa27644eb86c90cce0e24183897b04ce3932058c2fb22bd02b606981430dbe3d5a055c9e10aca478c26b40a78b16029a054c7dd0019027e0e7818a811f16e47b9408d82d60032040c16d038101ce0b280d880ab235c21a808480a3129c042404b889e2f4201fc06308fe056c1fc402f81ea346c2258d1c8057091c0424023877e021200ec02b00a200bc60381b7007e06bc00e84930046037a01fc02f0056014403980f2803b00ac01782b900a20d9c0b9800f070202a4613909f074a012c0db872b0102007402a80670aca02fc1688841036a3964107821704461c14171402f805e02340dc402f805600fc02887cb0dae00bc04781af01f619cc03381d7013e074c111894b106e1e24077915b1f0a06d204fc02b011e06bc23e8050811f008c01f87cb029e124a046c051002e06bc0478051184e00aa040c91d005500fe00e803f00931cb4033403f803a00fc0ee802b00a2012400780a9184e06dc2b2804b00ce0b4405f81b51086027c728879d035e074c08d88dd063202b2025c12b0055012600e8067005e0774024804b035e06ac05480810f5a395460180b0810300bc1a881dd0092012c0d781ab01520de4076839a80970d440ee83790056014407d8ee303a631943c2883a809300bc0ee81b5009206bc028802b01f603cc0da865306a221c45dd80a9036e1594305866708fa456c73c816d0a7e3dec6234049805e0d3415281ab0f6602c4054403f8b1202aa015c03f0056067a01fc04b007e00ac028802f01ba06bc02481b701ce03fc046404b8056014401780dd09250126015802f00a203742498081009200ac017805101ba041402588a30371041602487fd00a10206028893f009300ac017805101ba124c75c81b500560204015802f007e075c0248066817f2fdc8b080ab817e02a2024c653031d00ae028800f015202ac1b1803f224e424c015872b0e82019c00e8357009245844b08b4f1082074c04a8eab1ca206d432991368093014400780a901560d8c893909300561cac024806703fa20ba079c05101af005c0dc409d9cfe035a042c09d010a28da05dd293252902162da80bb010a33dc1b092b681771d140c0409d8b6a03cc005818101e616d41cb82051fc215cc389809d021229348ce80bb06a20e6c3d78e59129643a2079c117021229341cb82050302041439580f3149e06e42da83510f6628a4345880306d228644f98653031e043208bc1810372041439580f3149e16d48678a291806210472c806712960954522410581e6293c0dc81810b6a045c8678c15145204142b88c031082019c2548a44822f06042da839707860812086c643140d042e61c800c821329341cb82050b6a060474f80e11ce104161cb8735027d03ce0c084ad0b69038e10489de81b31d9c00640d58a8e16ca02bcd2d1ad635bc02b8d6c803345f400c40c9835606c44dc40bb86da0dcc5ae407b80f6020c031842c8157042c028409f813e0142051c2b9070202aa04fc85300d2005c07d915b013e06e2028c051017603240ee80d901aa0d8460b91fb07524a2c0dc872b003a0a4c01586cd1806019c0f080bf0cda211405187910579035606c80c903ba02ec02881b301aa038a076c29f0261038e017834f003a019c08b802f054e03b206ac1dd005e0db41a780e303ae14b40cf856d01aa019c153802e81ab085488c839b0c96088c3d788d3031a0352071c02f03ba019c14f836d069e15b439d91190736088c3d78e5905e21b3c02440d98922019c0d780c903ba02ec02880d9007e168c0eb891d003a02fc97681e110861e748d780b081b30b1409c8051019207740d78067003a1cb49a780b08193014490180c881ab396402440c9892202ec02881b306c2449c033920f003a1cb41ae856d017e00ac33688dd25da074c42088450ee239643ab8709172a1acc3258219007e01240649203035d03262ba806701c605fc21d809508f2128c25982d7030102ee05d8067036a01440d980c903ae0354907801d017e1cb47d98bf681ab019c14c820d0ca606cc2b6838b06b205bc017819f01e64a9c1b780b7105e1e843c58491025e09b2064c0bb00a2032401f80d501b103ce8cd849081ab097408240c984ba02ec02880c901aa199c06c802b076903660d9802f03623e340d740d580a206d403380bb0192194c0d9856d01aa00bc0cf876b254e007441780bf0c3d03563298359241e007405f872d1d0620bc41b8e550f121c641908170817706cc0da805102de02ec06c80d481e3083414c832681b300fc0ee8067004604e40dc801d0fe204c206ac1dd00ce06d40d9802f06da174205dc1dd00ce06d402881b301b200bc078801d01aa3ae40eb82af017503c61ac81310e6a0a9408687ad1e1903660338359070a2474729801d0ada0a4c096802a81470df44b8871a80a306cc02880a303de03c405981d301e206d400e856b0152019c079810901b2075a084c1d3036a025c033865504ba00ac33082a31a3103ce168812a81e3)) (q (ReplayFast.packedGroup 6 0x30486b853d01aa3ef4243818b0fea1bd40159123024e1a0432280f881ab00743a290d70a7614f404980d5025606e206ac68101be03540b38fa502d5037e37388df0a0d036e12b89fe81ab1bd41d985050c9217c48e9802a81831ef400e4091812200743a280978b76025a04cc41b12b6081c2e191bc812f024c00e874501aa132c0bd800f0046435c29e853b0a82049404b836122ce156c19a85fd0c0a096409392930e41025e35d86611be9024e00e87450f7a2212048c00d01221ae41aa800f05a61e5c41a921300cd02460d289d680931c8c00e401582f600541c3801d0b1e003c8b390b106c227dc35d86610166011e04b8d1e802b03740dc801d0e8a0052018c01d002b16ec095400f8062286c00a8a39001e247452c400f8062286c00a8a3903ca271c1af800f13be00742c480490e8a3f741d2829300ce0e0c7a98a0909464bb433688410c323964319921c802b0e5c0188a1b001e277c00e8015035645f40064031806200340238a39001e277c00e809313ea030404840939472003c4ef801d003202460d389c6808f011c52c801d0e8a019c396809121724acc504818f033a28aa048c0670e5a1aec3308e16808f0d5c00789df003a163c30786911456271c2b681a714720e1c8b390b106c229444fa86bb0d7204f43864031801e277c00e803114b206944e38093227e28e2018c00f13be00c43988a39034a07944e34031801e277c01881ab147100c600789df003a00c40dc896f034a271a018c00f13be00749a781a51456065c4e3400f803a16440188a39001e00340238a2b233a06e4858884c808f024452c80471436003c0068031147200742c890b114a2012419b4091801e00340188a39003a164485880dd01be2942023c01d0062022c51c400f803a00c451c800f0116286a007c01d219e28ac0188a390132296460b81b9001e271c2b6835d0b2242c4528819300cd00c606d8a1b0172296400e8031001a02440d88a2b138e20cc4fa806703061002018c0b914b21cc407881b901b6286c1b9801d0b22433c00b8a2b138e0adc36680470ab2061c0b7884110860464018879d08b60bd41c7825f141103c606d8a1b233a28ac04880fe81b70074078800d22fa271c2b680b914b21cc41a790cf145606fc0dc804701b621043598e59172a1aec80381ad130e28220dfc0f101ff002c00640f1803a06c44e38803184e28ac52885650a2e06e403380ff113e27d2048c0b914b200740d88731066e271c9a78a510ae606e425f80910652106484a40918ae606fc74d8091254a3a3205cc4ad0039024e00e89c70126277c7c180670ed6212c0f689f48127271c06e80d70125026604c842513e9026600e8393232e035c4e3816f06ba433c5158e9b016e026451c83ab22ee199c50d82b705be282407880668133088400e83931d360e5c05c86610f721cfc93e809883db07bc0f685d1138d07be00e836d0c1e28aa0f6c691003903068be80c0829715cc9a6814a8023004403f414b8106035c0f6814b007622fa0f6c08300d215cc2c685b30cc2035c8be83e903de030435d89f503da27da0f7c0d707d201a433087450d7628e451d81ed8046379a034d17d00d107a60f4801d03da07bc17388ed010107b60f4801d03da07be488874526b507b68ab81e98f7e00743ae907a839f073c00e41e5a1b6007209dc8090275078e09681b883c30f0c00e41df88ba01142708a96839302bc949814480970724025811b1c41075e0eb806683bb021467341d9890a4cd20ebc6510029075639585ad10c9074e0e9811b020a33f20e9cd0b0242390207ac0f519fa041c67a40f5810a0484710404b839238ba017c0f5009600ba0c4c189137619540fc41d183a238b40978cf883a3039c0428d088193467406441cf8e8a08aa0e6c6df1db9072e3629246839304c40838e40815302a400e41c78ae23052085c9b7003a1cfc08541c58b164d0a0e0c50309f213d46bf41bd9a1a04c467c41b7836e34c40988d36836f041c08d8d32836b16347b590051e3906ce00e82610b16408477441af896e00720d0cba30039067e2db801c8337162c76b403f80760f6c0a585c3007d06660d589e083271ae439680da8293187427b814880f701ec02a418f994243840f6418d896e0fac216418b86be45320c1c653054a1cd40c7409d871202720c0c05102661a7a0bfc50d084202f20bac84f269905c69a684b711e905962c59043083a05342844095812a27820acc13300cd050e27c8d148283050408681071c55050671180e71c75035629f80d4827f095400e413b87f618e209cc3fb037902162088084826718dc0424131881e0212097c415010904b628e80848257145404241218812021208dc4070109045e2028084821b100c042410987fe0212083c3fd0109041620b80848207104c04240ff8e76040a048c107012103ee58c837481e717e4101404f808a0f6c1ee84db009e01d439580ef98720072076c5f912e903a60658f6881cf102c04240dd8c4a007206cce51001902fe5b386ee8157148c04240959392069c51d407193a2069c5214021817e02144ed89e906e61cec064899f03de095400a894b10761d6c03881b90a2a2784351802113ad01c64a588370fa61944064899f010a1cec4dc834f012a278415680710a6623744ea409580ea15bc25f8681004a3d2406384410385) (ReplayFast.packedGroup 6 0x37f40628d4c80a700ec03f842b0149011e09e811f02a612fc47b88f903d2025c03f403b827a00ec0a988f7208500ee01d80470c0e014c04740479046367c09e8823077a13c40a780470bd602f403b8427033a0594009814d1bf623b40b081371bfe20943478e011a9a36f43088092817b0ef44118047007601fc03081fb1b79024e269813b027100460f8802911d10026004801080e3046c6f740458246070a011c4d3059a2cf2009c14b02a6004c022814d027a008c02a81610a12018c0528fa480a301c44f44023833e1ba405e801302c2052c0698153008a442c5eb4013833e004c375815302da052c0698093031a078c0a99187012a052c069800f014a01440118df08027004c0b681670296034c0a98093027a0534255819f05ce039c01c86f30a0a2f9a073c13d0dd217ec283401382da052c069813d033e053400986e90a0e108c5eb401382a6052c06992e1031a05b48c381670126078c00980950de63ee40a084d3099e355c6ac81171ab5004e0b681670296034c0a98093085a14143798013231d01160228ed2805317dc01486f0803f38bc0738e44803b007c00e41ed84260072034c069003907560ea801c82cb059400e41eba1ee00720b8c171003905d60ba801c82ff05fc00e403f807e00720f4d0190039066e0cd801c836b06d400e41e78b7600720e3c1c700390796809801c814f029c00e4019803200720f1cf410039010e021801c82b7056c00e40f781ee00720e7ce93003902f605e801c8397257c00e408b81160072047c08f003905360a6801c8187030c00e41c592ce00720dfc951003906b61e0801c83531d3c00e419d8f8e00720cbc80f0039064e307801c831f179400e402d805a00720c6cf530039061e8b3801c830742ac00e417da28a00720bdd0a5003905de899801c82e7435c00e416f9c9a00720abce8d0039054e7ba801c82973bdc00e41479cea007209ec58b0039049e2c6801c823f15bc00e41158b220072089c4b5003903fe39f801c81e71d1400e40f18b660072075c5b1003903962d6801c81c316ac00e40d58ae60072069c571003901ee00e843b0b1a15c41e8846a80d700742a785410a920d142a9806a80df11fc7c54001803a15cc1b480011c9d01ae2d9934d03a9004e2fa85fd0de5000600e80e1002601a40358f570ae60da40dc8001042a05cc03d81490c5a07cc1808c6709ee3022035ce51003a01a4006800100c201ac06a4013803a0da42b98e4f003a00040348013000e01bc035811307c9004e00e894f0002004c26380d301ca07cc36f801d0b16142a072c01d0b1618b4317851081bf035400640d98a0a00aa052c18d003901ee9a6882680b7208403d4001803a0da42b98e4f003a029406c858b0002016c03480e10ae6037c7bc8ec71e9e434c46680e50dd24d340af8ce50236338a072c01d08a2036206fc0a50002035206cce51003a038402d8069028e000400680d9003a01a400680e100b6047c0dc40d982be331a056c0ad02a63322056c15d02ae34fa052c01d00d2036202bc7610039000600e805b014a1634034836901c215cc0418fcb23ce1c0425b805d00c61cac7b59241029600340dc8149023e000402b40a5803a16340348369042a03840b9808324ce3f2c8f384b700ba018c24c92410936154c0dc8281068e1ab40a4407b8a1a078a02dc01d06d215cc02d8e4e80db0144007402b886200aa02dc01d014a007487b801d00d2037c7a78173042a0e241b482c101c201b493b805b09b63e442fc81c51eae01941dc829080b7007437486eb101a132c069806901c2201c15f8e51001a057c02d406d803a2034395838900d20da410a80e10ae605cc036830d0de60cfc27184dd00f616ac425855709020a42036c38905820c0c0568f89068e07ac03683cb00e9037e00e80691ca2003406a801d1f5606e418886e900d204b406f904d096e01ea06fc01d1f5606e4034836923ce018c0bb40dba69a0072052c0a50eed016e6658cd119c633ac02d8ce081ab057c0f3409d9042001c807409782c2498a049c5ff0c7500ce1b2809d00661bf41dd405180a2019a048cf951f460fdc7d2846c80b304140428e30808f37f40798dee802b00743c18014803f257c3a286c50da2072c30686f70dba2064407863e802b005400f8047142a28b4033801d0e8a003c7ee801d0ca21de441489ef105e0d841548e5509da47ec5018a3502c62762023c01f00ce00743a2860f01264acc8c886bb008e016451280eb14c101660bd80b302fa1cb46954047803a1d1495986bb003e024c8c886b30c1e019c00780db0e5a385a00fc1cf003a022c03380150e8a003c4ec835d003a45dc8a88a35070625845014015803a1d1408a8059002a298400f89e100ce00743a2800f008e0d7c1d2838306ba2584505404780b228741aa801f13c200545308067003a1d14007817b12c2194450590b9012627dc0599191008d007e02c8015003a1d140bd800f184a257c0458a610352019c3968c65105e3954601801e80b300743a280910116016404b800c80b30074048808b002a1d1402c401f837216dc2458489003d0166033817b0996053c08880e5001e15ac0d4865100b228943968d5f11d63ae47b08a010cda3582048c01d0e8a024400685bb01550246048835f002a0bb400e874502f63d4c8b3809303d20cd41c186c30d7e))) (q (q (ReplayFast.packedGroup 6 0x4740034063a4ce087a030cee9024a1bda026c0f3038d002607f86d5266a0022012c01f0d760012004c009004a020a004c00900e2074402680611c8e04bc6864061820a040c684404d836603bc04e403f802602a2004c00702aa044c0464007809a361c089804d1b0e06bc0038d8b009a361c6088c130262046c0828d7d1b0600fc6644007809a361c030842b183635f409381071b06001c0048fec80c301346c381af199230446098085024235f46c18ee9013a047c48d404d8946067a003c0831822304c6648085020a35f46c58007015a013202ec0130105014e009851b00cd01461af838105721b7c94681cd017e1a4a025c72d058d00e60b08024806f05ac012c03700f2009401c842b085240dc37481e302fe06e40e08053027e003c226807300ed00e609f8038808b06bc0b7403b8026014402e80668073009401d86c901fe00e43958013008a06e406b806700a21614025805d83ae008403789c28097003c89484a9108101160ba8036807700dc0b380790072004c0bf86f30372035c83f8149084200ec09f804503b60ac40eb895b1f7e4b8426a816e808b204c75680b520c6191a01dc087006f00dc0318fac806f009401b86e90a1a05240dc403782ce04fc012801f0e5601d401b80450f7e00ec030803512b5011609f8025003e00d4025403b824e0f6402283da807304fc7f5811508b60ca401c80d500d232a201cd203022a2ff465080130562059c7f5808908b6002c277803b08de06e40128fed0dd20522012c05d05b2067c0d78127002600e40dc81eb02f6009202ec05d02e6067c0b3808f0026059c0cf82b1007206e478d84870292033c03f408f835e3e948e9806323c101767f5805d2406328400982b1033e059c7d2842b00ff1bdc83f81da807300240c183e10e39004e07980130372035c093813f03ce05ec00a812b1391004e00980c101e600a47c7801301e6060c29e80c103e240e2009c0c1002600241f080f3030614f499b8161026a023c37b86a500fe400401c809106c2061c19980f905c24b12048c013027e023c079800907c2060c29e9337026a01fc01c8fa30cc2062c35d8098811f00241f0813d023e12fc0be8fd9117a0584479401382d605b409f80130182024c77780d8802705ac09a808f027a047c25f801308e1023e2a0806b0295021e08f80da8103198435d8d1e804f03dc01b8027224a3faa03dc0d301e101de03b84f5028501de68b84f71a4901ce79881b4809f274436689c080831944002c04f0242013c0028041025e38e2027c005008233f40868d04809b044c0064041800a074c07a811301da0202003c1df01d900160ee8c7102b2001c026800501a6049c089843b034207b402080ef0e5602442fc8621152e23ec0278f490df617cc24e9335037201ec333824b02a205a437480670152042c18889570d3203ec2c2881b0e3100160ac8005009b32ac64785f905ed0016003815918e2023c23f809500ee01341fa815b000a3ba403981d901ca1bb2026c7bf104e0274144400598e201dc3df848908fe056c0438eef1dd234a46ae8dad1a72392c6c480cd02ba06ec02682cd0009025604781591c5e188404a800d02d6121c7198c7103b24cd47dc80d501ca037470a8e370e22065400a89d0812b057c003408f811e001c0978e28811f001c0ac8c71011e02540ad8ee90121023e0038159011e025604e8090811f14fc003815918e2023c048c12f1c89023e77480ed018d001e0ac8c7119ea342c5d985f9011e0f5c1ed811f000e20847a4847f0295023e2fc8bb318e2049c089843b034201041ee819b0fea127203bc125024e11fc26c4073822611fc7dc815b1dde01ca038c0711a0204346844071825e048471f405980b206f2037c3c5180901b604f81a50311017e0658f0480a7014c27a84f71af5014e0d18d76804b04ac04a401f804a014c4598bd700ce04cc00f8dfc80a7009447583e101fa002404140258102428c0128bd700a9009607280e10102428c395807500a60094244805e804b020485188eb0c96009401585f11021017e5eb802a80a705ac06f4047825a0032012c02503b100ee1948100806b019c328800e80470a7c4ea401f803e041c6f9401f87c20424038401382f2096a004c03b0012004c00f81308027002401d8013003f18cc052401380a600d4061803b002607940368df08013014c01a80c30076004c0f28009003e389c052806c803f014c01a80c30076004c0f2819f03c6011c00f84231f4a002c0c686eb00da356471584d30129007e09e8053006a067c0a6801e801304f402980350076067c0a68009014a108c00fc6e90a0d00260298035018600ec00981e500fe3e9401c8009003e381c225800e8013078c061801303ca0024944819f008e1bac173806d1b42353c705802f0045014e01d8047027a017c95d806300ee143499b91990a7a03c402988b7036e360470f819113c2133c3728e4280a704c46f740358076011c278814f00a601e401a8039006e02448c3816700de025c04780c51b3901be6a68d4b0a0a01bc0988d50811f13c404b8633011e3ab406281fb1b75025e04b850503e237f204bc0971bde01bc6f9409782ae025c03780a709a203cc04a406f89fe01ba04bc15709a20254049c0f30de901be09e862100de04fc3c0863f00520754079832f0136314c159408f9bde) (ReplayFast.packedGroup 5 0x1cac00081e3138604fc0078067000a1d8c4178e55028e28ec2c291b5180603445028a27142e00cc15c803701663d64094910d00360c1c09540058002000c52180030002012451d80dd037203fc0184001827e000400680050016019c09f800f129620bc72a873b00020034002920303723ae40048013146a46d45014013827e001475c81b900ce003c4a5883b0eb620bc72a873b06a2300c509829f1e19002605c8005827e00040068011000a002406e80ff0372012401889c8801300144e88067027e003c4a5882f1caa26e42c4873b06e23014000800d0ca21dec41b875706a215a4305866702c626f4004804f037206fc033813f001e252c41b87570e76194415381808013301436480670b120dc409f800f0712461401b82ff21360a9c0c080b7008900161cb8067034e00840d380ff01ba064c033813f001e1cec000800d006e05dc0e784a30352275430a84610cce079c00491e0800306c40028001035626e2000c01306a2019c39d813f001e252c41d875b000a066408f839700ce06ac0bb8c27000e1a141cd89d30002008a002c067027e003c3288013029e00540d889c901aa001200ac14f002a06c400c804913a1006608f813f001e019c3288005800a078200ac067027e003c4a5883b0eb61cec1a88651029e0dcc0d8839b053e0a14093811f02f604fc0024013836204fc007806700260d4439d894b105e20ec72a875b035626e400a89c106da0e6c14f8284802b019c0c980c913a206e48da82848027035406d80aa800b036c00f802700090046009801903d604fc06a80db004a00e443c8156800f001c1bf83711485001e4ed837313d1000e09380f302f60304093803f000e03cc0d68013002a0074088810f01163b1c008800300b5007601f805d0f750056009801d010603cc030805900aa00ac9668014803b049c079807a800f03cc00386df012600a437880c100a218fc310818f0ab5001e07980ef000e049c016801d007e03cc0d68013016602bc85c80a30fee02ec3b3400781e64acc0034015824e03cc0d6801500cd001e093802d003a00fc0c980f3035a1984003806d1a3d001e07181b9000e012c033402d824e0e040c980f3035a004c7f8804d0396022c1d2803d00860d8431a80810cc2019c23280350096357a00ec01d01e603bc0d7819700be00b403180691f7a00ba031c01300c5017e07980ef002601940a292cf217200740d781970cc2018c017c12701e606b400981c9019601a41ef802f001d0076009805f007e00743dd4069870203cc01486f70126180c181802b00aa06bc8b1401d824e004c06580f3035a03a400e8ef4802b005439689d0800f)) (q (ReplayFast.packedGroup 3 0x3ae44ed400780220014000813f001e019c004800b0b0a005c4e180070ca21d8c1ae882f106e23740d7877b1caa1d5c50287170e32300c75c86c90cce289c4ed8389230a00dc17f909b016e06041498ebd00a5001e002870f00020de41558006802300143878194801706e400280010016276c2c4813f001e00444e1856b001206bc387800700d6019c0c286510ec60d74417860b00761dec33386c9014200dc08c8805016e004c37a80290c7d004e0d780e5003e31c43a44009824e0014000813f001e019c0cf80eb03c615a439589c30ca21d8c1ae882f0ef600240dc8037001604644ed860b091e2012004c127033e) (q (ReplayFast.packedGroup 2 0x4fc003800d001628ec0558127001206e400880050002036c0d781c502e20fac0ba853d033e199c05b850702321ba405884330d5e276a005c127001206e409f8007001e019c08f817d01b6007c03e80408013000400489c300ae04fc0038046801300142c2813f000e0034000800f00ce0d7446e8a05034a) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30665 : (runProg 6 (evenMask 217) (s30665,get4 s30665 0) p30665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h20 h28 h44 h62 h72 h80 h84 h92 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z999 20),(R (R Z4813 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1822,Z6202,Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R (R Z7702 u28 28) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4015 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1183,Z4923,Z1183,Z1183⟩,⟨(R u103 Z2006 103),(R (R Z6532 u28 28) u92 92),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2841⟩,⟨⟨Z500,Z4251,Z500,Z500⟩,⟨Z1401,(R Z5439 u120 120),Z1401,Z1401⟩,⟨Z2231,Z6855,Z2231,Z2231⟩,(R u62 Z3175 62)⟩,⟨⟨Z714,Z4651,Z714,Z714⟩,⟨(R u93 Z1580 93),(R Z5779 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z7364,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R (R Z4833 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1851,Z6366,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z7736,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z282,(R (R Z4047 u8 8) u72 72),Z282,Z282⟩,⟨(R u20 Z1212 20),Z5022,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2029 103),Z6590,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2893⟩,⟨⟨Z525,(R Z4356 u120 120),Z525,Z525⟩,⟨(R u29 Z1474 29),(R Z5547 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2255 44),(R (R Z6989 u28 28) u92 92),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3258⟩,⟨⟨(R Z774 u80 80),(R (R Z4736 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5984,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R Z7514 u28 28) u92 92),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6432,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z7782,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4106 u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1293 93),Z5106,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z6758,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z2986 124)⟩,⟨⟨Z557,Z4450,Z557,Z557⟩,⟨(R u93 Z1496 93),Z5632,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z7212,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4756 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,Z6052,Z1733,Z1733⟩,⟨(R u49 Z2505 49),(R (R Z7583 u28 28) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3992 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1152,(R (R Z4888 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1956,(R (R Z6494 u28 28) u92 92),Z1956,Z1956⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z465,Z4195,Z465,Z465⟩,⟨(R Z1354 u92 92),Z5221,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2180,(R (R Z6829 u28 28) u92 92),Z2180,Z2180⟩,Z3044⟩,⟨⟨Z593,Z4536,Z593,Z593⟩,⟨(R u93 Z1528 93),Z5716,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),Z7289,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3359⟩,⟨⟨(R u20 Z941 20),(R (R Z4777 u8 8) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1765,Z6098,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R (R Z7642 u28 28) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1008 20),(R (R Z4817 u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1827 44),(R (R Z6252 u28 28) u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2574,(R (R Z7707 u28 28) u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4024 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z4968,Z1196,Z1196⟩,⟨(R u103 Z2010 103),Z6546,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2846⟩,⟨⟨Z504,Z4322,Z504,Z504⟩,⟨Z1406,Z5474,Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z6862,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R Z720 u80 80),(R Z4678 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5803 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z7383,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z4839 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1860,Z6384,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z7743,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z4062,Z292,Z292⟩,⟨Z1229,(R Z5038 u120 120),Z1229,Z1229⟩,⟨Z2044,Z6654,Z2044,Z2044⟩,(R u113 Z2928 113)⟩,⟨⟨Z541,Z4374,Z541,Z541⟩,⟨(R u93 Z1484 93),Z5591,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2264 44),Z7022,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3263⟩,⟨⟨(R u16 Z781 16),(R (R Z4740 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5992,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u44 (R u16 Z2454 16) 44),(R (R Z7519 u28 28) u92 92),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3596⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,⟨Z1135,(R (R Z4862 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1934,(R (R Z6452 u28 28) u92 92),Z1934,Z1934⟩,⟨Z2731,Z7808,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z346 103),Z4130,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1316,Z5120,Z1316,Z1316⟩,⟨Z2133,Z6778,Z2133,Z2133⟩,Z2999⟩,⟨⟨Z562,Z4467,Z562,Z562⟩,⟨Z1500,(R Z5639 u120 120),Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z7233,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3317⟩,⟨⟨Z883,(R (R Z4761 u8 8) u72 72),Z883,Z883⟩,⟨Z1749,(R (R Z6060 u28 28) u92 92),Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z7602,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3999 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1160,Z1160⟩,⟨Z1966,(R (R Z6502 u28 28) u92 92),Z1966,Z1966⟩,Z2789⟩,⟨⟨Z476,Z4207,Z476,Z476⟩,⟨Z1358,Z5234,Z1358,Z1358⟩,⟨(R Z2185 u108 108),(R (R Z6836 u28 28) u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4555,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1534 93),(R Z5734 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7328,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3385⟩,⟨⟨Z979,(R (R Z4783 u8 8) u72 72),Z979,Z979⟩,⟨Z1789,(R (R Z6126 u28 28) u92 92),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z7662,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1833 44),Z6290,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2579 49),(R (R Z7722 u28 28) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4029 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,Z4982,Z1200,Z1200⟩,⟨(R u103 Z2020 103),Z6554,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2854⟩,⟨⟨Z508,Z4334,Z508,Z508⟩,⟨(R Z1410 u92 92),(R Z5490 u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2241,Z6878,Z2241,Z2241⟩,Z3216⟩,⟨⟨(R u16 Z729 16),(R Z4694 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1594 93),(R Z5849 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),Z7496,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1117,(R (R Z4844 u8 8) u72 72),Z1117,Z1117⟩,⟨(R Z1868 u108 108),(R (R Z6408 u28 28) u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2626,Z7758,Z2626,Z2626⟩⟩,⟨⟨(R Z296 u72 72),Z4075,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5053 u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6680,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2942⟩,⟨⟨Z545,Z4398,Z545,Z545⟩,⟨(R u93 Z1488 93),Z5599,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),Z7128,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u62 Z3268 62)⟩,⟨⟨(R u16 Z789 16),(R (R Z4745 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6010,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7558,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3978 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R (R Z4869 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1943,Z6462,Z1943,Z1943⟩,(R u62 Z2748 62)⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1329 u28 28),Z5158,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2151 44),(R (R Z6807 u28 28) u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3028 124)⟩,⟨⟨Z567,Z4494,Z567,Z567⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5653,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2324 109),(R (R Z7242 u28 28) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3327⟩,⟨⟨Z908,(R (R Z4767 u8 8) u72 72),Z908,Z908⟩,⟨Z1755,Z6070,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z7627,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3671⟩⟩,⟨⟨⟨Z141,(R (R Z4004 u8 8) u72 72),Z141,Z141⟩,⟨Z1171,Z4907,Z1171,Z1171⟩,⟨Z1970,(R (R Z6514 u28 28) u92 92),Z1970,Z1970⟩,(R u103 Z2827 103)⟩,⟨⟨Z488,Z4215,Z488,Z488⟩,⟨Z1380,(R Z5281 u120 120),Z1380,Z1380⟩,⟨Z2189,Z6840,Z2189,Z2189⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4576 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5746,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),(R (R Z7348 u28 28) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3452⟩,⟨⟨(R Z985 u84 84),(R (R Z4802 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,Z6156,Z1799,Z1799⟩,⟨(R u49 Z2530 49),(R (R Z7689 u28 28) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z6356,Z1845,Z1845⟩,⟨(R u49 Z2589 49),(R (R Z7727 u28 28) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1205,(R Z5008 u120 120),Z1205,Z1205⟩,⟨(R u103 Z2025 103),Z6578,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2862⟩,⟨⟨Z512,Z4347,Z512,Z512⟩,⟨(R u29 Z1469 29),Z5531,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2247 44),Z6977,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R Z3235 u61 61)⟩,⟨⟨Z767,(R Z4718 u120 120),Z767,Z767⟩,⟨(R u16 Z1626 16),Z5974,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7509,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R (R Z4850 u8 8) u72 72),Z1121,Z1121⟩,⟨(R Z1894 u39 39),Z6418,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2649 u60 60),Z7771,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4087,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),Z5072,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z6750,Z2067,Z2067⟩,(R u62 Z2965 62)⟩,⟨⟨Z550,Z4422,Z550,Z550⟩,⟨(R u93 Z1492 93),Z5610,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7158,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u62 Z3278 62)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4751 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6034,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7577,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3983 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,(R (R Z4875 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1949,Z6476,Z1949,Z1949⟩,Z2757⟩,⟨⟨(R u65 Z446 65),Z4172,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z5208,Z1343,Z1343⟩,⟨Z2170,Z6819,Z2170,Z2170⟩,(R u124 Z3032 124)⟩,⟨⟨(R u16 Z576 16),Z4519,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1508 29),Z5666,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z7249,Z2329,Z2329⟩,Z3337⟩,⟨⟨(R Z931 u84 84),(R (R Z4772 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1760,Z6084,Z1760,Z1760⟩,⟨(R u113 Z2517 113),(R (R Z7637 u28 28) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3691⟩⟩,⟨⟨⟨Z182,(R (R Z4010 u8 8) u72 72),Z182,Z182⟩,⟨Z1177,Z4911,Z1177,Z1177⟩,⟨Z1974,(R (R Z6522 u28 28) u92 92),Z1974,Z1974⟩,Z2831⟩,⟨⟨Z496,Z4234,Z496,Z496⟩,⟨(R Z1384 u28 28),Z5434,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u44 Z2199 44),Z6847,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4599,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5770 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z7357,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3458⟩,⟨⟨(R u20 Z992 20),(R (R Z4807 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1815,(R (R Z6192 u28 28) u92 92),Z1815,Z1815⟩,⟨(R u113 Z2551 113),(R (R Z7696 u28 28) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1001 20),(R (R Z4814 u8 8) u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u44 Z1823 44),Z6210,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2556 113),(R (R Z7703 u28 28) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4016 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1184,Z4924,Z1184,Z1184⟩,⟨(R u103 Z2007 103),Z6534,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2842⟩,⟨⟨Z501,Z4314,Z501,Z501⟩,⟨Z1402,Z5464,Z1402,Z1402⟩,⟨Z2232,Z6857,Z2232,Z2232⟩,(R u62 Z3176 62)⟩,⟨⟨Z715,(R Z4658 u120 120),Z715,Z715⟩,⟨(R u93 Z1581 93),Z5782,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z7369,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1096,Z1096⟩,⟨Z1854,Z6368,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z7738,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,(R (R Z4048 u8 8) u72 72),Z283,Z283⟩,⟨(R u20 Z1214 20),(R Z5025 u120 120),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2030,Z6592,Z2030,Z2030⟩,(R u49 Z2895 49)⟩,⟨⟨Z531,Z4366,Z531,Z531⟩,⟨(R u29 Z1475 29),Z5571,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2257 44),(R (R Z6991 u28 28) u92 92),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3259⟩,⟨⟨Z776,(R (R Z4737 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1654 u92 92),(R (R Z5986 u28 28) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u16 Z2445 16),(R (R Z7516 u28 28) u92 92),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1132,(R (R Z4858 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1924,Z6434,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z7784,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,(R Z4107 u120 120),Z343,Z343⟩,⟨Z1304,(R Z5111 u120 120),Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6761,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z2987 124)⟩,⟨⟨Z559,(R Z4454 u120 120),Z559,Z559⟩,⟨(R u93 Z1497 93),Z5633,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),(R (R Z7216 u28 28) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3300⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4757 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z6054,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R Z7585 u28 28) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3994 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R (R Z4889 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1957,(R (R Z6496 u28 28) u92 92),Z1957,Z1957⟩,(R Z2785 u126 126)⟩,⟨⟨Z471,Z4198,Z471,Z471⟩,⟨(R Z1355 u92 92),Z5223,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2182,(R (R Z6830 u28 28) u92 92),Z2182,Z2182⟩,Z3051⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4538 u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1529 93),Z5718,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),(R (R Z7309 u28 28) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3373⟩,⟨⟨(R u20 Z942 20),(R (R Z4778 u8 8) u72 72),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1786 u39 39),Z6114,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z7643,Z2522,Z2522⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R (R Z4819 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u44 Z1829 44),Z6254,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2575,(R (R Z7709 u28 28) u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4025 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,Z4970,Z1197,Z1197⟩,⟨(R u103 Z2013 103),Z6548,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2850⟩,⟨⟨Z505,Z4327,Z505,Z505⟩,⟨(R Z1407 u92 92),Z5475,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2238 u108 108),Z6869,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R Z721 u80 80),(R Z4679 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5807 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z7387,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,(R (R Z4840 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1863,Z6402,Z1863,Z1863⟩,⟨(R u113 Z2615 113),Z7745,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z4063,Z293,Z293⟩,⟨(R (R Z1248 u72 72) u84 84),Z5041,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2047,Z6656,Z2047,Z2047⟩,(R u113 Z2933 113)⟩,⟨⟨Z542,Z4378,Z542,Z542⟩,⟨(R u93 Z1485 93),Z5592,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u44 Z2266 44) u60 60),Z7030,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3264⟩,⟨⟨(R u16 Z783 16),(R (R Z4741 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5996,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨Z2469,(R (R Z7521 u28 28) u92 92),Z2469,Z2469⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R (R Z3974 u8 8) u72 72),Z88,Z88⟩,⟨Z1136,(R (R Z4863 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1936,Z6454,Z1936,Z1936⟩,⟨Z2734,Z7834,Z2734,Z2734⟩⟩,⟨⟨(R Z347 u72 72),Z4132,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1317,Z5148,Z1317,Z1317⟩,⟨Z2136,(R (R Z6795 u28 28) u92 92),Z2136,Z2136⟩,Z3012⟩,⟨⟨Z563,Z4471,Z563,Z563⟩,⟨(R u29 Z1501 29),(R Z5643 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),(R (R Z7238 u28 28) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3318⟩,⟨⟨(R u20 Z894 20),(R (R Z4762 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1752,Z6062,Z1752,Z1752⟩,⟨(R u113 Z2510 113),Z7609,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4000 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4897 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1967,(R (R Z6504 u28 28) u92 92),Z1967,Z1967⟩,Z2792⟩,⟨⟨Z478,Z4210,Z478,Z478⟩,⟨(R Z1359 u92 92),Z5251,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2186 u108 108),(R (R Z6837 u28 28) u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4565,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R (R Z7344 u28 28) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3417⟩,⟨⟨Z980,(R (R Z4799 u8 8) u72 72),Z980,Z980⟩,⟨(R u103 Z1796 103),Z6130,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2526 49),Z7678,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,(R (R Z4825 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u44 Z1835 44),Z6292,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2586 49),(R (R Z7724 u28 28) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z244,(R (R Z4030 u8 8) u72 72),Z244,Z244⟩,⟨Z1201,Z5003,Z1201,Z1201⟩,⟨(R u103 Z2021 103),Z6556,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2855⟩,⟨⟨Z509,Z4336,Z509,Z509⟩,⟨(R Z1411 u92 92),(R Z5499 u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2243 44),Z6912,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3232 u61 61)⟩,⟨⟨Z741,(R Z4696 u120 120),Z741,Z741⟩,⟨(R u93 Z1595 93),(R Z5865 u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7498,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1118,Z1118⟩,⟨(R Z1869 u108 108),Z6410,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2628,Z7759,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u72 72),Z4079,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5058,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u103 Z2057 103),Z6690,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2946⟩,⟨⟨Z546,Z4402,Z546,Z546⟩,⟨(R u93 Z1489 93),Z5601,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z7131,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3272⟩,⟨⟨(R u16 Z790 16),(R (R Z4746 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6012,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7560,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3979 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1143,(R (R Z4870 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1945,Z6470,Z1945,Z1945⟩,(R u62 Z2749 62)⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1330 u28 28),(R Z5161 u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2152 44),Z6813,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u44 Z569 44),(R Z4498 u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1505 29),Z5654,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),(R (R Z7243 u28 28) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩,⟨⟨Z926,(R (R Z4769 u8 8) u72 72),Z926,Z926⟩,⟨Z1756,Z6078,Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z7629,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4006 u8 8) u72 72),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1172,Z4908,Z1172,Z1172⟩,⟨Z1971,(R (R Z6516 u28 28) u92 92),Z1971,Z1971⟩,Z2828⟩,⟨⟨Z489,Z4219,Z489,Z489⟩,⟨(R Z1381 u28 28),Z5297,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 Z2196 44),Z6842,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4587,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z5754,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),(R (R Z7351 u28 28) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3454⟩,⟨⟨(R Z986 u84 84),(R (R Z4803 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1800,Z6178,Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R (R Z7691 u28 28) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R (R Z6358 u28 28) u92 92),Z1847,Z1847⟩,⟨(R u49 Z2591 49),(R (R Z7729 u28 28) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4035 u8 8) u72 72) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u20 Z1206 20),Z5011,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2026 103),Z6580,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2864⟩,⟨⟨Z518,Z4350,Z518,Z518⟩,⟨(R u29 Z1470 29),Z5533,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2249 44),(R (R Z6982 u28 28) u92 92),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z771 u80 80),(R Z4720 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1628 u28 28),Z5978,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7511,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,(R (R Z4852 u8 8) u72 72),Z1122,Z1122⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6426,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2662 124),Z7773,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z326 u39 39),Z4094,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1286 93),Z5093,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6751,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R Z2970 u60 60)⟩,⟨⟨Z551,Z4427,Z551,Z551⟩,⟨(R u93 Z1493 93),(R Z5613 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z7183,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u62 Z3279 62)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4753 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6046,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z7578 u28 28) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3984 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1147,(R (R Z4883 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1950,Z6478,Z1950,Z1950⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u65 Z447 65),(R Z4175 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,Z5210,Z1350,Z1350⟩,⟨Z2171,Z6820,Z2171,Z2171⟩,(R u124 Z3033 124)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4527,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5668 u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2330 45),Z7251,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩,⟨⟨(R Z932 u84 84),(R (R Z4773 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1761,Z6086,Z1761,Z1761⟩,⟨(R u113 Z2518 113),(R (R Z7638 u28 28) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4011 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1179,Z4912,Z1179,Z1179⟩,⟨Z1975,(R (R Z6524 u28 28) u92 92),Z1975,Z1975⟩,(R u103 Z2832 103)⟩,⟨⟨Z497,Z4236,Z497,Z497⟩,⟨(R Z1385 u28 28),Z5436,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2215,Z6850,Z2215,Z2215⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z671,(R Z4606 u120 120),Z671,Z671⟩,⟨(R u29 Z1567 29),Z5773,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2381 u126 126),Z7360,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3460⟩,⟨⟨(R u20 Z993 20),(R (R Z4808 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1818,Z6193,Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R (R Z7697 u28 28) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1002 20),(R (R Z4815 u8 8) u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1824,Z6218,Z1824,Z1824⟩,⟨(R u113 Z2557 113),(R (R Z7704 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4022 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1193,(R Z4933 u120 120),Z1193,Z1193⟩,⟨(R u103 Z2008 103),Z6536,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2843⟩,⟨⟨Z502,Z4316,Z502,Z502⟩,⟨Z1403,(R Z5469 u120 120),Z1403,Z1403⟩,⟨Z2235,Z6858,Z2235,Z2235⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R Z718 u80 80),(R Z4659 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5785 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z7375,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z1102,(R (R Z4837 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1856,Z6378,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z7739,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z4050,Z290,Z290⟩,⟨Z1216,Z5028,Z1216,Z1216⟩,⟨Z2041,Z6606,Z2041,Z2041⟩,(R u113 Z2921 113)⟩,⟨⟨Z536,Z4367,Z536,Z536⟩,⟨(R u29 Z1477 29),(R Z5583 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2260 44),Z7007,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3260⟩,⟨⟨(R u16 Z778 16),(R (R Z4738 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5988 u28 28) u92 92),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u44 Z2452 44),(R (R Z7517 u28 28) u92 92),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1133,(R (R Z4859 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1930,Z6436,Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z7803,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4119,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1307,Z5114,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6763,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z2988 124)⟩,⟨⟨Z560,(R Z4455 u120 120),Z560,Z560⟩,⟨(R u93 Z1498 93),(R Z5634 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z7224,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4758 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z6056,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R (R Z7587 u28 28) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3996 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1155,Z1155⟩,⟨Z1962,(R (R Z6498 u28 28) u92 92),Z1962,Z1962⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z472,Z4199,Z472,Z472⟩,⟨(R Z1356 u92 92),Z5226,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2183 u108 108),(R (R Z6833 u28 28) u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4539 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R Z5721 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7321 u28 28) u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3375⟩,⟨⟨(R u20 Z943 20),(R (R Z4779 u8 8) u72 72),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1787 u39 39),Z6118,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z7644,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z6256,Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R (R Z7711 u28 28) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4027 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,Z4972,Z1198,Z1198⟩,⟨(R u103 Z2016 103),Z6550,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2851⟩,⟨⟨Z506,Z4332,Z506,Z506⟩,⟨(R Z1408 u92 92),Z5476,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2239 u108 108),Z6873,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z722,Z4691,Z722,Z722⟩,⟨(R u93 Z1592 93),(R Z5813 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7489,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R (R Z4842 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1865 u108 108),Z6404,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2616 113),Z7747,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4070,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5043 u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6660,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z543,Z4384,Z543,Z543⟩,⟨(R u93 Z1486 93),Z5593,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z7057 u28 28) u92 92),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,(R u62 Z3266 62)⟩,⟨⟨(R u16 Z784 16),(R (R Z4742 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6006,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,Z7552,Z2475,Z2475⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3975 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1137,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1137,Z1137⟩,⟨Z1937,Z6456,Z1937,Z1937⟩,(R u62 Z2736 62)⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z5150,Z1327,Z1327⟩,⟨(R u44 Z2139 44),Z6801,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3018⟩,⟨⟨Z564,Z4475,Z564,Z564⟩,⟨(R u29 Z1502 29),Z5646,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R (R Z7239 u28 28) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3323⟩,⟨⟨(R u20 Z897 20),(R (R Z4763 u8 8) u72 72),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1753,Z6066,Z1753,Z1753⟩,⟨(R u113 Z2511 113),Z7618,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4002 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1169,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1169,Z1169⟩,⟨Z1968,(R (R Z6510 u28 28) u92 92),Z1968,Z1968⟩,Z2796⟩,⟨⟨Z483,Z4211,Z483,Z483⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨Z2187,(R (R Z6838 u28 28) u92 92),Z2187,Z2187⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4567,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1554 29),(R Z5739 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7345 u28 28) u92 92),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3427⟩,⟨⟨(R Z983 u84 84),(R (R Z4800 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1797 103),Z6146,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2527 49),Z7681,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1836 44),Z6350,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2587 49),(R (R Z7725 u28 28) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,(R (R Z4031 u8 8) u72 72),Z247,Z247⟩,⟨(R u20 Z1202 20),Z5005,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2022 103),Z6562,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2856⟩,⟨⟨Z510,Z4343,Z510,Z510⟩,⟨Z1412,Z5521,Z1412,Z1412⟩,⟨(R u44 Z2244 44),Z6923,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R Z3233 u61 61)⟩,⟨⟨Z742,Z4706,Z742,Z742⟩,⟨Z1604,Z5954,Z1604,Z1604⟩,⟨(R u109 Z2420 109),(R (R Z7501 u28 28) u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R (R Z4848 u8 8) u72 72),Z1119,Z1119⟩,⟨(R Z1870 u108 108),Z6412,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u20 Z2635 20),Z7760,(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨(R Z299 u72 72),Z4083,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1254,Z5059,Z1254,Z1254⟩,⟨(R u103 Z2058 103),Z6702,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u62 Z2953 62)⟩,⟨⟨Z547,(R Z4406 u120 120),Z547,Z547⟩,⟨(R u93 Z1490 93),Z5602,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),Z7132,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3273⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6014,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2485 u80 80),(R (R Z7567 u28 28) u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3980 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1144,(R (R Z4871 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1946,Z6472,Z1946,Z1946⟩,Z2750⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1332,Z5177,Z1332,Z1332⟩,⟨Z2156,Z6815,Z2156,Z2156⟩,(R u124 Z3030 124)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4510,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1506 29),Z5656,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R (R Z7247 u28 28) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3331⟩,⟨⟨Z927,(R (R Z4770 u8 8) u72 72),Z927,Z927⟩,⟨Z1758,Z6080,Z1758,Z1758⟩,⟨(R u113 Z2515 113),(R (R Z7633 u28 28) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3677⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4007 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1173,Z4909,Z1173,Z1173⟩,⟨Z1972,(R (R Z6518 u28 28) u92 92),Z1972,Z1972⟩,(R u103 Z2829 103)⟩,⟨⟨Z491,Z4227,Z491,Z491⟩,⟨(R Z1382 u28 28),(R Z5309 u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 Z2197 44),Z6843,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4588,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5757 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),(R (R Z7352 u28 28) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3455⟩,⟨⟨Z988,(R (R Z4804 u8 8) u72 72),Z988,Z988⟩,⟨(R u103 Z1808 103),Z6185,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),(R (R Z7692 u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R (R Z6360 u28 28) u92 92),Z1848,Z1848⟩,⟨(R u113 Z2602 113),(R (R Z7731 u28 28) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u20 Z1208 20),Z5014,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2027 103),Z6584,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2865⟩,⟨⟨Z519,(R Z4354 u120 120),Z519,Z519⟩,⟨(R u29 Z1471 29),(R Z5538 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2251 44),(R (R Z6984 u28 28) u92 92),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3242⟩,⟨⟨(R Z772 u80 80),(R (R Z4733 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1641,Z5980,Z1641,Z1641⟩,⟨(R u109 Z2424 109),(R (R Z7512 u28 28) u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R (R Z4853 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u109 Z1906 109),Z6428,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2668 124),Z7774,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z340,Z4095,Z340,Z340⟩,⟨(R u93 Z1287 93),(R Z5098 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z6752,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2975 124)⟩,⟨⟨Z555,Z4442,Z555,Z555⟩,⟨(R u93 Z1494 93),Z5618,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z7185,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u62 Z3280 62)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4754 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R (R Z7579 u28 28) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3990 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R (R Z4884 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1951,Z6480,Z1951,Z1951⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z455,Z4187,Z455,Z455⟩,⟨Z1352,Z5213,Z1352,Z1352⟩,⟨Z2172,Z6824,Z2172,Z2172⟩,(R u124 Z3034 124)⟩,⟨⟨(R u44 Z580 44),Z4531,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5671,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2331 45),Z7278,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨(R Z933 u84 84),(R (R Z4774 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1762,Z6088,Z1762,Z1762⟩,⟨(R u113 Z2519 113),(R (R Z7640 u28 28) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3707⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4012 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1180,(R Z4917 u120 120),Z1180,Z1180⟩,⟨Z1976,(R (R Z6528 u28 28) u92 92),Z1976,Z1976⟩,(R u103 Z2833 103)⟩,⟨⟨Z498,(R Z4238 u120 120),Z498,Z498⟩,⟨Z1386,Z5437,Z1386,Z1386⟩,⟨Z2229,Z6851,Z2229,Z2229⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z682 16),(R Z4608 u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1568 29),(R Z5775 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,Z7361,Z2382,Z2382⟩,Z3465⟩,⟨⟨(R u20 Z995 20),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u44 Z1820 44),Z6198,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2553 113),(R (R Z7699 u28 28) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1005 20),(R (R Z4816 u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1826 44),(R (R Z6250 u28 28) u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2558 113),(R (R Z7706 u28 28) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4023 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,Z4957,Z1195,Z1195⟩,⟨(R u103 Z2009 103),Z6538,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2844⟩,⟨⟨Z503,Z4318,Z503,Z503⟩,⟨Z1404,Z5472,Z1404,Z1404⟩,⟨(R Z2236 u108 108),Z6860,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R Z719 u80 80),Z4671,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1583 93),(R Z5798 u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z7376,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,(R (R Z4838 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1857,Z6382,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z7742,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z4055,Z291,Z291⟩,⟨(R u20 Z1219 20),Z5037,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2042,Z6610,Z2042,Z2042⟩,(R u113 Z2927 113)⟩,⟨⟨Z539,Z4370,Z539,Z539⟩,⟨(R (R u29 Z1483 29) u61 61),Z5588,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R u44 Z2263 44) u60 60),Z7015,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3261⟩,⟨⟨(R u16 Z780 16),(R (R Z4739 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1656 u80 80),Z5990,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R (R Z7518 u28 28) u92 92),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1134,(R (R Z4861 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1931,(R (R Z6450 u28 28) u92 92),Z1931,Z1931⟩,⟨(R u113 Z2714 113),Z7807,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4124,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1315,Z5117,Z1315,Z1315⟩,⟨(R u109 Z2122 109),(R (R Z6768 u28 28) u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z561,Z4466,Z561,Z561⟩,⟨(R u93 Z1499 93),Z5637,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z7230,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4759 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R (R Z6058 u28 28) u92 92),Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z7594,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3998 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,(R (R Z4893 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1963,(R (R Z6500 u28 28) u92 92),Z1963,Z1963⟩,Z2787⟩,⟨⟨Z475,Z4203,Z475,Z475⟩,⟨(R Z1357 u92 92),(R Z5231 u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2184 u108 108),(R (R Z6834 u28 28) u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4551,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1532 93),Z5732,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z7326,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3382⟩,⟨⟨(R u20 Z945 20),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R Z1788 u39 39),Z6122,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z7647,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1051 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1832 44),Z6282,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2578 49),(R (R Z7718 u28 28) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4028 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,Z4981,Z1199,Z1199⟩,⟨(R u103 Z2019 103),Z6552,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2852⟩,⟨⟨Z507,Z4333,Z507,Z507⟩,⟨(R Z1409 u92 92),Z5480,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2240 u108 108),Z6875,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3211⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨(R u93 Z1593 93),(R Z5839 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),(R (R Z7490 u28 28) u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,(R (R Z4843 u8 8) u72 72),Z1116,Z1116⟩,⟨(R Z1866 u108 108),(R (R Z6406 u28 28) u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2617 113),Z7754,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4071,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5046,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6676,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z544,Z4394,Z544,Z544⟩,⟨(R u93 Z1487 93),Z5598,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),(R (R Z7127 u28 28) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u62 Z3267 62)⟩,⟨⟨(R u16 Z787 16),(R (R Z4744 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6008,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u108 108),Z7553,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3976 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R (R Z4867 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1940,Z6460,Z1940,Z1940⟩,(R u62 Z2745 62)⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1328 u28 28),(R Z5153 u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2150 44),Z6803,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3026 124)⟩,⟨⟨Z565,Z4486,Z565,Z565⟩,⟨(R u29 Z1503 29),(R Z5649 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),(R (R Z7240 u28 28) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3324⟩,⟨⟨Z901,(R (R (R Z4764 u8 8) u72 72) u120 120),Z901,Z901⟩,⟨Z1754,Z6068,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z7624,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4003 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1170,Z4906,Z1170,Z1170⟩,⟨Z1969,(R (R Z6512 u28 28) u92 92),Z1969,Z1969⟩,(R Z2810 u39 39)⟩,⟨⟨Z486,Z4212,Z486,Z486⟩,⟨Z1375,Z5278,Z1375,Z1375⟩,⟨(R Z2188 u108 108),Z6839,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4575 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5743 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),(R (R Z7347 u28 28) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩,⟨⟨(R Z984 u84 84),(R (R Z4801 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1798 103),Z6154,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2528 49),(R (R Z7688 u28 28) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1838 44),Z6354,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2588 49),(R (R Z7726 u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,(R (R Z4032 u8 8) u72 72),Z267,Z267⟩,⟨Z1203,Z5006,Z1203,Z1203⟩,⟨(R u103 Z2024 103),Z6564,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2859⟩,⟨⟨Z511,Z4346,Z511,Z511⟩,⟨(R u29 Z1468 29),Z5525,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2246 44),Z6930,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3234 u61 61)⟩,⟨⟨Z750,Z4708,Z750,Z750⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z7507,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,(R (R Z4849 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨(R u20 Z2647 20),Z7762,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z300,Z4086,Z300,Z300⟩,⟨(R u29 Z1255 29),(R Z5069 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2061 103),Z6748,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u62 Z2964 62)⟩,⟨⟨Z548,Z4418,Z548,Z548⟩,⟨(R u93 Z1491 93),(R Z5604 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z7139,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3274⟩,⟨⟨(R u16 Z796 16),(R (R Z4750 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6020,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7575,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3982 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1145,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1145,Z1145⟩,⟨Z1947,Z6474,Z1947,Z1947⟩,(R u62 Z2754 62)⟩,⟨⟨(R u65 Z441 65),Z4163,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R Z5179 u120 120),Z1341,Z1341⟩,⟨Z2161,(R (R Z6818 u28 28) u92 92),Z2161,Z2161⟩,(R u124 Z3031 124)⟩,⟨⟨(R u44 Z574 44),Z4515,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5662,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2328 109),Z7248,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3335⟩,⟨⟨(R Z930 u84 84),(R (R Z4771 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1759,Z6082,Z1759,Z1759⟩,⟨(R u113 Z2516 113),(R (R Z7634 u28 28) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3689⟩⟩,⟨⟨⟨Z176,(R (R Z4008 u8 8) u72 72),Z176,Z176⟩,⟨Z1175,Z4910,Z1175,Z1175⟩,⟨Z1973,(R (R Z6520 u28 28) u92 92),Z1973,Z1973⟩,(R u103 Z2830 103)⟩,⟨⟨Z492,Z4231,Z492,Z492⟩,⟨(R Z1383 u28 28),Z5433,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2198 44),Z6845,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4595,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5760,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z7353,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3456⟩,⟨⟨(R u20 Z990 20),(R (R Z4806 u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1809 103),(R (R Z6190 u28 28) u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),(R (R Z7694 u28 28) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R (R Z4832 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1850,Z6362,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z7735,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,(R (R Z4046 u8 8) u72 72),Z281,Z281⟩,⟨Z1210,(R Z5017 u120 120),Z1210,Z1210⟩,⟨(R u103 Z2028 103),Z6588,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2866⟩,⟨⟨Z522,(R Z4355 u120 120),Z522,Z522⟩,⟨(R u29 Z1473 29),Z5541,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2253 44),(R (R Z6987 u28 28) u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3246⟩,⟨⟨(R Z773 u80 80),(R (R Z4734 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1647,Z5982,Z1647,Z1647⟩,⟨Z2435,(R (R Z7513 u28 28) u92 92),Z2435,Z2435⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R (R Z4854 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6430,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7775,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4099,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1292 93),Z5103,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R (R Z6753 u28 28) u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z2976 124)⟩,⟨⟨Z556,Z4447,Z556,Z556⟩,⟨(R u93 Z1495 93),(R Z5621 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z7187,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4755 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,Z6050,Z1723,Z1723⟩,⟨(R u49 Z2499 49),(R (R Z7582 u28 28) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3991 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1149,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1149,Z1149⟩,⟨Z1954,Z6488,Z1954,Z1954⟩,(R Z2783 u120 120)⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨Z1353,(R Z5218 u120 120),Z1353,Z1353⟩,⟨Z2179,Z6826,Z2179,Z2179⟩,(R u124 Z3035 124)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4534,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1527 93),(R Z5713 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7286,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3352⟩,⟨⟨Z936,(R (R Z4775 u8 8) u72 72),Z936,Z936⟩,⟨Z1763,Z6090,Z1763,Z1763⟩,⟨(R u113 Z2520 113),(R (R Z7641 u28 28) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4014 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1181,Z4922,Z1181,Z1181⟩,⟨(R u103 Z2004 103),(R (R Z6530 u28 28) u92 92),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R Z2835 u120 120)⟩,⟨⟨Z499,Z4250,Z499,Z499⟩,⟨Z1400,Z5438,Z1400,Z1400⟩,⟨Z2230,Z6853,Z2230,Z2230⟩,(R u62 Z3169 62)⟩,⟨⟨Z696,Z4619,Z696,Z696⟩,⟨(R u29 Z1569 29),Z5778,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z7362,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3470⟩,⟨⟨(R u20 Z996 20),(R (R Z4812 u8 8) u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1821,Z6200,Z1821,Z1821⟩,⟨(R u113 Z2554 113),(R (R Z7700 u28 28) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30665 ok30665)
