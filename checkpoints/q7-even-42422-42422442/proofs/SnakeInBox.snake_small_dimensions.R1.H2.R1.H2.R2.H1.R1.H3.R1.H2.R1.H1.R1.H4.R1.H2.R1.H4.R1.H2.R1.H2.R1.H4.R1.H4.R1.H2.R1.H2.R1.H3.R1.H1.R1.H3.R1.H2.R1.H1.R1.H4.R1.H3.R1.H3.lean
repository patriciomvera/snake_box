import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s26310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971124630487086) (lf 57349) (lf 57349)) (node (lf 12416606373) (lf 9298023799943902789678) (lf 12416606373) (lf 12416606373)) (node (lf 7852466245) (lf 118756383326216) (lf 7852466245) (lf 7852466245)) (lf 7584194641)) (node (node (lf 109962438189190) (lf 1117004865827602499) (lf 109962438189190) (lf 109962438189190)) (node (lf 1126004373065187498) (lf 9298276005921082507318) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810643) (lf 127552744914956) (lf 1810643) (lf 1810643)) (lf 1693419988264583256)) (node (node (lf 1564823) (lf 9150368779262130241576) (lf 1564823) (lf 1564823)) (node (lf 1035937878814244998) (lf 1117010363385823310) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 7305658333195195957270) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 8560118005452542083208) (lf 7527091331768779194412) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323595) (lf 7969624018563054534664) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 108864805060676) (lf 16040960235) (lf 16040960235)) (lf 3424633))) (node (node (node (lf 1089541) (lf 1080963977066709046) (lf 1089541) (lf 1089541)) (node (lf 1098979476094877844) (lf 1135002771931119662) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 122610110881991) (lf 738671712144752652) (lf 122610110881991) (lf 122610110881991)) (lf 16309182643)) (node (node (lf 94567463469188) (lf 139651063988302) (lf 94567463469188) (lf 94567463469188)) (node (lf 8523358271) (lf 963875879145553984) (lf 8523358271) (lf 8523358271)) (node (lf 6510338127) (lf 936849887092932622) (lf 6510338127) (lf 6510338127)) (lf 1007731)) (node (node (lf 10773348923201055662114) (lf 8855301938875533361192) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535120437257) (lf 9298276023513268551766) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 134150485868566) (lf 7449944167) (lf 7449944167)) (lf 3211591)) (node (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 891794099207192584) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 8781587036667273412678) (lf 139104396091627) (lf 139104396091627)) (lf 3473791))) (node (node (node (lf 7231862348606289805445) (lf 1080969474624847936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7010591510958326464662) (lf 7379562420672666271798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8707601870102859120652) (lf 1777753) (lf 1777753)) (lf 66528440148023)) (node (node (lf 663567) (lf 1117024662070427760) (lf 663567) (lf 663567)) (node (lf 12953575609) (lf 9298276011418640646208) (lf 12953575609) (lf 12953575609)) (node (lf 193520556818512) (lf 118756785979406) (lf 193520556818512) (lf 193520556818512)) (lf 14093884496544902529118)) (node (node (lf 100617059360903) (lf 1008898681950814248) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311039013061) (lf 1130511268005314572) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781959) (lf 107763280150566) (lf 16577781959) (lf 16577781959)) (lf 3473749)) (node (node (lf 96218744414351) (lf 1116987273641574444) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 7674593206973476683784) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 8781695128555888640080) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1134999476013858856))) (node (node (node (lf 13355835527) (lf 1080973874818842696) (lf 13355835527) (lf 13355835527)) (node (lf 1116998273120780456) (lf 8855355989767643299894) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120967257) (lf 107761535320076) (lf 8120967257) (lf 8120967257)) (lf 140204310421687)) (node (node (lf 118209782145171) (lf 7084324435803647606824) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907571875973) (lf 1080976068271784012) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 936856484565352516) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 7046766629) (lf 9372026945722454507560) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1130531063107223622) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 972886383511928902) (lf 136905372803301) (lf 136905372803301)) (lf 3490145)) (node (node (lf 4362444841) (lf 9372080991117006307372) (lf 4362444841) (lf 4362444841)) (node (lf 123709085556937) (lf 107761266884616) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 135255903092846) (lf 140203907735727) (lf 140203907735727)) (lf 1080958479508570156)))) (node (node (node (node (lf 1335429) (lf 1135014320159031342) (lf 1335429) (lf 1335429)) (node (lf 16443138197) (lf 8855337970971087274030) (lf 16443138197) (lf 16443138197)) (node (lf 186924762071108) (lf 134149546344456) (lf 186924762071108) (lf 186924762071108)) (lf 132507192074449)) (node (node (lf 13624254603) (lf 1144026466477916236) (lf 13624254603) (lf 13624254603)) (node (lf 499757) (lf 7896107289032050409536) (lf 499757) (lf 499757)) (node (lf 1827019) (lf 101165003030542) (lf 1827019) (lf 1827019)) (lf 136905775554745)) (node (node (lf 122058542596238) (lf 7527091329569755938856) (lf 122058542596238) (lf 122058542596238)) (node (lf 44535120453701) (lf 1117024657037197390) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 1107986673470193686) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 11745468587) (lf 8855256905078282829868) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 828740405888663560) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 8781587035567761784900) (lf 16040943787) (lf 16040943787)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1116999922186387510) (lf 4630618117) (lf 4630618117)) (node (lf 30239992635415) (lf 9150548926545760272430) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 936830095749414924) (lf 135804250415255) (lf 135804250415255)) (lf 8389599349)) (node (node (lf 918828891447050372) (lf 1117010363385823299) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953575607) (lf 1144019866924728384) (lf 12953575607) (lf 12953575607)) (node (lf 8523604047) (lf 7674728318260832927758) (lf 8523604047) (lf 8523604047)) (lf 2056435)) (node (node (lf 95119098552453) (lf 7896107275837910876200) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333810761) (lf 9298276029010826690656) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 12349374500) (lf 7449927751) (lf 7449927751)) (lf 3391821)) (node (node (lf 130303739076749) (lf 9298059827641410191404) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806791) (lf 9933225992) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 8560262136579375169606) (lf 139104127639725) (lf 139104127639725)) (lf 878296496611885096))) (node (node (node (lf 4764803079) (lf 1135012670153392192) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651826838) (lf 8265006136212335362102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729175) (lf 7674593209172499939340) (lf 729175) (lf 729175)) (lf 69826975031351)) (node (node (lf 663561) (lf 1144046255204073539) (lf 663561) (lf 663561)) (node (lf 581699) (lf 9371864833728054919240) (lf 581699) (lf 581699)) (node (lf 123709890961617) (lf 1098960782383546390) (lf 123709890961617) (lf 123709890961617)) (lf 1148555360443678942)) (node (node (lf 8486322024707362447522) (lf 1144006672785195048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502109321) (lf 1130533258238197772) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 114360350015526) (lf 66528037642313) (lf 66528037642313)) (lf 3424599)) (node (node (lf 131403384938639) (lf 9150548925446248644652) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 891813890416492552) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 130855843250256) (lf 69826572574799) (lf 69826572574799)) (lf 783720904101576748))) (node (node (node (lf 7305658333200028598407) (lf 1135017065582231619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516147) (lf 1008906378532208694) (lf 516147) (lf 516147)) (node (lf 136903762043081) (lf 8707754992490189996044) (lf 136903762043081) (lf 136903762043081)) (lf 135805189939383)) (node (node (lf 963870385950048390) (lf 7895981175048344272936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026930679425286276) (lf 8855401037858544992332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 1044943975134068806) (lf 1990891) (lf 1990891)) (lf 3522841)) (node (node (lf 92919941079177) (lf 7084333445201925619756) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 16846028880) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 1044949475108126800) (lf 128108474212521) (lf 128108474212521)) (lf 3195235)) (node (node (lf 925741) (lf 819750794927980590) (lf 925741) (lf 925741)) (node (lf 123159329734856) (lf 8707754990291166740488) (lf 123159329734856) (lf 123159329734856)) (lf 9372026984762366017710) (lf 1135014320024813612)))) (node (node (node (node (lf 1335431) (lf 878307492667850806) (lf 1335431) (lf 1335431)) (node (lf 12416491669) (lf 918829986730311726) (lf 12416491669) (lf 12416491669)) (node (lf 65426915254295) (lf 6124958620587021942796) (lf 65426915254295) (lf 65426915254295)) (lf 132507124990160)) (node (node (lf 909820592747806859) (lf 117653516173379) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953559213) (lf 9298059838636526469184) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 7969669057857863204878) (lf 2056395) (lf 2056395)) (lf 136905641238745)) (node (node (lf 319523) (lf 9150404808059149271080) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 1144050653250650190) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 108861718052886) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 15772016811) (lf 7527136367765052981292) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301325) (lf 7969633025762309292040) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792478765) (lf 118760409858116) (lf 68726792478765) (lf 68726792478765)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 1144021519950659638) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578646) (lf 9150593962542034059310) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068487) (lf 9933258764) (lf 135804653068487) (lf 135804653068487)) (lf 16980582645)) (node (node (lf 11745222795) (lf 1135024766928781398) (lf 11745222795) (lf 11745222795)) (node (lf 12819292335) (lf 9371909865326282195008) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 7969885230639977381902) (lf 17114587351) (lf 17114587351)) (lf 1711436586065690684)) (node (node (lf 8412490009117514285188) (lf 918826688195428392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 9372081028500401651824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 114360215797796) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 1062944631225090188) (lf 8265060173910305767468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 43435743043599) (lf 7969669054559328321544) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823917) (lf 130855172161606) (lf 132507057823917) (lf 132507057823917)) (lf 878307491728326696))) (node (node (node (lf 4764917767) (lf 1144021520621748288) (lf 4764917767) (lf 4764917767)) (node (lf 16711622839) (lf 9371810780636921724982) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 936849886958714892) (lf 8120901719) (lf 8120901719)) (lf 136905775538359)) (node (node (lf 14161207443) (lf 1144050655733727352) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 9150548940839411433544) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 11141283878) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9408965512754617893054)) (node (node (lf 1384489) (lf 9298122875837170237480) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 2056340) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 130853024677926) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391835)) (node (node (lf 1071952929991475342) (lf 9150593961442522431532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 1107986672530669576) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324271) (lf 129756868477016) (lf 69826438324271) (lf 69826438324271)) (lf 864785690951942188))) (node (node (node (lf 598025) (lf 112155421147203) (lf 598025) (lf 598025)) (node (lf 1548459) (lf 8855401025763917086774) (lf 1548459) (lf 1548459)) (node (lf 136354006221000) (lf 8707800028486463782924) (lf 136354006221000) (lf 136354006221000)) (lf 9150697582724241866934)) (node (node (lf 18791202838) (lf 9297933724652820332584) (lf 18791202838) (lf 18791202838)) (node (lf 98531217821735768226848834) (lf 8855446073854818779212) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 1071971070456479824) (lf 1990819) (lf 1990819)) (lf 3473693)) (node (node (lf 128104447402121) (lf 7895990184446622285868) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 16846258284) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 14497022040) (lf 136904835670185) (lf 136904835670185)) (lf 3211625)) (node (node (lf 925761) (lf 9371765740242601426990) (lf 925761) (lf 925761)) (node (lf 1728595) (lf 7969930263337716285448) (lf 1728595) (lf 1728595)) (lf 1144045712696983726) (lf 864786796906020910)))) (node (node (node (node (lf 1597579) (lf 918841538581725238) (lf 1597579) (lf 1597579)) (node (lf 16443023509) (lf 9150503890549486485550) (lf 16443023509) (lf 16443023509)) (node (lf 103367511432038939215151174) (lf 7674485122781442850828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577896691)) (node (node (lf 5167751181) (lf 136352529055822) (lf 5167751181) (lf 5167751181)) (node (lf 16980091053) (lf 8855355995265201438784) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 7231862345302922264590) (lf 16980353229) (lf 16980353229)) (lf 1121531562716496056)) (node (node (lf 1368227) (lf 7527136365566029725736) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 9298167937122211463254) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 114359276273686) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 3020201997) (lf 8855301941074556616748) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 78074452492296) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 134153572876356) (lf 62129722466349) (lf 62129722466349)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 105558351306816) (lf 13221601413) (lf 13221601413)) (node (lf 101717107859607) (lf 9372026949020989390894) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 82472767504396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023543)) (node (node (lf 122893) (lf 1135030262339436640) (lf 122893) (lf 122893)) (node (lf 17114325167) (lf 9371954901322555981888) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 8781587005880947834894) (lf 53332690018385) (lf 53332690018385)) (lf 1139548161054572732)) (node (node (lf 100617059377319) (lf 9150503887250951602216) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 1130517864806744072) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831)) (lf 3211601)) (node (node (lf 1433647) (lf 9371864818334892130348) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 7969732104954111623176) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127590573) (lf 8781623070961850581072) (lf 139104127590573) (lf 139104127590573)) (lf 1008898686447255592))) (node (node (node (lf 11208302727) (lf 963880277192015939) (lf 11208302727) (lf 11208302727)) (node (lf 12953526441) (lf 9298059833138968330294) (lf 12953526441) (lf 12953526441)) (node (lf 729161) (lf 7674728317161321299980) (lf 729161) (lf 729161)) (lf 136905775440087)) (node (node (lf 1237015) (lf 1144052852273938499) (lf 1237015) (lf 1237015)) (node (lf 5167980613) (lf 9298239987019668127816) (lf 5167980613) (lf 5167980613)) (node (lf 1925349) (lf 127555698065512) (lf 1925349) (lf 1925349)) (lf 3482023)) (node (node (lf 2751782921) (lf 9298167911833444024360) (lf 2751782921) (lf 2751782921)) (node (lf 8560226109437932765320) (lf 2056376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 972885284000301124) (lf 136905372803303) (lf 136905372803303)) (lf 3318163)) (node (node (lf 385069) (lf 9298239971626505338924) (lf 385069) (lf 385069)) (node (lf 6510223433) (lf 7969876220142187741192) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735787) (lf 8781713156148537688168) (lf 140203907735787) (lf 140203907735787)) (lf 918828887084204067))) (node (node (node (lf 92368171745412) (lf 1008918477656555596) (lf 92368171745412) (lf 92368171745412)) (node (lf 2056383) (lf 9298167919530025418806) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 8560262104693537964044) (lf 778315) (lf 778315)) (lf 66528440393833)) (node (node (lf 2326588) (lf 7379481348182792060968) (lf 2326588) (lf 2326588)) (node (lf 127008023060679) (lf 9298276018015710412876) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 16375775348) (lf 7852597349) (lf 7852597349)) (lf 3195173)) (node (node (lf 128105521160329) (lf 9297942734051098345516) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124497688531386436) (lf 5239505895649074839560) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150634525732254580904) (lf 7674737355146901635140) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3482023)) (node (node (lf 1990835) (lf 7896071250339426730030) (lf 1990835) (lf 1990835)) (node (lf 14430134419) (lf 9002947931467330224136) (lf 14430134419) (lf 14430134419)) (lf 62129856913489) (lf 918841538044854318))))) (node (node (node (node (node (lf 1106053) (lf 1116988373153112110) (lf 1106053) (lf 1106053)) (node (lf 12416606357) (lf 9371810776238875213870) (lf 12416606357) (lf 12416606357)) (node (lf 1531287650886631492) (lf 127552476479496) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 7584161873)) (node (node (lf 109962438189188) (lf 1117004870861127756) (lf 109962438189188) (lf 109962438189188)) (node (lf 1548349) (lf 9372080996614564446262) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 129751768203276) (lf 1810635) (lf 1810635)) (lf 1693419988264484952)) (node (node (lf 1826967) (lf 9297942731852075089960) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 1135024762163740750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 9076545764274534137878) (lf 7315693605) (lf 7315693605)) (lf 3326247)) (node (node (lf 1044936279962468488) (lf 819749695416352812) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912724082829) (lf 76974940848136) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 7969930296323065118788) (lf 15906726091) (lf 15906726091)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 1080971125167358006) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675118133396) (lf 1144009971320078382) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 122610110881943) (lf 747678911399510028) (lf 122610110881943) (lf 122610110881943)) (lf 9224480056519836713138)) (node (node (lf 112159649513604) (lf 1008923977362178134) (lf 112159649513604) (lf 112159649513604)) (node (lf 4228309039) (lf 1080969471202017344) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 1107986672933322766) (lf 8523620447) (lf 8523620447)) (lf 1007723)) (node (node (lf 88255274378863047984037892) (lf 9150449844055423057960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 9372062999808240975958) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 135249997512726) (lf 7986815079) (lf 7986815079)) (lf 3293511)) (node (node (lf 130303739125925) (lf 900814488709169196) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 936830095480979464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 9002947965552190685254) (lf 132507057873101) (lf 132507057873101)) (lf 3506559))) (node (node (node (lf 1105927) (lf 1080969471201927232) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 7527136373262611120182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 90169349013516) (lf 6510288983) (lf 6510288983)) (lf 69826975260759)) (node (node (lf 106505) (lf 1135039058432458864) (lf 106505) (lf 106505)) (node (lf 12953559225) (lf 9372062987713613070400) (lf 12953559225) (lf 12953559225)) (node (lf 193520556769360) (lf 129751902421006) (lf 193520556769360) (lf 193520556769360)) (lf 14093884496544902398014)) (node (node (lf 127005875364007) (lf 1080956277062484008) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 1130517865075179532) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 7674737338654227218470) (lf 16577781927) (lf 16577781927)) (lf 3539285)) (node (node (lf 131403384971431) (lf 1135001672419491884) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434573) (lf 7969741112153366380552) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 127557308317776) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1135014319756378152))) (node (node (node (lf 11208417415) (lf 1117002669690388552) (lf 11208417415) (lf 11208417415)) (node (lf 516157) (lf 9150503894947532996662) (lf 516157) (lf 516157)) (node (lf 8120901705) (lf 7674737324360576057356) (lf 8120901705) (lf 8120901705)) (lf 140204310323415)) (node (node (lf 12282159239) (lf 7379472340983537303592) (lf 12282159239) (lf 12282159239)) (node (lf 1026932878649893058) (lf 1117004865827618892) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990887) (lf 1044942875622441028) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 57727112224777) (lf 9372062974519473537064) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 13288562758) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 1107994372333289542) (lf 132506789388489) (lf 132506789388489)) (lf 3514795)) (node (node (lf 368681) (lf 7084369475098456277038) (lf 368681) (lf 368681)) (node (lf 132505178579145) (lf 7674737322161552801800) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485231) (lf 135256305746036) (lf 140203773485231) (lf 140203773485231)) (lf 1080971124496269356)))) (node (node (node (node (lf 1597573) (lf 1144021519413788718) (lf 1597573) (lf 1597573)) (node (lf 12685090981) (lf 9150485876150976970798) (lf 12685090981) (lf 12685090981)) (node (lf 1761367) (lf 135249057988616) (lf 1761367) (lf 1761367)) (lf 132507057856721)) (node (node (lf 11476787339) (lf 1144026463994478659) (lf 11476787339) (lf 11476787339)) (node (lf 8389107757) (lf 8265042170506912530496) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 936830095883632654) (lf 2056415) (lf 2056415)) (lf 136905775456473)) (node (node (lf 1843393) (lf 819747496393097256) (lf 1843393) (lf 1843393)) (node (lf 48933166964805) (lf 1135039055815114830) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 12349259798) (lf 15906709733) (lf 15906709733)) (lf 3391803)) (node (node (lf 11611234443) (lf 9297978762848117375020) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 7231763262812585050120) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 9002947964452679057476) (lf 15772246187) (lf 15772246187)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 1135007172595253302) (lf 4630814725) (lf 4630814725)) (node (lf 34638307581975) (lf 9298122879135705120814) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164807) (lf 972858892768444428) (lf 135804116164807) (lf 135804116164807)) (lf 16712114419)) (node (node (lf 112161729912964) (lf 1117010368419266646) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953575599) (lf 8855401031261475225664) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 8560172033800502018062) (lf 15101321431) (lf 15101321431)) (lf 2056427)) (node (node (lf 11342749829) (lf 8265042157312772997160) (lf 11342749829) (lf 11342749829)) (node (lf 48933703852041) (lf 9372081019704308629600) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 107763145932836) (lf 7449927719) (lf 7449927719)) (lf 3457357)) (node (node (lf 130304812884109) (lf 9371846803936382615596) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 6124994647185017716744) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 118760544075846) (lf 130307900154029) (lf 130307900154029)) (lf 878297596123529256))) (node (node (node (lf 2617368583) (lf 1135012667535679552) (lf 2617368583) (lf 2617368583)) (node (lf 9076653868811560468630) (lf 8855301946572114755638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 7969741114352389636108) (lf 66526963769431) (lf 66526963769431)) (lf 113038991888536552793096246)) (node (node (lf 1225023080049508360) (lf 1144046259834699888) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 614467) (lf 1080973869248528456) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 10067542038) (lf 15101305049) (lf 15101305049)) (lf 1148555360443678910)) (node (node (lf 8486285992611741450374) (lf 8265105207707556298792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595131529) (lf 16845471756) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 8560262118987189125158) (lf 66528037642281) (lf 66528037642281)) (lf 3490135)) (node (node (lf 131404458745999) (lf 9298122878036193493036) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192783) (lf 936849886690279432) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574767) (lf 134154378182736) (lf 69826572574767) (lf 69826572574767)) (lf 878297596391964716))) (node (node (node (lf 1122313) (lf 1135017070347386952) (lf 1122313) (lf 1122313)) (node (lf 11585104751533025017898) (lf 1080963973643878454) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 136904298930377) (lf 9076689873965052117004) (lf 136904298930377) (lf 136904298930377)) (lf 9372063017957968363734)) (node (node (lf 5972877321) (lf 8264916056523206393896) (lf 5972877321) (lf 5972877321)) (node (lf 1026932878448541828) (lf 9150548943038434689100) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 13288767558) (lf 1925315) (lf 1925315)) (lf 3375389)) (node (node (lf 128104447402149) (lf 7379481350381815316524) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053954476615417994) (lf 14496522328) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803273) (lf 1062963873617641552) (lf 136905372803273) (lf 136905372803273)) (lf 3228003)) (node (node (lf 532521) (lf 8264961095818015064110) (lf 532521) (lf 532521)) (node (lf 131955422757064) (lf 8781541966586139164680) (lf 131955422757064) (lf 131955422757064)) (lf 1080995317913796782) (lf 1144008874291871788)))) (node (node (node (node (lf 1597575) (lf 900819985864613942) (lf 1597575) (lf 1597575)) (node (lf 16443187365) (lf 7896125293534955274286) (lf 16443187365) (lf 16443187365)) (node (lf 65426781003847) (lf 828740406157099020) (lf 65426781003847) (lf 65426781003847)) (lf 132507124957392)) (node (node (lf 1155085) (lf 117660831105102) (lf 1155085) (lf 1155085)) (node (lf 16980123837) (lf 9371846814931498893376) (lf 16980123837) (lf 16980123837)) (node (lf 1126021967398977738) (lf 9076473702282449567758) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 136904835801273)) (node (node (lf 352291) (lf 9297978760649094119464) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 1144052852273938510) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 7969930271034297679894) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 8633859947400709554314) (lf 864785691690139692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 8559928836122088685576) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930564993069) (lf 127556503011396) (lf 59930564993069) (lf 59930564993069)) (lf 3473789))) (node (node (node (lf 13221568645) (lf 900825483422752832) (lf 13221568645) (lf 13221568645)) (node (lf 11437512780695877238806) (lf 9298167915131978907694) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804116066455) (lf 7305586270103599759372) (lf 135804116066455) (lf 135804116066455)) (lf 16712114405)) (node (node (lf 11745222791) (lf 1144031964036055126) (lf 11745222791) (lf 11745222791)) (node (lf 1564855) (lf 8855446067257749012544) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 8560181040999756775438) (lf 1827031) (lf 1827031)) (lf 14020088513050675347516)) (node (node (lf 1368103) (lf 7896125290236420390952) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 9372081032898448162936) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 8560262117887677497380) (lf 16040927463) (lf 16040927463)) (lf 3408207)) (node (node (lf 1062952877763674252) (lf 8855355984270085161004) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 82472499068936) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 134153707094086) (lf 139104396091597) (lf 139104396091597)) (lf 900812295390167080))) (node (node (node (lf 4765048839) (lf 918844280247222339) (lf 4765048839) (lf 4765048839)) (node (lf 106115288719529) (lf 7896107283534492270646) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288969) (lf 1107986672799105036) (lf 6510288969) (lf 6510288969)) (lf 140204444672231)) (node (node (lf 14161436819) (lf 1144050653250650179) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 9371909869724328706120) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 107764488765508) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 2751782949) (lf 9371909852132142661672) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906121) (lf 16845553686) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 135251071254566) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473755)) (node (node (lf 1071961176664260750) (lf 9298167914032467279916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 12349145096) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 130856380121176) (lf 69826438291535) (lf 69826438291535)) (lf 878307491996762156))) (node (node (node (lf 4899282953) (lf 112163272900684) (lf 4899282953) (lf 4899282953)) (node (lf 2056381) (lf 9150548930943806783542) (lf 2056381) (lf 2056381)) (node (lf 1117015867454570696) (lf 8781587004781436207116) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 9372063017957162926262)) (node (node (lf 153937533648904) (lf 9371720700947792756776) (lf 153937533648904) (lf 153937533648904)) (node (lf 98531217785703672605851654) (lf 9150666036628746534988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 13959856208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077)) (node (node (lf 101716168319113) (lf 8264925065921484406828) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388872717) (lf 16846274670) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 15570763880) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309929)) (node (node (lf 1466419) (lf 7379562416274619760686) (lf 1466419) (lf 1466419)) (node (lf 712787) (lf 8560226073697495678984) (lf 712787) (lf 712787)) (lf 1974385) (lf 878307492130979886)))) (node (node (node (node (lf 1335443) (lf 107214598160438) (lf 1335443) (lf 1335443)) (node (lf 846777896962130068) (lf 963865983540903982) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 103367511432038939215151126) (lf 7969633027961332547596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443662547)) (node (node (lf 5167751181) (lf 138546787237955) (lf 5167751181) (lf 5167751181)) (node (lf 1564735) (lf 9150503900445091135552) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 90169483231246) (lf 138553499295948) (lf 138553499295948)) (lf 1121530463204868280)) (node (node (lf 1400995) (lf 864783492666884136) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 9371954913417183887446) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 118757322850326) (lf 16443547813) (lf 16443547813)) (lf 3195205)) (node (node (lf 7315234853) (lf 9150449846254446313516) (lf 7315234853) (lf 7315234853)) (node (lf 130306960629901) (lf 675621317093015560) (lf 130306960629901) (lf 130306960629901)) (node (lf 59930162339885) (lf 7969930297422576746566) (lf 59930162339885) (lf 59930162339885)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 107215269249088) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669479) (lf 9298276001523035996206) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 6125057699778824273932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 66528440377431)) (node (node (lf 5435940877) (lf 1135030264486920288) (lf 5435940877) (lf 5435940877)) (node (lf 2089151) (lf 9150666030031676768320) (lf 2089151) (lf 2089151)) (node (lf 1585320401457315920) (lf 114358739402766) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548160517701820)) (node (node (lf 96218610196615) (lf 9298077839840896450600) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906183) (lf 1130531058946473992) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 130852890460196) (lf 16577847527) (lf 16577847527)) (lf 3375445)) (node (node (lf 3154436111) (lf 963864884029276204) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929465358) (lf 90169080578056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 9076770976141740277840) (lf 130307497500845) (lf 130307497500845)) (lf 1008898681950724136))) (node (node (node (lf 13355786375) (lf 963880284506996808) (lf 13355786375) (lf 13355786375)) (node (lf 16711688377) (lf 9371846809433940754486) (lf 16711688377) (lf 16711688377)) (node (lf 991321) (lf 7969876222341210996748) (lf 991321) (lf 991321)) (lf 136905775440055)) (node (node (lf 5838921751) (lf 1144052856904466556) (lf 5838921751) (lf 5838921751)) (node (lf 97926681079912863791333380) (lf 9372026963314640552008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 130854232948846) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 7046766631) (lf 9371954888128416448552) (lf 7046766631) (lf 7046766631)) (node (lf 8560262138234951729288) (lf 13154345028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 1044942878038360132) (lf 132506789404873) (lf 132506789404873)) (lf 3375457)) (node (node (lf 385065) (lf 9372026947921477763116) (lf 385065) (lf 385065)) (node (lf 7583965257) (lf 8560172030501967134728) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090799) (lf 134155988795496) (lf 132507192090799) (lf 132507192090799)) (lf 918841537910636588))) (node (node (node (lf 109960357789828) (lf 1008918479804039244) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466539) (lf 9150666024534118629430) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 8707836057283482812428) (lf 680011) (lf 680011)) (lf 66528440393817)) (node (node (lf 19059408908) (lf 7895990182247599030312) (lf 19059408908) (lf 19059408908)) (node (lf 118210990497927) (lf 9372062994310682837068) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 16509993078) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 828755251310133384) (lf 9371729710346070769708) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12248998395249496195084) (lf 828739306377019400) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052579047833768) (lf 7969885260326791331908) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3252619)) (node (node (lf 12282388627) (lf 8265006131814288850990) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 114358336749576) (lf 16309182611) (lf 16309182611)) (lf 7584211049) (lf 107214061289518))))) (node (node (node (node (node (lf 1138821) (lf 1116999921649516590) (lf 1138821) (lf 1138821)) (node (lf 16443187379) (lf 7527172397661583638574) (lf 16443187379) (lf 16443187379)) (node (lf 186922882973764) (lf 129751499767816) (lf 186922882973764) (lf 186922882973764)) (lf 132507192107241)) (node (node (lf 9597722763) (lf 1135019264605519939) (lf 9597722763) (lf 9597722763)) (node (lf 532541) (lf 7527172407557188288576) (lf 532541) (lf 532541)) (node (lf 2056413) (lf 130851279847436) (lf 2056413) (lf 2056413)) (lf 1693419988130267224)) (node (node (lf 1564815) (lf 9371729708147047514152) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 1144031961552699470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 91269531746326) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 1044936279962452104) (lf 7896026213243641315372) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886871749) (lf 6051171642093026263048) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8560226106682844512324) (lf 15906726059) (lf 15906726059)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 1116992774085738550) (lf 4630585349) (lf 4630585349)) (node (lf 1098981675520786580) (lf 8265105211006091182126) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 135804250415303) (lf 101165003014156) (lf 135804250415303) (lf 135804250415303)) (lf 2007157)) (node (node (lf 918828891447050372) (lf 1080981571400237142) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523341879) (lf 1116998268757852224) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 12349194254) (lf 6376054863) (lf 6376054863)) (lf 2072827)) (node (node (lf 10773348921001831055364) (lf 9298023796645367906344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933166948361) (lf 9372081014206750490710) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 7969741127546529169444) (lf 7047274567) (lf 7047274567)) (lf 3342663)) (node (node (lf 130303739125901) (lf 8855337969871575646252) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1044916486538067976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 9076734941847163109446) (lf 132507057873069) (lf 132507057873069)) (lf 3539327))) (node (node (node (lf 1543577607) (lf 1116998271643877440) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 864791189248278582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 7231871351402665394188) (lf 5973401673) (lf 5973401673)) (lf 69826975260727)) (node (node (lf 5435924489) (lf 1135039060579942512) (lf 5435924489) (lf 5435924489)) (node (lf 106115624304824) (lf 9372081002112122585152) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321433) (lf 135249460641806) (lf 15101321433) (lf 15101321433)) (lf 14093884496544365527102)) (node (node (lf 127005338427527) (lf 1116985074618318888) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455598217) (lf 972854493581082636) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 108862791794726) (lf 15503777959) (lf 15503777959)) (lf 3359063)) (node (node (lf 131403384971407) (lf 1144008871808450604) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465229) (lf 91268592222216) (lf 5436465229) (lf 5436465229)) (node (lf 9298226494919463764140) (lf 8781713142954398154832) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1144006675268616232))) (node (node (node (lf 13355901063) (lf 1117002666804314179) (lf 13355901063) (lf 13355901063)) (node (lf 499763) (lf 9298077847537477845046) (lf 499763) (lf 499763)) (node (lf 123709622509769) (lf 7969885229540465754124) (lf 123709622509769) (lf 123709622509769)) (lf 140204310323383)) (node (node (lf 14429642887) (lf 7527046293573482151976) (lf 14429642887) (lf 14429642887)) (node (lf 918844288368394372) (lf 1144026463994495052) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892547) (lf 13154549828) (lf 1892547) (lf 1892547)) (lf 3408153)) (node (node (lf 7046766601) (lf 9372080988917983051816) (lf 7046766601) (lf 7046766601)) (node (lf 7181295691) (lf 16845946950) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388457) (lf 13289062470) (lf 132506789388457) (lf 132506789388457)) (lf 3539297)) (node (node (lf 532525) (lf 7379517380278345973806) (lf 532525) (lf 532525)) (node (lf 132506252353741) (lf 7969885227341442498568) (lf 132506252353741) (lf 132506252353741)) (lf 140203773452463) (lf 1116987276527599660)))) (node (node (node (node (lf 1138823) (lf 864791194952532022) (lf 1138823) (lf 1138823)) (node (lf 12685090965) (lf 9298059828740921819182) (lf 12685090965) (lf 12685090965)) (node (lf 65426915254343) (lf 5534662810227242549260) (lf 65426915254343) (lf 65426915254343)) (lf 1085498367919587536)) (node (node (lf 13624270987) (lf 1144026468625399884) (lf 13624270987) (lf 13624270987)) (node (lf 1024061) (lf 8855337980866691924032) (lf 1024061) (lf 1024061)) (node (lf 1728715) (lf 9933275150) (lf 1728715) (lf 1728715)) (lf 136905775456441)) (node (node (lf 1835200) (lf 7896026211044618059816) (lf 1835200) (lf 1835200)) (node (lf 57729259987013) (lf 1144046255204073550) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 107762206408726) (lf 16443580645) (lf 16443580645)) (lf 3506491)) (node (node (lf 15772000427) (lf 9371765739143089799212) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 7305550239107557474312) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 114362363281476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 1135014320695902262) (lf 9463472261) (lf 9463472261)) (node (lf 65424633159703) (lf 9371909855430677545006) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1044916486806503436) (lf 118211661586583) (lf 118211661586583)) (lf 16980549875)) (node (node (lf 1171471) (lf 1135024764781297750) (lf 1171471) (lf 1171471)) (node (lf 1581247) (lf 9150548936441364922432) (lf 1581247) (lf 1581247)) (node (lf 17114603743) (lf 107761669537806) (lf 17114603743) (lf 17114603743)) (lf 2072701)) (node (node (lf 11611185285) (lf 9150485872852442087464) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 9298276037806919712880) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 8707755005684329529380) (lf 7986798663) (lf 7986798663)) (lf 3490125)) (node (node (lf 846771849111306380) (lf 918828887218683948) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 828744803935240200) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 127556637229126) (lf 139104396091621) (lf 139104396091621)) (lf 819747502097350696))) (node (node (node (lf 4764852231) (lf 1135014321366990912) (lf 4764852231) (lf 4764852231)) (node (lf 12953526455) (lf 9150449851752004452406) (lf 12953526455) (lf 12953526455)) (node (lf 6510288983) (lf 8707610877302113878028) (lf 6510288983) (lf 6510288983)) (lf 140204444672243)) (node (node (lf 10134659219) (lf 1135043453861691459) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 1144024264971239496) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 882795696850763812) (lf 15101305041) (lf 15101305041)) (lf 1148555360443547838)) (node (node (lf 8486322021408760414342) (lf 8855401018067335692328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 16845488142) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820872) (lf 118758396592166) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3539287)) (node (node (lf 855780147877691534) (lf 9371909854331165917228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223439) (lf 972878683709308936) (lf 6510223439) (lf 6510223439)) (node (lf 62129856700463) (lf 135253889826896) (lf 62129856700463) (lf 62129856700463)) (lf 819749701120606252))) (node (node (node (lf 73735) (lf 1144024267454660680) (lf 73735) (lf 73735)) (node (lf 1564861) (lf 1116992771199713334) (lf 1564861) (lf 1564861)) (node (lf 123159866687688) (lf 108861046964236) (lf 123159866687688) (lf 123159866687688)) (lf 9372063017957968363702)) (node (node (lf 18790662152) (lf 8855211866882985787432) (lf 18790662152) (lf 18790662152)) (node (lf 1630279) (lf 9298122895628379537484) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 972891878654148688) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 101716168335497) (lf 7527055302971760164908) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 16846094424) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 1107999869891428432) (lf 136905372803241) (lf 136905372803241)) (lf 3342691)) (node (node (lf 7583834153) (lf 8855256906177794457646) (lf 7583834153) (lf 7583834153)) (node (lf 131956429430988) (lf 9002902895471056437256) (lf 131956429430988) (lf 131956429430988)) (lf 1144046262788374702) (lf 1144021519279570988)))) (node (node (node (node (lf 1204363) (lf 900827140072210486) (lf 1204363) (lf 1204363)) (node (lf 16443187349) (lf 8265060175009817395246) (lf 16443187349) (lf 16443187349)) (node (lf 65426781003799) (lf 7231763265011608305676) (lf 65426781003799) (lf 65426781003799)) (lf 132506990739664)) (node (node (lf 368653) (lf 131954482479182) (lf 368653) (lf 368653)) (node (lf 1548461) (lf 918839882334961728) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 82472901722126) (lf 15101305037) (lf 15101305037)) (lf 1121531563521933528)) (node (node (lf 417827) (lf 9371765736944066543656) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 8855446079352376918102) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 8781587010278994346006) (lf 15906676933) (lf 15906676933)) (lf 3506497)) (node (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 8707502788712033533960) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 129755526299716) (lf 68727060930637) (lf 68727060930637)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 918839882200670272) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503480342) (lf 9371954891426951331886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571270) (lf 7969669056758351577100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980549861)) (node (node (lf 95667109314694) (lf 1144031966183538774) (lf 95667109314694) (lf 95667109314694)) (node (lf 17114325175) (lf 9150593972437638709312) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 9076689875064563744782) (lf 2089183) (lf 2089183)) (lf 1139548161054703836)) (node (node (lf 88859811084653856798556166) (lf 8265060171711282511912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 138001058430984) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 8707836070477622345764) (lf 16577798375) (lf 16577798375)) (lf 3457359)) (node (node (lf 8707709974640019669132) (lf 9150503889449974857772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 7231862342004387381256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 135253218738246) (lf 139104396091565) (lf 139104396091565)) (lf 900827139132686376))) (node (node (node (lf 9597689991) (lf 918844288233209928) (lf 9597689991) (lf 9597689991)) (node (lf 136902151184567) (lf 8265042165009354391606) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 12349177868) (lf 8120967257) (lf 8120967257)) (lf 140204444672215)) (node (node (lf 945853788350218387) (lf 1144050657881211000) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1728707) (lf 9150593976835685220424) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 108864000393286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3416479)) (node (node (lf 22542605918217) (lf 8855446054063609479208) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 16845668388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487591464) (lf 891820490707484740) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3490139)) (node (node (lf 1071961176664227982) (lf 9371954890327439704108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223437) (lf 7305793433487435923464) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291503) (lf 134154915053656) (lf 69826438291503) (lf 69826438291503)) (lf 900814488306286627))) (node (node (node (lf 110512261111943) (lf 963882476215304259) (lf 110512261111943) (lf 110512261111943)) (node (lf 1564851) (lf 9298122883533751631926) (lf 1564851) (lf 1564851)) (node (lf 136354476007624) (lf 9076734909961325903884) (lf 136354476007624) (lf 136354476007624)) (lf 9372058511608756486326)) (node (node (lf 18791202824) (lf 6715398561528040243240) (lf 18791202824) (lf 18791202824)) (node (lf 98531217821732469624815622) (lf 9298239989218691383372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 14496727128) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 128105521160357) (lf 8855220876281263800364) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162573) (lf 16846323828) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063144) (lf 15839199340) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244397)) (node (node (lf 1499315) (lf 7527136368864564609070) (lf 1499315) (lf 1499315)) (node (lf 942163) (lf 8707800026287440527368) (lf 942163) (lf 942163)) (lf 62129856946281) (lf 900815593925050414)))) (node (node (node (node (lf 1597587) (lf 963870386754863158) (lf 1597587) (lf 1597587)) (node (lf 1098981675520901284) (lf 1080959575597367342) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 119311441748167) (lf 8707502790911056789516) (lf 119311441748167) (lf 119311441748167)) (lf 16577880275)) (node (node (lf 112711552835723) (lf 138551552344142) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362592311) (lf 9298077853035035983936) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 8560036925811680657422) (lf 1826911) (lf 1826911)) (lf 1024123)) (node (node (lf 1466531) (lf 7896071247040891846696) (lf 1466531) (lf 1466531)) (node (lf 48933703852101) (lf 9298239994716249522262) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 127553416003606) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 7315234829) (lf 9298023798844391161900) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132676) (lf 101165002981384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 8560226107782356140102) (lf 68726792233005) (lf 68726792233005)) (lf 3408255))) (node (node (node (lf 13221666949) (lf 963875879145463872) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669463) (lf 9372062977818008420398) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 7305649320498383061004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 69827109511255)) (node (node (lf 122889) (lf 1144037461594194016) (lf 122889) (lf 122889)) (node (lf 1581121) (lf 9298239982621621616704) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 8781623034677966864398) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9335178535360133824700)) (node (node (lf 127005338443943) (lf 9371864816135868874792) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125705) (lf 16845438984) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 12349390886) (lf 16040911047) (lf 16040911047)) (lf 3391829)) (node (node (lf 7449468967) (lf 1008900880974069804) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644900102929432590) (lf 7231871349203642138632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 118761215164496) (lf 139104127393965) (lf 139104127393965)) (lf 1008913530189774888))) (node (node (node (lf 10134610055) (lf 1008916280780783688) (lf 10134610055) (lf 10134610055)) (node (lf 16711622825) (lf 918834384776822838) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769417) (lf 8560172032700990390284) (lf 66526963769417) (lf 66526963769417)) (lf 136905775308983)) (node (node (lf 12282159251) (lf 6420241649148895789096) (lf 12282159251) (lf 12282159251)) (node (lf 125907840344261) (lf 9372081006510169096264) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 1507476) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 57727112241161) (lf 9150666016837537234984) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 16845930564) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404841) (lf 13154844740) (lf 132506789404841) (lf 132506789404841)) (lf 3408225)) (node (node (lf 532527) (lf 9298276000423524368428) (lf 532527) (lf 532527)) (node (lf 7584096337) (lf 8707745983091911983112) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735783) (lf 135255500439656) (lf 140203907735783) (lf 140203907735783)) (lf 107213927071788))) (node (node (node (lf 900812293645844612) (lf 1080976068271767619) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2056371) (lf 9298239977124063477814) (lf 2056371) (lf 2056371)) (node (lf 1558312547588390986) (lf 9076770938758344933388) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 66528440295513)) (node (node (lf 19059408908) (lf 8264925063722461151272) (lf 19059408908) (lf 19059408908)) (node (lf 1035945575462789314) (lf 9372081008709192351820) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258149) (lf 9076536757075279380502) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 1044936279962468516) (lf 7084369473998944649260) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124497688531386380) (lf 7231754255613330292744) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150666052578913616040) (lf 8560181070686570725444) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342711)) (node (node (lf 16308953267) (lf 8855301942174068244526) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771729391762) (lf 8560262102494514708488) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7584211025) (lf 1008913530592428078))))) (node (node (node (node (node (lf 1204357) (lf 1135002774548742190) (lf 1204357) (lf 1204357)) (node (lf 12013838485) (lf 900815588220796974) (lf 12013838485) (lf 12013838485)) (node (lf 186924762071122) (lf 130851011411976) (lf 186924762071122) (lf 186924762071122)) (lf 132507192107217)) (node (node (lf 11476770955) (lf 1135019269370642508) (lf 11476770955) (lf 11476770955)) (node (lf 8389140541) (lf 900825483825446976) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 134149814779916) (lf 1827027) (lf 1827027)) (lf 136905775554793)) (node (node (lf 1826959) (lf 7084369471799921393704) (lf 1826959) (lf 1826959)) (node (lf 1646665) (lf 1135030259721961550) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 936849887629803542) (lf 7852564517) (lf 7852564517)) (lf 3424567)) (node (node (lf 1400875) (lf 8264961094718503436332) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 6124958618387998687240) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 8707800059272789360708) (lf 16040943819) (lf 16040943819)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 1116992771199623222) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 8855401021365870575662) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 882786900220870668) (lf 119311441649815) (lf 119311441649815)) (lf 68727597867123)) (node (node (lf 112161729912970) (lf 1117010366271782998) (lf 112161729912970) (lf 112161729912970)) (node (lf 8523341871) (lf 1135012667535769664) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 7305793436785970806798) (lf 8523604055) (lf 8523604055)) (lf 2089211)) (node (node (lf 11611218085) (lf 9371810772940340330536) (lf 11611218085) (lf 11611218085)) (node (lf 57729259970569) (lf 9298240000213807661152) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535)) (lf 3457353)) (node (node (lf 130304812884133) (lf 9150485875051465343020) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 1107966881321369608) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 114362497499206) (lf 139104127639757) (lf 139104127639757)) (lf 774711505823563816))) (node (node (node (lf 2617319431) (lf 1116998268757762112) (lf 2617319431) (lf 2617319431)) (node (lf 9076626847213796245654) (lf 7896071254737473241142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 7305658327697637818380) (lf 8120901719) (lf 8120901719)) (lf 69826975162423)) (node (node (lf 663565) (lf 1144046257687216240) (lf 663565) (lf 663565)) (node (lf 565315) (lf 918844280381472840) (lf 565315) (lf 565315)) (node (lf 15101321425) (lf 936831195797913622) (lf 15101321425) (lf 15101321425)) (lf 115457101795695841518534718)) (node (node (lf 6715398561535624495238) (lf 1134999473396236328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906181) (lf 1130531059214909452) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 8707800042780114944038) (lf 1908841) (lf 1908841)) (lf 3408215)) (node (node (lf 131404458746023) (lf 8855401020266358947884) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843434569) (lf 882806691161735176) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 129756331606096) (lf 1957999) (lf 1957999)) (lf 1144021519011135528))) (node (node (node (lf 13356032135) (lf 1117002671837872200) (lf 13356032135) (lf 13356032135)) (node (lf 1007677) (lf 9371864823832450269238) (lf 1007677) (lf 1007677)) (node (lf 136904298930391) (lf 8560181039900245147660) (lf 136904298930391) (lf 136904298930391)) (lf 140204310192311)) (node (node (lf 14429905047) (lf 774711500119310376) (lf 14429905047) (lf 14429905047)) (node (lf 8412634141899923931268) (lf 8265105227498765598796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 936857584076980294) (lf 1892515) (lf 1892515)) (lf 3424537)) (node (node (lf 101716168335525) (lf 6715398563727063498796) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 1130531063778312272) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899561) (lf 972891881070067792) (lf 136904835899561) (lf 136904835899561)) (lf 3162467)) (node (node (lf 7583834157) (lf 7527091332868290822190) (lf 7583834157) (lf 7583834157)) (node (lf 132506252353737) (lf 8560181037701221892104) (lf 132506252353737) (lf 132506252353737)) (lf 1144046262788374758) (lf 1135001675037114412)))) (node (node (node (node (lf 1204359) (lf 864791188510081078) (lf 1204359) (lf 1204359)) (node (lf 16443220153) (lf 9371846805035894243374) (lf 16443220153) (lf 16443220153)) (node (lf 48934106488855) (lf 6051171644292049518604) (lf 48934106488855) (lf 48934106488855)) (lf 132507124990184)) (node (node (lf 13624500363) (lf 117658683621454) (lf 13624500363) (lf 13624500363)) (node (lf 1581245) (lf 9150485886046581620800) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 7305586271203111387150) (lf 2056403) (lf 2056403)) (lf 136905775325369)) (node (node (lf 303139) (lf 8264961092519480180776) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 1135043453861691470) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 7674737329858134196246) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 11745452171) (lf 7379562415175108132908) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 7674485120582419595272) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 8560262135479863541828) (lf 1941613) (lf 1941613)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 1144014371850010678) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578662) (lf 8855446057362144362542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116164759) (lf 1098959682335047692) (lf 135804116164759) (lf 135804116164759)) (lf 139104933028069)) (node (node (lf 5301985295) (lf 1135024762163740739) (lf 5301985295) (lf 5301985295)) (node (lf 17114341567) (lf 9298122889031309770816) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 7674737325460087685134) (lf 1843423) (lf 1843423)) (lf 1711436586065756220)) (node (node (lf 15369347237) (lf 9371846801737359360040) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745161) (lf 9372063014101892137072) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 108862657576996) (lf 7986798631) (lf 7986798631)) (lf 3539277)) (node (node (lf 1062952877763674276) (lf 7896125292435443646508) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197556295) (lf 7305586267904576503816) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823949) (lf 129755660517446) (lf 132507057823949) (lf 132507057823949)) (lf 864783498371137576))) (node (node (node (lf 2617434119) (lf 1144019866924638272) (lf 2617434119) (lf 2617434119)) (node (lf 12416639145) (lf 9298023804341949300790) (lf 12416639145) (lf 12416639145)) (node (lf 66526426882121) (lf 91268860657676) (lf 66526426882121) (lf 66526426882121)) (lf 136905775538391)) (node (node (lf 14161191059) (lf 1135043458626453624) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 8855401035659521736776) (lf 1614019) (lf 1614019)) (node (lf 15101272273) (lf 11007066148) (lf 15101272273) (lf 15101272273)) (lf 1148555359906676926)) (node (node (lf 8486322024707295297670) (lf 9150548923247225389096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013001) (lf 118757188919384) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820840) (lf 127554489745446) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359067)) (node (node (lf 1071961176664260774) (lf 8855446056262632734764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965263) (lf 1044936277747367944) (lf 7583965263) (lf 7583965263)) (node (lf 69826438324303) (lf 127557845188696) (lf 69826438324303) (lf 69826438324303)) (lf 864785697394393132))) (node (node (node (lf 335881) (lf 1144024269602144328) (lf 335881) (lf 335881)) (node (lf 1548467) (lf 1144014369366589494) (lf 1548467) (lf 1548467)) (node (lf 136354476007638) (lf 8560226075896518934540) (lf 136354476007638) (lf 136354476007638)) (lf 9372063017957968232630)) (node (node (lf 153937533648904) (lf 9150359772062875484200) (lf 153937533648904) (lf 153937533648904)) (node (lf 47834058006599) (lf 9371909871923351961676) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 1044949472692207696) (lf 1990851) (lf 1990851)) (lf 3440925)) (node (node (lf 128105521160359) (lf 783720898397323308) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921925) (lf 16846225512) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789159081) (lf 13960151120) (lf 132506789159081) (lf 132506789159081)) (lf 3178857)) (node (node (lf 925737) (lf 9297978763947629002798) (lf 925737) (lf 925737)) (node (lf 131956429430984) (lf 108860778528776) (lf 131956429430984) (lf 131956429430984)) (lf 1144046262788341934) (lf 878301994572759086)))) (node (node (node (node (lf 1335435) (lf 918834390481076278) (lf 1335435) (lf 1335435)) (node (lf 12684927125) (lf 8855355985369596788782) (lf 12684927125) (lf 12684927125)) (node (lf 65426780905495) (lf 7305550241306580729868) (lf 65426780905495) (lf 65426780905495)) (lf 7986913395)) (node (node (lf 630797) (lf 136347495546947) (lf 630797) (lf 630797)) (node (lf 2072765) (lf 7896125303430559924288) (lf 2072765) (lf 2072765)) (node (lf 16980386013) (lf 6125057700878335901710) (lf 16980386013) (lf 16980386013)) (lf 1121531563521802424)) (node (node (lf 1351843) (lf 7379562412976084877352) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 9150593984532266614870) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 9076734915458884042774) (lf 15906676901) (lf 15906676901)) (lf 3522881)) (node (node (lf 3020251173) (lf 8265006130714777223212) (lf 3020251173) (lf 3020251173)) (node (lf 121509793800333) (lf 9002650693891923230728) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 130855037943876) (lf 68727060930605) (lf 68727060930605)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 918841539252813888) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957927) (lf 9298239972726016966702) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 9076473701182937939980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1135043461982863588)) (node (node (lf 1006739465) (lf 1117015865977405536) (lf 1006739465) (lf 1006739465)) (node (lf 1564847) (lf 9298167925027583557696) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 8560226076996030562318) (lf 1843297) (lf 1843297)) (lf 1139548161054703804)) (node (node (lf 88859811120682653817520134) (lf 8855355982071061905448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 1130512367248523272) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 118758262374436) (lf 15638257863) (lf 15638257863)) (lf 3178833)) (node (node (lf 1062952877763625100) (lf 9298077842039919706156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 7305649318299359805448) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 8560262142076933308496) (lf 132507057627309) (lf 132507057627309)) (lf 1008898681950502947))) (node (node (node (lf 10134560903) (lf 109964249645128) (lf 10134560903) (lf 10134560903)) (node (lf 136901614297257) (lf 8855337975369133785142) (lf 136901614297257) (lf 136901614297257)) (node (lf 794713) (lf 7305793435686459179020) (lf 794713) (lf 794713)) (lf 140204444672183)) (node (node (lf 10000416900) (lf 1144052854756982908) (lf 10000416900) (lf 10000416900)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 114361558532176) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 57727112241189) (lf 9150593959243499175976) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 16845684774) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205353373736) (lf 936856486981271620) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3539291)) (node (node (lf 4362461229) (lf 9150666019036560490540) (lf 4362461229) (lf 4362461229)) (node (lf 7583965261) (lf 7674728314962298044424) (lf 7583965261) (lf 7583965261)) (node (lf 69826438094895) (lf 135254426697816) (lf 69826438094895) (lf 69826438094895)) (lf 900827139401121836))) (node (node (node (lf 110512261111941) (lf 963882483530252364) (lf 110512261111941) (lf 110512261111941)) (node (lf 1564843) (lf 9371909859828724056118) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 114358605185036) (lf 778323) (lf 778323)) (lf 2039929)) (node (node (lf 2326540) (lf 7084333443002902364200) (lf 2326540) (lf 2326540)) (node (lf 98531217821735768159698950) (lf 9372026965513663807564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 15570468968) (lf 7315726437) (lf 7315726437)) (lf 3178789)) (node (node (lf 128104447385737) (lf 9150368781461153497132) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 16846340214) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 16376070260) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309933)) (node (node (lf 1466515) (lf 864786791201767470) (lf 1466515) (lf 1466515)) (node (lf 16309215443) (lf 8781587002582412951560) (lf 16309215443) (lf 16309215443)) (lf 7584211053) (lf 900827139535339566)))) (node (node (node (node (lf 7158066364012550996100) (lf 963877534855512118) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098981675520901268) (lf 1116988373153202222) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 119311441748119) (lf 78074720927756) (lf 119311441748119) (lf 119311441748119)) (lf 16577880243)) (node (node (lf 112711552835717) (lf 139646433083459) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362592303) (lf 9371864829330008408128) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 91268994875406) (lf 6510338135) (lf 6510338135)) (lf 1040507)) (node (node (lf 10773096719422698307588) (lf 8265006128515753967656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874309) (lf 9372026971011221946454) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 130851950936086) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 59926403915789) (lf 9371810775139363586092) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 882786899952435208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016382146554406048989228) (lf 8707800060372300988486) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3441023))) (node (node (node (lf 13221798021) (lf 963877535526600768) (lf 13221798021) (lf 13221798021)) (node (lf 135801968320663) (lf 9372080992216517935150) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 7969732107153134878732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69827109511223)) (node (node (lf 5435940873) (lf 1144037463741677664) (lf 5435940873) (lf 5435940873)) (node (lf 175926223028284) (lf 9372026958916594040896) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556818520) (lf 9076770939857856561166) (lf 193520556818520) (lf 193520556818520)) (lf 2089087)) (node (node (lf 127005875314855) (lf 963862685006020648) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 81373256704012) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 7674728331454972461094) (lf 16040911015) (lf 16040911015)) (lf 3424597)) (node (node (lf 61026049777679) (lf 1080958476085739564) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 7305658325498614562824) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 8707908152260916215888) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 1116985077504344104))) (node (node (node (lf 11208351879) (lf 1080973869248479299) (lf 11208351879) (lf 11208351879)) (node (lf 136902151184553) (lf 7896125297933001785398) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288969) (lf 8707745985290935238668) (lf 6510288969) (lf 6510288969)) (lf 140204310421719)) (node (node (lf 14429642899) (lf 6715389554328785485864) (lf 14429642899) (lf 14429642899)) (node (lf 112713432342661) (lf 963882476215320652) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 891820488291565636) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 2751766537) (lf 9298239969427482083368) (lf 2751766537) (lf 2751766537)) (node (lf 8560262142083443753096) (lf 1130517868967493702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915945) (lf 936857586492899398) (lf 136904835915945) (lf 136904835915945)) (lf 3440993)) (node (node (lf 925743) (lf 9372062976718496792620) (lf 925743) (lf 925743)) (node (lf 101553901350691461298487368) (lf 9002893888271801679880) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192058031) (lf 135255768875116) (lf 132507192058031) (lf 132507192058031)) (lf 963864884028997667))) (node (node (node (lf 900812293645844612) (lf 1080976073842098252) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2056363) (lf 9372026953419035902006) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 118756651761676) (lf 1827037) (lf 1827037)) (lf 66528306077785)) (node (node (lf 1237135) (lf 8855220874082240544808) (lf 1237135) (lf 1237135)) (node (lf 963880284776317062) (lf 1080981565829988430) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852630117) (lf 90170020102166) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 1044928033423917192) (lf 7379517379178834346028) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082885) (lf 7674476113383164837896) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 9002902928456405270596) (lf 7449976939) (lf 7449976939)) (lf 3408249)) (node (node (lf 16308920467) (lf 9150449847353957941294) (lf 16308920467) (lf 16308920467)) (node (lf 7852417093) (lf 9076770936559321677832) (lf 7852417093) (lf 7852417093)) (lf 7584194665) (lf 1080959579020197934))))))
set_option maxRecDepth 524288 in
private def p26310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3932749c05b1c993a460ad8e909caf016c6fcc53d1c991c7e2c085be8dfb149437e8e571d75071e02b807883870ac46fc414d82da016408c8e930a7e070c0e3814c8e1f01640b68e3a8e071c3c38146fd82220b2437e871f026e3bb417a4237805e3a0a0a6c14d046e0a0279ac05500f53cce03c8f31800a02d2748c111037a17ec7484f2f9d1e1542796c03306920922795c0e9000e01e2794ce8f0aa53c9e76a85509e4b046411d8543029138ee08c8e3a9d7b150475e473d8f1e1cf278fc2c91e3d3c8e73f849301a20ff211fc111026d053e0318119047e053a790c4f90cfe3aea718c1191c613c7e20782f49da704447694e31847238c2779c0611c7938ee2a18ef28863019c71d442b886210aa763c0651d8d10ce168806508660c0a734c4a31cd13c760ce850106ee15fa78dc02f00fd3b8e2878ee29e3300cc03d47098f361c241354f17852a088a78ac6190cd50ece29483b305e53c4e017807a86030b4429b833f06011df608c8e308c97192c3be87029cbb046472e4f118cba10ea787c17901010ba616782e89e1b00bc03c4f0b89b217aa784c02d00f13c1e13881cc9e0b00b403d4ef786963bda781c20d04060a022bfc57f0b3d3b1e29b82d106763b1a780c2c9045a3b2477287018e021c8a1cbc397070e124a215c42b09253bfe21480e89dfb06e405a4efb8c9a13ca3bec70f0ef93be608c814c9def143c2bc4ef5810a02d2779c23b02993bc62c085ea9ddf181429985ea9ddb102c775c22701d13b8e1678ee29dd306441404ee7822214bc11681369dc700f47714ee5822214c409b4e618a723982771c34705d114b6164852d081a0bd23b3c00300261d9a770c111015e04d276fc0031dbb003c06b4edb8e361c82380c7590e013b66244839c884713a42f8441f8846107c2494ed78aa63b563c3876e9da706f409a4ed189d218da21ec66d0bc613ca21dc43b090e10f2722c0671c893b3e28c8e8a9d9b0b3c3b34ecb806a3a9a762c22d1d893b26296841705e9092602b807e848f091c13a82489d8b04447624ec7884e0c0a762c527009e04da761c6190d1219c217ec2d105f93b060bc83530101089603083008443089413782209c63019c7184ebf896610e275ec42505f93aee29285529d7302140504eb7813231c275ac2b10481048e0878027033e048a691c5810b8919ce06d8d228cdf19bc2718672829f150c0a74eb385563902758c0b5031602140da4eaf859e12541754ead896610d23c1c2310f3e1c1e3c187069d5706bc0db818b01453aa6336866b047e10da753c08501453a9608d818b003d3a8e0dc85ea9d4300442794e9f8a620bce16482f29d3b0b2402982f49d3707d41404e99807a035a74bc1190a7e13ca74ac0d1083e0ff2749c16d0a7e01640a54e918aa204d4747c5ef0edd1cde3c387368f331e643cd873a966f0cb41898b369d1b06240e64acb879a2b2a201c4030f221cfe3c1873e9d170b3c1a4803305d13a2627986a90c3a124a3c6c5330ae91b563c686d50eba12fa3c0c7910d021b5e36b878085b70b1c16d4e87804e00ac61347878f0e1c7a742c10f02453a0e02b807a9cff1aa473f4e81858e13ec18f82da9cff186c2494e7d819a035a055c4b505761b3a053c0a7000a02aa73dc6a70962199c3664e798516167435847158ec21d8c38a46bb8d4e0abc25686cd0a760a4c24b86bb0b02020a73bc4ad1ceb1a9c15786ce9ce7126435d4e71879639be2e48dc881071a9435c86bb0c32144c27940818106000c0404e6d807a0b92735c58706d50c1603283049cd313043628e679bde1d6a732c75f0dcf1e0c373430585a210cc2a083049cc7143c1714e61823208e40b7814c9cbf13f40914e5d8a72053272dc1fd050139660fa82429caf1e1c3b746d18d4e1b4272ac515072a0baa729c6f90ee11e2628e803f05cd1c763ac871c8df31e2437c4e51866e393e29b8e4c85ff0b4417f4e4d85a20c02725c53d0a8a073a722c2d11c8937ce094801e8e6b37cc39a4e498b02179a723c6a7029e14fc2a186d09c8b15141804e438232053a720c18903a538fe2a08e3d85a20c1271dc2d10a8a0c12717c5b71c5d1dee24a83e1073d1cc63cd87308eeb1dec3ba4e398c3218da71bc4971c6b0a5c719c6a50d751c6e3c4871a9c6315140a647458f361d12717c3e3074138b6376875c8db31b6439a4e2b9be21d723a5c7630e951d2636b87488df71c743ac86fa9c530a4470846cb8d4e1b2a713c71b0f121dc2712c5810b81388e0c481ce9c4314d42b9457d89ae19b22bdc57b09ae15f270fc4e309d2179a70ec4d709b2179a70dc6db0f293866049858f1c21385e29d866c9bf70a246fd4e158d3e12a42e486c09c27046c08e82809c2306240d94e0f83e207944d24e0d86d2124a705c6a5053216f435e46af8d3a1aba6facdf5057d382638986ed8f1e1bb2703c1271c0b0a540d6476989aa0bd43b487890e41380e16982d50925380622383f3080d37fe1f9841a9bfb08046fb4dfb8b2e1ac26fcc1f51bef062414a82809beb37c438949e5853e0a744f247678a320ba238bc6f70bdf1e1c37e45ed8bda13842f746dd8dba1c5a369c6d30ece13526f9c7790f41060609581809be31e3c3c64def8f361e626f6c1891bd70a540d746f38f321e6c38846db8db61bca6f4c095012e26d26f3c3cb094213026f2c28501f1) (q (ReplayFast.packedGroup 6 0x1b843b25043891a122421c50418512025407d503f9b0a2fcc1878d9ca07b160c1b5503b87e61124203436f88f60dbc20250398caa075625886cc83a3075413b81d0a06f16cc1ce503587e61d3a819c5e1205d3cde79b81cea02718f48095031895a40be15c86cea05b1e7c361502b892e38ca814c3f901a9409e1498e32a04b120421c502380be051a810c4b11ce9407e067901d8c3a0ff280dc7811e7540663408fd50d85405e32b86cc9f9f128c7e7501586c60df2809c3f3088e106a808c6310d71403e2d885a509e53fce2538ff2a01b0a843614ff589523fd2805c7971fb140263a5841a8f330fcc223863d080e1e643614ffb892e0a6425682b51c661b3436785a91ff53fae14c8feaa00f049c10d50058b961b12801c1f5043d400624483a29f971a047e586ae9fff125c35c4feb892e3faa0a4c53f02913ff62f082b9039e017c0e94ffb8a76020a7fccdef0d893fde37a87429feb17243624ff38c7a1b0a7f8c28d0b1e1ac27f7c12704393fb61b183ba9fd716d47194fe98a7619aa7f3c54105f93f8625483631fc13f962c781b29fc7175c3624fe18d8a1cd41dd4fdf84f606ba7eec6290d5d3f6e2548fd09fb318a479d4fd78f12317a7eac6d70f3d1d463a887a29fa71924361423181b608c27e8c2a51f9f18fc3614fcd9f920dea07ec09b01f93f2e36b879081db34040764fc98e561bc23a5c74b0f453f1e2a08e928e5b1cb43ca46858f221b5c3424fc58f261cac1be4d018dda1b925d7c13903992eae03282fe808b01145d7805300a22eaa5d7c045177e013c5d74045808a011c0248d00804f14240134fc38a223f0601881309f7f14c40884f7180be3dc27dec2bb0d993b6e25686cc9d3f01846fc4e7980be39e228ecedb1d3d108628e84209f77052c0e18ef89f73018c11c8ef89f6f00e41724fb586660ba27d9c4fd004d3ec628e803f05d53ebe2c481929f5b033c1fe4fab89fa14842fd8f8b004d108601f82e8883b108420e84929f530dfc24942f38a4217e41d482f28ef3143c1a187789f4f00f4766477980721de27bec37d0ea71cac3a94ed38a0e009a0b5c16b1ef914ae2958ed29f4b01947274fa38a120b6a7cbc5371f2d3e861b3858c9f3f07d41224f9d899e0fba7cdc0611c9d3e66349834d0af53e5e19b82249f2b15140a54f319e6201ea7c9c60306261542793c40b099e11ca179cf2705e5389e16d8e270aa1009e01381991d093e46015830d024a394c75d4f8f89ae39327c6c2951c213e2e37c87710aa13e2602985311da53e1e02b834b00f53e1601881c69f0701547824f81806201ea7bfc03103613df629c85111df2052c0e181309ef709dc0d94f798a3a04c2180c05b06013dde02d8e4e9eeb00c403c4f73867201ea7a7c5271e9d0e9e293815d02210e861d08483074d3bae2f78efd1dca00547754efd8a62014c2f78efd02213dc60e4853f1c8539e60e48e789edf0acc1224f1f80a23c7a7b6cc9b018234c27b5c1a50b0a3d827b4c2a905893d9e25f870d0eb93d960c884f29ec713842df4f61810e064a754c53b1d513d7e70e878c9ebb14cc28586050ae93d6e28685350d0e15d27acc4af09a13d5e257849509a13d5615a82809ea714f471e4f518e9e1baa7a7c4fb0c0615443b785ef1e393d3624a839c9d0300a47404f4b837604427a4c0330a1e0b9a7a3c1f504393d1629a868d0af13d0e019805b00f53c560b8805900f9155e29a86871e29155676d813489a7155c26985548a9b1dbc2a64f4180b60bfa79fc4b502113ce61b480909e4709ec1254f218a4a0bca78ec04b0376149c0884f018cf2153a764c7011dc93a061b98e809d233a4474f4ea99c3e19aa748c7250e06044273cc53f029539de2a283029cbf14dc1814e479c063c8a21ec53b087937ee2a18ea88f37149c748478f8232391a3bcc2cf1e711db618b8f208ed717dc78e476380a63c023b0c2c91d911d660878e5e8d771a7473c46b38d7639da17ac69d0d6504860878120823f043c08f4125821e049209ac2c905e9044608881348d8f1a7c36346c38d3e1b0a360c69f0d811c6634e8dfa85ef0b2417b46b18d3a1ac2362c69f0d891bd638c86f48dd31c6437446e18e321b823a8c7630ea11d5e3b187608e5b1d8c39647238eb21c8a395c7790e551c9e3bc87268dbf1de436f470d8f1e1c32385c78f0e151ca63c787288e9f1e6c3a747058f361c1226ac76d09a91d563b584d488fb1d5c23e47538ea611f23a7c74f08f91d463aa847c8e1b1d4423e426b8e1a09aa385c70b04d50ece02683b29e7b015c7844ee580a63b92112c2d10449048e28181229d2b0b5474a4e9f80a63a7a735c2d31cd539ce3528e729cdb0b3c7364e55859e3952731c2cf1cc5188e35486228327046c0c946c98d4e1b22366c6a70d991b3e35386ce829704640a54149823205221b5c2d306d504c608b8130828f04640a342e5859e0b92175c2cf05d51636355858c8d731a9435c46b78d4a1ada35ac6a50d690c0e168830287fb0b541fe46bd8d4a1af279dc28d0d5d0b9e16782e685c70b3c17144338a8210ca730c0631cc139ee15a8e7a81571a9c0554789859e1e22705c4991c153ce61c682e69e6f09ec13b82429daf007c272814a85e314941648ed705e138c60b68e309e53186433a41b7847a3b0a09bc52702223ca409b41b1836209c40db4eed8a82) (ReplayFast.packedGroup 6 0x16477c506f9e1241ba8d0c6d30bb6177c8ce90d0a33f0a54162519d8d5244d28cdd191156e466614a9197855a0b128cac00d0145464e1838552a3230af40865179857245e286ac06f128137fe15b8df68da716c486a465d856e17848a1912c8c8f11246ff46458cba039c122437586ea1ac22a6c6450c8e1b4c2a6518f9776055c601517b83ea45740e186a922f546361588189052a049c1278139035e388c302817ca3170a7415f518981b61924119414f896a0aec0a7518784f6088a8c2c2870d5d460e33386d0a303084c0d7517f895226f28bec5b5205545ee0fa81c305621aac86c51798bca178c89a4f3f8156176479f517787ae2b9a8bace030105450e15c85e5039e150c878414f829e450c87851738b6639ca83ec28521553f8e2548fe29ffb255c4878fdb128138ee027907c8f4b0adc0c485e11ffa43c471d8e228dbb1b743d251719c8a10ea8b7c481091a0e928b6c11d227145ae4aa90e1126945a604991678d62386c7df51659be21bb47df86b10126163c7c6500188fe40028b1c5b71d4d45862db8ecaa2bf1aac0c68280a2bb0a5409786330439456e02a807ca2b318e47de515783ee37da8aac28d22a203e289ec0b322793f2e314845b1f951cb635d872d21d5454e02f80b4a2a3386c79d4a15a15628528a7c12d1d4d3ac675580031d61453609781aea29704bc0da5149816a1a8a8a3c097228b1cac87450eb8b3a43aa3c7c3f308f9053e0a7878f00be1a8a785c4d71e15450e7b8878f00c604228a0c0db01e13d9613d82711ec944fe13d8271043944f6058801ea27707e4311513983ee007a89bc5e30bca0ae43539135852a37dc70981f909e544ce2b18614a1db18a422d86808ccb19948765131a202000c0198e3d06b944be0f581e511d544b60e7912503a544ae1b38369032544a601c835e9ecb384c7b2828094d329a405789eaa24f017c71d512580be3be2891c261024e05fa4fdc9fb03b6247a890c56b0c25447e0fc8280a23b0b3c1688354a237136c26b8670a2330a04709818d09e5445e8558934a22b062c05a511380f20d62871c29d057e438c389511186ba0d5401981c6a21f071c351510d80720baa885c01501d144260f581dd11f92ace55981e9132d441e38b8124a20b1874279510387260fb2880c35f06aa016c71e50ff80b2051a87ec0550d4543ee0c482951bfa06b287cc08b032543de0f881e5139d43d614a81af21e7080414050f1896a1b22877c5e509e543b633084f2a1d70264874c3c520291b7636e82be9f43178c7d050e78cae3ef2872c2b30501438e1438df11fb943862ca86b0a1bf434430750dd824e37b286dc7191c36410286cc4f30ca2050c12150d780de03ca328c6510cb613ca7b7c1f51edd435614a812f21a706240d750d18bb6177c2794e698d3e39a211ac30d04690bce18982f2a107149c8414f918a123e427c9c5251f253d3e18f8f4ea00b0a9c802509f89f2427a85ac3c12029413624c904ca0d3143c8344fef852a3fba7d5c1611f553d2e0258f4a81fb0a2407e4fd3854a3f4a815c29721693efe14680fa9f4700ac7d14fb580a63efa7bcc03d1f693c760ad8f1c9d7b0b4475e476180a21d827bbc5191eed00fe01f8f789f870a4c8154f4982ee3f0a73bc34b1e91019e0338e76a19f0ae42f2813d1c4543361e984c0a19738b407c50c9851a431e37680f8a18b0a3407c4eb582723ad27e9c4a71fa5430e25682b50d99430624a83e509a142fe25184bea17b42f427986a903f237da85ec13d0bbe388a85dc49f097d42e62f080aaa16f12fc73386c2975f0ac45d74fbd896a3ef223ec36308f942d631886b6a16709ec1378127035d3f7e14a8fdf043942c614a825d024e3f7c7f750af850e3f72648c40d192142b62de8e72a157025c07d50a988261c3277dc6531df53cfe15d84b501561b342ee8efa8d470aec79f4395870a0e5424942698a2641ca11ac52509f608d422d8eba846b1dbc3c3844920e908ce11a826904651a8635086a30da50e9e02383a69eef00f41754c9d86963dda5c9cb9302ca056464e4b93970e056c5c950a7970e054c5c250a59202077449150a3884a19ba850c53d0bcd427e29186790aa54276234869885e7014c179509b8e360b6a84cc0031c99425e3b38e4c9e5f3cbc088509589f60c8c3cd4e9180a63a42751c53100a617bc7518110a12700ac2848e84a12316dc0514ea180263a82748c5311d21423e2df809f0b810b6e27d82da835300dc0d4508d8cce092a0d4c517035204c277bc5351ded422e29d85ea9f33182c7cc5089805e035a843c7171d09421601680a2a10713dc0ae8550a1030a343584f9580ce3e5283fc65508691bee01585090df6009a836c51500660d1483646fb8df60b6a777c5811ddd41f638b8110a0f7002c279507989d2171283bc0530f353ece0b08fb2a0eb012409a50738b023a5a838c5230cfa154a837c12d035941b61c582e6a0d713842e25069868e1a4c2bc47778c120faa38ec7770e3a0b6a833c539029541962b78358a0c70664830c0970fb5417e2d185af09e5417616a82d1086d416e259865d01ce10e282cc0df01ca007a82bc4750875415616782d30739414e2d685a109e54146316863509e5413e2518fcf1cce12fa826c5b307493f3e1528fcea097410471684bea0930f342509047a082411671684c08dc3))) (q (q (ReplayFast.packedGroup 6 0x41be14782c4a05f1bbc37380ee9f7712cc07381089bfb15043364d018a8619b23d1c6db0f4525ce8a8904091fb23f40ec81db11d523f647e81e312e52e9e25a8e02973711dc39e8406828b05140864a699c120afa51ac8bd1463340407a49fb9e1200b48ca494b80aa01640e649418d4a3ef405584b50a7645d2495c63f0d0122fe88489fa828b0a540a287a584b2465a3c2c0f51a0203da0a2c14523321e943c247b98d4a43d23d2c18905561a9414a90ad1bfa16d46fb90fb04061e9449a895507ae0fb467947a5855609343dc88bf0a7e1e9245fc189039a02cc78488be8f730624155824d04b6073c7598b9b00be3c244a047858f0a051414a90ad126a466412d895708b6093448788fd0f72025c07b86ef0dce03d4078807101b2036c495894b0966463c2da8a35204e28c4240853d0a7610fa51ac5b5142a156c518ca25052a1adc6fe8a310c5a063483d4a31852a42b435b82131d551ff614a820123611e163fe9199049a096c0a282950b6a45cc51286b71bfa085431682130236062c0c681b11d5600b4005800309e646dc0a387850a66385c05a8b9314d2076c05e8a31146a18fc5d347858b6a28543c286109dbb0bac7d88039035937f614a91810d6d378627284eb0bcd2e6e0c48539173644b2664c295025a46a25cdc2950f1a3d748a64b19855e0b12517c02f1db9289614a86350b721ada50ac5b50c1d22f604b80f68ffb076c0f78a2e8f0b156c1f441f3851a42aa0a2c10d055a05120a7c3f70c9e18ac89d4149896240ba0a2c10d0292053c8cf8259117a093412d818903e61e940a285390f0a1ff44a0c06f167a300c6fb816104022eea3d2c1891f72449477c912d0212004c3d28941091627ae2c090f49283467474b47fd8ffa256a45ec1890d4e450c0e18fbb224a018c35147bd861a2f8a3d2c003001a0a5409781af035a16ec051414f852a053c0c3c2590589053e0a48189039a02cc71181f3233e096c12687850f7a061c3d2814e830f388c45f818712b51ef671188bd0f7a22fe0379161167a37f23dec7bd0f72468245ec6bf1c3a1e343fe88bb80de2f140ad8c028ffb3ff43ce828d22c91e1614a906e8efb07d412041878d4e062414a87bd22f222ec09785bb035d053e45f88bd234105268cd8187021a096412d824d02923c9487f814f0efa23f44f58a31146a18fc0378c0a8efb1df40ed895a8efb076c4ab890f128218fc2eb8de0830f061c086423380ae43f20c3d19b03e61e14126825b04b2061c8a4818700de076c1199161042219ce0378ba8846728c402b805502121a8c2598a35144a19bc31f8672830f23f44ab890f0ffa2854119818701861c2658c8fbe830f0a548af88fd167a0a040c3918f051a23f4151869d236a2f1407f8b9b176616c411481b104d6024c3be423391fa285414a80030ffa0a3448782a30d3a04bc10882331992030c7df86eb16a20a040c381a10e12313c1148c389993457c5cdc8fd17662f1406d81bd045a252c6038c0b0a763a8432f85f0942b243c4ab805700aa042435184b31282256c33780af0c7e33123fec28d052a09ec1008b9a8f0b466c0f9824d04b609643fe8785199201bc0ed81ef145e28548b0cbc502a62eea50ac28d052a3c347848223036218942c785b705ea386c50a4cc98ffa0a54664514983b627aa88ac58f20370a348b347858ffa0a5447e8957121e45a466491ad0f0a00148d982230c4a45244ad863f1996406c0758ba88f0b0a5466488fd0f721ef48c791bb01b6252c2598109222a1e1414090291d49445614a9115035e45840d651bb92ae0a348d7c0f90dde1b9c22d80f0a35b0a3414a8f0d1e12088c0d886250b1e22e417a5169921e0a5407f8cc922d246b4140818b235e46cc1118625236a030c8a88fbea37318241ab51b78bba02aa8dacb9903762f128d9c28d006a03e40d886f50b1e18a43cb82f4a35f1ee43de801f20b203344a582230c821144312901aa2d3036403580ec99930a3413d8b9b835e45a40d647fd852a045c09682130402084403c82331992076c3fe89eb00de2cf41408ea501aa0fe451280db1735332603c87bd12ae243c3c282811d4a03541fc894b0c52036c66447858f7a123c8d680d5003e021459e870581862d2a119c11701b203fc8d787fd11fa27ac518806f167a0a040c59059144a190422880f30dc61ba438287850466056c34151b183460a028d7c1db01b2045c3de8957121e46b4140818b034241644a5864108a246bc06180bd183d46be07986e30e0a08cc0dd8b98a35b2cf48d5c0bd1699424684881aca337467c086518f83be076c4aa51698b1e45a28c4c55d09e545ae13d81aca22f01bc8c78bc4a017035c10d4f3394f24312595c54300be052a594c5350cd92c9e14680f916331bd48054b0787fa124a53ccff7207528ce1538ff281db0a3407680f891770a3488b8e1b22d5081e103828091731e5436d90c48efb1b6c7df465d80aa3cca117c05701d107ce8c88ab723360b04519818923222adc8cd8259049a096c5948a7912b222ec45c829503de2c9c32e91a11656073c7598b07054a18fc25481330efa449c361879f0e0e08cc8c4822f01b22c640f984b30502123c21f51a9805a06b2837d06f00f128ce8c88ab7233609644ac81db1465469e15582c49fbf04bc7ef4f2b80ae3caa8d2c00701d1468e0e981cd0a7e) (ReplayFast.packedGroup 6 0x3f8e1538fe2a30707fc8c1521b804634c237ec0530df93bae02e8eea8f33129c3cc5219854a278a07dc28501f53f7e2868fdea42f0a8415388f69ff3128c7fc84bea413109c90449f185420a7c14e89f0a42b2f6418f8bfca427005406b4ed782323b5a908c0fd12f903ee53480faa41f14641754e1b9c361aea906c1f313c1482e05e80b901822dfa5bcc0c9018e2de2904c0650605481e0068003014148162a284f297032e045c880c3183544361cc910ca3f347dc5ec91f917f92e0605c80bd17013fe67fc875aa40707740f2897aa403033c06b51fb822e47ea8a7c295035e453c0d951ff854239a28fec3271b0511764b1845d125d47de8fb8d8f061e36a28fdc11b035d47e61868be4a3ef0c6c1938d7aa3eb145c2e251f3833606646384ed18a263b442e251f189f641da8f7c50f05d12dee31f864915591ebe5bd80c717951e9e3d381e50f5d42de25190b6927324f449c904f121107de0fb91eca0f3136c83c51ed84fa07e458351eba3d62f0c0a98bb8a3d7057c0ac8d24a3c7045c8f147c983ca07743e44fc18a2e3f02835c4d720d547a6230844d08be2b428f3d1e703d6076c4f951e791f2077448b5119852a44628f2ca9b01fa266a8f1c11902f547866cd8db706362fc2886c5152219477e13a826d044543ce1bb89a08417082c8794f558d4e07d47aa51dd88c2117c49651db84f609c411151d99f5634c28ebc5110a1a3aac0d881af006a461a8eac4b70219474e0ec89f891bb23748e951399c2644e414051d3a3a6076c0ec88e0a3a725a40f188f6a3a3138c26b8636a39f42bc1438df491bb07940ee81eb11b91a0e2308682a217003488551cd89de139433851ad851a1bb46f88fbf0d62024c8d64e258a1638928e5c2bb21ce40e407440bb81763292882c02d1d4d275600289d48c5f380c88284928b7316e431786b6a3331a9c7099198a37f12a405791be9fab3f5434140bb98aa02ec6b750d5854a435212ac2a904a946ee0fd91baa3930fdc24951c78c9e0fdc21a51c58c9e19648074e898a823a228e1c6390d01470603580f2a37f175c7e551bd89c6108a8ddc2571d6942b614c90aca36f0a6414051898aca46228dac08d06d5250615d86a71c26250471951b1802a003c05a49418b5225028d6c58f03614506228914091d70a3447551a5855e29223ddc7bb0e25467e09c82b11c45466e15091b4a3070fec3114f298d323ca434d4ae7812e2b9a8bcd145018e03245c151759976451e05e8bfaa28b31dc0618bfa89db139c27685e6a1ef005400380a2a1df005405150d5894e46c2826c117023205f27fec1b3031a17c212ac25505893f2e1b183c5077509ae06d826a9f770a8415f4faf879e0ed270cc599228a1bc255cc2cf05a60a2c8264ab787c62ad62b7861495670aac524c25f058928d615a918293ab000c05a49d385663eea4e8c293058926f615682530589265e5d7827b1d69261e8bc86ee8f0707147d7426b854a19243c18fd2832f065c135495ba28e1e4a4acc58f0c2903b603780ec926b163c1d0490f8dda23f6389918a8f770a343768df10f7523ae0f98e1b21c11eee7df8e190d611ede1528ff48f47001c00780788ed3005c00480a28d87178c87743f587ea4694052414589fa0492036c10d1ffa0514036825911d5166e13186c28b2739f48ba403b843e00ec10e43f5801a000c052428b8032002c050406d91fa42e447e82ab05160a5c162825b04b209348b98145233e1e8c4ac890f2336032405e81e320821edc3dd89350dd61bc437786f500da01c422d8def0e621cac37380f121aa036c874859b0b26256c1b1869f054a18fc254847d0d8e0edc1fa85d30ed125664ac904108b628c24acc9b112af116c51a478b88b635c2145c145235a0a2c126824f12ad0a2e3c5895911fa051455990b9149205141458997130e27544e889bd050e0a8425482bf0de63f424acc1450f1646b412e8957a25e247e48f899692ab13a427086708f4727440f189568f1746b412d8259028a1e2c4e981e312b11e2e47e814511d642e43c581e30f451e2e47e814511d642e43c5862913a11e2e3c581e312a92ace87b8ab2923f078c48f4a4993a6079455b428b83ca0a2c5248ab9156a18fc7e551b58dba1b128d9c11b0232073a8bac21b22ea04c209ec13d03a146c632486c69dd31aac77440e381c6037400f4063a342018c0e651ad9ffa04328bfc2ab20dd3ff614791a711f91e8e4ad8ffd0f4641023c5c14513a627544e889871e761e2c6f7917f1fa146a62b483eea23f1aa488f495592e62562475d1a911d607a44aa51a983c607bc4e751a183a6073429f8ef8a2870a5c8084ef5a2863bd28cfc095012e26c27d7c08b1f5d4676784802d001a02828cdc06f11d5243e037890ea333126473985a712814656119807aa0f71bb482048fda0f60514086825911f9463e30c857d0c6d08c63208230a3030fe424951798dce03c243dc62520751916159864490f321e443d801ea013129c3248fd308920fcc06d9008a02f0ad480b51758436146c10f51698206391a8b3c2b3048543960fa90e4a25744ac1405165893216cc35e516180de03d28a8c05500f1453601c8eb888f712cc084441b894a1cc43a283bb08f6106a8a4c56b0d3541ee83d810ca287000c75c5109851e2c6287fc09718513e8e1b88fa2a1fb116c204507b855a)) (q (ReplayFast.packedGroup 6 0xe8442a4f2f86e60dc480d4dfd926a3cbc6fe88549e9718948aa4dfd892a3a447428e8916da37f2797c93500160b3c00c836d012e028c6308e8918fd24d6146800b0032110449a88551e5e028c04b90ab0dda1bd43ae87972176420442e82cf18c20dc42678c769e5f110449a88551e5e0a3442d8f4b10ba12fc3ae8f718dda42aa797cf7110b63d2c7974f71894a215a7a5c467164e219a49ac9351e96133c7974f4b9d221254797c85d0942215a49ac935099e217425f8efda1921d7249ac2cf1d22125442e8935097d3b2614690cb09853a4616982cf20aa0e7c2c7809320353a2620091549d0b0b3c5ae8dfd898e380a6fac02d225131e626b84e10b8531c627e85508f1b15e48dc878c98cf0dcc37d451d861214747d14c5f8cb210d262ec28d1bea420262dc34b0101315e1ea8af2989b016403c4c4b8a7e17c2623c3ab169931162b5911c875f0ebc3a745438d521a9c2a1823b0cd91556028855484232d641088b5098872dbc33c8b74988306f447c4b398d2611d259bcb3716720c6c5af4c3f8d561aa41689204983b1aa435385430cd5305e35486a70d1e305a60dc6a90d4e37f260bc541084a19aa60ac72f0dea03da608c6a90d4e19ac336840b044e3032607c63d16ed2056433863f10293036764876a968f0b4474449a989ee17d42a748318b922dca414cb5d061e2cf240fc831103e18f441449a38a7617c24d0c1bd1d211c5e21083e11f61132629881531e961c5c849404d87ca1824053804d1901059e0b98080809b059c1f280a7009a2e0a0c2c15b00a63cba026c3e5014e181c1f385f31cae061402680551e3213244d18c69189a317c292815b09f626824d1c0a7099213dc6368c4f0a4a056c4d0c5510ede056c02a8efd000a01ea264c0551e321322471c19b1d0901360c283e71cae0f94053860713420132264c4c9061a0c5c47144c998ae0c8c26449a19cae31b418683170faa238e2678c5a8fab00cc172404d87ca029c2f9804d02c213f447185270faa154460e87710336048637c812091c713f40b08c4d188e066c2928f8b024101361f283e70be601346268c1d18821f543c484fb18bd01362f984f7009a311c60b87d580961f52026c4f707ce17cc292804d1822303c0ad80310aa21dbc3c384cf1d06306c78f8c0c809b13dc2f9804d189e1f560ad81bb1e5d06161f38e5707ca029c30385f3030a1f546368c430a4a029c0b084fd0aa21dc437c81210336320a3eac7d5062e31b23eac4cf18fd1a860cd8c3e8993133c632418580b200c40b4807c82cf059c1f280a70c12181c1f383bf0b8e17cc0c284c90faa133c0538165009201ac3508235134230540ee88e3168e05fc3c48c448d4302f4292816500920b246388c4b09ee420c797876f03b21e1c4d186a10ed526860b28049046a30544d089a3131e0d8c1bd8fc30e5e26a461dc6f503e530560ec8b47189a31140cd878918752d1e79784f719051f561f28609014e3202264c31b246106161f280a70c120f9c0c287d50a7a37e417e800d000639ac60a8b47099231e419282e518b91326264841c982b0c9c1978c1509920b945a0841c982b0b9462d47d598ce133c1978c64830b059c1f280a70c12181c1f385f3017a06146348e9f1839061605e81851d3e307a0c2cc4718ce056c02384f71e5e07640ee810b131d059e1f280a707ce391463683e707ca181c30480a70be648bc640831b0a4a0124164806b077e171c05e8167030a13dc2a8876f0f0e3c8483a86a103ca066c0ec87d5099e2e0460782350f1230523eac3e70392042c4f9418580d630746388e79046a3f5c0c24167990602f418d852500920b242e384f70aa21dbc3c38f2120ea1a840f28f7102ce042c48b46a1894a15443b787d513421a841b18fcb0e660fcc3864f7183ca066c0ec8c0f1ee2072473c825313e548c618c84cf18f148be0b28c80a45b096c8d3515b8a4e154a797c5271e5d261e4c380f8a023172c7344f878b6e184278ac297092e404274ed0c51c5a48aa6fbc2af0d9935de14a8df722be17aa69ecd3d1aee2fba64ecc9d1b4e360418e8daa9aef36041928daa9a7b34f4600830f1b2134f6185831917c1327664e8d91061236f264ec2ed062248b2343c68d0d1635c43438e9d060e34f478a8d7717a632746b283111ade1de462a915b017232926bbc3071aed3c566b8800300662f4c19583191ade39446b24d3d9d3a1a1c346868b1ae234f401e8cdc9a7b0c1c69e8bd31aef0c646b284331aed34f60a88307193a05dc0b88d651a5234f418885311ade41b43bc8d7518aa048c37b85ef1e963cd46524e9d8d1a1a1c74e8bd3193a35943458d71069600cc78a8d3d00a614c47c38d0b1e3e1c94381808100f6054402a8111037632927c3c6870d1a3a745e980331f0d3a76343868d018631543bc80c91add35de0758d0a8ed714c474e471d86ee00a438e876a8d0f1a1c3468d76a45b36341858da6a457110c85d522980b23c6a913c6870d1a143c6bbc68b1aee35c236ec6dd201935de6ae84011aed121e24384d0a44b03dc71684bc9db3125476c84d0a4470a4c35b4c7198f6133c6385185897638ac79d49358eba1bb46f88fbf2102024c49a47818f024612910c4610985487e1499172a43b0af48ea50678a6e0bf202fc05f20cd3e8615390b69e9f056c7a745b9853216e20c8c1911f41) (ReplayFast.packedGroup 6 0x1f2e1e084c08f1b48743c647b588a6233a3d8c457219612f23d5c45311391ea615d90388f1b47343c687b12172076c3f9478d896a139426e82d1003a004c00582cf003239d485c8fbd016a052c35181c723961ea41488b191dfe34f43c6835b0f6a1fdc42b80af17251ea63d587a903b61f2a3d5c1e303b21eaa8e6d1d5051e473291fc30f195d473612c8b188d970abc73a86cb0962473291ec25b058948ee06d89869f170f547c55109849a442291cc2c105012e9e3538ba6a46f0a642da86b685ab126416a523588ea34f280ac6391f3d0f0e1e19014a46716d48694f69849a3da277fc01d002608f477f52318932450a917c631052e087a704ce0901f148b66c6837718ed4816143918a990707d412682a904810456229888709d6137400582cf003202a42e287e9013603f46308c830dda0dc408a51f78ad618528dcce2d098540de42a809b0fad3b261e6889c9cdf007400580d716a1399e15090b69bcf3f2c39886ea91470f3444a488387aa13021bace67097508d611a888306e90b5616982cf206d08d64518375046a34f400582d305aa00648fb84c70c160f9442a84930d4a09cc13f821110d606bc3eb80a50b3a02645a448a39a7a46e2439c4970d4a379a1bac375240a0dd424b8f589063125c25cc4ad09a10dd600584b9003234f44398831095a134424a80a3003a0dd444e8887079e025c06b8c2890631a9c76444b990e612e469e883109d613942f38375110e227446d83c31cdd21ce69e922e897334f4439886109722312439cd3d106213ac27285e7234a21cc25c88da90e712e444e83cf1cdd20c627584e50bce137441885bf07c2218442b886f0b922dcc76448319d9213ac27285e710e60f844308857106221ba439d22d10e62254451889ca45b13ac27285e7245a48be1ba88c4a45b20c446d888d114716545b84235859e0b4411a8355114648163528ec891470b3c168823506aa0f841ad8019210a114c443809716963b2211ac2d10026002c8fb83bf1d92228c5b28b6d16de01ec59e806f046947de69e8f592373125c8d2c45310d5165e2cb887f0b3a1f8a2cbc5950b2e1f6a6a5c16102a6352a8c3c4ab086d3a36229884c91c70aac74645038a06238a894c49709561342748c19b212513260cd84c8986b105c61a4d3d9d2234f263dc19918f544768fb8319065e0c946be507f8962124a82ec30b062e2f6a69ec2cf05a234f282ac32317cd3b2616982d51d9138be16982cf01f203dc14480931c5e1fa264ec3dd1189216e24a905488a7216c229887990f20b4416982d5193a3a1426284cb06122d942494c9d993a21e41688b6d06162d9264ec2d105a60b3c16a8c9d1d931334263849290f30b4416788a3077e327416784c509962d74701445390b60b44167845310f2110464e487990b60b4482e887906420c247488bee90f34174764845310b60c1c00988791e0a41fc841c30f17f541fe22982d11b4d1ef619387bc90f3114c42d801d0026002c167801905b221e41d0858f1171417622982cf1b1a0b441678d8110b60c1c16783150e162f82803c295024e461c7034fcd83ea0a548034e91860e1c2a70dce1b01f93a2614891a48e17004c005807a822b1d742614113822604543854453877e216c03684531d912176147922c90b7216c036837586ea2174742c4cf098a132c5b48e0290bb21741ba8e851d1213346de4e8590ba3a245b68de7895e380a45cc8b92101220e168801300160b3c1f3835706aa15bc03c485b86ea216c77e84c30982128444184611131366623088c091071274441493588f21302449c0971f992176449885d06ea228c42d806d110624d2449c375093a224c49acefd0981224e1ba88a300d9220e16882d5093e12842518893114211a483f485d86ea21741678375114601b442d888308820d3c2618be10eba1bb40618fbe91070dd4451806d10b624d444183e31182226477e8de69107002c16780190146220c04b8c60926b0b3c6c883751146118403648a390ba1334742485d859e363225cc3e11d210dd642d828d097236641ba885d088211a423589351145217625c837510ba11041468b27115624d61f980f9116f1bbc39f840490bb119482e43758972110445b836d06ea1d7449a8469164e217245bc4b90882420c3ae893508d222da841c3bf210542ee0ce87daa10737c484082cf0dda3efc049858f07423e2e1e688729b333cbc42d84b9088243243ae8d99116e11a449a806c916f366425c8441164e22dc25f84a1113124d649a84be9b3312e41df846b1d222c9c44144b989720efc16882cf06aa3e2c2b5800b00320efc74880a309de1ab426e8637059e420c44186291b323a246ea5083859e025c7978c6089730efc16782d106aa3e2c2b584b920bb2c9c45b4f8b877e0b3c168835506ae139426e8f8b0aea05e40bb86ad09ba007400584ef01ae18dc1104f8b877e0b3c168835506ae004c005857100f13a4624a8e90897312e46fecefd1f4512e624e84b9126a417406c828d130d24d6250849f11250dd614686ed1be20dd47df43d3926a21cc1e98894926b0f041e5887e90bb220c1e0889890b737f442e893505a20b547c58efd0986130424e849f0946216c43784350caa11844334f8b9bfa21747c5875d10ae3f5e2508fa388ae12fa7c5c3bf051a0b3c3768df11f7e420404983750b1e)))) (q (q (q (ReplayFast.packedGroup 6 0xe46098837709d613742e280a91a7a0a4c27285790d26465a054c00b003202a481b8c7686ef13ac26e83770daa170a1bbc16902620b441678d9f1b0e36fc18680a590aa1f5c0058019014a3ada0b4c131022a163c1bb860d10a205a21bbc58f022a184409884e509ba165c2bb8573052637820b4c7d710aa1664430413189d61374168800b059e006418388110e3a170c2ba8359072234c40988169014a1f6c1bb84f71b0a14046374377822a31cc0ce837689ef13dc0058019014a0b442fa887f0fc60264631907718911f6e08a82d1059e367c6e28d871b7e47c46a3439189d6137438e85c310220e421bbc115059e362400580190fb60ddc0528c728aeb204438e8575059e0b441ab8f491a6213ac26e85c30723002c16780191b8e02a4916839118ed15d627584dd0e3a170c40884e50026002c00c8353014a206414992230d2215d412c91a7016a31dc5fd80b71975206627584dd0b86165c6e3471d8daa002c40884dd0ade04c4698800b003202a48318c768a03140438e481182163e2c03646d5822a184a358c6d50d610e460cf87da86e30c4c1968bd486df22d440f88d50c9222aa0a6c87900d9045608a806d029a12541c883e510b616dc16782d305160e7a0a6c36f08260dbc08a806d046a13ac26e800b0032132c26280a3102217147018097059e05345a483711681204670187d384e609fc3e3c2110359104e229888686df0454439806c85ab0fcc1b7874e830b0a8407d414d846a133c11a8b4309961314701411585aa04542e387c71d92128c8ff8e69098220dc408875b1032274c39880ad1f9620ea08ac7d31d920b442098da7059e36345b487c709460b541c885f30b8e002c00c81b9014639a42608c7704c61d746f88f71022a0a4c8d38fc31b8e18149248dc3206e13ec0c28359029a35227e1cc77059e48b485d4115859e363400c800b014613ac26e85c5022a371c200922d0d5e221a7b8c2ab052206248d3820b03593da60e28f029d930b547c54e8d87aa0f6442a4de184be465a446c097111931166c690831b4d214638591cc8f8f0e443c682d5111a1f1c1e088a08f8f1f1c1c8878d05aa223420985c709821d6c3ae87310e5222841b183bb10a218542c780b9216921462e383910f1a0b5444688a106c61f1c260875b0e620eec20982cf0c0a371c9169147003242123e3c3910f1a20fa209c3910f1a104c3e3883f894222823e3c3910f1a0b54209888d0f8e20fc3ae86ed20fa214241fc3bf0981204615082a51021206634f85c70eb61d746f787310d8a1b041508837107e20ec1b190a90769104e251869f0f8e0b541df85c723fe39a42608837054a1d6c3ae88111bde1cc4360883b06c60eec1da870d015a104c4e9883e8f8f0b541c886070c120efc3c685c7174e1f1c2518e690982098c152875d1ee220623e3cba7051e1394009800b055a0b1446d825924461f1c03c8ef90426445a5d3c28f1ed1233e69c815b1a4d213604b87f788ae48923e9c3910f1a13ac27285f085ab0e443fb82d507221e342e388db094639a426085bf84c6432a16ac391077e0b542298ec88837110422a8c450f690e46467806d1bc2491420d85bf1bc20e4422088cf00da130c3ae86ed174e1f4c24c84531bca2132467cde124960e423e9c4c30eba1bb46f287d301fa20da43bc4eb09ba21dc2e1441b8b7e37841c884eb09ba233c20d8fc321f6170a20dd2511bc201b420d83910b7e233c14982af09d613748cc85c308ea0fb474682591ad549466f083910b7e233c2c782931ce601b41458441059e130c3ae86ed20821f6c1f6922c919f1104925806d09861d743768453119d493622988c4a227128482545978b2e23143f48599110d43ee1c884cf11493f9675186f71d213a3627284dd05a2004c00582cf222516fe1c88e851bc213ac27285eb1d1a006400580a3021a062415c86a709d6137414881b30b7e43ec4e84e8d9fca42b427584e50bd606246f082b90d4e3a341488453174e4934927d0f5058949361cd81ef1c0e1f0a746c1f11d193f961c8844109d61394926806d08a6231414c85eb112a128425e875d0e5242b40c4800b0032028c43f80971fca43a2926ce850721492e2658ba6916b207c31f86411169492616882cf1b1a369c1868dc2a397024c07b51138aea444a433c8bd11190e4611a810d2396219c11a806d09d6139422992490bd6378444e90490fd20a445d38391071e3842924d1cb09322e9c6f051cb846a0fb443348db88a6236a87fc21104fe09cc0d74867846a01b427284dd05a20b3c6f0841b10ce0d5c1aa857502f2228c6b74867846a01b46f0841b1a7a21844338857079611546de4c9d84c603e2452c4eb09ba0b4c167828b073e0e8443bc4990b81106e3c684b7003a004c15d8ba721ce40e48e5841b09320fb400c800b0146007406b88a507ba327487f8876993b127c2268cc701b62064458c0972449229641188a510fe036c1ea8cc688371e3415d91d521ce12d473a9039003a004c8e58df70c720424229882d1162327405685c7093e113425e80db0eb6106c44e5247851e48f2922c78d11470f74451524387da36f2404c4531011473616882cf239a40fc186924186362f5a91ac68b1f79473616882cf1af21ef46ce4a31946203e277fc625246d2e4e1839234919f41043f447f7a15a2ae23f9c2991c65) (ReplayFast.packedGroup 6 0xf4c5ae407f96ee019c5b2821116aa09fc139848b04f209f42478b53087e105c03f8b5704961d8c116830d06262d745b4906d035e2dc40cd898480ff019c5b28b5902da0164494807f061a00cc5ae41bf842205845aa406780ce02de1678b5080cf019c5b681bf016e2dbc181cee316a102de5a881bf00ce2db47bc84d7016e2d2c11280b9169902de0df8e6d016e0e345b4832d167a016c78240b784222d5427e81bf00ce2db42098b770922121405b830316a610645a88f790a2a39b41d18edf1e0a114c59e44198dee1be42f787711d8a427c5ab8b750232146461f430380ce2db40df920909ae3de45a840b788322cf45a881bf00ce2db47bc84d71cda08941c68b4d016e2d2a0dfc06716da104c5bb8b5d060606fc59e84dd09ca2dbc291821116aa142401584cf08ea19dc2a9877109ef1be409244e59f2e46aa26ec1bf167a03245b441bf860606fc20c8b6e897708445aa8c671e0a2d2a20cc05b04222d5472b8f0516e63eac5a5430396ba104c5bb821116aa0c0c5b78327167a016c7828b4b1d2615145ab80270dee02e42f78b4d1d8a03fc5a9430396ba019c5b68b59037e2cf41908b69099e2ce20dfcb5900b605e478d8b5080cf019c5ae8b5908022dd410a8b5080cf104c03385450a6e2dbc0df8303065e2cf41e9c0331d050c0e20980670a8a14dc18181bf96ee2dbc33e8b570882122c13c827d091e2d4c21c824b082208b453983d30d29019e220841316ee08445aa848b091e10645b784fd037e41c43b785ef09762d4c21c8ec500ce2d5a25dc413083206fc181c303167a08445aa8b7716de13f483887710df2114e01181248607019478c41bf88262ddc20c8b6f0cfa148c2208b590916123c1978329167a2da402d8df920da08941818b7316e22d3421c89a91c621dbc5ab85ef037e012c08844198d561aa42878ea11c99104e2a084131d262cf2209c43316a62d6460b80eb16d90f4e7d38b50875f1aa43538b28874b002c08c86ab0d520c5c1858b6f16ba14e428784f2872308445aa8311062e0c2c5b48b6f16ba1de48368b4b02462dc2169c53b0d521a9c70b8675081604d418b868716dd0b3e0a8821116aa057c0a98b3d24522d5a145cb5d16e208445aa827f092209cc2428b4b036a0e940cf90f284bf002c0d981af010a37ca10dc27b04e2086a11acf8d007d0536142918a803318f48064013894e1a7c1f984bb0eb637bc3a286c1075e1062005c01300da08d4742801300da053443983bf00160b4c16780190f560f3c1e284130ef6216c05085b724990536009806d04be053442b8453078a21ac42a8feb15710536009814c84bf097c43083c91129097e1e783db10ad095638a8114802712dc009810c84a712b43644115850a3eea03ec2b50d9d004e08a8013003b12d473a40138026097c08588a300d9004e009807d003a002c00c80a3111a02a606b8c3080fb01f485688da8027004c03e8253051642b43da825501510a2e12f807d08a642b44624253821601b4251825f04a6213443f4253821601b4251801304a60a2c2e587f9219a0dbe3ae86ed11790a2e12f810b022a0fb46e4425384be042c036811507da39c412a88988153042c03683dd11b613ac4044013821601b412f8253002619dc03e828b0d4a0dbc0548d9911963e8482788010386208a1b7c10b00da01f445084611f42413c3fd81c3103502a6085806d0152097c451807d05a60b3c260875b0eba37bc3768e1508c2219c2de8499074a024c912428b821601b41298677174e0a2a129c1150155029615482528027042c03684dd0026097c08a863921e20ab433b846109ca0dbc14584b30d4a380c24c839107a6130c3ad875d1bde1bb405284ef10cd13961268e58802701f414884e5003a004c00580191c8626f476b44ef8946401226ec6390cee01f408a84e500260aac759841b21e213bc03e8189022a3acc1558291021601b48cf828b09ba1a9414044ef9df203fc12944eb854e404226ec00b1c0e42cc2de8ea688ab0abc4e8441b8556388a1c8c7ef100a202c1bbc455209d097e03e8291232e096c12f425580fa0a4412a811509ca0aac0c48ab32259097e085806d0f1a01f408a80130016097c3da828b11b6118425184bf0eb637bc3d58fe31012467c03c84530f8601bc1268b3503850dd6251888285a30dd47e7428b8f6a236c230904f08a620b212fc07d001616d490f922305223aac109919680fb042c036828b04be487c3c6807d077e115c05484bd0eba1bb482090612449097e168875d0dda1d6c6f78377096a097a1bbc10b00fa0a2c73783ed0932380a168c10b00da01f41df845709850a2e085806d08a61fa4824889c84bf03e413182890fc61f747fa87ec84a709347cf4169a0f61d72098c2931491029646588c11f9e208a03ec0a500fa042c03682d3059e0a2c1cf83a1026212642c7878d0152106c25f875d0dda37c48408e2e814b01f405288a482630b4c167839f10ee0e82054c4a3107d0296052810b00da0f6438582d1059e3112052c07d243e469203ec10b00da04c4746813105a2004c00582cf02d202a46cf8d8704a601f40524253859e05a40548d8705a2367c1bb8131022a1394277839102f2097c1298bf50d9619b4187886f102a377a1c8c169015235aa052cbf5061e0292054c10b09d613742e18377072215b40988b930151)) (q (ReplayFast.packedGroup 6 0x3cfa1d9c00b22f50ebe0058664874f002c85e43a580163bea1c8c00b20e50c0e005900e85e7002c86c42f180164342169c00b21bd0b3e00586508517002c82c427d8016414a134c00b20bd092600590508477002c7fd4239801610f2113c00b1d4906fe00586b28107002c0414137801613ca00fc00b003d04d61288e588243148c27c8f00821f128c35840b7806a3ae203fc0571e09019e59b8b6716760c545b0405d8a7e07242f8405180a2017451385c9145901762eb85cd163d01465828a1b0b962bfa013c0b7004d012601982e8804f009c5b7806716ca2d64245848f009201443468693022210d45b6813506320c2c59e8b5d02f200cc12440518092009c5b7806716ca2d6424586a7091e014402e807f16da0c641888b3d16d205e473b8ef70af6258c22e83e5086a113c58d407f80fe009c5b78b5900ce2d94024805d0a1e122c353848f1e8a2ddc0878b53087e105c4a9405d84222d5413f82730d4e2d744148309061605e45b48b6d1f3206bc5b8819b11e50146024802716de019c5b28b590916123c02e8535075e014411e843700fe04da02ec049004e2dbc0338b6516b2122c247805d086a10fc03f8121021f3cb459e831516d21de4382407f80ce2d94024802716de2d640bc8303105101765bb807f0092009c5b7806716ca2d64087813500b904de8348120826b2d4c5bb827904fa0c641d28b3d16ae092c0bc822d1219043e03f8049004e2dbc0338b6516b239845ab810f129e18fc77286ff0df211c45b6831907222cf2090cec11051043e0138b6f00ce2d945ac8179167a0c6402e407f804e2dbc0338b65081601445bb840d00bb11c45b640518d521a9c29a866a8093009c5b7806716ca2d643538049081604440288b5702de30744978c0f125901460058b5900ce2d940138b6f0092044435586a90d4e01445b9853300ba01fc279810f10d90446346869316ee10345b6410f88161aa4353866b181e218a03fc53304222d54355850f0a1615945ae8fe516e10176005802716de01445b985330092102c0338b6504222d5435586a90d4e1ecc49784f309ea143c5ae807f0dfe3b9411386490cea2dda028c0510b8e04cc13f8279039e3102028c00b0b8e04cc0138b6f00ce2d94355827f0d5209e435381cf037a26843fa8a0f0b9246245044049804e2dbc0338b6516b2012402e8b730a5201443928703021e3e245ab410f8916123c730843f086e1a3c2a140518ed604d45ab80511cc22d4a02ec00b0092009c5b7806716ca2d641088b550d561aa4245848f0a6601743d984f309ea143c5ae807f0e421dac5ab8e61087e489c2a1407f805613da02ec5330d561a9c0b7817916ae2cf429880530ed61c943818111037203242f4860916d101260138b6f00ce2d945ac892902de05e45ab8b3d0a62014c3b587250e0604442958b730192077c5b48609159d009e0338b6505922d641088b55021e122c353848f09fa009c5b6831700922dcc02e8b77086a103433e8ad315a206fc49482f104ae17242e7854d14a501765ac821116aa01740ab816316ae1c3c59e405d80922dcc0338b65004e2db45ac805d0a862d5c0338b6500922dcc0138b6d062e08445aa84fd20ed017618b852504222d5427e86770aa61dbc3c38f1f07662d445a98b4d019a08f402e86fd01d22d5c205870f20ea2cf2024c06716ca009c5b683170a4a2d641088b550d52122c353848f00922d5c29f807f1bf608ec38786890cea2cf45ba840b02c641d476a876c80ff002c35486ab00ce2d940138b6d00922d5c74b83170a8e122c2478b77086a103433e8ad10c661a52024c31704222d5427e815700a601245bb90711daa14b2024c05304222d540ab83170a4a13f429d8c110cee456c09b876f044e1e1c169402780ce2d941088b5509fa151c5ac86a90d4e06fc013868f0a862d5c0248b3d00fe0c341898b5d16d241b45b885ff033608e470b82271dca048437f423984222d545b8819b04fe09cc0d78b5704f22dcc0e7860f037a25d203fcb59004e1a3c2a18b57037e08445aa84fd00ce2d94608853b20ee2dca024cb59004e1a3c2a18b57037e019c5b2852504222d5427e80230636304426b853b16e60bcc5b480491e4e41d2024c21116aa1aac35287210e461be43b9875918e206542f985f50b822dc2013c1bf00ce2d94292821116aa2ddc0138b3d00460c6c0248b530ec21c8439186f90ee61d640f48c708093019c5b28027167a0c6c1088b5500462ddc0df852509fa151c164810f0d4a1a9c03f8b5700923aec33b8c4304d2089c11c8ee5181a2dc437f87030c7a18ec37c84d515ba16443ac404986360124292876f0bde1e1c1d390751e42102c0578eeb169909a60338b6506361a9c1348c0d0c7a296a134c31b04222d54011852509fa190483a84f70e4108e635486a50a2618da03fc06716ca2d6411c800b063614941088b5509fa151c354807f1d7631c462185fb0bfe2dcc1348b7080ff0c6c1088b5501862d2c01185250ee21dbc37c87870eb241d40ca819b081603245b8910b07ea0e4c5b4402796ee06fc5ac807f004e05b4040402780ce2d945ab805300ae06fc1088b5509fa1aac13f8273059e1e6c5b9841316ba12ec5b48f05169606b414586fb004e181c1b686f718f23a8a209c05704222d5427e85471d9e310c37e80cd16a10b3e0338b65061a) (ReplayFast.packedGroup 6 0x16f625790c08aa7001c00180e8834708440d1401989460062279c31920b913c618f87bc82d708440b54047808e154a276c6051c49137e01781c689ab12cc2e244138522469a1d9c2b90bc1045e13b8116874f0e2426a42f38672395a115c6d3074d08a615882f2841708443fe419f84a20eca0c3c50b1fbd046e108820a82330a644a0411784fe104a041c4b10b821b3200dc0831ce9004615790388013061c00480110036045c403873703be230a08bc11b022e0a440d68093222a47ea008c1870236045c6f58009030e046400881dd033e1ffa0f6c6a5236d00462da8010836b025c80d41198b1e0464049801b2036212208cc1870236045c702400983da061c08d81170012046442481b50dea1e5c840858f1bd506d608d81171f7e024c70241198232106c0da87370d4e13b2004c6a5036a00220f6c1ed030d002608b800883db0af408b81ed00130a64919800883db0af4008c0110219079e1508c5c82a7054c0b08d4e83c3128c82241b585561d8200dc6a5030e0a64709801b056e06d40cf884103ba1ffa0dac1870532046c08b85b50daa06d20cfc1f103be1fc20cbc2a101f5061e0cb81870f4e07ac0f187ce823b125c2684017852e4392004c009002e04743b185bd0145047608d8117030e1bf43b1401b8d4a1d62008c22b0022006c2338155164e0a8414e88d109be199c412401b8022006c11581e1023204742c1819f03ce09b412186670f69079e2c187b30f9a20bc70d81e7102e1e3441041e1845608a400dc1e1002213cc004801b01ae3d2c08e8117044609b481c825d03d9078611582bf0542078426fc4df0012006c27880d70c6e1dac7de81e50cc90afe14287ad057d08ae008815505420a7446b822b105513ce14282510e1620aa273d02509a1078600881e104ba195434481ed0012006c3df80d70ed507b62558009003607b486080d70ed6160c4448e1b0fd507b62c188c703da1f120f0c4e709e213cc336800900361c8c12780d70ed61b4408a866503c21f12279c0110012006c333872301ae1dac279472389be13c431b4229852a067a008c01104520a5400887230ee61c943e4476b823a045c78b4725852a08a2368c63b0e251b0e12786c2833f047408b80ed9e960872008c76b09ce13c4008867504a2160c36882950f6900463b5819f04ba006c008872501d2046408b80ed105622b446b87c10c92036c67e81531a0503b62c188b3105e1f1406d80ec8f7f1f9c0f087c0833f1dac39286d1052a067c2c188b2833f067c3dac7eb03c2065c3e247ab81b634220cfc2a1050a045c15f87110e2637bc3768fd310561f3462e8fbf033e34a2392c11904a21c923b5c7ab0b061daa392c725048d1dae27884e70cd6235c45988d10236045c0f287eb0f6a1bb46f88fbf2102024c2c7876a8f6b0a1408c811d0dca1c4c15f829b0486092c06c845101e601bc12787c48f571eac46b882f0f6705343d6d0c90e251eae15081150e2237bc3d58ff3103a3f6c44747ab914e3f4c412478d895a43023b9c4ad20651dae14a81b48d031144320868084570acc08c811d01ce42320cbc76b04ba1dcc35282971c2608ac0cb4773832e1dcc27946db87ca1852279c1e50fca1f3427987e684570adc3e442298d4e0aec70941978ee6061c422845b0012006c06b8187101a1f3c08c8009022e005c0508289012a261c8208c2118462cfc11582290db6065a3b9c24f0ed51db6254919a8ed7478c82681870012004403d856f0ec71c8c42081e90f9d061e156876304e648f43b18273030e1d8c13982c50ec61dac3b18119022e2d5c0a98b548ed709343df87ad09e21a9c273866d0f8a18fc5bb415b9a4a056c6994769863e389a3b1c28f1c251d8608d811d05220a022dec5bd053247ea3acc2ad0526384a090c1211d1e3b1239bc2910012046c08b8017212247ea392c1190022006c08e916701d11c8e0f281f10fc11c868d688fc8e3b0f9c8904715889248ea385c90f1bc91c16382870b19ce0c8466f470b861e0c54670470597422e7c1848ba28e070f8426846fd853206b237dc45914611b560048017014242b43b446d18012006c08e8117201512262d086d10d9e11fc2448e3304e21632368c26d04ee38cc241858c8aef198c2bb45e18bc21b42365c5371de51b0e09c8e588d83482c5bc8b8f0186306235ec3dd079a26fa1c8c1d307220732359d05d17a91ac609b85090a660d5234ac1d32366113a332c9e1164e277a32bc00d0006028a07dc09701f519466f390aa8c771bb46f245f5a2b2191a2f4c3d909850ede1b183c50dbe1cac36c80cb06f60edc03582d705da0d6a041c0830d9917161fc80df08711706331865f026d165e1508ff30de604522c8c22f000e3a0a2c1c2851c1204522bbc4b10d9108fe14b86b8834f12b424b86cd01061b3a0aac28514d203e2011c02302aa011c843823e8347068c0d382808aeb1ae423f86cd1c260e922a9c1590a55153618983df0e6e3c822a1c4e104a207d427184d705e5020e29d8e330b02020a296c657218514a603082fe8a13160429e813689ef11ac2b5869489e70a1c87144e58ce23d5433544dd8072443417585190d7913562c1808906d5002e00591188977002c8b6448b801644e2071c00b01c5117600591c488a7002c361444f801644f221ec00b226d106600591348827002c7b243f58016))) (q (q (ReplayFast.packedGroup 6 0x1f5e49f87d1852a08ac09385a521a5127624e806c8e6b46fc39a8fe28f9f41040f989ae8f9b128c36447a78bbe440224ec7a709391f2671592208f4f1bcc3998b2716011d3e5938a288e8712d473a85d90f06064c35191092215139688f84e48e673bf47eb4727929e413c48646c988c2412a342c3dd07aa2ba224ec685093a2c743648685093a2c740ef8a2a893b12d41569033093a28ac14882c504b2076c4a846f3855a491a364d17f04b207bc4a846858d0a2c9442e8b2108c2413c3a78a748d0b2c9451587591605199e0f291d28b43115c825449d945607644e5447f88b618a43428fd888db0c0c3d343cb8bae0f047f042538ca6094a1e3c299034d03b614a812703ea03b2198c53b0d4a3bc48458d77205607d44aa42cd879617248ff42cb84b2469a164c2871fa21bcc8c542c78a8211fa0dfc6670d9206fc3e68726837f168436482c70b421b2419881bf059a0b241658f67078e2dac5b1833308ea004423642c786621274261875d0e7a0b1a24ec49d00360cc425083d510e1168636485a106620b1c3a1873d0dea1d7407b84c3012e0f743e4888a8e4f0af42d0833111b21ccc230844d0e4d1cce1988733066212fc3ae86ed059a0b2c7b3826701f11c9e39388cc8d93115c19845a186620b34165869f0946115c7b3447f9c7a0c1403086a284eb1a948a1902b052e18c4240847f0b5a16842ba83a504ea188c36485dd04f91f0632c864f026d1d4e0c780e28e9f09348bf474187ee44ea244c5d909111cee7fb90fc851712cc1458108858f0b1c16684048aef17742bb47338942226a393c8af0022212a333c1bf02190f1e16382cd05962d6c7b343b5896a006a198c06d037f042c19887c1107a06fc4198445058e0b34202873b0e861bd41da884f218a410442587d1092e04621dac2cd05961a7c253874e8663042c3e081bf10660cc41e4883886630ed422087c1037e20cc16382cd06610ed608583b50f8206fc41982c7059a1164198c4050e821c9c19843b582161f041da884f037e20cc33388350f1a210c1e388388ccf042c3e081bf07a220ca1dac7c1037e042c41983b5106a0f4408587c1076a20d43e0869f0ea612a441c43b58f82042c25583b52182210a1dac7c1021620e41da86670e66098c8634753858e0b3416580970ea51f063eb87cf095e1f040df90c110a611643e081bf10a601c416382c90fb51f3e0f881bf10be11643e7440385fa3f9c20147db980236447a18daa8f831f043e747c585ca0b8c0018f8e8f831f5c0df87c108b21f1483e8449077e1bb442c8f590e26120424b905b10d2481440947c188b2116c43244038bba094a198c2c7059201c419843798572069a0dfc37907ce100c0df83bf07c21f1443e4379895e1f6c08e84af0fb60de426884950f8222123edc1bf0faf11043e7c2c7059a1cbe45b8de486f30de422087cc86f31cbc1bc47c3812e256480d472f8b0606fa1bcc3790f8606fc397888b0f8a0f1444f472f837e1ea439788750f8a0f1444847c3892a12e425790c1037e07c4464464583ea1912333cff50e6a0ed2201c1f1037d0de60df840309560de459388d31bca1bb438982bb03ba481440188270cce28d40fa89d301ce0724125440388062c9c4544403837e3d5c20187c520fa0f1437a8797215e225a397c4490f99100e440844708050de63e18b270952225a0dfc1bf06f2042c15d872f1062212c3e6845b0892211c81c883c8f9b0b1c16688b721891cbe1bc810b058e0b34220846b08ca211c41e84050e861ba437a9141218a03e4407884b05061ef2386cff701f10de608583791096213c41c84a90f850ed625482c9059617247d74379821620e4085884f0d3e12a41da8843079e0de21dac2cd05963fac3e88f51208106fe1df83e7037e042c1bcc2c90596213c41c88430d3e12a42e483b50e1a1cca0dfc3e707c20efc08581bf058e0b2c4258835108616541bc8c3b0e5d06fe16382cb092e06fc41a8843057604640d387d1050616641bc872f0dea42aa3e4d21f11911f1616382cb112641f23a9c75306f51f0e34e82cd05961d3c37590c48f830b1c1658097117a1bc4395837b078a226a381c4950e051efe2ca908088070b1c1668629080642ba3dec2b5034d1ed61478e9a804708b4011415b9a96056a0d0c1a102351ece22781088f5b02cc08447a7831209bc0fd81af1c2200dc00f470d85960b34386476b80c2397a3b1c03521de035a3b0c1c9010a454a3acc2a7079a175c7344655a18a115c8dc401b855e0a4c24c801a8123063c048416189fa05842a740098012195200dc0090035020e00480828a13002428445c180121702358c0090d61069e00481a68a8700242a1425f8012097a317c0090c5d1cde0048b4681c70024071445d80121172229c00908a5113e004844e87eb00241fa419f8012067a1d7c009075d08ae004822a874b00241d2430380120c0a114c00904510bc600482f085a7002416942cf80120b3a145c009051509f6004827c84d3002413442498012092211dc009047508e60048238837f00240df4137801204da00fc009003d1c960278ee68e47429c0ac815f192d1c2e255846721811bf614a8f548dab0adc0f646d18c26160430a46658c7a3fcc2288fd4897704b425d4655816602c400f80e3237517862b68183006205f22e2c1fb2051022604483831cd5) (ReplayFast.packedGroup 6 0xd623fcc1f504951fd62dd85ab026d146e28d801e8faf03043eb47f18c62382a3f7c945209e242a3f6caa9015e280a3f5c63921d91fa631484068fcf0f741e683d515c1081e10882068fcb089c0f647df99761f5e05c8c768f7340fc27892411af11e4e15087928f67115c6de4793854e48623c2c3cd07aa2b923b6c2b70f651d566b88d0b01d62f4a393c3f708711a160f88af68a37089c79c445387b20f341ea8ac686f7016c7b9422b831206b20dbc191059208ac2da8293055a0b140db81890f7106de1648ba7045606dc25b833103220b24333846f05260ab416292370b6a42b43d287b90426114c0c581b10e4e421432b814723d506de0c882c905260ab416292370b6a42b485c8fbd015614ec0db85d91d861a8c1d7851b1d610cc60c8917d0457064425b822b0cce11bc85684b706f6490a115c19105920ab40988331215a08ac12d841288a72bbc4a9809708a508ae25b837b0d0a08ac58f84a30fed08ae229822a8e9f1d7437680f688a7115c037878486630b24157819108a63ef419880aa8e23130c2308b228d0b2b9c1bd809715d22bbc2758a1286f70dec3428b148ccf115c22d8b168c9b0bc430842c98322043424b82c90c9a16cc1f28feb095e1344333874f0c2a1c442b784708ccf0f9424b84af09a216cc35a86910c2919363268191021a0b247f585cf0cce07940c289cc8ccf3fac2e78497152e265455080fd0de21cac874858f1c6919361648191021a3fac3b986668b2b42b40c842c98b2a064485682c88b2b16540c8810d092e19345748aff012e41f4378872b21d2163c7198299059119360f8859585922aac0c8810d152e16543268ab1056e2a84254869f095e125c352829903120a045508363012e2aac1eb87551c0e42cc1d3858f09260fc47be464d812e125c1bc8119050626545508e19215505ae0b581d083f707ec12544538b7202ac7de864d08a5034630e80d107f91dae5588b7b148d1d3e0f581e313291c4647481e512390b2638882c88ccf199c3a747558eda24740f78aaa8d8b1b144e644ff89fe23a40f4894c89ff07bc0f189c6837f13fc0df474f92e207744ca472183e638b41ba471183ca07a455542c9859226522cac5950fca27e22cac1dd03be2aaa2bfc28d0b2a256c87041bf837e15fa37dc4c11c561aea362c9c90c7e26122e9caef15d618fc52f45cf812e02544d7437b87ba45da115c8fb09d6254a0c8c49d032208ac2e78b1d06f628ac0858aaf03ca0ffc4e5437b83ba0dea2e7c1f106f7042c5574287850a1bea115c19106f62abc576849d03e2077458e8a2b0ee6065c5924191893a0a1c115874f03221c840f2836d0fbe273415081150e221c4c6f78df121023cec4dd84ff09523fd4362900d0b9e174c2bf8617037d1c860f28773059307c44e3428784561d3c0c8849d050e0b2415081e501f626ba164c1e513990a1e3b9876b21b623ac4d7422b893a06443a7822b05921c843aa85c7050d1d568cf87550edb07c40f5894c8e431c842e38191093a1d3c11582c9050f0a1c0f883ff15fe1db458f47218322127411581f103d61d541438a71129a049c390475587ca3e1a169c6a91cb50b263b9879284571d3c0c8849d0eaa1dcc15b81eb04560b24150829d12a6463453b42c98fae1f9c25480fb15d624cc8c682c884570adc0c481eb0ee608ac150829d12a629dc5d7825702721784004422b831203ec49982950da608ac88f856d0b4a0b4a3f3c0fb15dd1d563a781910eaa1e4e0c4828703e207ac4a686fd024e1c845384775853a03ea3aac1f115d2065c58f474f83221d3c0ee81e512e11d3e3aa8191093a1e4c0ee874f0b0628b22cfc59f037f1dd40df474f83ba1d3c3c685b707ca48d430a47e583e2289a3e7c3af1f791d560c887e50f9e1bc439587e703ba286c8758970837f06fc3aa47e58fca1fa45938aea8fd30a1c83e86f50f2e07747ee8a288fcb1f943f3c1dd14251f9683e80970de21bd4395879703ba286c874858f1e7607ac31290b111f51f8e0c580e285930b2452f47ad87ce1fa23c9c79303211dae0f289c683230dec0c846958ed6184a347c46b22910dee085849c832312741bd819088fb0adc084443d87ce47da1bdc37b0fc90ffe15b85b7052a06243698f8d223e43fc04f82f122ae1a521bdc37b07ca10f455884af0b7a11ac2208a89218a01c437586ef1bde1b9c07780d915423f8c1e489f919e62fec15b87ad1e250dee21e8ab1152e2a840f986f50f2e3cec04b86f10e561a7425483c506c611f41ff837a887b12bc3b98fbd13f20b1c550843d152e0f9486087e5074a1a3c54483c91add10f605781f3012e0f141b186f10dbe1cac0ed80cb06f62474035807105ae2a241f39064874b12543f64191955612743f38aa10fc62a5c86d8995087a024c04f8fbf20361bac2c78def03222ac43db8a4721fe070a0c8d01b0b1e1f8c54b81910fca12547de83a5244e1fac3f6c3e10fd11fae544919500e217fc601443d9556436c4ca849d0fce2a8421e8ab10fca43143758def033e1edc52347e988d612e221ed0db132a06243f18a97052a40c421e85bb22951f9e55581df13f11f965938aac8fc707cc04b85950de21cac8748aa08fc3031c60f47dd86aa150488047db899e30023cac4cf1b211e4e0f881dd144d1d5e2ce80990f261e543958757126a0df224ec49d0219)) (q (ReplayFast.packedGroup 6 0x110411580930dc2130c3ae823902ca057c69c42398e521bb449c879b21d21fba0d0c14923aa002c20981b30966088c14882ab034212dc1f484530845088e1558eb3108a238a0a4d1d51082002c11181b3047212dc5d380ff096642b420982ab03120a4424d820b223e16ac2dd81ad0fea423c0a4844f09aa0fe421f82f908e908e620982ab1d66238c29f8fb908f5052611c841b02923402111d1d500160a4415581b30342088c3f384b707da108a0d0c18912960682111c4b707da1f5a0d9c00b23aa096420941a18312209441d409d8bb2216a005c809001621048ea809d0cba0a4415684b3215a042407281c71e7a137c4278cc91eea07f42dd8381071e09ec13f84930b8a088a04ec809001642b442091d505220ab416281b30b6e210c04e89d50bd60f8c06b86110c2a39e42a3866310420f3422b815906760d1c1d081a10a39198e67983cd128a11fc4a345eba3aa0ab400584b710822024421809d01fe21242f584b708ea115c0ac45eba3aa0ab400584b710822024421809d13aa477406b847519e914760648bc517de30145dd851d17c106ce8ea82ad001620248568841108602744ea834301ae19cc22b81b30986077c3ae89011be2215a04ec4b3021220a4072809c8a0317345974343879a0f745848b27161506ce4ae8b2712bd056e2db8ab6828f01dc16f835881532bec0f98b32811330040618c7e80172024005865d1012002c8ea8841011217ac0a38ba720460c1c15690210522056c42189d51d4e02a445d806f0c160d0c6028c07170614045f040a990a211840d980a882b7184c308855b0606447c0d29178828f202404084b708a60fa4331400b8bd6475414882ad058a12cc04490211082274c08480e51012051c3918f091eea020400581fd06a20d3c3bc815b03b6118451e8a3b0e4228623bcc85108c206cc63f4723a3aa210404484b70fae1c8c1f4400b8d4a48dc50a8a250c5a08142ad800a8e470a4415682c513a612cc08480e5028e1f5c41481a10e460efc81084570f9220ac1a68a148e4720a488b806f0e46182c728877917de2f145dd8c0509922f823e4c85310a2115c82787c912c90ede1db86f08f3725940d98fbe8e9f201c21d45eba3aa0a4415682c50112408442084b707da1f9c6e486630e9e275407f865d1d4e17aa3a7c4b3021207f465d80e513f600b40bc816d02e601ec6e18d491a620c1c3cd46638fae45144ea8ea68c0f372463b91d91b8517ae0a889bd02f205b40b985eb037b372468c8c771b8635246988fb30a4206f471d45eb87ba0f544008af706ee2982211d1451d9633ca0d9c0971271022642091d5052202244ea88091d4e198c0d985331eba3ff20d9d1d5174e12dc8ea8291108202244ea8ea701fe17ac40486630bda197473c91b1015a171c211874f077e181c0d9822700c210ec22084c30eb61cc445d89390fbe1fbc4a447df89423fb23a7c5ed0c2a20b42d8853d0ff5198e15684b305221b3432f866310be0c0c2ec8eab025e216a2f5c3e91d3e415c29d85eb105a169430a45318aca04da17bc3591f6205fa160c53105ed022604485331dde475442f82c10be20634156849ba1fe0a4492742c185220abc2ec91d7010502264e9884123aa202442f8089084646f424d80810fbe27ec1608607069e06c47c2843a85830a448cb86150b6216d416084b30212082c26f81ad04f618dc111449ba3aa217c24d86070fad126e8ea82ad096604240728843096e0a448cb808910be43fc30a90f5077e0fa40c682270be204b429e81b1012600e41ad84410e9e130a044d1d510be12dc25882af0d9a17742ec80830cbe0c0c512812f0c2a06c404484b109360424217885890bf0a442f686a7055e0b140ea818d13d5216e1578082901347543f0c2910f491f7e179853d1059108e70b853b08451f5e8ba80c901822e620fec7d70fc21f7a0eac5ed211607520a0c14103fa0a02236c189052220220fec1fd028611b242cc6a720fd215e7ec890290ab0be429a843a90a7274c48489130e4224522f5cef10bd521464a289630eb22402427cf3d1efe071a425c3f7072921267ca8b2b20ad15f626d857c908f328405e8bca8dc3130c37080ca900f0fdc336421b824e086c70345eb900e17aa2e2c3f70c6d038607085c48f37012c27e879a908b04242ef8fb8901338a440481ae9087005400391b1051521068ea8291232e20fe12d91d4907b0d541ae8033241d20ee7ba81ac9073135c7b14435a2de10d241bc5ff1b7e17ec6e245ff8bee17fc6e04835824e44fc70348338cae3c12417c0551e6120b630986d10be120a64148b990186307a415cc01017a3302414c0bd01722e0a0accc0102b23532413c6f9023d20964a58f08904706cc28b81ac904335240ac8bfa903f0cbc1918bd6903b1184561416b85e205aa40ac631102a48ba40dc35500660d7240cc4b1206505ae0c482951f1a06bc8a7860f0cae04b40b548178c2618442ac8302902b00ec73e48138c66158434d48118a8214d41ae480f83e207740f588fe901b118457d429f853a0a7c4f447c98f923f6204ec09f01391b560c486d49017025c54d4809806e3a9a28dc1770361027628d809d003d201e0c681b287b30f741ec8aca900b07fc81448038b0e46d2400c3dd18ad1ffe0938dea8ffb39e43fc45a5857616942d880828c8b094432247fb85d6) (ReplayFast.packedGroup 6 0x1bac10e86ee8ab702ac2ec90b91f7a0aec35386190c3e48dc140819321f216e2148c29116310b5606d86490c8d087639f82d4840f0a54159825103ea400c01d821d22be457410382cf0ab51a0e0f88a368d03093c3be44c1852a43921b7d1d506de1304318c2bb248d189e0f4899a898313042d4844d013212dc053846f0bfd18062728783032616e688586a28b53026425b85cf014e115c1f6c46f18fd007600e8fbd0a7606dc2268099096e11bc6de83ed05222c6491b8ba71d8504b6148812d049a3d1a2bac2950d4e18c481585b90b5215d2096c1270d4e0a54872818b056a07d48af812f025a0ebc07190f10ffa1a8a2f0c53b09c916860fa824f10f63fba22ac29503121f1c6ff41ed83ea0acc0f6818b052a457c22a459f8ea643922c4c1270455156e3f18f6e8a3b07a44cf400984ae04e42f08009175e1d4c4cb44eb88de2db21b7c36f23a90f56159825103ea457414a915f059e3e7c06c90d686df0dbc1ea44df81b6435a1eac0990982029c1ea809704b631521eac09707aa03dc376875d24561c42260c1b7089a0f5424f88b086eb085467a436f86de0dd224dd1cb10691156128863122ba00ec16780e31f3d114e312868087972dec31e8a4c8783373c7a78d9086cb0f3452e409981324752168ca9f1322078625185a083ab0a543dd9204813b2a6c1bb8a4281330f2c04e809903aa078400583dd078207a40f788e504b20d9422a89b683c3002c57084a105a1075604c809d08a6002c0ea84a307ba13043ad8def0016385431c81e9014a0782229c4a300160b4657986c91365026604c885d05a2026440c87850016128c168809d079a26b43648ae285a30b441e5c85d01310b4604c881905a20f06005809d1372203430042d18946002c04e8ba7208e07864da82d11301027604e83c103c21f9a1e0c4b707820fb4005855a878302740f0c8190131027690e809c8383274c07382a90382320a04ec3d50132027425b885d021902761e0800b08ee078422b809c8783002c23b84530132217400583cb0942128c1e043cb89821d7437680fd241a0f2c23081f313b911de25b8ba702190f061e089c483c3137c230881d03c247921e0ce1b162504f62ef813c8527177c14943b782723c8c5d741418422050204ec3d5012e1fdc07b847908ee1bc4377872b0e7e0df4203858f076d026604c800b013a25b48248a10876f18949114365964e26d2052c0e70149027604c809d03b2002c0ef89b283ab1f9c4d68ae302d305a4910409d801602648ea81d5013a00440ec89b8813b475404c81d5013a002c0ec89b7137200742ee85ac813b0264005809d08c207644da409da3aa02640ea84b3055a002c1db80af079a3f5c3ad875d0ebe1cc46f886d703b212842f989b513721f6473a809d230a420436685c709ea189c31c83bd07761a0c29283650b3d0ede0ec89ac83ab002c04c8457054e128c7fc85d7209626b2054cae306ee297204cc3d503aa0edc05483c1013214740f48a36878302a41db800b03aa25d4475897881530edc0ea91d5078202a40ec80110016276c47589e08783002c27581d90e4227621dbc00b03aa47541db849b00220f0451f85890eae25ea24dc1d500160edc24d860108c228ec3968a1e8c0305a4261449b92de25e425087cb09361d721e0c1d5076e002c25190470e4225e21dbc3c103aa02a48ea80110c02110400584b7014e025c63b83e90ad607644e2920d094202bc1db43c183aa0dd43ac800b07811806054800b096e029c04b8c7f18ee11a41f4449b8dda07ca1e5c7211316413c4ee40a9801607548ea80a709660f2c2ff80a9015e126a2ffc09718fd0f2e220836f09850f063ae86ed03b207cc4e140a9893602a425087cb1cea1d6c2e383c08153126c25087cb07961d74376846101510f0639883c08b1328fc35d897a8937118424d420984120daa0eac3d503aa12dc00583e90ab7029c2c442938ab6184a0eac3d503aa11a400580a7012e115c63f41d5801607548ea829309462132149c293147a288c4bd846122250a4e149919703b2076c12c88f28b13025c63b44b1a09225da20dc1d903be276a104c58b050107561ea91d5096e0abc25886cd1cea14ec2d684b1055e1b3473a853b05261a940ea83ed1de216249118281040a082466b43cb854e0f2a111c22308350f061e087de842f18042ff4207842e081a198c00b06610aa615487b4836f002c0db4673866a3d0a331c0551e1117ae0c48bae8b8b0ac436145438562150a2dac4fb0ed1110e2c086b08027110c00945ad89120a5c2ce824909021adc2d6827d0b8244ea2d5c0fd1325167614b82490d7106360c5818d06d5147637d86bb0b3a11e47e244538caa2a74562899d0946114a26fc4c30eb61d746f786ed23ca137c54f904f1485137e07e92111f9e267a24dc9c11c362c3a236c1dd03ca25b2229c09b0fed108e14b86350d6d0b4623084a305a1106e20d89fd03d225a220dc1df03b22662209c5cb15450e3e54c81e913210aae0a78633026d08e60f289c4844707c40ee81e512e906ce0be8f81030505060c4814082bf00cc17541498966471a011c52f0045002e005814907fe057a0d0d0ff21e9057e8ea800b0366052440c84130556062442082910966088c05680ff08da163c2da85b10342447c18182f10ab60be420d86130286449c1df843b0416))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc09f849d059e28fc51d922b0b7e0a9a167c4b7243e04fc74e849c827f487c379800b027e28fc51d87cd12f1096e4bd897706ee259a09fc7330dc2096a009c051243a280c00c813f13fe0b3c164863d13ee0f3400942cf940627fc23084a3001611a209fc4b72462112c24e844d018a48ac4f1875f056607d412886e70b260a54103915d22be0f543158137059e23dc09f81348b27128c234d04b12d1112e0058969209227da154c87b1c1505a61ee816884b30b1c7a990f081131ac407c405180a23ef48ea80890c620a3c14887a51e4a06dc005844d096e11bc6a681bb198246c44ea80d719e9022609884b50036022431881df08d1022604480ab0bb20a3c35381f5049a26f415487830895022605585d91f7a14ec318828f0b26197c2e08269232e09642d68081096e11d422b882b1dea02222d6c3e32265164e29d82bb0c01140682586bc88d3076422fc9d7164e2762225c6a3032600142c944138bae104a20dc3cb0ed50eee1828698854f112c33041bf8b9a2aa2089c4912255043e3208a82815f27041bb898280a348740288019021e07643ac92311fae1d7439e8297015e487c8b2899f1586189470081b6815f1d640ec80af089a11840db89de815f17b47eb875d0e7a1d6c3988759015e0f3424c86a5094212dc20d800b036e382c23786250c5a044c1dd8cbd06c246c40838b0682273804280410f8eb2076408784b7021a06dc3f08e9d03b62592087c4a11bfa2782028c019243a014412d84a3021e487c9188aa508ae412c7d089930c7a06da087c25b06da115c15385f31ff23e842e885d5022606dc25184bf0eba37c4376904b0b5a0a343578617021d044e1538ff90baa17447d0863d0c86128c2f9904b021e2a9c3798b0e821f128c25f875d1be23fe434f828d021e1abc08981be84b72aa490f8b131d3a078690f8b13096e06dc24e89c5208225cc37686250eba117c5668b271622096c2b584690d350146374805108ae0a9c2518ff9097e1c442e5875b137e37bc0db87f114662c22028c6e903c20142388c4a3209501463748457054e3fe42e58b0b137e002c02846e983be2c3235dc6770d8a19044c6427595de1904533409d84ea0272280c5011621014674e80508d670f741e68a1c8d0b25e48248a208cc318f485b45e9896e11bc3d945b9805a3ae22d6d0411385117e22f85e88b1316242d4c5a9103e0b422d4c31d06520cac5ed459997e6478418b8be28b1348545f84577a262483a2bac0cd1d3113be0f6874b21a90b5629d813683db129c16a409d813a0a5c05584ef0bba07b2156c2ad1c99152e2a586648ab70da400f43b785620eda294c363093513be2bb85ac897b0fcc3f4449b894a40d20d3c297034d12262b082f088ef1584229c5b10c29108e7a58834875f0ebc861436f87ce2ad213ec62d04f90b3616682fc86cb1a7c1f987511fe5094e24b859c81fb1774129409b8b32026c07e8fc90785092609f824885a336146db832517e50b3629482ac855f47e488e86b2855b14f472281d084ab0a542c441ed9f7a156c3384131a3aa007600c8fbd0c720074098849f2456036c2dc875a826306dc37985a8803b0dbc04c813100320abc23b8a5f093e11348258365130215d400e4131a3aa12dc04c849d089a11dc00c836f24561d743af86ed0dce1b5c12a813109be1aec49d8e8904b207b457c4131896e026424e922b0eba1bb47df836f08ee095406d875f0dce11340984255a4561d7437690c514c904c606180f281531f9c921409d891202ac7de85dd0cc20ebc13e8422803300641b780a9153e027434240a9815202641b7801915de2e9c53380db089a127c915875d0ebe0ab437686e70dae435c825893d137209640988afb03db114c24d40a981320dbc00c8aef1d3a2bf200cc09d015200641b780990592031453081f11485031622682a50c9242da00cc0c500321134054825506de0acc14b81f504a207b41688815202a399a00cc0a9013a0dbc166922b0eb61d746f786ed097a18f400c8e15152912f66f28a9a859b2a642cb8af2818b02a404e836f01322ba454b82cd15bd02a604c836f013a2e9c38880a9018a48ac3ad8def1fa613bc42e89e6818b11342518a6101b6192432387470e9a1d2437686e90ebe03dc07780c5097902a604c836f013a2e9c388871906de48ac3ad8def1fa6298c31e8e1501511c66530837715e51c465748a5f054a115c7fc85c915bd095604c836f032248ac3ae86ed04aa43246f28a9c8c771894103425581320dbc04e819124561d6c6f78fd30eba37c43768ba714ca29847df8719210213bc04989810b1e38a44f3409d81320dbc04e863b15de128c12a8fa28c7748ac31d875c8dc3128c6fe46b18b721baa04ec09d06de1ac48be86f305a11ac6358922b0eba37c4376875b1bde02741b786f3153e2a747e98f3b1486189410386e08df702544c046bba08226da04ec36f0d621aec352922b0eb61d746f786ed0df62a7c54d809d146607d44fa8dff0dc11bee915875d0e7a1bb43ad8def089a127c1b786fb209640ec77f89b88df73f4c361836f174e298a370d04113211b260c7801e8d7748ac3ae86ed0eb637bc35d90c515f91aee37686bb0d8732747f946bba1922be2358c36f01322bbc54b809906de1ac43798aea8d63128c23084bf0eba1bb40db85cf01ed16e63a28646843b) (q (ReplayFast.packedGroup 6 0x47e4157911d09e64152098ce4b1de502be18a8da880a32ffc5d8841717c901063488220805337746d684171a3900460f288ec8017002c41f8010803307440e68533022d004600882b7096e41bc086400b8262002c0088019217212dc0868ba7056e0a3c16280af07fe014407f840b0cde01040148ef305260b32028c051002104b61f1829304d216b43264051889a102c25b846f198248ac02880411b7a05a409f81b7086238f402d81588083102c33783e302ca0b3402041078d924682081cd13082e366a034c13b00ea01a200cc011003202bc8ea4041881612dc0204029881612dc2378457005102a6218824d03a101068f484730053346c6d584171bad00668ea800b0816004415b828f0032041c0148e751f7a07142f284e480530a3c00882b700320b1401481890342082c0d68011031202cc058800b08160adc25b844d0262027c275848a805300a400c80ff174e010400540998c7a1aea014c00b051e004415b82c50816115c25b846f026212641ba86b88033002c00c86a301b21134078849f0dce1d7c25f40198262004415b828f058a00640c481a10b76447c1c8401980322e9c00580290083102c33784b708de115c0208dd71b7a346c0e083ef082e36ac2188337067222ea014c40b1e56442c2a980a110510066005840b096e11bc22b80a90016102c22b84b708de2e9c337828f1ce642b400c80411bae36f468d841707de440c6d583391701006614786a509321ae48568e730016102c22b81031c8e0e0402085e880174754014801923aa00a404c801100160a3c85c84b7234e02bc5d3845703c2096c07f828b025a11d41e68dbc825b00a400891d521720a3c04c91a7015e2e9c12d80ff051602cc00581e108ae12cc1498ef9054e04b46de8291036e0c040ac412d86a60f34410812c854f0adc3098615038a447c134428b8016115c04c84b7077e0f8c096847501020564893917084b74754014801121720264147800b174e02bc8d381e108ae0adc25b847b01ca46840c7828b02ca096c23a82ad02d1096e008809900160a3c8d380af174e05941498ef90022074404c82df00160a3c8d380af174e059422b81e1094212fc3af86e704b618141d0802d0fad096e12d8dbd1a9a0f04660425b81b2109c8e0835882cb0efc1f1808108ae12dc23a812d180205640b28e611b9d078622b8051097e128c0f041b788ae0f3402890bf129100a625b81b70052026405385cf0cce0fb2014c1b723aa004401480af09fd00a600891d5005202bc0db8343038207bc0f1845e8383115c261875d0dda410486288f0825b130c3ae86ed04b500a68ea828f00221264014812d0d72409c05786350c5a169c09b80ff054e070442a82f905530d7440d9150854f47540db8029025a004424c828f0d7203fc31a90270b4e18b409b80af09660ed425b844108ea0be402082a7068e3d6c21f848d073e02dc67942a789320a3c35c8635204e169c3168137002204b425b847505f20c1c35280ff015e0adc1538215040a084c8148281089e071416f8359233a181a153d17f002104b624c83b50d4a12dc81385a70b3a04b423a81c187b21eca096c011015e0adc23d80e503820be409682a7222104b600882b708f6107c1c481fc808304b42518500805300448ea86a5038212641da828f096612dc1df802900820fbc35c90270c6a18b42d38381026e124c17c83f1036e115c5b584c3198236ac02883b109423d9a153cf5f1cba0742020c011056e00a423d91d50d4a1264147841f070239ca014c4b700220fbc18380b323aa1a940e08499076a12cc1b6804108ae409c2d3838b072603fc2ce8d9118fe346c153851f05f200a46e78dab0aaa0b6a153c8551ca20a463a78436808312dc00883ef0d4a126414784b3056e0d041a786b9204e0e041c99181089e0b1410a8213008102be14782ca80a31d743768051208202ba12dc0f9051223bc46f837711e509360e68e1f1c3a14f408b4169998236ac1d58dbc827f0eb41d58dd30a7a36aa096c3dd13b6412458640c589b6135c33a401980320642052c5af0c29014682089c4803b1844309855904d1006e1b081f68033487c0984013852e45ca008d1d5002601440088019003a48c400d800b0662113409f875d0ebe1cf437390c9089a28fc06289ef07aa1684481401b88ae006c3ae86ed208243244bc401b898612fc1ee84a31471004609891d50026014425b801d002212d400d849d089a37dc31c9017027e1d6c3a2849f1d3a191c06d89ee803b007400c801d014a05a409681b702d204fc3ae873d049a43241548a3a849b06dc3ae873d0dda1d6c6f790c90d860aa451f416988c21134514412d814a04fc3ae86ed025a41044bb413f89860f749158a26825b1d6c3ae8def0dda41044bd86c312e1029609f800b014a128c51c897b07ba410437a8a3d0eca4882052d04b097e25ec4ba825b0eb60f7405287b11bde18e42cd401d803a12d425b801b049a12740b48e9d096a006c51d922b0eba1d7c39e86e720764504312812d13dd05a625b849d1d3a05a2126c00b02d21acc32a413f8016118409f4169946e28ec0b489788027004c02891d5096e18c4147809d096a39d42ee8fbd05760a9c24e84e5089a1d0c14887e1049a3a7448189ef09be399491542a780161a14593813f8962287a009c051243a004c00c84b7243e) (ReplayFast.packedGroup 6 0x2c9c1f6420b809a0ad470d8a85088e1c2c86d8a8c82d70ad40268a91051a111c59383ed094603e437586f51bde1e5c45c858f0c8a05ac385820a82d7013415a849902d62a32251c2b5009a27cc548828d01f21bac6f78fe3150d0ad6085806c847747442c541d5812e43a2026c1f1009a16740ea8e7b13ca0552026c04d232216742d3856d08e21e32026c04d0b520afc0ee856d03aa160c2cc8a0e809b16a415f81d50b5641f4378872b009a07745068a0703d623e407690eb12d501362c19191009a3fac11d8ada809b025c0ea8583240607548c882bd095a0ad441886cf009a128a2d5c1d503ba28122d4c1dd053a075407d8a048adb464415e859d0a5a0afc142856d08ce1c54164456d8b3a169c0ea82bd07ea15b440945a783aa0774504459d83aa160c0ee8a0e8b3339ec23841d583ca46440dc859d004e169c3b981d503e216620eac5a7057e464415b83c70ee607c40ea8ad88b4f160c2d381f115b5169e8c88feb07fe160c564907d0dda1c4c0f5814d125e028c15f416b8da6053c0b5459da322160c4d587731c1d166e2db86da81db093c0764599934a070c50445938c7e24ac80c8b9b0efd162e2c98ddb0b16378a2c9c5930cf219fc6eb45939bba19ec6e7458b8cfa37521f6c3ed151e162c1f68a8f03ba282c0f581e5056e24b43e889a68b1707c456b43ed82160fb22c4ca8515121e3c5434577889240bc07c456d84ba479a0f0c2e305d2078486044878902121a273c4ab09cd108e211856d19c20cb4671456d864e0c846774559902244c22aac22d02d1112e2b688dc8253112c094454d9e2a01b227fc5772201112e2258ce90612338a225c313063e337a15fc2bf1482042c22542bf88960afc4f284ff0ee6153215fc555057e29622aac44b0216290422581e512fe3fac2a6c1f114ad14c65478b271521140607f86c0848b091407f87d689ff0a741508a5a848b05b40408e311cc2206c12244b780f2020402d8354896335946ae83091add11be0308f52872711dc1788816811f023c14042d185a20e4a135c64904d6099425840a9826202a2209c41319560c246594413863e0c4c65340af882611bc05784b717c9043e31e810e8133026436244f3907a13da278c58120d617c21a1c095068513ae2ae853089cb15b404044df80e22f245e6830b178d130e1278fcc897f431437a8797051a2c9c8708a9a897b341c5e580eb1acd12ee235835c896f11bc1898bfc88df104c057832906222f9a057c32d065602ba209c59923c20cbc18c8d9c869f0cf47a041bf837e0d3c55f437188261ee4278837088472e7c5d1831f17490566320815888271ee4209832106122f9a209cbdb062a35f20dfc34f037e280a01bc0371532042c2094037806e160c57b4037806e2bd425a8412806f00dc5938af2806f37943768713006e19140a68a60806f11bc5798ae9096e2bdc25d8af503d6079449b89b304ba07748648423142e1e7401b8fd314c112ee2378af31e2a104a25bc46f15e62ba414284130a5a1c54530446f95d2104c2cb845115ee0aec7de863908de069c57a44b58576069a258c2a10db908fe24b823e894728240ee8a8c89433e5c351849f886601946fc90f0893b097434c401982e2006216dc2db05962ac224cca910f7e2a12245c285235d11d623583e10239106e4e384750836122c4cc852d13b6129c0f588ed1bca1bac6f7900d0c721714111448b8216106a23ac41b08ea042c4cc447588ea1bb4389814d131111d620d90c51e2a2762237c6290f01070612781c088d30f2c24944619a8a341420b8d5288bf143c28a861488af2f745fa830917d10d2e190830f1a85085e10b88370bfa180c6ec426f84de45aa024c34b009109160b68c4c82971a9414b90e5056612bc3de8f15092e07d427484e10b0a162c33586b50926391c1fe82450ff2003c127814a82cb0ac433481648017002c2a6444d801622fa225c00b14a9111e0058a8a884f002c4d8441b8016273a1efc00b07bd104e0058af087db002c56a43dd812e2a7212fc06500ae0d620d7c449146104a66708cef061a339a051c255006f0a542f58085031204a40a081af006e028a0a0c5b1028104a68cf85eb02720624042865721ee3a9c842825f02521c7c285817e87b310dc776843883a70bc408b81d287ab142c38f43cd85ca3edc0198b7e87971aa4355813687831a1c7de43b585723b6a1d8c26d1ef50e7e3ff91631c0d0e061c0862715750b46005912e837b16240de839f05a20c846c7439f865a47f21c9c00b123d0e0e42380c101922e221c0c1f103ca275a1bbc447097901b6005806c869f104c1a7437583120a5422a84bb0359050e0f889608283062415882d305e2062415882d31c46050c0a08303035d0d3e4fe85c913ed0d1e14a8127219e1fd48694343812e2642052c56501490b2e1658ac30c822942163c2c71f790cc623b83f4837f104c0df42a38f26280c1518a5085b71afc20d42cf85623cda165c40b07950b162d785ac855f129c80941bd888216a20a9c15303790a9e8f98d3085230a440ce86a0852331ec69a428f86422fb2145c5ab1529096e2a08ef2849b345c6dd840f1b49082e5468a870f6e29020f0c039200107060fa8eb4836f07ac0f288e683432a7c7e98a4282d3025c37d416582861fe20acc63d1229054e0a988ce827f0e0c1c4860c8277))) (q (q (ReplayFast.packedGroup 6 0x33606682af08d60eea157c46b055e1a6a066c0cd21110abe1ad80af07c23dda038c0710011074e0e987ae855b02544dc42a781163a7c309426983d609a2147c41717590a1e14388e503ca2462143c1e303d62642134c1ef03b627f2122c48d085610b412541d999da331c0758ba2837b06f41af8008836700242118e5f0e0906762188ef30399002e177800880030f7c00587390002426a0a0c1890b62050405883908333117c175416b88d615ac2794045808a0196257806c808b05ac15a806507320e241cd85b70b5e168c022800907c60a4c1e5862f07660adc90380671c7a04242dc808b0ade098404c416b80ca0e241cd85af008a0024259816a822f16bc08b826882d70f8c14981170259041e1498e3c80cb041c0b5804500120f8c15b806d095e0194084846f0d961832032c2b700ce019407f8f531c8105ae0838045001205ac1f1856f056a043424a84651bea0664339839d06d20ffc0504199808a0024232849507c606741af8c1b070e10aa0b5c0450012041c17d83e31e1205ac0cc806d033b0be4259849508ca13546fa835f0eda0b741c3842d08d106660228009020e0cec15a84b3218204320b5c107103212cc851811fa18201b2083c11f020e0ffc022800907c601b43b9810b04c2467404cc66f02d60b6c0f581e5013223ba094c2b701fe018a083c11f008a002409483e3020e0b7c0ba8356820f0adc0cc80ff01ca037c0834199801212cc3b683f9086e05d6232806c825312cc15b802d038e198c084411f808a2adc004411787964722033d10b0aa60282022c307041611c4105806d03660f9408582b7002609843e884af0ee6019c059830703b204a476081750aca15741e58045229a0a3c08b811f048a066461e819b18d106660cc819d1a5909161e4899300e20a1a08fcbe30186318a08bc06d095e06cc1f2810b056e0984094855d0aca0f2c03387730026082c18380b303b2011414782e900421f448a6817502de3b040a881b9022e34c412282a7023e1bdc2f78fb501863122147c84b04d109165e08b7f1f6a066441386fe822f06cc03683e5021604a4183820b00ce1dcc2578013016607640228ee31d820c545d4404584c215742b2817502de3b0415b87d102a202c40dc828f048a01141568117062a2ed45de85071f6a1bfc37c81251da600840508b7c822f2f5c698921b1a7e141c08b42ad8a0a0c241878d31178200ac08bd1071f690116760824507960adc6c08505008a0d2c19080251a62049437b85ef008e36847b48ce6808b14141e582b7177e2edc01581250dee17bc5d08f030f06045c5f587410a5610a4022428fa31e18dc30d80ff087d0916147824517be0c546c5428f9b460a3c6bf424586120c3c5fc4129856e0c1c03380b300da0f940ec81b30216098412281c9038a046c0bf807b1e2600cc094424580da0f94309420b8b7a01b20d9c20b00ce02cc18382451c9e39140d98080848b02ec105806701660c1c03d8033096108d662980c71ad9082e05d806704162f4c6b783151ac9082e059830703b33a7c727861283a703240618c5082d735b40648bd081770f940364067856a019c18382cd056e02ec3e8806d095e0f94084910b0aa6028474186c081770c1c040826107060f9423984df05a20e341c582350361019e15b847b00da0f9403380e5060e0e0c78280ba825703040638c1280cf05ac15b847b01ca0c1c15687d100da0f9400982b708f60394183806703b201ea033c2b700da125423d86c1025602841b4818f039a39841228067083d04ae09581d283b300b4019817903b202e40608c6318de0c3462c41d9882632a4657830d196d074e3608039011639840e884ed03a602f4064923f1951074e22b81d3171a2e3c1848b8a83a703046988bd717c613245e0416b82d60ad4130416b856e11ec031818904e205ac1f291a705a105ae183808107050596319862b03a501ce0398008815f0d740578008827701947a9408b86b20dc4004404d8276002200dc2d900130ad402680091526022c544801b0f5214c2045c04d056a022c00d85308117013415a8a87094a006c548828d088e0024549852d057e036c7de86390111006e02682b5088e002425a8a928013022c1f682b5009a006c548828d0012059454484a7088e12bc34f80f90dd61bd43a281ed057e05ac54690c10b11022e15a804d00362a440b28a890c523cca00dc2b5009a0594544808b057e082c1f6801b131e0a2438a401b856a01340ec89f30daa111c04582bf054a125c0b28a89094e12bc00d836483b30ad402684471fd62a340b28a8901160afc2e584ee81171a9415a804d088e022c4c78feb03862a340ef89f281170ad4026844702ca2a2410583ed0d4a0a5c87281f508920acc257819520821bac37787450dce0abc8b080d9122e04241278eb50116052c0c94009856a01340b2844708e23c5415a804d15220ad4026816515124314375874503da0afc23886ef0e7e40ec3128207131e05ac54681e303b2245c00489f282d70ad4026915521b61894103898e82cb0ad4026816b088e12641f684a308b608fc3128165057e094e152859282cb125c14b8e330d4a0acc07390e5099e1614129866902ca3e7c7b5824f010245e2251c04d056a111c22d8cf5047e08546b8449982d6082e15a804d1e2a111a0b5c2b5009a05ac4c78a910416) (ReplayFast.packedGroup 6 0xfe06c8576803b0074022810d07ce09a4008818900a212bc01f4051803a011408683e704d200440c48051052a02640d6820108a9026602882610a9a043400e846b008a0f9c134801103120f8433182b70166453c1f68839225a0c74724835b0f520962028c01d008a04341f3826900220f8405980b1013e0dd2022c10d003a02640288045015201e47848005006606cc081865d022e0dd4008411788d615ac3d3871c8207011402880a91e123dd43d1822f095e04241368277056e06b446e40a980a21e8c022822f0592026400e800300aa016c054826108d602dc062868d0fba3abc7ac40b7816e030406bc24d020610442068d0e816f06a405b8411082e32c205bcc91191d02a60288055003a02a423580b7022e09a40c4812881530114164809902b1011605484ab003a119438180451add02a6255801d08ca0144054801104d206246648079038e016c2438436815302a4130814f003a01443d1870b0e3a10f484480d708ba11dc284816a81af153446e8fc120d60adc094816523b502a613080510cba01548a88663000a0dd4008870b050e025c63b83c5036d014600e87d700a21194054826101ae004413480ff03120a5413084ab08ca139c3468703037a3b741708ea71045035e25584650ad610f407f84e70da213440de87c105c23952054c2cb0fad01463eb801d0592035c130846b022209a4008818901fe02a4064812b0892014415b8130825720443468ef3015d02a600e87d701ae0984054811188d615ac38e846f015d02a600e80d704c211ac16487d7013209a40c480ff03b2080c15b8dff01522d7c08880ae81af1f5c04c801d0256035c235823481af07841644099803a0f7c04c82b90312035c16a819d0772098419843b9878212ea198c0d7025635ba16ac0d70fae007423287a904c20b2e095823581fe12f206bc09907be062415c91a31992454204cc3df04d2026432e910f0d4600b40188f2b0b4a06c204cc26907be1f5c4ea91b10662098404c80d719ad05663378159194603046b641e18cde05646b641b384c20b243378159046902661308099025506a665a8cbf081e324a0acc15903d60b2a095c0c917a5045e2b5871d0d1e1a6423b86d105a902de00e88dd0852004204fcecb19b901160228099818e02640959151005e309204cc0c10cc63c2476f8c88808b03241df87d703a63b2c5ce401d8102007403880450fae02640e98bcb1f6e2f1c18f8309179e3e6c5e44099813e0dc404c409f84c2153400e8071013e0a141688a30813f246454e828d00e50266040804500e22fea022c04500e2020416887da80c73e5c30481d0808b0fa400ec10d003a009c0088269031212bc01f80b101660dd415b809f22ae113a01fc2b700c6042200ec08107ca1f5c00e8e9f007e1c2c34a403f81020f941dc88dd04c201140e9401d87720f7c04083e50fae12540f085af0b660074130809903a612ac1c481a9022e138c31b80b70441007638582c901020ee446e83e50fae007401f81b303a500fe04087d709c644941ef88dd03f218ac1fa861301161e0c0e5803f223e0a0c20c91170e2a241a20cc1e503d61c5446f43f58d261064243862283c30f941fa82610c2a158434981e11db10fd61dc88dd01020f940e9804501020f940e983b90fae06ce38588dd07ca02cc05b914d03650ee61f2859b1f0e14cc1dc857904c2061a1dcc3e51f0e166c29980810fae1c2c23b82c907720a9c38582c906b201c404083e50fae03fc1fa80db120e076c4f143f5975a1a4c5d843b986b201c42e381dd03d60a9c47a80db01e61b8c6f790d507ea2412153c1cb0771007600e8489054e184c22f82f088531dcc235871d0ad61a3c14985db05563ca20dbc1b71236078c4c94129856e04a4213c06502110e462b5871d1bea02bc0de86d10a7a117c09b83912379108e85281eb03b627fa20fc6250d1d104e2098be088333d14346857c88270c2c5f743ff98060c8c5f043af9802300c18b8bee84fb09f411f407d875e176403e43ed80720e3475343e393363fac55d43df80221dcc46e4269901e09a2008c01103d607bc0f18998802300440f481f111c10046008892082b30564488864912c50b9e01982e709ae3a4a1edc487230d0f5629085b487a31c94116864a8793000c17443bd8b0626e421381f108da1dcc01b439b87ce0e6a1ddc4b70379087e10f920122750ee62ed82ee80e70b440398a30876711ac381439d849e44fa1cdc46522510e4675784b885ab186416a438b8bc21b3a1c3cb130ee628821c1c411186509a61c1826903be23da1c1c26912410c1e1838550864b0c1c2694009864a0022193c32700110c8e191800886e30f440044365879200221afc46300110d761ed800886430c84004431f863e0022195c32b00110d66222800886370c6c00443198632002218bc31700110c5618a800886270c4c004431186220022187c30f00110c36186800886170c2c004430986120022197c32f00110cb6196800886530ca4004434b8a920022156c09705590676725819c80030c4c000414b829601b219dc33709410c7630283d4854727c415140d1885e0342024c50f009108fe11f806c834f069c03642fb879618ba177c3cb08310b7e7a0906703790b7618e800885b30ef423c83b885a3116400442bf8592409c0c842af8c9e1c9a104c2090925)) (q (ReplayFast.packedGroup 6 0x15a4011851102f63a4c2b2850d030e38740b78f0a830f06ec05681330a22143c0e8819b030e25d20cdc5f71b62365c2648d3a80a702b401185110aca15a41f7850d00a6074470e816f857244fc0e6410b8046142c6ba4053832a042c11140478a5e0f42011c0470046010e267806c8047008c0ce81790a1a30242008c00804702f40ce804700a63e5c2b48043001233042b38569008e014c0d7804302de3b1c7cb851109ea133c2398c9b193e3254212819b004633120d7cf970a16330a021c19d008e014c7cb816f02f21444285850d0aca15a426c84d702a22e1c5c28b95172e3a4437b85ef1c9a010c2958401035e06cc5c8419d808e014c7cb850f02f22f8405e8cac80a701b402981790a1e2f846c085690632143c023879500a706dc0ce856900a60c3c0048daa80a705e4286805317da071c2008be4838f011c26781b7836e011a029c04702de05e42b285690616071c0298bc3033a0fba0e3c6f7008e14442b2856909ea05440e3802b0249071e0bc8f9d1771014e0a880530bde3ed429581b9035f05e42b28f0b180d0676267804682b3014c1604047808e15a40384047808e06040bc8ba2826b04d46c18bd7063235e209ac13500120c3c6cd413597c60c2c5f84047838e14440c08d3102a205e428781350ad2142c0ac85030dee17bc0234159833a361a023c16f02f2060428785650ad205440d785690aca0604287816f02a2011c69f830f1a85011e02381591e1606e47da8da682b305646c441af97ae2f8c5e081af1f6a06e478541c78ad2135c76f8e4c83673e5c0b781b307dd06de2b291a8836707448508ebd076906be0d78be317823e245fb41af861e05640238d42833b367c1878bf4830306042b28569033a06a61b88036833b06742b481810aca0d94285850f077e0e8428880c1019236540d489bf03362ed47c18c98835306042b285670a16143c1df856906ca2c241d080930a1a06a20cec5670a16143c1df8565030215a41b28b090742144428684d706420c2406081b3035e06747498dae836734bc7498225170906be049819b137e06a67058709161506761908c0483130ef44c841858c7a09d20c0c56906b905ae309846f011505960b5816506420c7c5e7416b9aae2f2c1938d6882cb2f1c1968d5a82b30c3c1908da080831a4c020414f8c4a08fa0a1c14306120c545f0414397de0c846c0408f811e124a0a0cc791c6904d6698921b00562f5a098c24f044104ae6b68bd1062a358a094c38b0d99045e19982e48223373c1968dbc821b04346c88dbd06423002086c10d1b1a0cac5f0410d85ba00245fd41039c9e08ec72640f380e203ca065c01d0c2902ce00e91208163116c1294099875e026418c831b1b9d02a65fd830f1b4d027e0c48295223e0d1a04ccbef1b4e36b4267832f1b55017e0fa85c50272167c01d80770aae0602028c46b218101161368f06807f17643e7401d87ce01b2008c01d007e043402881eb03de078c03780450022017c4ce854d07c6116c8b08a310dca0a0c3769173117a0a1a02fc06f0132163c593899b0c8a10f402f4099851a2c9c862899b0dea1914128879700be107c17a4045807e007404c80450385026604c805103de07ac01f801d013e2af204cc03f01520072028c03f003a0264028809f124a02a686286f50f2e07d414a818905660a047f890fe813f1a940e140518132043400888e120821bc43958051124a125c14b80131c6624642c781d51235014604c88e120821bbc39f810d002200fc00e8b271246191412882c9089240ec312868f010201c4028891a813304340f2809907be160c4794099807e00740c481f50dfa070c22a8045012606140a14045856609cc354804480bf0b240408359132601460058365059a2f8c2678be4808b050487f403f808a0b2401f81eb089a23741348feb03ba240c00e90c50dde1cfc1bb903b0c76108a022c03f03d6113446e82691fd60774481801d218a1bd43cb90af0c8a108a01fc44d11ba09a47f58051124a0a3401f82c9218a1bd43cb804508ce017a022c01d007e0b24073844d095e23741348099008a123c24886ab21fe461c21c85b10e6d0266226801d11ba09a47f58051124a00fc16490c50dea1e5c146848120b6017e7ee8422808b113400e88dd04d23fac0288925007e0b2486286ef0dae039c0228f1108761fac211404593a627548d88061044e130201fc44d11ba09a47f58051124a017c211803f01863efc377873f06ed00fe02f844d003a23741348feb00a2249414684af0566011401f8108808b113446e82691fd6014449280ad008a246404b81f30de21b7c06583c512350116211844d003a23741348051095e0f94205859b1f0e151c237809900fa246c32e85630089026649392170cc9017e028844d003a237425782690566405c49380990212027c48c90c10b36017c3458134813f113446e82691fd6249447b81f30dd61cc48df891a81331134134840b013e036404c409f80d6030c06480bd00e20f9c23581110722306204cc44d11ba09a47f58051124a0a342bb4051889a007446e82691fd6076c0378a01013227d404b81f30de21b7c04f80510591027e4e980ad01960f144fb4099889a23741348feb03b62804146806f01320b24385842308b628c204cc8dd04d211347f581db140201bc028c28d035d0116005836517c5) (ReplayFast.packedGroup 6 0x15ac01c801d01fe083c2a98065023e0aac17a920f09fe04f41dd42ab818a0fd43ee420f8ad600e400e83c9041e0c1440d835508be0b2a107c01d00720e842b5909d05ea3ab417c82b70556083c1028ee882bf15ac01c801d02be0f9c1f682eb015d0fd62a981ae87db0bd428c801d007200cc0d7c2cb035d0f9e2b58039003a0d54175c2eb0a7a02ca175c56b003a20b20afc56b003a057c32c882c82bf15ac01c801d018a1f74032811f02be15641754145864a1dc438d86f9028a30847408ccc828b3a1c0a243d9814e31da1cbc6990cb613fa147c28f1b550d3e1df809885fb0a3c6d584191b010a3e208828e857b0b041ec428f87fe3642092c1251ca60c1a145c28f06ca0872143cdb51b9a0c54605421d8b060a1c15a8065152a0dc45528b27043a2a9a143c2b5077e160c1048a9506e21534553856b0f85087634f8209077e1534166839b023a0b2422084a7050e2a5410e828a850f129c34f859715c6087483e427d84fa0f7a104c28704120efc05481eb045e0af41e48afe857b0a1c10483bf03d606045868065056a09d41f38597161109d601c811c84130f141f641eb850e0ad41f38275078a41f4376871303ba07940f5814d143a26fc10480a314d50a1e1eb827584ea0ad41f34275857a00dc0f883e684130fd41e283d712850596291854f1d1e1c92029c0431b8501061f988b701ed00e602180390d2609d4143804108a6014c6e18bfb064e0bf46c6405382ca0bf4029416586420c7c601405397c20cb46c94041807209d402186930636009c143820904060104227803309b601ec79a800f072e07f2020c31b1d16080a01cc04302ca00e413a808102ee066c0204039850e09d40b290670072014a0b2c03904ea0594143834f04ea00e41014453850e0d3a223cd19063e3472186c0431b4d0a3e1b2837115c900e601c82750086111c095cd6f1ae60c4c6b2403984ea47bc01c80490086140415a828705923b8c13a80490d16010c223830d02560a3c66a439787fa0e5a223c28704ea0bf221bc4371a21087e11d8492807700ec10f43c9858205d4129430d99ae0c5466a420384060c34184831f1b59080e6c682031b850c6e18d844707920c54601431b9b86369c18d8bfa87930c4c223430d9b1a36041898d9284070c346d3410f821e080a17fc50f0792393a023c679008d0bf617f82fd09ae0f22227c3490fa9045e0198116889b0ad416444479b5a0cb45f74247932e268c4cb8c4b048d0c461888dbd18020c546d5431186220cac18c8da686232fbc1888bfa87470e8c1b385e6808f185c023444599c20c8c67741d99dbe076221fc53303e510f602181b2886f34341848d18885f33cc1968cf68853401c13043ef845609b4711429185220fba211c13507c20896040817904490fbe0d8818885cb398c17187d505ca135c84c80ae87c30fbc1f0441f844e06be0328252826b04d40d78135083e2f641848be4883f04d418a83211af50fd601b83cf1261061e0c38d6687df0fd419483ee87eb0fd418882dd1af90fd61fa8d848807100c2088419864636b2209c09513311046186830b1b9d100e6c0837507ff0c5c6c943f5861636721f7c3e1062e0c8c6bc43ed879e00da1f4c2271c190f9e1f38037079e2a521f3c3d7078a2a8a1f1c5131c7100f601e8e54844b0f8c1f3831104490f9e6ab830b1abd0f9628692270d2d0f8e6b08d67061235621f0c08d1b0635ec1898d8e811b02346cd830d1b6d0236184831f1b5101b6046806c837706ec03643df9c6e01b2099c13300d90ece1d9806c87b70f6c036407d80fa01b2028c05100d90e6e1cd806c87a3461c0364099813201b21e3c7db00d90f06214806c870f0e1c03643b98e1601b2066c0cd00d90ed67a6806c875f3ffc03643a58e0601b21d0c48700d90e46894806c8717139c036437988ea01b208ec11d00d90dbe1b7806c81fb03f40364377878e01b21bac79500d90d6e347806c868f1eb40364333874a01b2198c40300d90c761bc806c861f1e3403642f589ee01b2170c83100d90b5638b806c859b3fac03642cb9d5e01b2160c4ab00d90a1e233806c84eb11ac0364269895a01b212cc3e100d9094e268806c849b1334036423b899601b211ac4c700d908be24b806c844f1254036422585ba35520d9c1b300d90826262806c823705fc08d818284072ccc3248a8081d733d45d480eb199506a60d4806c809b0d6c026420180da02bc1df8098830f061c03641f38af6008c2b941e38aca114a0f0c5150379076e03882d101e9073600e91f6811b0234042877a8097012c77041c787e6112439741bb87f2461a0dbc1dd0d0506ce0d981b70f2a0c9c6e741b7865e00246c941b387fe30020d7c32b06220b745ea41438af6008c71040538286014a0d4c4cf0115067668884111b69066e76f8f1283030aec0d3417b812e02544d6416f9ae635741868d64821705ec6c8810b1801023e047820881530d740d4405381523632011c053004606046b7413382f604ca029c50f0aca15a4029819b07de0674722817b02dd06765e28d41001206720cdc5650ad20fbc029850f09ae05c4749819b033b133c6a6419b9a820c2c6a24187899e35c20bdc413063200246c0416f899e04ce3ed879502170c3c6d540538ad2008c288850d00a604cc0bd8ca500aa3c4c11040538266042c02980ad09ae)))) (q (q (q (ReplayFast.packedGroup 6 0x79455f41e78b1e1fca0ecc70d2075075e02182fc839f3b943808158839b0d6416441b184b206c20e3c2c9243e06420d8c227079106be15a8151002106b612c8080833b0194249418b800a184a0c2c5150a1105ee161923881e70d7c079415f85a233b209ac357026905160ba83da827b30a405c8c8a82670d94009413186fe407c249412994022a9c56287351539040e0ce8daa811b050c21f90f0810714dc0f94041830a298c3248afa807f2914527857f1485004e15a8013011a2aa4020807d010601c42208a3105060a348b98aa68027020c0098041020601f401f90b90cee11c473d829f03ba04c2081c08d007e040c5938b12820702340944083807e2c9c041808d02062c4c094c2cd0471040e041808d020607741c34103a172020c16681e503ba25ba041c08d000a2aa454a807d01062a9c1668993014e02541b88c7681070234554807d0082110401f8005010502360028103059a023410e817b07b102360819173050601040468175088201c45184103856a00fc2c18128811b0ad401f82c9011a04a41668993047e41043128a78811b165c01f40838c523f6423f87910e7e102418f8d6f1b96085467940418082116c01f4041807e0014041807d011a0b5c10580410722040c58986290e764312020c20b007e00140208133043a06442288dbc82670014032811c8083020c03e8b05007e082c228808300fa2b9404682d7012e0102081c005043a36f2046c08300fa001401f8065023e047422d8dbd1b2208745898f2f15c9020e00280830582047c1728423000a020c160811f05ca0e4401f810d0cee016c7e38102810700140419067011a089409a408d8106019408f8e6281070194002811f016e0b947a083e0807f00fc039c073010600f401c800504160b92041c03d007200140414073807a00e400287a907720b941458073011a02dc0408fc7093902360028e4f06023e940ec4073807a00e4002807281070b7c039c3e109ca04d201fc03f056a2a9201fc005050a160c58880ab00fa0b440398945010639ec01f8331160211c4011808d038d020e0028583162201f41428073128a02ac2ec82bb2172287c536871503ae2c044e081e3010504c68e78a2082532c9c553411380fa17c207ec065074902ee3aa80bb006603f417486731e6a3b3421d80490d46274c34d857c81fb0d6422640bb81760c2c1918d6500b63c4c1808cd88177066c669406383ba28e200ec3eb000b0074002806300860d3c00e8063000a010c09980bb003a398a031c005008602ec00e80811066018c07e81130c16146a089c01d01761f5420140fd803a02ec419801d010202ec08981b10c1603f2089c78902ee0a3a031c01d0176001402181131e921e24031828e8227001402180bb003a044c30480630faa0a3a089c2b50086001400e80bb1066018c089860b0bfe0a42089c01d0c1e03f6836828e80c700741684005849a010c03280bb003a3914031883306023a4c7a08fc706f60bcc27080050062183c1b580fd092610b4094826d04ee0acc0d68112825300747a0806501760dec0028e9309c20dac419803106020bcc30780fd092610b47e38e45021220bc1f781cf04f60914089c0bb003a0b4463f8d4d1a3615546eb40fd81761a94139827f035a41aa031c01d01761f141268043056a019405d801d01fa1ddc305833b00c639447d28f9720ce14dc00686570212274c1d8827704f2044c215836b09d2112c3364113a08610e42c683f709d6237207ec01d0879018e00e8e4500c502de17281bc813b41ac83c866a80fb032c13490b9007a007407e817501563ef415d809d058e18141f1811300fa0b1428a8517011602dc0988221047a197408440b78156176401790892402005405b4113825209a4065803d013a3ef405586050bba03f40ba82c70576110485c86a7003a446c338813d03f218741138493072a0fa4089808b050608cc05a86a301b2261a094c269019600f47de80ab0bba176407e8175057616dc14a8303025218740c580b6827b09a403e907920d6348c33890f081fb09a400e8253019603f405585a50bba181405940fd861e007417080cb20d609a401e8ed104a60ad485c85f301560aec3028d230166117c28b8e7b108606f4844822104c2054407e8cf719f219fc67a40fd814e37a461681451851032e06580d78ade031615a8010816f09a4353836b043d00f600e80390ad600f43d480fd068e0734059d1311caa440201ec03d003a00e41d082b320b602dc1ad82f504ae08f405940b78072007401e8065023e0e8482d856b04a20e5a059c56b00720074032810904b60aa2028ca4314ce079c532403d8ad600e400e813d00a202cc0de80eb003a0f2401e81cc8167007401c815f027a01441dc838b07b60b0415783930166171c1e082ed0c7202dc0bd82ad02d212a415286c70f421b6405c80c705b102de01c801d07b60cd401c801d07161a2405983b905820abc1c983c9014e121415b847b038a3c0c6138c2b080230ba028c15f027a0144062856b007200743ee8293226206ba028c56b0072007417a820f00a244c490780390a9a064400e81cd073202cc05b846f01ae031c15582cb186a3192165c40d07050aae61b8c7d081e31aa05bc6c1066a02da028c56b0a9a007427185df07261834835806500a1083e2b58039003a0a4c880413d82be) (ReplayFast.packedGroup 6 0x24013807500f30bf41e9804680eb0efc013800900720262013c0271756011a01ac0ff03f9009e12e8081001200e401a805b0582089c1298027008e06cc2168fa880b70fac05b40358072001401a40099e1e00e4004401f80ee01d400f405987e61124202404f856207ea025d20107a1012627e8124807b004c551402b805635c40158cdd0042011c19c8d6f018e315422487630b2a0092015c0470672016c0158f0d1e1233cc0638c308057011c19c833f005603f4024402b808e0cd419c803d005636346798401042a372a015c17302da011c19a8151007a0084025802b009e031c627404f8002013c0638f4f212a307c2378c848097011c0008d411a56180c027852709fa0c1c3b785ef0a563c746cb846f195900ae0b9816d02a200840258d270c0600ac02c80c1193d016623791051aa20db41ea404b82e6011c19c807702a200f40108001009e012c7b6909508de34ea025c02b0a4e180c7a785b506da3a9c3b18c8c807b011c19a833f067236f46c88dcf007a05440b681731a9a34dc30180c70a4e3d3c0158c7f0b6a33041b69104807b011c19c8dbd00b63c240638c7e8043011c19c805b066a0cfc0d8838b007a3c341dd8f751e1233dc0108cdd0e1e33cc6728ccf1862334410483730a4e055c2f985b4807b011c19c838b03620cfc024803d1ae20cd46c883391b7a1c3c6a680c71e9e31fc8828cc0807b116c01e40499b8633dc3b1804a807b011c19c81b105f20cfc0248dc319ee08243b1807d007a32046b98de902e6083402c404982a2011c19c83c9045e0e2c0d882f9066a0cfc0248dbd1b2208242f983250ee21c6c37c8e8118fe029c0ca8d71212605cc69b4049808e01246798ce504120dbc01e83e3080233e2024c1510ec601246c68d5d18c208240b9820d04ba37a403e8059845620b2024c4fb0092464c19285270be607ac6b7870f1a9101263b8871b080201246e582151add01267408c55042a321a023c0590062012402380010102054403c816702da021402182fd05e6016c7828cf7186202d47d986f70df217bc3b880bb1b2e0c8c6e940bb8a4217ec0b0835f1a9a013c29540b59a560c8c69b4085805e0dec0eb407980b200c4024804719ba00bc1bd816e80b300c40218047010205e405d8d708063011c040803102f201246b783011aca0c246ae4031808e0204024820300b601ec782803100b235bc72b816d02a5016602480470406016c7828059063e031c63040598092011c101805b1e0a012e0638c808093011c02580810ce601240bc805919d633dc1898cf28093011c339804b009204aa02cc033145e01ea025c0470faa011c019807b00b202040a88f350ce6010c836838d00f2021420582d505a237446d58cc11a9a373c63f8d370a4a048c37b85ef0f0e012c0ac4085849a08d40238673008641b400082bf004e0d646d584171bae04c467a40798092011e00480430012000403c85470636021405a8bfb063e2f842a3831b007211c4210840b084a302c7228e4d222e2f143b38047181102d60008327065a363475e8dcd016a425c6e540b5865a0c9c6c684211a62058c01c8471081639140238d48810b01e42a3831b0012000426b8085064e0cb46c68f79085d02162a3831b0a82151429e802717f6301c5e28c0b063e17e45f08085181213e433c81af02c9021626b84e3007218dc23882e3045e0f7c1c2841c80f300040388c0300f2002401c8071180607cc0998bfa80f32fec29c85330a6e14d40d78bc5180e2fbc143822d0752105c0e740358622043401a8079010a370c1958c02810b0cbc1948bfa80f30c4408680350222300201ad0670582094c1138e6280130b440388c008003000468c8005006a096403c8d1d010a344472880830602000c01c8bb31a3600248f78d0c810b000468c803504b202145d983190439021603c8d1d0002346401a80bf035901e60008d19043a000468c803504b20c8c18b832f1a1a34443398bb2806b332c01a8bb3005e021476f8078810b00d45d980c319fe02f40008d19067234441a28d0d016a346c0428d1d02a2116c7c840c3818634841098d0a818700d45d980bd000234641a28d0d016a100468d4035816a01ac01a40bd8002346410e80851a3a0c8c18b832f1a1a34441738bb2810b000468c8005010a0d441f540b58002010c68c40858002346400283eb17660d3401ac0eb017a030c10f4001844a00046868035010a02d468883151766316c05fc1791a1502d6042803500020bfc6864085806a00046868d1d065a0c4c5d98f431a2100d60008d0d044203f2000c03500020b5c1df8321086e0c045d94035819200d4000835301f900d610480c90002021401a80550ade3c34665408581920b7408b8d1a806b325419f8d110756004c1044025806a484c0504001810a00940004085818e30e2012c6031a3900061df84471a3a0b5c112836d036200045d9808b004a02fc64a846f1a3e14842da843102b900061df8447044a03f4112836d1a3a13ec1df8447067a344400083a90756347c64a876100aa021433180b51a0a05440dc8f931d1e3ed2112c0c9018e30e40609105192903260648bb2822f0efc11281171a1a111c7608d0a844b0efc6888437062639dc68e415d82ba3412110c34917660d040648d18843f30e47658c94843b010c68d420f882e103468d420b93b6)) (q (ReplayFast.packedGroup 6 0x3fc06b807d018a001409580a1002601d41f48e9509c604ca007c07f221a032a006c00101fe055a003c00500fe0f240ba80d700fa032c0a282f90265000e35280168003019403f80d700fa03140a880050be60084059823b03160434001800d002a001c007803121ee0dac7a9808b006605cc00091b102663db428f853b00821a9416684930326033c069817b1d0e00a4164404180ca01fc06b807d000204cc00691b100660054086800306d643dc065818b016608ec03984f123a21f4c24980cf056a01cc0ae84288003003403f80d7000a000c0038031001e00840c58f5301160314019816d00e601f4065812504fa0ad405c81c5073e027402780ad0322004c87b85c70b1e010400080db02d201441e28c7480830644252807f00fa01cc020810f051a1942019c00d002a01fc06b810d00060dac0c580cb016608ec019812504fa019403f80d7018a0adc05c81c902fa084428b91f5092604dc31081a2806700348d88033059a01a2019c00d00fe035c08680c5031601f4099853b2362091c002800f00423d4c00980a503210036019800d000601fc06b818b016608ec010807d00e60314022815d10060564024816d0566056c125404980fe0084059823b0006035c0c5803302ba200c0ac810d00fa0acc02e8240808b000c02280a7000a45e2022c06500660034001807f01ae062c059823b004201f40ae8803008a1f4c0848492808b000c03f80cb0042035c8869105028d00ce0068033059a0ad4010819100fe01f400180cb0b1e000406d8051008a01fc03e82a301f6293a022c0210322000c03f807d0002036c065858f036a0142019c00d000601fc06580d7031601f401984f0805301240144033806604140344033884e000c03f80d703160034352810d016608ec01090f91006056414b8280801b01fc092827d00ca01fc0658003001a01f406b818b021a0174062803323ea01b40bf403380fe035c0c58125018a04c4153400d80ca01fc09280030196035c086818b016608ec0108073018a031c19e803308620034022818302fe0dac108851705f6124c17883b70c360ebc83c88e32245031e03f80130006008403e8073018a001403482cd0146064433780a581aa029205cc06508f9029603f807d00e6008433780030196163c6da8191094a01fc03e8073000a01040878363078a1a746578d0f017210547be406d80ee1db2034c003000a029c0fe400380ca01fc06b810d031602cc11d8021018a001408880a5038e000c176812b018e004c089812500da0354034855b05f501b603f80d700fa03140e5878300ba01b41a4811a8227019403f80c7004201f406b818b237a0ff406581610026000c17681c7000a000406a841700da2ddc1ca406d80fe035c0628005011601b400f40c7800601fc01081c701ae062c0028013018e14ec2ef91b101ab000420b8dcd07563312063c0650042000c176807f018a029406b810d016608ec03e8073079604dc09983fb03fe124c06a866f049e3ad2001c07f01ae062c01080c70a7a000c0078e3c8007019403f80c7016608ec089803300061db2089c07f01ae062c29e810d022504268de83fc81ab019403f812d0196035c0c580c5000a12341b483850116007c8c181ff01aa085410c817d056e072408440c780ca0314052807f0196035c08680b3047600146d38121024a058c06382fa82c7019403f8121025a00146d380cb016608ec0b18e7f018f0e240638c6c82c7019403f8121025a035c062812b23061db2090c07f01ae36b400080cb0b6600840e380c5031601f40a880730be605846da81330a7e474423081211b65058603f807d00e6056a0aec2b3084d056e8de8fe882b301948f640b380ca02cc0028253004201fc06b80cb031605140c2853d2201051603f80d7000a0d5440d8e5481670194271800504a601fc01080d70166032a010c065000a01fc0ba83a10872008430f83c9090a051417c839b0362035c03e80cb026637fc83c402182b201fc002814505f206c40ba839b01ae031409b80cb031604c4010802682b301fc06b810c82af00140fe405580aa015c213407f800a011c07f81fd00fe1f5a02fc24f00bd054e11383a2828f00140b54141845e050201dc1f9007504ce002882c813f0ae404f4131800a078a052c005014904ae12c8146824b00141494123845e137208ec7d10189021615a8084823300e41f2411780e6106a088c15b0189043600286d0820f08bc08c4103802629aa07ec22f0fe503d630d8fac804700e434c401980460062054c133015103260328039091e317c1e540c3874a011a060c3cf0b9233c205fc013161902f610a823e8177001419b8082816f0004081840f041e375a05ac0650d4a0ebc136827105322644053834320821bbc37380b5000a047422080f500d6074c7818c30816b0ebc14c838e815f0a5c352839d21c902660a7840680f70efc15a822f013229bc5338a51012e0d8c83e86f101361cac03d898c81330ad40f88a45056a290c04b809904c60d8c04b83bf056a08bc04d90ab12fa1bc4395807a81330d8c1df82b5045e3fd43ce86ed0e52484403dc1e706f9010602085d280eb2d946238b6880c33e947278061084d00ce00283c9020d00c60028198804f0014691860503c1002601c8009004e01d405783e1006601ec02b8030810b1ea40e640758072) (ReplayFast.packedGroup 6 0x379437a8797215e1bb4389811500f2053405c805d013e028a002c007000a009c083807d00121b9437688bd01f200cc1318e0b0c4a1e6405882c9018a00dc0284009804e0014083807d018a00243cf86ef01ee024c12a803d1fc6013a004c007004e116c0628005020e01f439f874900560b240ed80f101b2002201bc12705320acc0fa80e70d0202bc8af8248805707b42d080508013001c002802708b60a6401586250d6e382c2c78033012e002401e402b800e05d436b873f080e0fc48e18ebe804f001c245815501b20a6c150829d034e009c03f801783820312002c005052e160c00b831d00010016003845b020a03dc37786e70e7e02641f982c903b600140ba80a718fd008e003835d0696014c6e74013878e2fea002c0070362004c002401f800e0d7c054801b98fe00660218c76800300040f8851c80270364079400f8cee001a004cc1503a9001e15a8037000e2a94004800f1536003400986ef0e7e1bac164903b003218947058ac11172163c02c400d84b2003200cc037056a001c313804880270ad401b8007001e2a6c8629041158242b44cd400f800e0ad401b8049154a15fc0074009856a00dc0038aa50092002454d84bf001f026c45e8ac113361bc4395801f03a900260d88009000e00dc15a880b003a2a6c0388aa500920f3c16883cd0035002601b82b5000e01c45528049079e00240028bfb19e603947894009856a00dc0038aa50092004c0028ac301b2039c52687b70f3e1b9c03882d101dd001e01b82b50072002400780710032001c01182d119ea066c1e34023807a0d7401c804102bd006601e8a95003a23ac0718aa6800f0ad41648007155200f4804854d148a2a9c86d91550c76264a007c2b5007a0064164800f000e032c5548aa7051a436c4c9900903b218ec522400f856a003c01e4019807a06c4007ca9511d615345534009807e00ac0d880090056089c01c82b500b6001407f810101ca003c03081190292008c0688063021606b4782855f0032033c3fa801680c700242ba8cdc80b700ac01c841e8083066c76f80410aea3a641fc82bc808304d472781bc805700e4074802b0012007417284230082066c76f8e4f00b501060388bcb19da0c04222402b856a004401c857104ba33740668755005601dc025403f80820ad416484a5006e018c03486ad051a436c2bf8991218a076437586251bde1d14103803f0342036c2fa4069807211242a68a9d07ba22f43758529168a1d8c5a7406380820ad401b8063079e0b2401c800d000e09640658ac50b9240242248a4f19da36e40488035011609440fa8229033e150c2c080250211018e86286f50f2e42042c786ef0e7e1bac15a82c9001a096402cc69d00b2126a020c2b5059200e4006804101aa00ca02cc361021a0162020c449117a1bac5b58528801b0d940064037806e01a402080d506ca002401c82d1030d010601b806303e2079408b87a90b060102022c1e50089018e01b854d00e6439c0f8803300c61dd402e406380663ef432990e7057602ac07d81dd00660a7403181b50bc6163c064407383e200dc2a68033010a01cc0ee807501460312042c2b5006e15340428011033e03b405c4085806e01a415a854d010a0b24252826b00661cd402e8063036a004405fc58f21b902163d4864503e200cc0cb80738eea01fa036c077105101a601b858303e202fc873800702061dd40194007a1ce1ea401c8333000e01c42c88085180100de0f880370b0601ca01bc1f1018601a401b810f0e2601b2087c1f101864324034406d829a0314076806c806f079401b40c385760ad41bb80c28027010c12c8012821b0b5c1da400d808e0b245d5800b061a0032064cded025e0bba009c08d0025008e01c8ead01921f041b3819c801f002401c800f0866008a000c0010415016e000805a821300040a940838002020a032c06507d10416000841281fb000421f40e980020822071c06504e90236000808c81bb00040f940d78002050206ac0650765023e032808e81a700040a140cf80ca10d2065c06506f1031e00081be818700041c040b9800206da059c0650ed902b603281f6814b0004754409d80ca39fa048c0011c3d022e0008e1c80ff000453f407d80022afa03cc001166101d60008a3880e70004597406d800229ea034c0011659019e00085c280c700044f6405d800229f2028c0011495013e00089fc8093000455d404580022762020c00113b500de00089d6806b00042f64033800200da018c0011579004e009800e8053000401b81df13e9009e00081f100c5008600085870bcd007e2c780fc8037006c1ba8d8c802f00041114013893e001a007c0790401003600583591b55001e03280c2800b06c4023400180fe035c06280050002001c065818b024a09f415b80ff023a00340ba81b10792037c01380a70906024400f400d800a001c00082b7023a00340338034801b001c03f80d7031600040628005027203fc07380dd175e04ec0c780e3003e04ac17b400780ca00340038001020203fc03f80d7018a0014007825f002e029c87b813101d2032c0c58f6b03560b4c284844307fa004c1d3823b00ea124a00bc005000201fc06b800d001e097c00380ff002e019408f8227000201fc06b8005002604ec71e813f09c63a542498b73169a0eb45b4401780ca000403f8111023e))) (q (q (ReplayFast.packedGroup 5 0xa0c1328263001e00041648451004e1a9411780e9002601bc0068189153e24647f981270f3e1c1c1188a43056607d426180af01ea023a006c00700020b2422880e9012e006c142828304ce003c0068027003e006445e863d002d007e32b81231c7e06a40264019800e0004164845100321d8c67d4019803231f200bc6eb0a522aa2007c181004d00360138181001a001c00780bb00160d3412c80010592114401386a5045e001400b8299075e155c6eb80b70c8245a403d818d0005005e053803718fd003600281f1001a001c0078027052e001455483cf0016000416484510d4a004c0378927002e007c00e866f05b6373200fc035018e1fb465c80ff1a29007602f81c0802f01bc49380db14a2093c6b7400d80020b242a3800520120034522801101b2077c00b89f68023001c31e84a70c8e02243a4826320590036003863d08a23f5470a400b800e00041648451000a0d740388013000e001400082c908a2008c00780070002023400282c908a201c4008808102e23c3c06980fd01060d740f881df03d200744fb80c7001600346d0401d801e0b2415b81d1059e388c07f897d05b61eaa008c83300460d7400f802b006d0006003800500220d7c011800f000a0044010819b000220cc040835d004e03740bb80d7003a0a64115882f027900860038005002201c41af835d0025004600780010072004408080ff01ca039c06f8261004e0a5c352823f07be081428982810b0a019c3f281a500d900460ba801101d600e405e80268023004419f803c802300040ba80270d4a08bc0028011005e012c90082f9067206741708021042e40f400a90888023003c0ba8001004e00f417c833905c2004426a880501c219b201ec175000206ec008c00700d600140f8801100ee02cc4ab80288073001c0ba878a806f025c04a83bd068500060d88000806707c40f489928003001c002835d06be01c4009800f000a00c40cd803301fa023478781f103d200044c985c919b500ce003835f00460012018d0ad004f00140f88039006e00cc002802703620964003800f158a0b2431e8aa7079e17240184027806600e45628027000a0f7407b81ef0dd624946f78aa70252028c3db8a4e807300cc55380050066009c0ef80111402027c1ee8a9d01ee1bc439580bf078500de0038027000a0d7c038835d0046011c00980c5005608dc0728f0f1e0a086a019cb27000d00c66e480a51b9900ae00780dd0a72034c06280470026164402b8f0f02ee0acc1218f0504dd009e00281e9000e0024593899c801307c4002c005004e00240038de50dea1e5c8578044804f001c0028b27006100260628005000e) (ReplayFast.packedGroup 3 0x477a001c0270302025401382970016002412c800d00020b243528005001e267c008900901b225f4159815d000601543c181df12d2007478680c11325003e0188009800e00041648451000a003c053803700120f5c00d4009801e0624144800900020b2401381d90c4a02d2007c00503e2009c14c80010592004c45e86ef0e7e003c81d401380020b2401386a5020e2a7c8048a43038600a2007c625075d003600680010592009c0a781d8801b009c00690ad000e002c006825905120a14141826504c6003c00082c9004e1a94002899f1fe6152c3cf88e10e0e08c44be8003003a052c7b090f90d8100360038289050a)) (q (ReplayFast.packedGroup 1 0xc007800b00360f3c019400f804e000416480090006382c3128a7901ed002e016919d004a028400a836900ca021c056901d07fa0a0404e803b02e6) (ReplayFast.packedGroup 0 0x2b5000a07c40038009001a00041648451004e1a941178005052e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26310 : (runProg 6 (evenMask 217) (s26310,get4 s26310 0) p26310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h28 h42 h64 h72 h76 h78 h79 h80 h90 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4408,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1335 90),Z5540,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u42 Z2150 42),(R (R Z6868 u64 64) u128 128),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u24 Z2856 24)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4611,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5705,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2314 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z5337,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R Z1814 u103 103),(R Z5825 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),Z7323,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩,⟨⟨Z1039,Z5445,Z1039,Z1039⟩,⟨Z1953,Z6724,Z1953,Z1953⟩,⟨(R u113 Z2708 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3860⟩⟩,⟨⟨⟨Z35,Z4498,Z35,Z35⟩,⟨(R u90 Z1357 90),(R Z5564 u103 103),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2220,(R Z6903 u10 10),Z2220,Z2220⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4648 u103 103),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1557 29),(R Z5726 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2384 45),(R Z7120 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z905 u26 26),Z5369,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1831,Z5860,Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R (R Z7396 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3644⟩,⟨⟨Z1127,Z5464,Z1127,Z1127⟩,⟨Z1973,(R Z6755 u10 10),Z1973,Z1973⟩,⟨Z2762,Z7772,Z2762,Z2762⟩,Z3884⟩⟩,⟨⟨⟨Z87,Z4538,Z87,Z87⟩,⟨Z1407,Z5653,Z1407,Z1407⟩,⟨Z2242,Z6954,Z2242,Z2242⟩,Z3009⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4712,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u80 Z1638 80),Z5750,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7157 u64 64) u128 128),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨Z979,(R Z5392 u103 103),Z979,Z979⟩,⟨Z1855,Z6064,Z1855,Z1855⟩,⟨(R u113 Z2615 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3712⟩,⟨⟨Z1186,(R Z5485 u103 103),Z1186,Z1186⟩,⟨Z2032,Z6810,Z2032,Z2032⟩,⟨Z2782,Z7804,Z2782,Z2782⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4576,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1464 u76 76),Z5676,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u12 Z2261 12),(R (R Z7000 u64 64) u128 128),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3038⟩,⟨⟨Z554,Z5316,Z554,Z554⟩,⟨Z1754,(R Z5792 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z7249 u10 10),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3399⟩,⟨⟨(R u24 Z1002 24),Z5414,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,⟨Z2665,(R Z7698 u28 28),Z2665,Z2665⟩,Z3762⟩,⟨⟨(R u24 Z1212 24),Z5508,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2067,(R (R Z6847 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2822,(R (R Z7851 u64 64) u128 128),Z2822,Z2822⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4416,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1343 90),Z5547,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R Z6882 u64 64) u128 128),(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,Z2872⟩,⟨⟨(R u65 Z227 65),Z4618,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5711,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2319 109),(R (R Z7042 u10 10) u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3082⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5354,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1819,(R Z5832 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2532 49),(R Z7351 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3589⟩,⟨⟨(R u93 Z1070 93),Z5450,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R Z6737 u28 28),Z1960,Z1960⟩,⟨(R u113 Z2720 113),Z7744,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4504,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1374,Z5574,Z1374,Z1374⟩,⟨Z2225,(R Z6909 u10 10),Z2225,Z2225⟩,(R u42 Z2958 42)⟩,⟨⟨(R Z298 u78 78),Z4683,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1580 93),(R Z5731 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2396 45),Z7129,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z921,Z5376,Z921,Z921⟩,⟨Z1835,Z5866,Z1835,Z1835⟩,⟨(R u49 Z2587 49),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3672⟩,⟨⟨Z1140,Z5471,Z1140,Z1140⟩,⟨Z1983,(R (R (R Z6763 u10 10) u64 64) u128 128),Z1983,Z1983⟩,⟨Z2769,Z7776,Z2769,Z2769⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4546,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1411,Z5658,Z1411,Z1411⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6963,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z3018⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4719,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5760,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2472,(R Z7185 u10 10),Z2472,Z2472⟩,(R Z3258 u128 128)⟩,⟨⟨Z984,(R Z5396 u103 103),Z984,Z984⟩,⟨Z1859,Z6084,Z1859,Z1859⟩,⟨Z2645,(R (R Z7611 u64 64) u128 128),Z2645,Z2645⟩,Z3719⟩,⟨⟨Z1193,Z5496,Z1193,Z1193⟩,⟨(R u8 Z2037 8),(R Z6830 u28 28),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2795,(R (R Z7814 u64 64) u128 128),Z2795,Z2795⟩,Z4314⟩⟩,⟨⟨⟨Z139,Z4583,Z139,Z139⟩,⟨(R u29 Z1473 29),(R Z5682 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2276,Z7004,Z2276,Z2276⟩,Z3045⟩,⟨⟨(R Z562 u76 76),Z5321,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1762 u106 106),Z5803,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2515 113),(R Z7259 u10 10),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3439⟩,⟨⟨Z1018,Z5420,Z1018,Z1018⟩,⟨(R u109 Z1906 109),(R (R Z6628 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2670,(R Z7706 u28 28),Z2670,Z2670⟩,Z3767⟩,⟨⟨(R u24 (R u8 Z1217 8) 24),(R Z5524 u103 103),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6851,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2835,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1347 90),(R Z5551 u103 103),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2199,Z6888,Z2199,Z2199⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R Z244 u77 77),(R Z4627 u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1528 93),Z5715,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z7061,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3092⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5360,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,(R Z5836 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R (R Z7369 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨(R u93 Z1083 93),Z5455,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1965,Z6741,Z1965,Z1965⟩,⟨Z2743,(R (R Z7753 u64 64) u128 128),Z2743,Z2743⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4512,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1383 u28 28),Z5578,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2232,(R (R (R Z6916 u10 10) u64 64) u128 128),Z2232,Z2232⟩,(R u90 Z2985 90)⟩,⟨⟨(R u79 Z340 79),Z4688,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1590 93),Z5742,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z7138,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z932,(R Z5382 u103 103),Z932,Z932⟩,⟨Z1840,Z5871,Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3680⟩,⟨⟨(R Z1144 u88 88),Z5476,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1990,Z6772,Z1990,Z1990⟩,⟨Z2773,(R (R Z7793 u64 64) u128 128),Z2773,Z2773⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4552,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u90 Z1443 90),Z5662,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u12 Z2252 12),(R Z6984 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3029⟩,⟨⟨(R u65 Z447 65),Z4726,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5776,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u128 128),(R (R (R Z7226 u10 10) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3263⟩,⟨⟨Z989,Z5406,Z989,Z989⟩,⟨Z1863,(R (R (R Z6232 u10 10) u64 64) u128 128),Z1863,Z1863⟩,⟨Z2651,(R (R Z7629 u64 64) u128 128),Z2651,Z2651⟩,Z3735⟩,⟨⟨(R Z1197 u88 88),Z5500,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2043 8),(R Z6837 u28 28),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2802,(R (R Z7826 u64 64) u128 128),Z2802,Z2802⟩,Z4327⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4591 u103 103),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1486 93),Z5694,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z7011,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3049⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),Z5325,(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨Z1786,Z5807,Z1786,Z1786⟩,⟨(R u113 Z2519 113),(R Z7268 u10 10),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3455⟩,⟨⟨Z1025,Z5425,Z1025,Z1025⟩,⟨Z1936,(R (R Z6688 u64 64) u128 128),Z1936,Z1936⟩,⟨Z2674,(R (R (R Z7717 u28 28) u64 64) u128 128),Z2674,Z2674⟩,Z3794⟩,⟨⟨(R u24 (R u8 Z1221 8) 24),Z5531,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2083,Z6856,Z2083,Z2083⟩,(R Z2839 u103 103),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4480,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1353 90),Z5556,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2210,Z6893,Z2210,Z2210⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z263 8),(R Z4640 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1535 93),Z5721,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z7085,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5364,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,Z5855,Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩,⟨⟨(R u24 Z1107 24),Z5460,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,(R (R Z6747 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2750,(R (R Z7767 u64 64) u128 128),Z2750,Z2750⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4523 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1394,Z5583,Z1394,Z1394⟩,⟨Z2238,(R (R Z6931 u64 64) u128 128),Z2238,Z2238⟩,Z2999⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4702,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1594 93),Z5746,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2440,Z7148,Z2440,Z2440⟩,(R Z3207 u128 128)⟩,⟨⟨Z967,Z5387,Z967,Z967⟩,⟨Z1851,Z6000,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3690⟩,⟨⟨Z1148,Z5480,Z1148,Z1148⟩,⟨Z2000,Z6799,Z2000,Z2000⟩,⟨Z2778,Z7799,Z2778,Z2778⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4567,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1450 90),Z5670,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6993,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,Z3033⟩,⟨⟨Z512,Z4731,Z512,Z512⟩,⟨(R u42 Z1723 42),Z5784,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2507 113),(R (R Z7242 u10 10) u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3335⟩,⟨⟨(R u24 Z995 24),Z5410,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1867,(R (R (R Z6532 u28 28) u64 64) u128 128),Z1867,Z1867⟩,⟨Z2659,(R Z7690 u28 28),Z2659,Z2659⟩,Z3756⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),Z5504,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u8 Z2048 8),Z6841,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2815,Z7833,Z2815,Z2815⟩,Z4333⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4602,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1492 93),Z5700,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z7016,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3054⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),Z5330,(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1799,Z5814,Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R (R (R Z7291 u10 10) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩,⟨⟨Z1035,Z5429,Z1035,Z1035⟩,⟨(R Z1945 u46 46),Z6713,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2678,Z7733,Z2678,Z2678⟩,Z3830⟩,⟨⟨(R u93 (R u90 Z1287 90) 93),Z5536,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u109 Z2122 109),Z6860,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2846,Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4411,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1336 90),Z5541,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z6873 u64 64) u128 128),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R u24 Z2859 24)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4612,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1500,Z5707,Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z5338,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1815,(R Z5826 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2529 49),Z7330,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩,⟨⟨(R Z1040 u88 88),(R Z5446 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1954,(R (R Z6730 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u113 Z2713 113),Z7741,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1358 90),(R Z5565 u103 103),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2222,(R Z6904 u10 10),Z2222,Z2222⟩,Z2942⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4676,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1564 29),(R Z5728 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),(R Z7126 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z906,Z5370,Z906,Z906⟩,⟨Z1832,Z5861,Z1832,Z1832⟩,⟨(R u49 Z2577 49),(R (R Z7397 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3649⟩,⟨⟨Z1128,(R Z5465 u103 103),Z1128,Z1128⟩,⟨Z1974,(R Z6756 u10 10),Z1974,Z1974⟩,⟨Z2763,Z7773,Z2763,Z2763⟩,Z3885⟩⟩,⟨⟨⟨Z88,Z4539,Z88,Z88⟩,⟨Z1408,Z5654,Z1408,Z1408⟩,⟨(R u42 Z2243 42),(R (R Z6958 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3011⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4714,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u80 Z1644 80),Z5751,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7166 u64 64) u128 128),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨Z980,(R Z5393 u103 103),Z980,Z980⟩,⟨Z1856,Z6072,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7597,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3715⟩,⟨⟨Z1187,(R Z5486 u103 103),Z1187,Z1187⟩,⟨Z2033,Z6811,Z2033,Z2033⟩,⟨Z2783,(R (R Z7807 u64 64) u128 128),Z2783,Z2783⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4578,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1468 29),Z5677,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2262 12),Z7001,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3042⟩,⟨⟨(R u79 Z555 79),Z5317,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1759 u106 106),(R Z5793 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2512 113),(R Z7251 u10 10),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3432⟩,⟨⟨Z1005,Z5416,Z1005,Z1005⟩,⟨(R u45 Z1873 45),(R (R Z6599 u64 64) u128 128),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2666,(R Z7703 u28 28),Z2666,Z2666⟩,Z3763⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),Z5521,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2068,Z6848,Z2068,Z2068⟩,⟨Z2828,(R (R Z7852 u64 64) u128 128),Z2828,Z2828⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1344 90),Z5548,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2189,(R (R Z6883 u64 64) u128 128),Z2189,Z2189⟩,Z2878⟩,⟨⟨(R u65 Z232 65),Z4619,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1509 29),Z5712,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),(R Z7045 u10 10),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3086⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z5355 u103 103),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1820,(R Z5833 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3591⟩,⟨⟨(R u93 Z1076 93),Z5452,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,Z6738,Z1962,Z1962⟩,⟨(R u113 Z2726 113),Z7745,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1377,Z5575,Z1377,Z1377⟩,⟨Z2229,(R Z6910 u10 10),Z2229,Z2229⟩,(R u90 Z2976 90)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4684,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1581 93),Z5739,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z7131,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u90 Z923 90),Z5377,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1836,Z5868,Z1836,Z1836⟩,⟨(R u49 Z2588 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩,⟨⟨Z1141,Z5472,Z1141,Z1141⟩,⟨Z1984,Z6766,Z1984,Z1984⟩,⟨Z2770,(R (R Z7781 u64 64) u128 128),Z2770,Z2770⟩,Z4260⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4547,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1412,Z5659,Z1412,Z1412⟩,⟨Z2248,Z6964,Z2248,Z2248⟩,Z3023⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4720,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5764 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2474 80),(R (R (R Z7187 u10 10) u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3259 u128 128)⟩,⟨⟨Z985,Z5403,Z985,Z985⟩,⟨Z1860,(R (R Z6100 u64 64) u128 128),Z1860,Z1860⟩,⟨Z2646,Z7612,Z2646,Z2646⟩,Z3722⟩,⟨⟨Z1194,Z5497,Z1194,Z1194⟩,⟨Z2038,(R Z6831 u28 28),Z2038,Z2038⟩,⟨Z2796,(R (R Z7816 u64 64) u128 128),Z2796,Z2796⟩,Z4316⟩⟩,⟨⟨⟨Z141,Z4584,Z141,Z141⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5683 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2285,Z7007,Z2285,Z2285⟩,Z3046⟩,⟨⟨(R u12 Z574 12),Z5322,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1763 u106 106),Z5804,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2516 113),(R (R (R Z7264 u10 10) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3451⟩,⟨⟨Z1019,Z5421,Z1019,Z1019⟩,⟨(R Z1920 u103 103),(R (R Z6651 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2671,(R Z7707 u28 28),Z2671,Z2671⟩,Z3769⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),Z5527,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6852,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R Z2836 u103 103),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4475,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1348 90),Z5553,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2203,(R Z6890 u28 28),Z2203,Z2203⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z247,(R Z4628 u103 103),Z247,Z247⟩,⟨(R u93 Z1530 93),Z5716,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7066,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3098⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5361,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1824,(R Z5837 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z7370,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z1091,(R Z5456 u103 103),Z1091,Z1091⟩,⟨Z1966,Z6742,Z1966,Z1966⟩,⟨Z2744,(R (R Z7758 u64 64) u128 128),Z2744,Z2744⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4515,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1384 u28 28),Z5579,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2235,Z6923,Z2235,Z2235⟩,(R u90 Z2987 90)⟩,⟨⟨(R u79 Z343 79),Z4690,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5743,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7139,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R Z3183 u46 46)⟩,⟨⟨Z936,Z5384,Z936,Z936⟩,⟨Z1846,Z5872,Z1846,Z1846⟩,⟨(R u113 Z2602 113),Z7546,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3682⟩,⟨⟨(R Z1145 u88 88),Z5477,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,(R (R Z6778 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2774,(R (R Z7795 u64 64) u128 128),Z2774,Z2774⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4555,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1444,Z5666,Z1444,Z1444⟩,⟨(R u42 Z2253 42),(R Z6990 u28 28),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3030⟩,⟨⟨(R u65 Z452 65),Z4727,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5778,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z7238 u10 10) u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩,⟨⟨(R u24 Z990 24),Z5407,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1864,(R (R Z6292 u64 64) u128 128),Z1864,Z1864⟩,⟨Z2652,(R (R Z7632 u64 64) u128 128),Z2652,Z2652⟩,Z3738⟩,⟨⟨(R Z1198 u88 88),Z5501,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2044,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2044,Z2044⟩,⟨Z2804,(R (R Z7829 u64 64) u128 128),Z2804,Z2804⟩,Z4328⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4592 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1488 93),Z5695,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2293 u76 76),Z7012,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3050⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5326,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1788,Z5811,Z1788,Z1788⟩,⟨(R u113 Z2521 113),(R (R (R Z7271 u10 10) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3456⟩,⟨⟨Z1029,Z5426,Z1029,Z1029⟩,⟨Z1937,(R (R Z6700 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2675,(R (R (R Z7722 u28 28) u64 64) u128 128),Z2675,Z2675⟩,Z3799⟩,⟨⟨Z1254,Z5532,Z1254,Z1254⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6857,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z2840,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4484 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1354 90),(R Z5560 u103 103),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2212,Z6894,Z2212,Z2212⟩,(R u113 Z2927 113)⟩,⟨⟨(R u14 Z267 14),(R Z4643 u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1553,Z5722,Z1553,Z1553⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z7094 u64 64) u128 128),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5365 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,Z5856,Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩,⟨⟨(R u24 Z1108 24),Z5461,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1970,(R Z6748 u10 10),Z1970,Z1970⟩,⟨Z2753,Z7769,Z2753,Z2753⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4524 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1395,Z5584,Z1395,Z1395⟩,⟨Z2239,Z6946,Z2239,Z2239⟩,Z3002⟩,⟨⟨(R u8 Z357 8),Z4704,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5747,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,(R Z3208 u128 128)⟩,⟨⟨Z968,Z5388,Z968,Z968⟩,⟨Z1852,Z6008,Z1852,Z1852⟩,⟨(R u113 Z2612 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3707⟩,⟨⟨(R u24 Z1154 24),(R Z5482 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2001,(R (R Z6805 u64 64) u128 128),Z2001,Z2001⟩,⟨Z2779,Z7801,Z2779,Z2779⟩,Z4295⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4568,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1452 90),Z5671,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6994,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z3034⟩,⟨⟨(R u12 Z522 12),Z4732,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1735,Z5785,Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R (R Z7244 u10 10) u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3337⟩,⟨⟨(R u24 Z996 24),Z5411,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1868,(R (R Z6567 u64 64) u128 128),Z1868,Z1868⟩,⟨Z2660,(R Z7691 u28 28),Z2660,Z2660⟩,Z3758⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),Z5505,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2049 8),Z6842,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2817,(R (R Z7841 u64 64) u128 128),Z2817,Z2817⟩,Z4336⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4604,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1493 93),Z5702,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z7017,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3055⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5334,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1800,Z5815,Z1800,Z1800⟩,⟨(R u49 Z2525 49),(R (R (R Z7292 u10 10) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩,⟨⟨(R Z1036 u88 88),Z5430,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1946 u46 46),(R Z6720 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2679,Z7734,Z2679,Z2679⟩,Z3854⟩,⟨⟨(R u93 Z1292 93),Z5537,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u24 Z2847 24),(R Z4392 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4412,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1337 90),Z5542,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R Z6877 u64 64) u128 128),(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,Z2867⟩,⟨⟨(R u65 Z221 65),Z4615,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5708,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2316 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z5339,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R Z1817 u103 103),(R Z5827 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z7331 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3572⟩,⟨⟨(R Z1041 u88 88),Z5448,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1956,Z6734,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7742,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4502,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1359 90),Z5572,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2223,(R (R Z6906 u10 10) u28 28),Z2223,Z2223⟩,Z2946⟩,⟨⟨(R Z296 u72 72),Z4680,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1566 29),(R Z5729 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2393 45),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z907 u26 26),Z5371,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1833,Z5862,Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z7494,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3651⟩,⟨⟨Z1131,Z5469,Z1131,Z1131⟩,⟨Z1975,(R Z6758 u10 10),Z1975,Z1975⟩,⟨Z2764,Z7774,Z2764,Z2764⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4542,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1409,(R Z5655 u103 103),Z1409,Z1409⟩,⟨(R u42 Z2244 42),Z6961,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3012⟩,⟨⟨(R u8 Z366 8),Z4716,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5752,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u80 Z2468 80),(R (R Z7172 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3235 u64 64)⟩,⟨⟨Z981,(R Z5394 u103 103),Z981,Z981⟩,⟨Z1857,Z6075,Z1857,Z1857⟩,⟨(R u113 Z2617 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3716⟩,⟨⟨Z1190,(R Z5487 u103 103),Z1190,Z1190⟩,⟨(R u8 Z2034 8),(R (R Z6817 u64 64) u128 128),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2785,Z7808,Z2785,Z2785⟩,Z4310⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4579,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1469 29),Z5678,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2273,Z7002,Z2273,Z2273⟩,Z3043⟩,⟨⟨(R u79 Z556 79),Z5318,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1760 u106 106),(R Z5795 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2513 113),(R (R (R Z7256 u10 10) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3433⟩,⟨⟨(R u24 Z1008 24),Z5417,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z1885 45),(R (R Z6600 u64 64) u128 128),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2667,(R (R (R Z7704 u28 28) u64 64) u128 128),Z2667,Z2667⟩,Z3764⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),Z5522,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2070,Z6849,Z2070,Z2070⟩,Z2831,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1345 90),Z5549,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2197,Z6885,Z2197,Z2197⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z233 65),Z4620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5713,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3087⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z5357,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1821,(R Z5834 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3595⟩,⟨⟨(R u93 Z1077 93),Z5453,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z6739,Z1963,Z1963⟩,⟨Z2731,(R (R Z7747 u64 64) u128 128),Z2731,Z2731⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4508,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1380,Z5576,Z1380,Z1380⟩,⟨Z2230,(R Z6911 u10 10),Z2230,Z2230⟩,(R u90 Z2979 90)⟩,⟨⟨Z300,Z4686,Z300,Z300⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5740,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2411 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3158⟩,⟨⟨(R u90 Z926 90),Z5379,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1837,Z5869,Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z7534,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3677⟩,⟨⟨(R Z1142 u88 88),(R Z5473 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,(R Z6768 u28 28),Z1987,Z1987⟩,⟨Z2771,(R (R Z7786 u64 64) u128 128),Z2771,Z2771⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4548,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1440 90),Z5660,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u12 Z2249 12),Z6966,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3026⟩,⟨⟨(R u65 Z434 65),Z4723,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5767 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2476 80),(R Z7205 u10 10),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3260 u128 128)⟩,⟨⟨Z986,Z5404,Z986,Z986⟩,⟨Z1861,(R (R Z6168 u64 64) u128 128),Z1861,Z1861⟩,⟨Z2649,(R (R Z7617 u64 64) u128 128),Z2649,Z2649⟩,Z3724⟩,⟨⟨(R Z1195 u88 88),Z5498,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u8 Z2039 8),(R Z6832 u28 28),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2797,(R (R Z7817 u64 64) u128 128),Z2797,Z2797⟩,Z4322⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4586,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1484 93),(R Z5684 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7008 u64 64) u128 128),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3047⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z5323,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨Z1765,Z5805,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R Z7265 u10 10),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3452⟩,⟨⟨Z1023,Z5422,Z1023,Z1023⟩,⟨Z1924,(R (R Z6652 u64 64) u128 128),Z1924,Z1924⟩,⟨Z2672,(R Z7710 u28 28),Z2672,Z2672⟩,Z3774⟩,⟨⟨(R u24 Z1219 24),Z5528,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6853,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R Z2837 u103 103),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4476,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1349 90),Z5554,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2205,Z6891,Z2205,Z2205⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R Z4636 u103 103),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u93 (R u90 Z1531 90) 93),(R Z5717 u103 103),(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R u109 Z2357 109),(R (R Z7067 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5362,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,Z5853,Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z7373,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3618⟩,⟨⟨Z1095,Z5458,Z1095,Z1095⟩,⟨Z1967,Z6743,Z1967,Z1967⟩,⟨Z2748,(R (R Z7762 u64 64) u128 128),Z2748,Z2748⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4519,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1385 u28 28),Z5580,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2236,Z6925,Z2236,Z2236⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4692,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1592 93),Z5744,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7143,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z959,Z5385,Z959,Z959⟩,⟨Z1848,(R Z5988 u28 28),Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z7547,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3684⟩,⟨⟨Z1146,Z5478,Z1146,Z1146⟩,⟨Z1998,Z6796,Z1998,Z1998⟩,⟨Z2775,(R (R Z7796 u64 64) u128 128),Z2775,Z2775⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4556,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1446,Z5667,Z1446,Z1446⟩,⟨(R u42 Z2254 42),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3031⟩,⟨⟨(R Z455 u77 77),Z4728,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5780,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7239 u10 10) u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3331⟩,⟨⟨Z992,Z5408,Z992,Z992⟩,⟨Z1865,(R (R Z6400 u64 64) u128 128),Z1865,Z1865⟩,⟨Z2653,(R Z7688 u28 28),Z2653,Z2653⟩,Z3739⟩,⟨⟨(R Z1199 u88 88),Z5502,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2045 8),Z6839,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2805,(R (R Z7831 u64 64) u128 128),Z2805,Z2805⟩,Z4329⟩⟩,⟨⟨⟨Z177,Z4599,Z177,Z177⟩,⟨(R u93 Z1489 93),Z5696,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z7014,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3051⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),Z5328,(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨Z1789,Z5812,Z1789,Z1789⟩,⟨Z2522,(R (R (R Z7277 u10 10) u64 64) u128 128),Z2522,Z2522⟩,Z3458⟩,⟨⟨Z1030,Z5427,Z1030,Z1030⟩,⟨Z1940,(R (R Z6708 u64 64) u128 128),Z1940,Z1940⟩,⟨Z2676,(R (R (R Z7726 u28 28) u64 64) u128 128),Z2676,Z2676⟩,Z3813⟩,⟨⟨(R u93 (R u90 Z1281 90) 93),Z5533,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u45 (R u42 Z2089 42) 45),Z6858,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,Z2841,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4490,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1355 90),(R Z5562 u103 103),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2217,Z6896,Z2217,Z2217⟩,(R u113 Z2933 113)⟩,⟨⟨Z283,(R Z4644 u103 103),Z283,Z283⟩,⟨(R u29 Z1554 29),Z5723,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z7101,Z2382,Z2382⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5367,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1829,Z5858,Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨(R u24 Z1111 24),Z5462,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1971,(R (R Z6753 u10 10) u28 28),Z1971,Z1971⟩,⟨Z2754,Z7770,Z2754,Z2754⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4531,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1396,Z5585,Z1396,Z1396⟩,⟨Z2240,Z6950,Z2240,Z2240⟩,Z3005⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4706,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1606,Z5748,Z1606,Z1606⟩,⟨(R (R Z2457 u16 16) u46 46),Z7154,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3209⟩,⟨⟨Z969,Z5389,Z969,Z969⟩,⟨Z1853,(R (R Z6028 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3708⟩,⟨⟨(R u24 Z1155 24),(R Z5483 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2002,Z6808,Z2002,Z2002⟩,⟨Z2780,(R (R Z7802 u64 64) u128 128),Z2780,Z2780⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1454 90),(R Z5672 u103 103),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨Z2259,Z6995,Z2259,Z2259⟩,Z3035⟩,⟨⟨(R u79 Z550 79),Z5313,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1750,Z5788,Z1750,Z1750⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7247 u10 10) u28 28) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3339⟩,⟨⟨Z999,Z5412,Z999,Z999⟩,⟨Z1869,(R (R Z6568 u64 64) u128 128),Z1869,Z1869⟩,⟨Z2661,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2661,Z2661⟩,Z3759⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),Z5506,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2050 8),Z6843,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2818,(R (R Z7842 u64 64) u128 128),Z2818,Z2818⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4607,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1495 93),Z5703,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z7020,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3060⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),Z5335,(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨(R Z1812 u103 103),Z5816,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2526 49),Z7318,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩,⟨⟨(R Z1037 u88 88),Z5443,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1948 u46 46),Z6721,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2680,Z7735,Z2680,Z2680⟩,Z3857⟩,⟨⟨(R u93 Z1293 93),Z5538,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2133 u106 106),Z6863,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u24 Z2850 24),Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4414,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1341 90),(R Z5543 u103 103),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R Z6880 u64 64) u128 128),(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,Z2869⟩,⟨⟨(R u65 Z226 65),Z4616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1504 29),(R Z5709 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3080⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z5352,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1818,(R Z5830 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2531 49),(R Z7345 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3575⟩,⟨⟨Z1042,Z5449,Z1042,Z1042⟩,⟨Z1957,Z6735,Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z7743,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1360,Z5573,Z1360,Z1360⟩,⟨Z2224,(R Z6907 u10 10),Z2224,Z2224⟩,Z2947⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4682,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1568 29),(R Z5730 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z7128,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u90 Z920 90),Z5372,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1834,Z5864,Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩,⟨⟨Z1139,Z5470,Z1139,Z1139⟩,⟨Z1976,(R Z6762 u10 10),Z1976,Z1976⟩,⟨Z2768,(R (R Z7775 u64 64) u128 128),Z2768,Z2768⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4543,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1410,Z5657,Z1410,Z1410⟩,⟨(R u42 Z2245 42),Z6962,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3017⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4718,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5753 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2470 80),(R Z7180 u10 10),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3237⟩,⟨⟨Z983,(R Z5395 u103 103),Z983,Z983⟩,⟨Z1858,Z6080,Z1858,Z1858⟩,⟨Z2628,Z7607,Z2628,Z2628⟩,Z3718⟩,⟨⟨Z1192,Z5495,Z1192,Z1192⟩,⟨Z2036,(R Z6829 u28 28),Z2036,Z2036⟩,⟨Z2787,(R (R Z7811 u64 64) u128 128),Z2787,Z2787⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4580,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1472 29),Z5679,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2274,Z7003,Z2274,Z2274⟩,Z3044⟩,⟨⟨(R u79 Z557 79),(R Z5319 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1761,Z5802,Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R Z7257 u10 10),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3434⟩,⟨⟨Z1017,Z5419,Z1017,Z1017⟩,⟨(R u109 Z1905 109),Z6608,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2669,(R Z7705 u28 28),Z2669,Z2669⟩,Z3765⟩,⟨⟨(R u24 Z1216 24),Z5523,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2073,Z6850,Z2073,Z2073⟩,(R Z2834 u103 103),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1346 90),Z5550,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2198,Z6887,Z2198,Z2198⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u65 Z239 65),(R Z4626 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 (R u90 Z1527 90) 93),Z5714,(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R u109 Z2323 109),Z7059,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3088⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5358,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,(R Z5835 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z7362,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨(R u93 Z1082 93),Z5454,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1964,Z6740,Z1964,Z1964⟩,⟨Z2734,Z7748,Z2734,Z2734⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4510,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1382 u28 28),Z5577,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2231,(R Z6914 u10 10),Z2231,Z2231⟩,Z2983⟩,⟨⟨(R u8 Z310 8),Z4687,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u93 Z1583 93),Z5741,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7137,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u90 Z927 90),Z5381,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1838,Z5870,Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3679⟩,⟨⟨(R Z1143 u88 88),Z5475,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1989,Z6770,Z1989,Z1989⟩,⟨Z2772,(R (R Z7790 u64 64) u128 128),Z2772,Z2772⟩,Z4270⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4551,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 Z1441 90),Z5661,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2250,(R (R Z6970 u64 64) u128 128),Z2250,Z2250⟩,Z3028⟩,⟨⟨(R u65 Z441 65),Z4724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5775,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2479 80),(R (R (R Z7214 u10 10) u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3261 u128 128)⟩,⟨⟨Z988,Z5405,Z988,Z988⟩,⟨Z1862,(R Z6207 u10 10),Z1862,Z1862⟩,⟨Z2650,(R (R Z7622 u64 64) u128 128),Z2650,Z2650⟩,Z3733⟩,⟨⟨(R Z1196 u88 88),Z5499,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u8 Z2040 8),(R Z6833 u28 28),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2801,(R (R Z7822 u64 64) u128 128),Z2801,Z2801⟩,Z4326⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4588,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u93 Z1485 93),(R Z5686 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2291 u76 76) u106 106),Z7010,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3048⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),Z5324,(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨Z1770,Z5806,Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z7266 u10 10),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3454⟩,⟨⟨Z1024,(R Z5423 u103 103),Z1024,Z1024⟩,⟨Z1925,(R (R Z6672 u64 64) u128 128),Z1925,Z1925⟩,⟨Z2673,(R (R (R Z7711 u28 28) u64 64) u128 128),Z2673,Z2673⟩,Z3793⟩,⟨⟨(R u24 (R u8 Z1220 8) 24),Z5530,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6855 u64 64) u128 128),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R Z2838 u103 103),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4478,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1350 90),Z5555,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2209,Z6892,Z2209,Z2209⟩,(R u49 Z2895 49)⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R Z4639 u103 103),(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u93 (R u90 Z1533 90) 93),Z5719,(R u93 (R u90 Z1533 90) 93),(R u93 (R u90 Z1533 90) 93)⟩,⟨(R u109 Z2358 109),Z7082,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5363,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,Z5854,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z7375,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩,⟨⟨(R u24 Z1096 24),Z5459,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1968,Z6745,Z1968,Z1968⟩,⟨Z2749,(R (R Z7765 u64 64) u128 128),Z2749,Z2749⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4520,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1388,Z5582,Z1388,Z1388⟩,⟨Z2237,Z6930,Z2237,Z2237⟩,(R Z2993 u106 106)⟩,⟨⟨(R u8 Z354 8),Z4700,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5745,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2435,Z7146,Z2435,Z2435⟩,(R Z3206 u128 128)⟩,⟨⟨Z960,Z5386,Z960,Z960⟩,⟨Z1850,Z5996,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3689⟩,⟨⟨(R Z1147 u88 88),Z5479,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,Z6797,Z1999,Z1999⟩,⟨Z2776,Z7797,Z2776,Z2776⟩,Z4293⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4560 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1448,Z5668,Z1448,Z1448⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6992,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,Z3032⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4730,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1712,Z5783,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R (R Z7240 u10 10) u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3333⟩,⟨⟨Z993,Z5409,Z993,Z993⟩,⟨Z1866,(R (R Z6448 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2654,(R Z7689 u28 28),Z2654,Z2654⟩,Z3741⟩,⟨⟨(R u24 Z1203 24),Z5503,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u8 Z2046 8),Z6840,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2807,(R (R Z7832 u64 64) u128 128),Z2807,Z2807⟩,Z4332⟩⟩,⟨⟨⟨Z183,Z4600,Z183,Z183⟩,⟨(R u93 Z1490 93),Z5697,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3052⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),Z5329,(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1791,Z5813,Z1791,Z1791⟩,⟨(R u49 Z2523 49),(R (R (R Z7282 u10 10) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩,⟨⟨Z1031,Z5428,Z1031,Z1031⟩,⟨Z1943,(R (R Z6712 u64 64) u128 128),Z1943,Z1943⟩,⟨Z2677,(R (R (R Z7731 u28 28) u64 64) u128 128),Z2677,Z2677⟩,Z3816⟩,⟨⟨(R u93 (R u90 Z1286 90) 93),(R Z5534 u103 103),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u109 Z2121 109),Z6859,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u24 Z2844 24),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4492,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1356 90),(R Z5563 u103 103),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2219,(R (R Z6900 u64 64) u128 128),Z2219,Z2219⟩,(R u113 Z2934 113)⟩,⟨⟨Z292,(R Z4647 u103 103),Z292,Z292⟩,⟨(R u29 Z1555 29),Z5724,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R (R Z7106 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z904 u26 26),Z5368,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1830,Z5859,Z1830,Z1830⟩,⟨Z2575,(R (R Z7394 u64 64) u128 128),Z2575,Z2575⟩,Z3642⟩,⟨⟨Z1114,Z5463,Z1114,Z1114⟩,⟨Z1972,(R Z6754 u10 10),Z1972,Z1972⟩,⟨Z2757,Z7771,Z2757,Z2757⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4532,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1406,Z5586,Z1406,Z1406⟩,⟨Z2241,Z6952,Z2241,Z2241⟩,Z3006⟩,⟨⟨(R u8 Z360 8),Z4708,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5749,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7156,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3211⟩,⟨⟨Z971,(R Z5391 u103 103),Z971,Z971⟩,⟨Z1854,(R Z6035 u10 10),Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z7589,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3710⟩,⟨⟨Z1167,(R Z5484 u103 103),Z1167,Z1167⟩,⟨Z2030,Z6809,Z2030,Z2030⟩,⟨Z2781,Z7803,Z2781,Z2781⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1457,Z5674,Z1457,Z1457⟩,⟨(R u12 Z2260 12),Z6996,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3037⟩,⟨⟨(R u79 Z551 79),Z5315,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1751,(R Z5790 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2510 113),(R Z7248 u10 10),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3395⟩,⟨⟨(R u24 Z1001 24),Z5413,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1870,Z6572,Z1870,Z1870⟩,⟨Z2663,(R Z7697 u28 28),Z2663,Z2663⟩,Z3760⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),Z5507,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2051,Z6845,Z2051,Z2051⟩,⟨Z2820,(R (R Z7848 u64 64) u128 128),Z2820,Z2820⟩,Z4345⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4608,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1497 93),Z5704,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3066⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5336,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1813 u103 103),(R Z5824 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2527 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3500⟩,⟨⟨(R Z1038 u88 88),Z5444,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1951,Z6723,Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z7738,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3859⟩,⟨⟨(R u93 Z1299 93),Z5539,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u42 Z2144 42),Z6867,(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u24 Z2853 24),Z4406⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26310 ok26310)
