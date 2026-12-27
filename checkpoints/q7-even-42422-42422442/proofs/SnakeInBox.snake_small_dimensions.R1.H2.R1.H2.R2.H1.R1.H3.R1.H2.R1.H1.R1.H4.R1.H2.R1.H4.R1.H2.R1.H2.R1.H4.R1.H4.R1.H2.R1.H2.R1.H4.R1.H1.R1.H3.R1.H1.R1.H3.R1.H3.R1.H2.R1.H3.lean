import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s40827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 918821190502694928) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758980235) (lf 9298167911833444024360) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 1130537660042870852) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 4899086345) (lf 3383707) (lf 4899086345) (lf 4899086345)) (node (lf 129753983254668) (lf 1080981565829988368) (lf 129753983254668) (lf 129753983254668)) (node (lf 12396716465226405969936) (lf 1008901980485746734) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194343) (lf 972885280778911752) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361898509) (lf 878301993499017246) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 8265042150715703230492) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765570287955020955674) (lf 1008918473160163404) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 135805928259766) (lf 1062930883168108564) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1302683) (lf 918841538581725238) (lf 1302683) (lf 1302683)) (node (lf 125907571875973) (lf 7896107270340352737310) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 10403102742) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 16510550134) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 783720896249823248) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 9297969755648862617644) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1130537660848177232) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 109964249595920) (lf 11476787339) (lf 11476787339)) (node (lf 96218677297294) (lf 9297870667660967264284) (lf 96218677297294) (lf 96218677297294)) (node (lf 102158438002440724053245970) (lf 8265042163909842763828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 9395699724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 900812289282998307) (lf 1220629) (lf 1220629)) (node (lf 466985) (lf 9298167905236374257692) (lf 466985) (lf 466985)) (node (lf 1810525) (lf 9298167937122211463254) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 14496743446) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 1135017065582231619) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 118210990497927) (lf 9298167906335885885470) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 137999849816102) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 1071971067906097208) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580040) (lf 1080959575597105168) (lf 127554691580040) (lf 127554691580040)) (node (lf 14966988999) (lf 1008900880974118956) (lf 14966988999) (lf 14966988999)) (node (lf 110016382146554406048989228) (lf 666607515399782408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835723) (lf 756690501989851164) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579237) (lf 7527046286976412385308) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672278) (lf 900819986669961270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 1098997065730392076) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 918828892922937388) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 7379472335485979164702) (lf 4094074925) (lf 4094074925)) (node (lf 1135030266232406172) (lf 1130517864806744072) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2072817) (lf 127554355527716) (lf 2072817) (lf 2072817))) (node (node (lf 1400995) (lf 138549404860500) (lf 1400995) (lf 1400995)) (node (lf 12101532530700077023240) (lf 9297942731852075089960) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16443547813) (lf 13959913552) (lf 16443547813) (lf 16443547813)) (node (lf 3277107) (lf 9002947964452679057476) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 1135007169977434128) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978771065159822) (lf 9297969756748374245422) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104127393965) (lf 108860778528776) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603766799) (lf 107212853379100) (lf 25840603766799) (lf 25840603766799)) (node (lf 134152566751380) (lf 7379508363183486566428) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 9298167919530025418806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416615604) (lf 8707538824106122330132) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 963870385950048390) (lf 1008901980485435427) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1614019) (lf 6715425577628246376478) (lf 1614019) (lf 1614019)) (node (lf 193520556818524) (lf 1130537656284774412) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178761) (lf 15972810808) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 774704900767711248) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 7896107275837910876200) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 16846094392) (lf 15638257831) (lf 15638257831)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1080950779503951888) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 7527055302971760164908) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 118760543928347) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110512261111943) (lf 3506559) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026049810447) (lf 1135039055815114768) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206733) (lf 8855401021365870575662) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 8560181037701221892104) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389073414974177288) (lf 86867056287774) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135252212596902) (lf 7896125283639350624284) (lf 135252212596902) (lf 135252212596902)) (node (lf 2056413) (lf 8855401037858544992332) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 7674728321559367811092) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478020865789331144716) (lf 1008906378532118582) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026930679425286276) (lf 7896125284738862252062) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 138003206029334) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 134156257230956) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 918828887084204048) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 8264961094718503436332) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 138004682965102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 13086916624) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 6715371533333206204444) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089988771729391762) (lf 9298077846437966217268) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194321) (lf 129751768203276) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704491029) (lf 918841537642201128) (lf 5704491029) (lf 5704491029)) (node (lf 516147) (lf 6641584558137745408030) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 747682759421771784) (lf 6510321693) (lf 6510321693)) (node (lf 1711436585662906428) (lf 118757322588182) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14966579351) (lf 963882483530252364) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 774711500521963560) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1130531060959739942) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 135254426697784) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 3020251147) (lf 918833285130780688) (lf 3020251147) (lf 3020251147)) (node (lf 14966988943) (lf 8855401020266358947884) (lf 14966988943) (lf 14966988943)) (node (lf 139104127639757) (lf 8781316786604770230280) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552966797) (lf 783712100156727324) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 8855211860285916020764) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881943) (lf 918834385179476022) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 9529917454) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 963877534184423468) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 8264916051025648255006) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 1130531058946473992) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 135250937036836) (lf 3162371) (lf 3162371))) (node (node (lf 29140078338053) (lf 1080981571400237142) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147973) (lf 810740297540993064) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 15570526312) (lf 7986815079) (lf 7986815079)) (node (lf 3424565) (lf 972891882009526342) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 1080973869248479248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 8264961095818015064110) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 130851011411976) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961448974183116652550) (lf 1080949679992627228) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 8264952078723155656732) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 8265060189303468556360) (lf 123709622509769) (lf 123709622509769)) (node (lf 974963) (lf 747678905762365460) (lf 974963) (lf 974963))) (node (node (lf 3825393673) (lf 1080971124630487086) (lf 3825393673) (lf 3825393673)) (node (lf 1613893) (lf 8264952079822667284510) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 1130485979774369812) (lf 15101321433) (lf 15101321433)) (node (lf 3358987) (lf 114362363281476) (lf 3358987) (lf 3358987))) (node (node (lf 8412490009117514285188) (lf 900805692213133328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035209) (lf 918826688598081576) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 138005219033144) (lf 16577781959) (lf 16577781959)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 819747494782369808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388872717) (lf 8855220876281263800364) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 1130531063107223622) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900812293645844612) (lf 86865915133968) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328842320922066958) (lf 6641539521041959993372) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16175079633) (lf 9298239972726016966702) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 1071975467697684488) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675923) (lf 1080950779503992862) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 963856087936303132) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 9298239989218691383372) (lf 2056415) (lf 2056415)) (node (lf 7852597305) (lf 972891878654083092) (lf 7852597305) (lf 7852597305))) (node (node (lf 85837127663780156267462668) (lf 1080963973643788342) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027664485213765386246) (lf 963857187447930910) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990891) (lf 1130537656955863062) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 936856480001851448) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378424328) (lf 1080958476085461008) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8117504253868195217548) (lf 8265042159511796252716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 1130537662458789992) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740152582149) (lf 123158389325840) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282405043) (lf 7895963154052764991516) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879316) (lf 1135006070466052148) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16175145169) (lf 1062926485121597452) (lf 16175145169) (lf 16175145169))) (node (node (lf 99516339626131) (lf 1008913530189774888) (lf 99516339626131) (lf 99516339626131)) (node (lf 11584834534455200006170) (lf 756691604454309918) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369933) (lf 85221278416904) (lf 8389369933) (lf 8389369933)) (node (lf 16980549853) (lf 972891878788300822) (lf 16980549853) (lf 16980549853))) (node (node (lf 1843357) (lf 1080976073842098252) (lf 1843357) (lf 1843357)) (node (lf 57729796874311) (lf 6641611585233067819048) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 1130538757541249062) (lf 15906709733) (lf 15906709733)) (node (lf 3457321) (lf 1071986461069115448) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 1080962874132037648) (lf 11745452171) (lf 11745452171)) (node (lf 16040681615) (lf 9298239971626505338924) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823949) (lf 7674521149379438624776) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828892453707914) (lf 878301993364799516) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593337364) (lf 7379481341585722294300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 9298077847537477845046) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852564533) (lf 130851414065166) (lf 7852564533) (lf 7852564533))) (node (node (lf 118209782145171) (lf 878300895061114926) (lf 118209782145171) (lf 118209782145171)) (node (lf 516151) (lf 6715398556030482104350) (lf 516151) (lf 516151)) (node (lf 15101321431) (lf 1130484879725854732) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 127554489745446) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044026257412) (lf 1080987066810892384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 7379517376979811090472) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 15973179502) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 1044953874765250640) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 1008918473160097808) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 8265042160611307880494) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211051) (lf 891787497708126216) (lf 7584211051) (lf 7584211051))) (node (node (lf 10671480971) (lf 756694358199435294) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258007) (lf 7527091322972686172188) (lf 65424633258007) (lf 65424633258007)) (node (lf 15034163400) (lf 1080973869248577608) (lf 15034163400) (lf 15034163400)) (node (lf 7986667575) (lf 14496727060) (lf 7986667575) (lf 7986667575))) (node (node (lf 153935386165268) (lf 107214463991860) (lf 153935386165268) (lf 153935386165268)) (node (lf 55531042086981) (lf 7527091324072197799966) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843421) (lf 138003206012948) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 127557308317776) (lf 3244303) (lf 3244303))) (node (node (lf 30239724216359) (lf 1008892084880637968) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560226109437932765320) (lf 963862685006069800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 936856485035114564) (lf 1908841) (lf 1908841)) (lf 3293511)))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 963862685005709328) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 810742496564248620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 138003206504528) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 107213926793232) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 711654508668895260) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 8855256909476329340980) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 8707529812508821061644) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 1135014319085289502) (lf 12013723795) (lf 12013723795)) (node (lf 466999) (lf 8265105201110486532124) (lf 466999) (lf 466999)) (node (lf 1728667) (lf 1080987063388209236) (lf 1728667) (lf 1728667)) (node (lf 206716105719864) (lf 90170020102166) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 990878240020267148) (lf 109964249694280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430052551) (lf 8265105202209998159902) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 16845668388) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 1044943972181000248) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 918829986595848208) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898083468) (lf 8265060173910305767468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 1130538762775740532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217805837) (lf 138546787147792) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 8855446060660679245876) (lf 1761367) (lf 1761367)) (node (lf 7986896979) (lf 8707800028486463782924) (lf 7986896979) (lf 7986896979))) (node (node (lf 98966516703378) (lf 878297596391964716) (lf 98966516703378) (lf 98966516703378)) (node (lf 1400987) (lf 9297915704756752678942) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130511267736879112) (lf 16980386013) (lf 16980386013)) (node (lf 210014640652350) (lf 107763145932836) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 352291) (lf 123151745450051) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 783718699776720936) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 13154607172) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 8560181070686570725444) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 100061195714576) (lf 1417261) (lf 1417261)) (node (lf 16040845455) (lf 810743596075876398) (lf 16040845455) (lf 16040845455)) (node (lf 132507057627309) (lf 91268592222216) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 17043571204107) (lf 918841536836894748) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322573461) (lf 8264925057125391384604) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068439) (lf 8265105215404137693238) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664461493) (lf 1044953870336065550) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145159) (lf 918841538044854318) (lf 118209782145159) (lf 118209782145159)) (node (lf 565315) (lf 7895990176750040891422) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 16845471756) (lf 1826975) (lf 1826975)) (node (lf 3482023) (lf 13959299128) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 1135039055815114819) (lf 99517145063557) (lf 99517145063557)) (node (lf 119311039013061) (lf 8264961092519480180776) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 16510050422) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8707908152260916215888) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 123151745450000) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843385361) (lf 8265060175009817395246) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449927727) (lf 1062924286098341896) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 878297595452440606) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 8855256896282189807644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 8855446071655795523656) (lf 778323) (lf 778323)) (node (lf 7986667575) (lf 891794094777892884) (lf 7986667575) (lf 7986667575))) (node (node (lf 253979) (lf 1135006073083625524) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 8855256897381701435422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843409) (lf 1130534358286712852) (lf 1843409) (lf 1843409)) (node (lf 3457297) (lf 15571026024) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120685952352403462) (lf 774706000279355408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 8265105207707556298792) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 138003206406212) (lf 62129453998121) (lf 62129453998121)) (lf 3457353))))) (node (node (node (node (node (lf 90119) (lf 3440973) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 86867055984656) (lf 127005875314855) (lf 127005875314855)) (node (lf 1925323) (lf 9298239969427482083368) (lf 1925323) (lf 1925323)) (node (lf 128108608430249) (lf 1130538759554515012) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 1135024762163740688) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078722576) (lf 1080959575597416494) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192058031) (lf 8560172030501967134728) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898505) (lf 900806791725080606) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418967) (lf 8855337961075482624028) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1080976068271833164) (lf 1827037) (lf 1827037)) (node (lf 135805928128694) (lf 1071938082557067284) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269907) (lf 100061195821110) (lf 1269907) (lf 1269907)) (node (lf 1026932878649893058) (lf 8265042151815214858270) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990885) (lf 16845553686) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 129757942218856) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 810742494416699408) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510062301381) (lf 7527091331768779194412) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 1130538760359821392) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 112155286593552) (lf 13624270987) (lf 13624270987)) (node (lf 130853629149350) (lf 6346436651858344083484) (lf 130853629149350) (lf 130853629149350)) (node (lf 16309215443) (lf 9298059832039456702516) (lf 16309215443) (lf 16309215443)) (node (lf 16175194349) (lf 114358605185036) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946329107) (lf 900827139132686376) (lf 1946329107) (lf 1946329107)) (node (lf 516157) (lf 9298239962830412316700) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 9298239994716249522262) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 130851950936086) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 1135017070347386952) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503909063) (lf 9298239963929923944478) (lf 15503909063) (lf 15503909063)) (node (lf 7047258149) (lf 1130511269750145062) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 127557845188664) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 127554691563656) (lf 1135002771930857488) (lf 127554691563656) (lf 127554691563656)) (node (lf 16040730823) (lf 1080958476085788716) (lf 16040730823) (lf 16040730823)) (node (lf 139104396091627) (lf 7674512142180183867400) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95118293049477) (lf 756694358065217564) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579221) (lf 774704903452196892) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 8265042165009354391606) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 82472901722126) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 918841537910636588) (lf 2080563219) (lf 2080563219)) (node (lf 4094074909) (lf 7527046288075924013086) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 118756382826504) (lf 1826911) (lf 1826911)) (node (lf 2072801) (lf 129753378816036) (lf 2072801) (lf 2072801))) (node (node (lf 1466531) (lf 138546787287107) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077006856) (lf 6715425583125804515368) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15369543845) (lf 16846028880) (lf 15369543845) (lf 15369543845)) (node (lf 3326259) (lf 9076734940747651481668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 918844280247222288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978771065127054) (lf 7527091332868290822190) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9298240007368016167116) (lf 114358336749576) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 25840603750411) (lf 963856087936163868) (lf 25840603750411) (lf 25840603750411)) (node (lf 1098977826827436180) (lf 7527082315773431414812) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 9298239977124063477814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 8781325800401094754324) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870386419851398) (lf 1008901984982138926) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1630403) (lf 7527082316872943042590) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 10403037198) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211529) (lf 16375513144) (lf 3211529) (lf 3211529))) (node (node (lf 125905692565637) (lf 783712100156669968) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 8265042157312772997160) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 138004279394360) (lf 16577847527) (lf 16577847527)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 127005338427527) (lf 1134993975837704208) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551710789) (lf 783720898799976492) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 118760544624710) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049777679) (lf 6198817663272125448220) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 9298122879135705120814) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913796782) (lf 972891877848776712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1225023080250851340) (lf 963877533244899358) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135252212596886) (lf 8265060165114212745244) (lf 135252212596886) (lf 135252212596886)) (node (lf 1810587) (lf 9298122895628379537484) (lf 1810587) (lf 1810587)) (node (lf 7986913385) (lf 972885281584218132) (lf 7986913385) (lf 7986913385))) (node (node (lf 10478164980977407000588) (lf 1008913531129298998) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026932878448541828) (lf 8265060166213724373022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 1044920335768289302) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 135255768875116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 94563637493776) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 8855256905078282829868) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 138005085618292) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 117653515821072) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 7379454319987958022172) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 963869282075836468) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177961) (lf 130851279847436) (lf 16175177961) (lf 16175177961))) (node (node (lf 3556941829) (lf 107213658685480) (lf 3556941829) (lf 3556941829)) (node (lf 516139) (lf 6715371534432717832222) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 1130494775062216712) (lf 6241820749) (lf 6241820749)) (node (lf 1711436585126035516) (lf 1062931982679736342) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 999886538786652302) (lf 1008918477656555596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120453701) (lf 7895981175048344272936) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 1130533259983028262) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 1062977062656868408) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 98961684070416) (lf 11745468587) (lf 11745468587)) (node (lf 16040730767) (lf 9298122878036193493036) (lf 16040730767) (lf 16040730767)) (node (lf 139104127639725) (lf 6124994647185017716744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 783712101566103580) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 9297933718055750565916) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 7896125297933001785398) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679221) (lf 114358739402766) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447049751) (lf 1080958476085461027) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 8855211861385427648542) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 1130534357481406472) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 11140530214) (lf 3187075) (lf 3187075))) (node (node (lf 55528894341157) (lf 1135024762163740739) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 7896017203845363302440) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 16846225512) (lf 7047274567) (lf 7047274567)) (node (lf 3522869) (lf 8560226107782356140102) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 1135017065582231568) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62127843418185) (lf 8855256906177794457646) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 134149546344456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961448981879765196810) (lf 1080971123422527516) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424767508519) (lf 8855247889082935050268) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687688) (lf 8855355999663247949896) (lf 123159866687688) (lf 123159866687688)) (node (lf 974951) (lf 9002758786880050085908) (lf 974951) (lf 974951))) (node (node (lf 3825377289) (lf 1135014320159031342) (lf 3825377289) (lf 3825377289)) (node (lf 46734412161093) (lf 8855247890182446678046) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 10403086356) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 14497120324) (lf 3178765) (lf 3178765))) (node (node (lf 8412526037914533249156) (lf 918820090991050768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906121) (lf 8265060171711282511912) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 891820483057057819) (lf 16577781927) (lf 16577781927)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 900812289282998288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 9297942734051098345516) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 1130534361642156102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 900812293645844612) (lf 107212987154448) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328850567594852366) (lf 6715326497336932417564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132505178579145) (lf 819754093865517108) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 78074720927756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 1080950779504255006) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 1008892084881096732) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 1008923970718318676) (lf 1826971) (lf 1826971)) (node (lf 206716105818216) (lf 9002947938064399990804) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10537312397) (lf 1080971125167358006) (lf 10537312397) (lf 10537312397)) (node (lf 12027736542807803314182) (lf 1008893184392724510) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 1107970730551590934) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 118760409694264) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 1135001672419213328) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707800064226900869260) (lf 9298059827641410191404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 1130538761970434152) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 24740957921293) (lf 131948912074768) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 8264898035527627112476) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 8265105214304626065460) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587536) (lf 1107962482066391052) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99516339626117) (lf 1134999476013858856) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466539) (lf 7895963155152276619294) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 137997836550152) (lf 6241755165) (lf 6241755165)) (node (lf 16980484317) (lf 1108004265656238102) (lf 16980484317) (lf 16980484317))) (node (node (lf 15033680028) (lf 1135019264605519939) (lf 15033680028) (lf 15033680028)) (node (lf 44535120453641) (lf 6715398561528040243240) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 458779) (lf 16443580645) (lf 16443580645)) (node (lf 3375405) (lf 1099008059235991608) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 1135006070465789968) (lf 15772016811) (lf 15772016811)) (node (lf 16040845511) (lf 6715425586424339398702) (lf 16040845511) (lf 16040845511)) (node (lf 132507057823917) (lf 972859992011096072) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7527046286980775231620) (lf 900805692213452828) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 7527055294175667142684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 1008906378532257846) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 134149948997646) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488007) (lf 878301994572759086) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 7379481342685233922078) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 738675560435449868) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 134151559610406) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 1080987068958376032) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906183) (lf 7527091329569755938856) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 16846274670) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 1062968273274765392) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125925) (lf 1080976068271767568) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418129) (lf 9298059828740921819182) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211047) (lf 936823494652919816) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 878294296917508126) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 819740899725983772) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 1135017065582329928) (lf 778333) (lf 778333)) (node (lf 7986896983) (lf 129752305074196) (lf 7986896983) (lf 7986896983))) (node (node (lf 153935386165256) (lf 1008905279020490804) (lf 153935386165256) (lf 153935386165256)) (node (lf 46734412128261) (lf 819741999237611550) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101272273) (lf 1044920335634071572) (lf 15101272273) (lf 15101272273)) (node (lf 3293455) (lf 129756331606096) (lf 3293455) (lf 3293455))) (node (node (lf 88859811120685952419553314) (lf 1080949679992307728) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8560262138234951729288) (lf 1008898681950863400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258185) (lf 1130517868833275972) (lf 7047258185) (lf 7047258185)) (lf 3342663)))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 1008898681950502928) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 7896017206044386557996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 1044949473161969744) (lf 7449960523) (lf 7449960523))) (node (node (lf 80396297311661228071944203) (lf 107214061027344) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131403384971431) (lf 7895918118056491204636) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 9297978767246163886132) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171728) (lf 8707538819708075819020) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 8855401011470265925660) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 1135030259721961556) (lf 2056395) (lf 2056395)) (node (lf 206715971502136) (lf 7305658333195195957270) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1302559) (lf 963880284506996808) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 8855401012569777553438) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 118761215098936) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 95663149137936) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027415751) (lf 8855355984270085161004) (lf 14027415751) (lf 14027415751)) (node (lf 62129722466349) (lf 76974940848136) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017446539126980612) (lf 138551552344080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 6641602571436743295004) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 9298167918430513791028) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 9002947933666353479692) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966046916740) (lf 878300894926897196) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056363) (lf 6420241643651337650206) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 891787497707888648) (lf 16980353229) (lf 16980353229)) (node (lf 210014640521278) (lf 108862657576996) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 417827) (lf 123158389325908) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 7895990182247599030312) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 16845930564) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 972891881875308612) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 963870381587218448) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978771065159878) (lf 7896017207143898185774) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104127590605) (lf 7305658325498614562824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25839664226315) (lf 85767544397852) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322458773) (lf 8855220867485170778140) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 8855401025763917086774) (lf 135804116066455) (lf 135804116066455)) (node (lf 138554908754148) (lf 1098997065864609806) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 819742003734659206) (lf 95663149309998) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 581699) (lf 8264925058224903012382) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 882790748511567884) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 1769528) (lf 3514795) (lf 3514795))) (node (node (lf 125906229469349) (lf 1135039060579942512) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035269) (lf 9297978760649094119464) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 16846340214) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 1099005866923688040) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1140924423) (lf 3506557) (lf 1140924423) (lf 1140924423)) (node (lf 129753983303844) (lf 131948912214032) (lf 129753983303844) (lf 129753983303844)) (node (lf 62128917192721) (lf 8855355985369596788782) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995246) (lf 1098953083654176776) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745353871) (lf 810734798842003486) (lf 11745353871) (lf 11745353871)) (node (lf 93696104703966975552176150) (lf 9297978754052024352796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778315) (lf 9298167929425630068808) (lf 778315) (lf 778315)) (node (lf 135805995245751) (lf 936830091722686484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 221203) (lf 900819991971561526) (lf 221203) (lf 221203)) (node (lf 97926681115943859833552900) (lf 9297978755151535980574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1130537656821645332) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 15839461484) (lf 3522833) (lf 3522833))) (node (node (lf 100617059377319) (lf 783713199668314128) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328511995280900106) (lf 8855401018067335692328) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047028777) (lf 1044942876092203076) (lf 7047028777) (lf 7047028777)) (lf 3162443))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 963857187447488528) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663115) (lf 6641611587432091074604) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 936857579513495579) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 4899282953) (lf 3441023) (lf 4899282953) (lf 4899282953)) (node (lf 25841409253391) (lf 1080987063388209168) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553901350691461164236816) (lf 1135002771931168814) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194287) (lf 7674737322161552801800) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 900827138461597726) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 9298059818845317169180) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1135019264605585484) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 1098959680723943444) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 107214598209590) (lf 1269899) (lf 1269899)) (node (lf 918844288368394372) (lf 9298059819944828796958) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876163) (lf 137998776074262) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 130857453863016) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 819749693805658128) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 819749695819005996) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 127557845606504) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 112163272884240) (lf 13624500363) (lf 13624500363)) (node (lf 130853629149326) (lf 6420223628153316507676) (lf 130853629149326) (lf 130853629149326)) (node (lf 14430134419) (lf 8265060178308352278580) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 14496661516) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801122323) (lf 918826688060915747) (lf 46732801122323) (lf 46732801122323)) (node (lf 499755) (lf 6346436652957855711262) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 9298240000213807661152) (lf 6510321741) (lf 6510321741)) (node (lf 1711436585663037532) (lf 135249997512726) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 86441664369572064459407374) (lf 112155823800387) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14430036103) (lf 7379472340983537303592) (lf 14430036103) (lf 14430036103)) (node (lf 7852630117) (lf 1130512369261789222) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 130856380121144) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 819754091852234768) (lf 1400875) (lf 1400875)) (node (lf 14027382927) (lf 1135001672419541036) (lf 14027382927) (lf 14027382927)) (node (lf 132507057873101) (lf 972858892499451912) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112710479093893) (lf 878294296783290396) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 7895981168451274506268) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 8855337975369133785142) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 90169483231246) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691241495) (lf 94563637682220) (lf 3691241495) (lf 3691241495)) (node (lf 8389107765) (lf 774706002963824670) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 138003205914632) (lf 6510338135) (lf 6510338135)) (node (lf 1974497) (lf 130852890460196) (lf 1974497) (lf 1974497))) (node (node (lf 1351717) (lf 138551552344148) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 7379508369780556333096) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1769627) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 1044953873959944260) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 109956800512016) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1071978770662473870) (lf 819750795330633774) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007368016167084) (lf 14496628744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25840603750407) (lf 1008892084880957468) (lf 25840603750407) (lf 25840603750407)) (node (lf 134152566636692) (lf 810733700471226396) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061472918) (lf 918844280784126024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554908639412) (lf 90169885884436) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1543675913) (lf 1008901980485607470) (lf 1543675913) (lf 1543675913)) (node (lf 1663171) (lf 810734799982854174) (lf 1663171) (lf 1663171)) (node (lf 193520556818512) (lf 16845488142) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293449) (lf 16509747256) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 810733698323546128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107668971721) (lf 8855337967672552390696) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 138004682096696) (lf 16040911047) (lf 16040911047)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 127005875298439) (lf 774711497837576208) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336231399437) (lf 7895990184446622285868) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 138003206422598) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 92368171745412) (lf 85766403489808) (lf 92368171745412) (lf 92368171745412)) (node (lf 11142112669538808283150) (lf 6346391615862070296604) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101206729) (lf 8855446057362144362542) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 8560226073697495678984) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080250851336) (lf 1008893184392585246) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135252212498582) (lf 8855355975473992138780) (lf 135252212498582) (lf 135252212498582)) (node (lf 1827027) (lf 8855446073854818779212) (lf 1827027) (lf 1827027)) (node (lf 7986913337) (lf 9002893894868871446548) (lf 7986913337) (lf 7986913337))) (node (node (lf 10478164998020038606868) (lf 1080963973643681827) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 8855355976573503766558) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1130531059885998102) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 135255903092846) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 963864884028997648) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 9297978762848117375020) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930667) (lf 138005219836022) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740152582155) (lf 117660831105040) (lf 24740152582155) (lf 24740152582155)) (node (lf 3691421747) (lf 7527028272577902870556) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879364) (lf 1008905279020630068) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507057856721) (lf 134149814779916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704687637) (lf 1008898686447255592) (lf 5704687637) (lf 5704687637)) (node (lf 516123) (lf 7379454321087469649950) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 10402988040) (lf 8389369941) (lf 8389369941)) (node (lf 14020088509751603462204) (lf 1107967979624529942) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1302685) (lf 1008918473160097859) (lf 1302685) (lf 1302685)) (node (lf 57729259987013) (lf 8264916056523206393896) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 1130534359494672422) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 1071984262045827128) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 963869282075574288) (lf 11611234443) (lf 11611234443)) (node (lf 16040681671) (lf 8855446056262632734764) (lf 16040681671) (lf 16040681671)) (node (lf 130307900154029) (lf 675614714654539784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918820095354028164) (lf 878297595318222876) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93089501971846011145191444) (lf 6641611578635998052380) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441649815) (lf 8265060179407863906358) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 14496677902) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488019) (lf 1080971124496269356) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 9297933719155262193694) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1130537656016338952) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 114360350015526) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 1135024766928781398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013063) (lf 8264952085320225423400) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274535) (lf 15838961772) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 8707800060372300988486) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 112155823800336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388905489) (lf 9297978763947629002798) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007367613317292) (lf 135249057988616) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961448981879765196806) (lf 1134992876326379548) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424767508503) (lf 9297969746852769595420) (lf 65424767508503) (lf 65424767508503)) (node (lf 15034163414) (lf 9298077857433082495048) (lf 15034163414) (lf 15034163414)) (node (lf 974935) (lf 9932570644) (lf 974935) (lf 974935))) (node (node (lf 1261038683465875464) (lf 918841538447507508) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 55530505183301) (lf 9297969747952281223198) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305049) (lf 882790749048438804) (lf 15101305049) (lf 15101305049)) (node (lf 3244301) (lf 14497136710) (lf 3244301) (lf 3244301))) (node (node (lf 8412526040113556504708) (lf 85767544340496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443769540) (lf 8855355982071061905448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 891820488761327684) (lf 15503777959) (lf 15503777959)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 918826688060915728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 7379508371979579588652) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110232232) (lf 1130538759688732742) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 109962438189190) (lf 92369915805712) (lf 109962438189190) (lf 109962438189190)) (node (lf 11142328850567594819598) (lf 7379409283991684235292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 132506252353737) (lf 7896026217641687826484) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 81373255860236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 1080949679992766492) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 1080981565829988436) (lf 1728715) (lf 1728715)) (node (lf 1693418338862825528) (lf 1071975468502990868) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14832345237) (lf 1135014320695902262) (lf 14832345237) (lf 14832345237)) (node (lf 98531217821732469624815622) (lf 1080950779504394270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1130538756467507222) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 1044942872669356088) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 810743593928343568) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132620) (lf 918828887621337132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662957) (lf 1130537662727225452) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 42333143965709) (lf 131954482479120) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936883) (lf 8855193845887406506012) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 8855401024664405458996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 972885281047347212) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 1135014319756378152) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466523) (lf 8264898036627138740254) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 882780298318929928) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703836) (lf 91270471270436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 1135019269370642508) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 7379481348182792060968) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 1269816) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 7674737355146901635140) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 900819985864507408) (lf 15771984011) (lf 15771984011)) (node (lf 14966907023) (lf 7379508373079091216430) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091597) (lf 8707538817509052563464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828892453707908) (lf 900827138327379996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517816152213) (lf 783712102706954268) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 1080963973643927606) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 135249460641806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532423) (lf 900827139535339566) (lf 118208171532423) (lf 118208171532423)) (node (lf 516143) (lf 7527055295275178770462) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 1130494775330652172) (lf 1827031) (lf 1827031)) (node (lf 3416479) (lf 13153894456) (lf 3416479) (lf 3416479))) (node (node (lf 95119098552453) (lf 1135030262339436640) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125705) (lf 819747496795750440) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 16375832692) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 1098997070293794896) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 1135019264605519888) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 918829987132964910) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584210991) (lf 118756383064072) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 96217938911367) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 7896026204447548293148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 8855401035659521736776) (lf 761939) (lf 761939)) (node (lf 7986896951) (lf 130851816718356) (lf 7986896951) (lf 7986896951))) (node (node (lf 153935386148872) (lf 1008913530995081268) (lf 153935386148872) (lf 153935386148872)) (node (lf 97926090784102505085681668) (lf 7896026205547059920926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 1130531059751780372) (lf 15101272273) (lf 15101272273)) (node (lf 3375377) (lf 130855843250256) (lf 3375377) (lf 3375377))) (node (node (lf 88859811084653856798556166) (lf 1134992876326060048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769480) (lf 1080956277062533160) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584161865) (lf 118760409694235) (lf 7584161865) (lf 7584161865)) (lf 3375433)))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 1080956277062172688) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 8264952087519248678956) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 1130531063778312272) (lf 7449960491) (lf 7449960491))) (node (node (lf 9597722763) (lf 107214597963792) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 8264852999531353325596) (lf 131403384971407) (lf 131403384971407)) (node (lf 7718215763) (lf 7527172400960118521908) (lf 7718215763) (lf 7718215763)) (node (lf 1657386792662138960) (lf 90169349013516) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161436819) (lf 878296496611885096) (lf 14161436819) (lf 14161436819)) (node (lf 3825639465) (lf 9298122869240100470812) (lf 3825639465) (lf 3825639465)) (node (lf 1663131) (lf 1135039055815114836) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 972868789043773462) (lf 2072827) (lf 2072827))) (node (node (lf 10551816850382935736334) (lf 1080973869248479299) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13490512007) (lf 9298122870339612098590) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 11141341222) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 1044949469739221048) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580068) (lf 963865983540641808) (lf 127554691580068) (lf 127554691580068)) (node (lf 16040730827) (lf 9298077842039919706156) (lf 16040730827) (lf 16040730827)) (node (lf 59930162339885) (lf 78074452492296) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 95118293049483) (lf 711654507528044572) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 6715389547731715719196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672326) (lf 9298239976024551850036) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662547) (lf 1044953870201847820) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 878301994438541356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056347) (lf 6641602572536254922782) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1130512367248523272) (lf 14832738461) (lf 14832738461)) (node (lf 210014103650366) (lf 114360215797796) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1351843) (lf 131948912214083) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 8264925063722461151272) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 13288824902) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 8560226106682844512324) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 1008906378532012048) (lf 59926403964965) (lf 59926403964965)) (node (lf 999913480043151502) (lf 8264952088618760306734) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104127590573) (lf 9127264264) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17043571204103) (lf 89620667334684) (lf 17043571204103) (lf 17043571204103)) (node (lf 99517749035156) (lf 9297942725255005323292) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061571270) (lf 9298122883533751631926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 7674521155976508391444) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963857191810515078) (lf 107214061338670) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 614467) (lf 8855220868584682405918) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 1130511268005314572) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 15570108472) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130181) (lf 711654505045000208) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455598217) (lf 7527172394363048755240) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 138001863180344) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1108013066178445416) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924421) (lf 3539325) (lf 1140924421) (lf 1140924421)) (node (lf 129753983303820) (lf 138546787287056) (lf 129753983303820) (lf 129753983303820)) (node (lf 12396716473473078755400) (lf 9298077843139431333934) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194347) (lf 7305793433487435923464) (lf 16175194347) (lf 16175194347))) (node (node (lf 783713206178758790) (lf 878300893987373086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 7527172387765978988572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778267) (lf 9298239987019668127816) (lf 778267) (lf 778267)) (node (lf 135805189939383) (lf 118757188370452) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 221195) (lf 900827140072210486) (lf 221195) (lf 221195)) (node (lf 125907840344261) (lf 7527172388865490616350) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1130538756333289492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 15973679214) (lf 3375385) (lf 3375385))) (node (node (lf 96218610196615) (lf 810734797835190288) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679563) (lf 9298122875837170237480) (lf 1679563) (lf 1679563)) (node (lf 108807456308923179341512744) (lf 1130531062973005892) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260747))))) (node (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 1008893184392282128) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 6715398563727063498796) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388457) (lf 1130517868967493702) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810471) (lf 1135030259721961488) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432137) (lf 8265105211006091182126) (lf 14027432137) (lf 14027432137)) (node (lf 16040943791) (lf 972886380290555912) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224988445433233416) (lf 918841536971112478) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617260679318) (lf 918820091528314908) (lf 100617260679318) (lf 100617260679318)) (node (lf 1810635) (lf 8265105227498765598796) (lf 1810635) (lf 1810635)) (node (lf 135805122822326) (lf 1107966880112902164) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1286173) (lf 963877534855512118) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 918821191039942686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 882790749182656534) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 130857722298476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 900814488306286608) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323533) (lf 7896026213243641315372) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 138004280311912) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 5637693456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130853629116558) (lf 6641584557038233780252) (lf 130853629116558) (lf 130853629116558)) (node (lf 16309182611) (lf 8855355988668131672116) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074449) (lf 127552744914956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3557007381) (lf 918826693899681832) (lf 3557007381) (lf 3557007381)) (node (lf 499739) (lf 6420223629252828135454) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 1130484879457419272) (lf 8389402717) (lf 8389402717)) (node (lf 1711436585663037500) (lf 936831191234314262) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10671546511) (lf 112163272949836) (lf 10671546511) (lf 10671546511)) (node (lf 8486466154191170060422) (lf 7527046293573482151976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 138003206160422) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 134154915053624) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 900818886352863248) (lf 3154485291) (lf 3154485291)) (node (lf 16040845521) (lf 8265105209906579554348) (lf 16040845521) (lf 16040845521)) (node (lf 132507057873069) (lf 8707529810309797806088) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835717) (lf 878296495806578716) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 8264916049926136627228) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881991) (lf 9298059833138968330294) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 91268994875406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838725143) (lf 107213927120940) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 7895981169550786134046) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 1044920334828765192) (lf 794719) (lf 794719)) (node (lf 16913400032) (lf 134151425392676) (lf 16913400032) (lf 16913400032))) (node (node (lf 29140078370853) (lf 1008923977362178134) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 7527082322370501181480) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 2056408) (lf 7449944167) (lf 7449944167)) (node (lf 3391797) (lf 1062968272469459012) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 1008916274136809488) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 7896026214343152943150) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 127552476479496) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961376916589078724614) (lf 1008913529384468508) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1499191) (lf 7896017197248293535772) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 7896125307828606435400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 9002749779680795328532) (lf 2023543) (lf 2023543))) (node (node (lf 3825393685) (lf 1008913530592428078) (lf 3825393685) (lf 3825393685)) (node (lf 1728707) (lf 7896017198347805163550) (lf 1728707) (lf 1728707)) (node (lf 193520556802128) (lf 1130531059349127182) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326217) (lf 108864805060676) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855906) (lf 819740897712504848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119311039013001) (lf 9298059825442386935848) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 138005084799032) (lf 16040911015) (lf 16040911015)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 783718697226534928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162629) (lf 8264925065921484406828) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461608) (lf 1044943975603830854) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 109960357789828) (lf 107212852920336) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328850567594852390) (lf 6420178592157042720796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16174948553) (lf 9298167915131978907694) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 1044953869933412360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250834952) (lf 1008913529518686238) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107986125593821334) (lf 9298077833243826683932) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 9298167931624653324364) (lf 1827019) (lf 1827019)) (node (lf 7986815033) (lf 9002902902068126203924) (lf 7986815033) (lf 7986815033))) (node (node (lf 10478164998020038606860) (lf 1080963977066709046) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027736550504451858498) (lf 9298077834343338311710) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 1130534358420930582) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 891820483057057848) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786378440712) (lf 1008900880973791248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8707854109071898132676) (lf 7527172396562072010796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722712109) (lf 1130534363923857512) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 24740957888523) (lf 123151745310736) (lf 24740957888523) (lf 24740957888523)) (node (lf 92487031301390908245950482) (lf 756690504942682140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544200348022960848916) (lf 1080962874132299828) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16175177937) (lf 135249326424076) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801187861) (lf 1008898681950724136) (lf 46732801187861) (lf 46732801187861)) (node (lf 417835) (lf 7527028273677414498334) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 16845438984) (lf 6241820701) (lf 6241820701)) (node (lf 16980549869) (lf 972886381230080022) (lf 16980549869) (lf 16980549869))) (node (node (lf 1843359) (lf 1008918479804039244) (lf 1843359) (lf 1843359)) (node (lf 40136939708425) (lf 9297933724652820332584) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 1130537658029604902) (lf 6778560549) (lf 6778560549)) (node (lf 3375401) (lf 1099005860212703288) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 1008905279020367888) (lf 15772000427) (lf 15772000427)) (node (lf 13624729743) (lf 9298167914032467279916) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091621) (lf 7305586267904576503816) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891447050372) (lf 810737553593761820) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 6715398554930970476572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 8855355989767643299894) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 127552879132686) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 1135014320024813612) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 6641611579735509680158) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 1130538755527983112) (lf 778271) (lf 778271)) (node (lf 3293443) (lf 14496874534) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 1080987063388209187) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 8855247895680004816936) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986864231) (lf 16846258284) (lf 7986864231) (lf 7986864231)) (node (lf 3408183) (lf 1044953874094161990) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 963882476215304208) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62128917192781) (lf 7896107279136445759534) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 882780298319167496) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 1135014318951071772) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258023) (lf 7379517370382741323804) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159866687688) (lf 1008916274136907848) (lf 123159866687688) (lf 123159866687688)) (node (lf 974903) (lf 114359142055956) (lf 974903) (lf 974903))) (node (node (lf 153933104447496) (lf 98966985932852) (lf 153933104447496) (lf 153933104447496)) (node (lf 42336097181701) (lf 7379517371482252951582) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305049) (lf 1130517865612050452) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 14497218640) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 963856087935844368) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 9298077839840896450600) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 1130512371275055172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 92364614205456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 7527082324569524437036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992018976014504) (lf 118761215713360) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 109962438189188) (lf 94568939094032) (lf 109962438189188) (lf 109962438189188)) (node (lf 91277957943849737030778894) (lf 7526983236581629083676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069898653896) (lf 8264961099116549947444) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510992464) (lf 666609714423037964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 1134993975838007326) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 1134992876326518812) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 1135024762163740756) (lf 2056403) (lf 2056403)) (node (lf 206716105818168) (lf 1098997066267262996) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 14832345229) (lf 918844288233209928) (lf 14832345229) (lf 14832345229)) (node (lf 12027736550504384708614) (lf 1134993975838146590) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 11007123492) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 118760543928376) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 819750793317302288) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 7896125292435443646508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 1130538762373087342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217707533) (lf 138546786885648) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 9297915703657241051164) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509764628) (lf 9298122882434240004148) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986913395) (lf 972891878117212172) (lf 7986913395) (lf 7986913395))) (node (node (lf 85771907383428) (lf 783720904101576748) (lf 85771907383428) (lf 85771907383428)) (node (lf 2056371) (lf 8855193846986918133790) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 882790748243132424) (lf 15101305037) (lf 15101305037)) (node (lf 210014640652382) (lf 11006312484) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 319523) (lf 117660831105108) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 7527055300772736909352) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 2056248) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 972886384317087812) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3309935) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 918834384642424848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040648847) (lf 7527082325669036064814) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091565) (lf 90169080578056) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 918820090991370268) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 7895990175650529263644) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068487) (lf 1135007169977679926) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664576181) (lf 118756785717262) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 918829986595848227) (lf 118209782210711) (lf 118209782210711)) (node (lf 516127) (lf 783713202218582046) (lf 516127) (lf 516127)) (node (lf 14967038111) (lf 10403020812) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 13288128568) (lf 3449251) (lf 3449251))) (node (node (lf 125905692598437) (lf 1135030264486920288) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147913) (lf 7896026211044618059816) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 16846323828) (lf 7986798631) (lf 7986798631)) (node (lf 3473723) (lf 1108004269548552272) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 117653516222480) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 7896125293534955274286) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449960495) (lf 1044909887320424456) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671480967) (lf 878296495940796446) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855654) (lf 8264961085922410414108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 9298122893429356281928) (lf 761883) (lf 761883)) (node (lf 7986798679) (lf 134150351650836) (lf 7986798679) (lf 7986798679))) (node (node (lf 237595) (lf 1080971125033140276) (lf 237595) (lf 237595)) (node (lf 97926681079912863791333380) (lf 8264961087021922041886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843417) (lf 1130533258775068692) (lf 1843417) (lf 1843417)) (node (lf 3408145) (lf 134154378182736) (lf 3408145) (lf 3408145))) (node (node (lf 88859811120682653817520134) (lf 756691601501437968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443753096) (lf 1134999473396285480) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584161833) (lf 118760410406980) (lf 7584161833) (lf 7584161833)) (lf 3424585)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 1134999473395925008) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 8855247897879028072492) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1130533262801600592) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 109955995164688) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 8855148809891132719132) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 900818887158333492) (lf 5704933395) (lf 5704933395)) (node (lf 1657386792527921232) (lf 91268860657676) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7748434236364146507923) (lf 783718705078321192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466997) (lf 8855446047466539712540) (lf 466997) (lf 466997)) (node (lf 9224371956932425629850) (lf 8855446079352376918102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 10066788374) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 1080973874818842696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 127008023060679) (lf 8855446048566051340318) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 16845684774) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 1062963868517138488) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 1008901980485435408) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027415695) (lf 963864884029325356) (lf 14027415695) (lf 14027415695)) (node (lf 68726792233005) (lf 639585917635510280) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 878288799225069596) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 7379472334386467536924) (lf 1482805) (lf 1482805)) (node (lf 12617996332616565440534) (lf 7527172402059630149686) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662515) (lf 1062968268711362572) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966516703364) (lf 900827139401121836) (lf 98966516703364) (lf 98966516703364)) (node (lf 137450900242586) (lf 6715389548831227346974) (lf 137450900242586) (lf 137450900242586)) (node (lf 16980353181) (lf 936833943771676680) (lf 16980353181) (lf 16980353181)) (node (lf 1720439936224313406) (lf 14496858148) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1368227) (lf 131954482479188) (lf 1368227) (lf 1368227)) (node (lf 12101424440460528091144) (lf 8855220874082240544808) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443547845) (lf 16845946950) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 8707800059272789360708) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 33538124849165) (lf 1080963973643681808) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074081079438) (lf 8855247898978539700270) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130307497500845) (lf 107761266884616) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25839664226311) (lf 85767544659996) (lf 25839664226311) (lf 25839664226311)) (node (lf 134152566751396) (lf 6715425576528734748700) (lf 134152566751396) (lf 134152566751396)) (node (lf 8191327264458147414166) (lf 8855446061760190873654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908754100) (lf 972859992816402452) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 963870386419851410) (lf 963877534318641198) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 680003) (lf 9297942726354516951070) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 1130531059214909452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 15838576696) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499013) (lf 756690501989793808) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906181) (lf 900812290088566824) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 138002668585016) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 1108019663248212084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751602697) (lf 3359103) (lf 2751602697) (lf 2751602697)) (node (lf 1062944631225090188) (lf 1008923970718318608) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632368042000) (lf 963865983540953134) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507192090799) (lf 7674728314962298044424) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9346855575561) (lf 819741998096760862) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 900805693018800156) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 963882476215369804) (lf 680011) (lf 680011)) (node (lf 135805928259798) (lf 1044916484390191124) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1286299) (lf 918834384642424867) (lf 1286299) (lf 1286299)) (node (lf 112713432342661) (lf 900806792530427934) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1130494776001740822) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 16376332404) (lf 3408153) (lf 3408153))) (node (node (lf 127005338443943) (lf 819741997224149008) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772262603) (lf 8855446054063609479208) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 1130533261996294212) (lf 132506789404873) (lf 132506789404873)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p40827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17741e99082a2cf17441c95165832600fc066516386020cfa8b0c57b2179457e43788410af945762d8821922a108560df8214a2b7177c1e485b50c2545663f68fdea1a706dc02985d78bae434a8abc72f0cd945561ac802b06f1454e355860ca2a31aac307514fa16a198a8a6c6bb0e5e1b6a8a5c7870f254526129833ea28f16cc3705145836e17640fb51438baa42f28a0c8751066157a382c35b036e17640fb839505ce12e4382513f8fe244b40fa513d8fba1fcc7ef513b832600fc06a5139800e44de0098136a26b15dc2785133a07e1fb2898c3f109e144be0038013224544b641787aaa257178c43f91298b221a2a893c4c9098a147a892c39321522122891c193026d448633290b58b221b6a1c8c35b072113961b183cb2169138e271850d09c9447e35d85bf0b354476278839909d942de2df90b6907f0d8441f511b807e064c86c510785e6441a88cc5d509760e523b2c82f0ec9445e0328092a22b17a403483a6a2271b6c15a866ca20f06dc8835111807601a4049477190c21dc2887c5970b16443626683a6a217002c003815aa213001c0ae51078b9a01740fb510587d60252881c5550732137281ec075207944061ed85b50c19058e01b808d0022033a0afc1630026057a87fc1bd00820792372c3fd08b91b7e08981348cdb1b942c186de8cd319b42c08668a1fb14c405b813f0c7e09ac87dc8790f6f217c3db50f988c6116c05180fca1ef091c14950f58b8607b2879c61f0d1543c604e80ca9d7302dc75c50ef8b32008a7fac11302b93e862bf8edb8b021a2a76cced90e223b6a7cfcf9d1f421a3c7cf4ec19fea0a4a75ec0b716151fae76087111d79073643687eb072500be0da802f04c60732876c6bb10fd43ae089813aa1d3027407e50e7813a033a383c09d00451c0e381858b0e0d43967b98f750d1e3dc2871c1bf042f17ac10b50e186c214dc1c547db91160cc43ef87daa1bf0be444287d190d21f4286ec3610b860e2a86dc27b0502093406650d9813a033286bc18502fe0332844d0891ef143560e0824d004542f602a90bca1a70bac0fb50d1802a166a7efc5d907270d6c1c94fa99fbe1c447d450cf86b601841ca50cd85620cfa7d1c70d1f45432e0238136a19306fc2f3859aa18f1e9c3b050c58236131425450c380c6426a860d0c114a61b3452550c18d9e1b4c53e50bfa152202285ec35b0726021c3f5886d0ec142ee12582a0a17321dc40cc869103142de1b083e1216b00f41c450b38b361c7c360851ea163176c30750af800a1e74436874890e706d481981d08eab21cc3aa90ad90661582433c8770e2e1d5e3ab8866a157149c392437786b20dda1c7c35b071d42a643687eaa14f142c28e8430a14b06d40e650a380ca023a850c3450e4d427638f909ca13f0d642d083b706ed427635e851ea137092c05080fc81ab044c09b40d181a2002406a509988e2042a84bc179069e05140d050958dda1cda09fc3490c7e1caa09cc4c110421e5204bc139001604fa04ac097000e0252849c0470709424626a851ea11f158c846c73d21173f9c418478190d21e02844cf5b0e1e3e02843c5b5070542162d181cca0c30d8c830508389960e9a831c30520c54206050829901f941fe2d9860ea0fb0ae419f43cf86c60f3c2ef83a6a0f70ac41845075834e41d407e5079808e04ea83bcf9b1fa21c3c7eb5075803205720ccc17f033141ce08981609daf3b643878ed6a0df0d84837507186c206f40248022a0df0e2c2438388a0db16ec214838aa0d710ec220906989a6147a833c5c300920e1a3f3c82f0fcd41960d3815b003203f23cfc86f0f3d418e35d8704a0c313341e683a68f4b045419f47538ea61e92053c185014d40d605a80b715911e4681a8790a0bf17942f682a2a0bb14dc1fe84890861416e0ea8022a0af111482b504ba0961e4282cc66f05491d7e3c8875f1062158a82bc443054941562f58214a0a706fc10b50518232056a827c11302b5413607d82a4a0972204418504981f6411e12582a4a08b40dc2b15043837e17b410b476d90c21db2428c86110a141060d78b8c8f971aec36d475d8eba1f2a81fc86f0fc540f62f68214a07720c440ec881103940e63c388328f6b21d43da50379fda20ca81ac88110e1208e41d882290431d5c41050338fce20bc3d150318a7610da817c7c910d21e22816c7e310de212a815c6cf068a1ca2814c85d0d35409e3e4886910ed409612582a2a047177430646178afe1c0230ac6150afe185a810c75b10f5407e054862b203121fe2f1870090bb21fc44088588eb31d6442e5003868e400a80ecfe710e140461a19010a03707040e1833ea033092c13e50178802147a80ac71d0cc21cd2809c5f70d39404629a86cf0e51403e3ac877902151e1e43a8786a01b074c13c47c790ea1f1a805c36506ce147a804c49b0961401e24d84c0a00b18e413550038a6a18e4395500185623ff27ffc87310ea1dfa7fec24b067d3fee0bb853503193fe624c851e9fef14d4394483f8b7e0e223d3c86d0f4d1d2e3a5883f0af93fd67f8873c9fe70a4c7f8c8870f7b217c3de47b991021ee27f7c11300453fb643a88729fd722043c84fe991121e6641d87989fcf220443f478d815209f23adc75b0f193f960bb80b3031e042c2b3c78710ea1dda2b2c56709e615927f1c6290672147a7f0c40308b5) (q (ReplayFast.packedGroup 6 0x431c0fa523587ca1852919c5df07a6184a918c5ed04251dae3a4876b017548be2ba84eea26710241c9913306ed48b61bb902d0bf948ae2e081eaa453140c27052278b6e07a2912c03b23c947562ed91d4a44700ec047522180760a0290fc5e10b6e487610a821303d640040f4521b8b8607aa90cc3e70129485e2e181e8a42b0f5c04a521380760792908c55509b946be01d808c8873018c8d744338866141c21c520f8cb21aca906d1cf07fa140c22d520b853e48262f39052a00b0a7c80251c7a38e4372903c4a70d86047a831c5eb20c547c631191f08af700c4208857a8f831edc3e0480b8ac21f64419457b8902202c404903f215215ea902c5bb240710b41c55201822641e28ffc6931e8947f615882dca3f717ac10951f983260b928fbc8830e7903b6129859a81d703b400180eaa3eb144c28e845ca3e7189c8f8c09f04ad47be2ed85b10d42183a8f6c5b10c1d47ae034808ca17f103c84f447f9fbe42fc23f51e987fa10ba8f3c55b0365039e04c80e721b94796032808ca3c716ec1c551e18326025a8efc6c10951437601890dca3bb1aec8d240e98ab206aa002c00501d1476e342845ea3b300f48ebc069011d447e174911ea3ab1a9430651d380ce02428e8c5dd231d41968328f36800b1dc400251cf87fa10c28e6c80d0fc92dbe2dd91aa965b2cb418b8b6ea397100405351c988220dda2bdc57b06ed1dbe0808e9c81cf1dbc07351c7a05a462a8dfd18b0b4200cc425903f06f146d67f581a0a3331014230518b8b4217f289fc5e5074d447e7ef9119a25a451287ec5b10c194376208909ea0eb41d47ef50958a1a145422e50858b6a0e2283ac7f30f5a07d2832cf4104463cd2802c5e70425220628188809fcb154c3724fe38bda0e9a7d1c5df074d2206283845c8e0b018438248758a521582436d00b233121a603891be90c30d1c7f2485f807e46d242ac5d1227d211e1a490fc908b012486e484380d6419241dc06b20e920e63908fe2905f0d24802482d86c2447a415c061223120a6030918a904f1c2c7d14813836a42123efc54b212906360bb818c833b05e40ce41a382f2068a0e8c1b503a1073e0da81ce831f05dc0c7419182ee06420c4c1770311062e0bb818a86eb0d641ba437b86b20dea0d2c179034906860bc81a0833f05e40cf41f9836e07e21cac35b072907d60db81f483e706dc0f9439786b60e5a3cdc7df0f351e3e3ef878e8f071f7c3c1477b8fbe1dea403c83b10711f7641d8806855f1f7415747518fba1d423b3c7dd0ecd1f0e41787c28e9f20bc3a747f1905e1fc23b9c82f0ee5201642f88048ff3217c3fc47b190be1ec23bcc85f0ef11fde43487f68f9321a43e447d990ea1f623b4c8750ed1200643a88008ff722043fd409b9102026a3e6c8810f991d3642a874c901b218440647d790da1f5a3eac86d0fa91d2643687488afb211c2be4811908a15f23ffc8430af9140641685008ffb20ac28047fb904e14023ecc8290a01128640984a08faf204425043fb8ffa0fea3eac7fb07f51f0e3ff83fa86631f6419847c18fae0cc23b4c7d506610abe3e182ae8e9b1f04157409b8ed2026a002c74d00091d263a480048e9f1d3c00247518ea20012890c72f0b7244828e2c5910cc9443e039910ea38701948c0514580c2451287ac1bd21e900be2d4802ea18b0d9c8624fdf80c23f7a849c361212541b61b0906ca10f0d84843506180e64182840c06d2101047e0c1811e8d8f1c7c36342578382095a109c1bf042508460df821083db06f40f641eb837a07aa0f3c1bd03cd07a60de81e8841f06fc107438586c20e121c5c361071518a63908628874f0d8c1d342bd83860af2254c367095107960de81e4835706040d547358e3a1cd27fbc34b1fed0e1e1b0838687070d841c1505580e24152437c5e910dd410e03a9042a0cf0d8483350158a7640528e0c333061146fe0df820f02ae03f28dec0230b1a084a3b7c76f0fc146ee2838460a37300f41e58092a36f026407451b5832604d400c80caa22b0f541b184cb222946ce30f8662a36300f41f6516f8b7645ba8d7c03d01191eb63ee87aca35b00e485151ab87fa10d28d4c5550dc9469e031808ea34b178c37f51678bc6459a8d1c61f1fc141560df830520a9468628a84e6a33f15648cec3fd08b5466e419881790ea205a8ccd09d0a3e046c2545167a2521bfa1bcc35906f107de0db81f6a27f06dc8b3828b227d465e07f8086842f01c40df8305042d45362dc914ca32b172c1c9516d81e6008a8a0d141102d135e26b916ca3271eb42be87dd108d4436039910ca11f115428f486f86c601cc26d83a6908319ec2be885310de2102231c547211d117e22f850f08c51dbe436876ea323069c0ae47d391021f4c198518f8d761bfa8c6c5b10c3e1a84333457b8af60e4a8c5c2e9228940f60df903ca31300e4047513d80c244f42eb438986c20e228c3c039011946162d991838bba183a8acc5150a1e13723f1c7e310de01848ac5181806e02328bfc037011d45f628a84dca2df0d84021916ea2f70a0c33d517987fa11822ebc1b70bad45de30c8640a2eb1b0c380510d8bbe0d8c1e9910ca2e716342c78022a2330d6c1799119228a44b689687f0a2e30d8c2d88043079245be2168386884310ac210851ea2db134428f516b894a45a62aa851ea27b44f43d6508386c6) (ReplayFast.packedGroup 6 0x7446968d97082a169c19c83351b6a089c0178ba70f46090c11d87e70bc20ddc1d783b91b7a37046e290612106415c185905283a3365c0bf8ac1004a00e46b5812702fe07443d187e727460dea9d2ca27157e02d461753a382522b029b2c17f030249862ba81b2a47f1ad43a549418a4e24de2a493649237178410948f589960c2a1eed3a307b91a9e1b1846487bb1a9c19c827d0a3a060c2858185030237346ab8dd11b2e0f74131843706c2008c0df82a31b3a24dc145889781fa358a353c33904fa14740c1850b030a37346ab93a31b2e098c1ee8435086e0d8401181bf0b0e3674353821924c200bc6de879d0bb201843d381f5030223d42258d6301c2225a353c1bf1b3a163c2c3891b043e3724353923e87bb365c1318183030a250420984151b8236e41b08023037e161c6ce838707ba0f6c696823f043a246a9d1cd571b9a0ce413e851d030605fc2858185037a41c401184371b7210544a188d9016622924a0c183030a25044a18022a4c3147428593a324c20e1a9d1c3cb079208fa9d0c3af217924de0c18185127224dc011539f828e067a92dc5ed00ea496a9cec0b9031d4e6e32286510b35476e247839901f6476a9ccc7210c4a147a9cbc1c1037e0a829cac52925354e4e249837f07ed4e460a7815500454e3e2a381770a521f629c6c4f109c54e2e101823ea7130b6c9a7538784a20a929c2c36106ca10ba321c64f0c86166a9c1c6d70db2166a9c0c54725024dfe8458560a6fb01fc087537b8b1615fc37053798a524d6a940c35125014dde1fe9369085d4dd6294935b26e740e42b053718a524d6c9b7d0390ac5412e8258564a6db1594085877b8ef620f29b5c5ff073e0fb29b4c5bf24960e249b3c0c50331143e28a850f09c14d960d1826fa0961582134c26f064a09a29b1cfe71fd60d5c99381a30cde4d8606b8464a6bf15548d08464a6bb122c8bc535b868e02cc0c7535987fa10da7decfbd1d1a0ebc7e5535783f60a9a9aac53124ea1cb29a9d11305b94d4603784e6a69f17040f6534d8d9212c29a5c555074a11929a4c5f1048504fe2929045027d4d1e32a842ea68b4cec11d534383f60c329a0c6e706114cfe0fd933da3820a8a99dc5b703d94ce63769006a4f33d8c93c8f36a66f19bc0f782a2a66b17ac10853338a4e40aa998c247108d4cbe252811ea65b01b4107532b90de3f8c18452f9a5f221da994c675264f0d5c2a7873ca5f74bec38d53258eb21a7a991cf5f0e5e3d8a990c341038e0c74169531f880a029a98ec0a904c94c6e1a4834716094c662de81e8a56b048495a5317822a04ea894c58b22514c56298872aa6271bbc15687db0e75499e361926690cf1bb44338ff6a6231c5c945873aa0b3035c82c47bf8f321efa167c32f059d4c3e33a8738a61b07ec151530b8a461572984c5c10b7a1cd2940c54725014c1e123826a8e5b18fc298872ca60b14c409f530383fa008a980c32905a14bfe3668716a5fb13e425852fb8eba21aa97cc81909614bde0a084c0a5eb1cbc14052f3840e0c1a978c74f10214bbe32986470b354b262a592c8a5db21f494752eb868a1b5439452e990461302954d0290d3613ec954885aa5cf074c15982dca5cb074c16e52e38cea1cf2970c2b105c14b7e2dd8388a5bb050418652db84020c1a96cc54f250549ee296871724f61ca23eec7dd082d4b5e0f782f6a04f0d148138728a5ab0d3c2a6814b0de2069417c87d10f294b4e2f38210a5a33f9c39e52cf843a3d42966c78f10354b2e7f68728a5931bb439d52c784f24b162de81eaa58717dc34f52c1869614d4315872aa57f074c95d92bd8e5e09ea95dc1d305bd4ae68158ae0a56f0e8c2cd52b58d920b82959c3171eb94ac60368022a55f19d481452ad900e1572955d2830d9a220c7f690aaa05340a439e52a99002106a953c7bd051d4a961aa835716a54a8e1ab873b25433fa40d1529fa13a1b8294ec62b04f94a6e093818ca04f409c16852999fda40aa94bc2e3252b0ccc13d52938cde31ac06b9046a52314b43668728a51f1b347fb528d8e2e4a2e3ab8884a513206425652878df21cea942c14905f14a0e1a892818dde1cea93fc2ad0fa549f62f08210a4f71d5c43b4823904622223eec7dd10f549e62e081e6a4ef21dc3ab871aa4eb21e4402841aa4e71e1c3bf527184f249be127866283cb01140f2509982821b9c1854f1b83f60a8272dc5b703cd393e05b80e103464264725c7790f2d017678d805d00c2017c725405d9e36396c02e8e4e9e37014402980551e3549b62db803b03d149962d992649fdf01ac7f7526ba19a1b82934c7fb102a12d2933c1150579498e93181eca41701b490552658bb61a9430747e388e61f8a802c06d2009498e0648096a4c3110c21a525f808207a23f1c7e306ed44063539100a4bb1afc15e525b8b86012490e5259808a170416d81eaa4af44741fb525584ae0cfa929c62704ad16062c885810dc1465e013804f232d49462e180490711131e26384c30a3d493e138833ea49b16bc1bb90a50812096487341cd839a1e72925c047107d487e11a921ea11f113c8475249832643c2923c57509e149162d9860ca48716bc1bb50c78ba6009c07f90c6a4830ebc1c951c98b5e472291ec5d1247948fe1ed8610a47b009c08290bca4770ffc314523985620c2a91bc5d300a6040c863c28b010e))) (q (ReplayFast.packedGroup 6 0x1046cb81cd008636e42d185cb226507360688259039a204a069c02501a51d966de81bf00da42f40c18185004a00ac01183611b71034e01580291b72365c216827701a501360268dbd1b921d940138d568ecb172c1da90a722ba42f22e9c5a106ed109630f86a30d150136416800300ea1094037800722ba373422185d3009a36722e9c3c5070d01366e88d530006013485381f50f561d940438dc9077636e20fac5d303ea441e1458d62884b000c0378075009a45746e6882d088610946e88db91b3a358c6e48d570776431a212c3c5084920b6001806f067201d41508073002a45746e68d9d1ac637246ab8d811b82173401383bd246e465c6e887630ec21d9430f85e5207e1e9c42690dd220e36e46ec882d1baa167c2fe868d0d154116822872aa76f40dc3954425884a419a8aecdcd22ba4f44696515da2ba44068808dc8a2bb45742f093d11a5a36741108db49a8f01049eb4d318bc2183a1e7c51d0a260f3c2304d29a76e351c69482231a614f5e2de827703d14f469e88219220a37129eac007006e000a9e8cdc904324f446ce82231b694f4603393d0a7a7109c86b53d1a302000a9e7c06323e94ed628e85130006018c9da53cd807204da9e5c33902fe061406680d1008209ea9e4c03701214f1e0c18185037e01d401153c584f614740bf850b030a03440658043085d4e9e9d38ba701662ab29e1c7992783153c0d151cda39a0dda9dfc59d044a17f29dec53506961caa9ddc14b0df2364a9dcc3bb1bed48c603a9230a76f36741128dc8a76b01a422e53b38a9e4b647f49096a7630ecc91e50ef82fe06040d950a78006355c8778d630202429c6e053af81c2319a877c0631a5a43bc6e253ad807204f29d5c36308b54ea653189e90172289a9d3c9df142a02e450653a1867206140c080fd08ae0a8a9c5c5b10d42176c3065161810e1d8c81f916106ed4a8e2a792a2a71312240d94d538052009c6a94d3f808a4e2269bcd3707760ef46f84d379a7e0edc69b4d87817228826b6cd6d017605946c3526180aa0e5291fc18302fe48d60228136a467187c86451c986c20d8c1f951739b7237041c3c5bb070d44061168db48177060c0c084cd02b9000e05d8dc9000644046da45a38b42168c6dc80491b2d45460ef8278a20344043878dd8a2031c448a68dd4a1df05fc0c0810524c23702853d3651b892e960c1817f026d1e860c181850b2e43ba1c3c425070d02ee6ab851d0306142c0c280bb0f42008c1b083631b7236f45d28dc1086210441d589971b8a0fac696810511492e9605d837500062e946e247a181760dd40018dc5174a371419c81bd04f2165405d80030b62147428587a108621aac33347a187be0e223b6c6ad0c190dd60c1818522e502ee05d8dc483a316c48a840bb8eda34b41ba8219017636e46ab80030a3a144c3d08dc1020a0ee40e883d31b7a01542bd85db08b515ee2d8857b0d1a183a0e8c00306ea1e8410c85b103a2147428985db0bbe116a3d0c2190d5a48d23b6c3750432000c6e283eb0eda1ab430a476d800602ec1ba82191b8a0fac6dc80391ad616c46ab817f1b82429c20892331b7a0eac57e812919c918462c4866a86eb371405d8db9004a355c19c83750b8a176c2f085df054636f43088d2d007600e49b283eb1b82429c20883ab0eda2f72308c61127410dd605d8db9004a000c6ab833906ea00e40228d2d04f2365c3d08dd12202454e5d28dc0a20304141dc923d239236f43f4910d0ece36040288086912f0ea41e983e51b7a48f46e047a18b62147428586a10c3e1e8433383e508610dd605d8db9004a000c2d88d5702fe35ac44b86a10c3e1e841d483d307ca0fac6de8dc1214e34b40258055020a1044333808703be07543b18bc7155a40fc0978374912f35ac05d8db90006355c6e88897007634b45d28dc1077248f49d48dbc974b16c435683e50c19225e05d80030b62012c1f5860d0d56000a3b6cd971ad60ce419a8185030208dc1518db505ba03f41628d630202292205dc0030b62012401e80471b2e34b405d8dc507be1db48a947a18b621a84306476d9ad634b40c085c50bc2177c6ce8dbd00a605946c083dd0972442c17391450f561fc41cb4611830a060407f889687bb060c0c0815c83a31aac30840bb843208746ce85e11b8a0f7c309400387ba07446dc8049007a365c6968dc500060864115821d1b9236742da83df0bc2184a001c33904fa0f746e68d5703a236e46e280491b2e098c0238d6b007a34b4012802f0f421e8c3b68765220237245d28dc1082604141de80bb0006021a5d2cdc91b2e00bc3d1876504c606d4696817f07b22e9491f8dbd06b601541da8087157e048c055874ea47f41849d34ba59b92365c017879d0f4e34b42e28ba5076a36f42f685e91b3a376402986ef03ed2e966cb82631a5a060c0c08ba502ca4e2c0ad8d80a20301246cb8dcd1aae00bc3ce87a7008e35ac01e8d2d001a003c0c0923f275244046de85e11b3a45140b282e72216360291fc3df0a3a142c21a9086a20316d46cb8dcd005e1e742d481b51ad64ea46de910106b6373428e85130a16146441c8dd10b3618642e8923ea75344349d3c1651b0107466ab8dcd07ba074413193a71b2d07461ee81d1274f00ec0228d2d274735ac0b58db483a3142c28e8369086e355c6e684150b4e0f74012833904fa) (q (ReplayFast.packedGroup 6 0x362a6c0c5371b0148f601a9242884b178c21252378a5a4baa831c0651fe91cb61a4872c9f53133c8314fa79f521c2c3878fa6a067156481948138b7a204a3d4c2d90f511e862df87a0a42f0d8c9e352058092485a901c23924d93f8e03a8fe2a1eb012487a51b78e3a05fc39a865b0c9245ce28f84a30b3545c60ff9024a2df06649259358a2c314942378562859f0b3c132515d8a664e728a9c529229f0d0c2b090392729450e2bc8496a2670d5c39d5107869614d43c38fed031a4ad47fb50d18a5a04a41a5818ca18f07ec18350bd8a964a1a841c3fd0912118283ac3830a7a4da2839c52f26b5225e2998896a06703ec0d54e258bd213441d34e1b8a8e15825b7cb6f0861382e705859b0e3e0ad47fe4e0f85663672705c1ff0d0640926fdc54510e937de0ab80e8827304e40d04ded9fce1cf439c84fd05de1f4a6e8c1a31c9604326e6c54d028e06826e4c5490ac6118c418866f1fd6411c06b81a29b8b0ff429d90150cc240c421a82810b7e01248374dc18ac236f6845873a9b730ccc0e9827a9b3b0a8c152809d2561366e94a82de9b1714d40c74d8187fa122421a4d7388e6042a6b6c18f1ad71e3c43e872a9aaf01b4871485590aa11826a9c04725bd34de3af81a292f7122c8d54897816a063a42ad0e900de116a416c2dd105704c486a4813808209dc0f647f387fa147c2118460883f107c214851e85fb16e491942fb85fa0ca417d47a9822a49723d0c04707151dc6032907286f3060c0c283788ecb16e48a747638e5e1c162b987468d5b121c372457b8752183228ece0b1bee0eac70b4025804a3712187c5af0af50096012830f00d20f5428e430f804a0c3c28e9365279d14768bf8002861f00941f083e727aa14746e6817f030a0c3c9da451da76a0ea428e40bb80c61172030c061017515ee01a857a8a3b365c6dc80350a39168e0308854804b009469643dd8cb203321edc06f27410e1e1ce860c861f09dc06541f580da03f2069c01721a1013e2438662804b00946e6804f061e0f746e880d307b6000a069cdcd070e034c409804f1b7a07d48b78db90a3b45746e6817f030a0334065840904b209dc6cb85af0af50f766e680d3070e0c3c6e08813009e36f40fa805522ba05fc0c285d1247a42f41c98d5702061fb48b780cb1ac640fc3cf8db904ee49346cb40d3804e034c6ab4387861e37046e68813009e36f40fa802522ba37141ef8db900560e1c2ee85a306e90e1e187804f0a3a144c1ee845b070e37322bdc377206642921eec0251b8a0f742bd83df1b7200ac1878dcd1026013c6de81f500aa457428e85130f421ab404387610f4e42a43828d9d08ba204c8ae804f1b9a36f40fa830f0d5a1d8c6e885d10ec91d8e0c2818122651ab66e08dbd00aa147428981810206358c874845b05060a7c05d8d9c87bb0c3c027851d0a26116c8ae804f1b7a01546e6881303ea37141878dc1004a0f7c6dc802b0b460f746ec85d50af642f40c081031ac60a7c87443dd9bb217540c181811b3a20ac6c083dd09720e540ad87f305ce1eb48a245a39bb2168c0818d6300da01ac6ce882b1b01168e8a18dd88af700946e283df1b7200ac1878dc11b9a204c0278dbd03ea01542d8915d0a3a0ce42858003214e355c2188017002a021c44b84110ec61d846e8903f0f4e187c2ed918d06ee166c2bd82790b5608d46ea8db51b3a1aec2eb8dd887b7176c1c3c51d0a26109407c845c861f009418783e51b890c3e6e6802510260c3c6dc802b009e36f40fa805522ba0e1c2048427214e45821c3cdcd004a371435685a2861f0f6c1c341f587520ebc1d99172809f371402783a9061e01bc6b1836310264f1c6ce8053004a45746e6938b1ba207d414587a90ee220b485391b71aad20b62ef91711b720ee48a9476d84ee08ea027c30f00de358c1b18813278e3674029802522ba37346e283d3271637448638d5701a648dc027430f86c6204c9e380250bbe37340c181850006008c8b88db90eda37146ce8335210644341e98dd9061e3604179897a8edb16c41d483b90eda3702409c007000600fc9d145a38aea125a05dc5d920e90136096812913c9009603c8dcd009a00941d4916f01760ed41dd8d37277237b42d18007007e35b205dc025009a37341d4916f1bf60ee470d93d31c4a0ebc7078007007e35cc0b280bb1b1500960128dc886f306f40208022839b16ec0219202809f4f4c6e04025804a07340278379004a0734026807922ba0ce41518d9d1b8237442d18041047e37141e68445220e2ed22d1d3d31b990de601281cd06c601349e38041009e01e419c8dc1088a0a941219230809f110c6e04025809a07340128d9b008620b4020803f22ba365c6dc85a31ad6204c6b1804f010e1d8c81f879f1aa60de2409d15d1b9a05fc409482da2ba37340bf81031b72358c409c4571ba2171c349918b109640fc3cf882d102603426cdc04d004a366c6e6817f030a032c40990331059366e86b804c804b07341b1804d00f23734012802b00524f1c9028d9b0482351a0e6c1cd009944ce14f80fc9aa704b40e741cd839a36f2416c409084e10b46e0909f1b71204e8ae8dcd04b209dc4098d9681a705fc0c280d2839b01546e6817f030a034c8ae8dcd02fe06140e680cd27a6032c204842d1b82096413b8db9213e365c3f48753102507362e5915d02fe) (ReplayFast.packedGroup 6 0x1d1c0e98e0b05620b7414b8ba113ae2754a638c8f01c24a8c373830b0612530c0388203036605fc09990d52a05382e14b8ba11c163382a84c71f28294b6e0c980bd282e0b72705c7470dde4a8c06b80e1191e1a14823429783a6275c4ea8181035a382c15892bb05ba51c43a382970476090c10186070d56166ca5786bb22760c2a14bc9d513ae06043a394c7191e0d540e982b105ba048496d92bb164200e4047860b047a07bc1019503048a43540a6830b1a361aec8a6852f0dfe52bc86d85570152510c0d5818b0cde035c3c287b9052d541e7528e6501fe3b32a82cf7d1ef21a3c7bd4e0b9c160c6467053ff80220332705c7471c16074c9ff82430c1633ec27880811ce94ffe4ea89d703020ac496d81d305ba048495d86c900f200e4047860b047a080ca8190d5029a0c2c373871727fe05d2a81c27b067e1c7c97754f989da3d6a705c18103a6275c4ea94f9049609ec3a393590c8e382aa80c71f0b3553fe06a9032a9fb1f444428738a9f333843a386ef1eca074ca7c94fb848653dc11e54f983a6180435587010d76366aa7bc06721c553d611e920980ce4822a79c67527f253c67f49326a5b7054c96d47e3806a1f8aa77d48f27d23d2aa76c54b250d53ae88591e4a9d3092c82653598ca64d62a73c0c304f153960ab830aa9c742640b954e1828a0be2a6fd00d29bb0ccc16e54db810205d2a6cc06301d1535e3528e66a9ab153c84b54d38a62104c39554d180e24d7aa67c007041d5336064853d2355532e84a84dea9934cd4821820f00e2138aa63c24b03a607ec13d90250d4208f217dc1490df20beaa62c03905b9530e159811305b9523ea478ce0a9830ccc17154bf89fa1ceaa5ecb4927f2303aa5dc6ef18d152e60f7830ca96f05fc9cf833ea09b1a1482654b5969241cc5c9548d8cde5232987c6ef261d0a1e1438738a96714eca5454b1a0e6346aa26d44d04c952be0e98280a95b02a405b81990a7a343aa55c0e1021552a61fe843727ae4942a53c4731a0d529616e833f038a091413254a38e6a4e0ca50c2532831527ea0484dea5ef1b9c97b549d8e62402c9c1549b8d921c52a4cc1d905b9525e0ec82e4a92b31348398d18a9271cbc1725491a2b610caa47cc0103e2323aa46c0d726b9522e5de80e1166952265a48b9f277e2a72a43c39908bd51aea358c28a90b0e842714e0f8666383aa41d13329033fa40d0547fa26642640d054798ab21a14a3c547d8a0a145421b547b838a0b92a3cc0fb26b951de0e19416a8eb2ffc98a8beaa0b34c9c82c93c0a8e702a46b654718e42093c19f546f8cde035ca36c55526b951ae96c8b48a7f3153c9fc4ded9bda0a3aa34c66f0d65519e0318090a85f50bc646541181925042a32c33305c1518e19f82dd03be435298ec7b50ed24e8c1558ccd05ba14f40e2931d0331403e8078796a8c3303c9e38ad8a85703dca15545f83a608f2a2ec0630475516e29a872aa8b30aac3e94287865e0a1c17b545786a6068a8b6c0f922d951560c182b31ff9514e29a834b28960632077c0f501dd49ee366927aa8a304cc9b3544f9d924cb47a5544d838a0b729edc0e106a64f6aa25d0211fed51263db878aa88f141c0cc544595b2225c63c54438926483aa20c1df21b150fe874800721cd50f605b8ea8a8771b6c16f54318db650c29cfc271273d09fe32981e104fd50e60388212a86f1b6c1705435826204cc011543386660b5413c543185be0b840f081952016166aa17c0e1173d50b6254851ea85703c4011542983de41ea91fc2e105be48fc19f5427848a0cfaa12c333067203b2a11c33305bd03be07780228d4f0d94353542199b2051c5bb541f8a5a1caaa0ec2b50d8d274e16f82e1008a07a24e8c9d113a6166aa0dc639187150662018628a82f0acc01154159ffa406ca09c2b50b3535ae1a485351ad64f1aa08c53d0331503e3c08172a81b0944011540b83fa03d415354098a2a116aa00c2a328020a921ffc3ff0802095aa03c251055103b680d80ed067d02968f98257014a10d2a02c04121e1500e0a081ef05f550060368214a7ff1e0c43553fd856a0cfa9fdc53113554fe607081a2a7ef0ad417153b9a7720b8a9fac33f2036093c2cd53ab86ca4eaa9f9cbeb112e2aca9f8c1e105014fbe80590d4a7db02341f853eb80320582360c6c10b354fa6033820ea7cf4a4462053e58142095a9f1c1df05014f4624393d0a2ab45547aa53a38c7e4e8a9f0c0b702154f7e2438432a7bb182c35953db8a9a068a9ecc787112d4f5e24391aaa7ab032413e53d383a636e416e53158c6e4c529e8c0a923554f3e0ed8242a78f14d49ad53bfa00614d4810935aa7730ccc13f53b585ba071413453a3816e09aa9d0c3e71cb94e7e0c982dca73b19f4340859aa717074c121536981ae119c9b2c55508c14d660f092eb849609ea971c0b726f94ad61cc84e2a56319fc341859a9c9f0d4c72752af86aa4aba3f1c4790fc5498e01f926281cf040407352ab8b9a4efa94dc52309614a562a392aaa38f0edc8e350758b7e41d2943c35525c52dbe1fe8b6ea4db1514803524180aa4902926c54d273d46461a1929a8faf01ac8c844a186be1f5a0bec35f0941026e0be809a855f06ec157474d83761d323e1c35d0f851f561ae87d487f70d741fd5243868e4572899c54f226542f61a890bca107154c8414d8b8696)))) (q (q (ReplayFast.packedGroup 6 0x9e432f80cc9d971a143a34ec386ae523a74fc0632a5d3a4e15883069adb2cd49d98bd8907702040b9482da1360cfa3c8c34b0a6a35b21eec3dd04f11c1e7f390bc89b350ac07440f581ea136441d81d30e0e20b4158820125760b7436481b302fe27540c9819502624034140833b21aa18ac8a68967121e402c4dd830b01c2150c2968141033e1e44392482d83a620b412181b31d260b740c98ec705013a4e0e9882d048606cc1998db9201a1aac06481930eca0b92416c1d3037e019ca6f90530b1a06cc18b900d066620b2383c0f5107651cc0e984d9037e06040d688e715b21c1c1588203257651c416e86c902423a4c12195270b361aec185913b1626055c140852d163218ac80490b90e493a4ea3981bf03a60ac495d820303de01e411b8e931bee03a4276830521113a4e0c082b128e206b447380d7034e0c2c35d859b0b720a0413d8b130152091408387750eee1ee47f6828d06464a42383c1d30e0e090c2f092db20a51c1e82181d3037e019c90494df20a6023c2c5857f0b121c1c2ac845f2a7a123c33190da8e0f537c47387070db64aea383c33305661c1c806483b89b248c4a8194ef1c9a0ac441d85e12a4e084c03695389c7b38f474981051d9520eea8184d929de3a7ca778e4d056220ec038830b2a82551241dc1b329de393415889d502fe48c4109858d0bd6179c185883b289e52dc19f908121aa04c40cc8d658a06141c232483b828206cc0bf81ef29162cd41a9819d0f2e1ef441d8d65284e0a3241dcb350426179c918883b2a8e155487c86af2a2a2ffa726c1ef04224cd4107932d0bc201c47618bbd18d22d6c03f8315028a3932761cec327e60384a9f8b76aa87549c30755398c1e543635886a508bd3b3e71e8ecf1d91513e6978ed59b6e08b46e54ec397b2522c761944f05da3b5296dc06d25b538ee71e8e3b0202398aa81c4d92a060ac4a8684d92a060ac40c0923100e2069c0d4814d0426162c2c6857f0bce54e419f90d503be50eaa9ec3fd08c954e628d8464a9df019ca9754d780fe39729f9ce3d289e3b3e1168ece89b313640e9823b047a535c9f981b2a8e7074c1a5947325760b7436481211fee40847fd54738a6a0d2c1998db9201a18aca3954d7a9be074ca7792bb05ba16cc0c98131201a0a0436d81c1049a1aac2c5859729ad53bea6f81c306660acc6dc900d0b621aac06480bd0cc6164c2c494d780460224306543180ca056a9f9c4d903a608eca6f823d035a4fcc16e9137011e182c3a353f39b723b1e355874689b34fcc1588307298a136474fd541177913669f982b1060e531418480f52a7206ccaa29431296e136403581591d3e3b1c72e94ef01fe3a82763d54329ae459a74fce591d8e03fc74f54d78442088ca6b9542a86354f46db44d9856205fca3889d520360cfcaa486fb0dfa054426c90d50b0a50c2aa4c15d1fea530c17081e10f955516373948b25462cd2aa1c2211c7a0a2c734553d9b3e0884697553985620c1c0c081ad034e055ca62953905620c8472e8db71e963b2410e80ff067e3cdc1388ea0aa730ac45598bf9220e220ca3a53f381ea54f4aa2954327e654e4a988b35028a0c6476488431e3d551e84d90e904f94fce9f99545977a31a4a9fc07f062a39729f9c1ad2a7e550ca988ab306323974764808102062f8c7ac848f090e4fcaa9fc1ad034e54fcaa1cbd92a8301fc1908e5caa7f54c455983191cba3c7c0b292ed17e554f6a99952f00ca018ca9e8bbd18d22d6c18a81451e3d54f6a9c8ec92a7a0c845ec553d9d923b0c1748ec6aa771bbc9515539a9160384a988b76aa6f0e64a9ac55508b554cea97806529b154c60f883151e9554be8c39181011a077ca96c2dd2a570ccc13c54df83a600e401b94dea93f1554a4f55298aae1c0aa93c1e10b660b7aa92c5eb00da084aa91c0632a3e0232a90c5dd0e014bb61a58ffb0f1e4bb2a8fc00901f9547623c85f50d39545ea8b8c68aa3707c4a8b55198a9a0d5c85e814b2901545e66f8b772a2b0d4ca79547586aa4b229f9c34b030e4fcc8109474aa270b5419f551188f20432a87c87b0eb64342a62c065298a0232a86c30b0bd6084c03680e8a98b077ca625503841e4cb496dc07101d127560ef813305b90c5e06192da852f00dc13c41f58dce1cfa07ac0f5052e30044eb89d5062e0ac4a8181f5040e08246b1871f0e42166c9ac87469ac74004a2a8185004a429c011862b018e4f2a0facba1191e03840fa835303de4fe43cb87bd051a091419f83211b6d07d60c281f51ac5542e6da8ec92a13420419f5503862e0ac407a8ba106125424a818c8eaa131b9c12582a101ae4a8aa81c31705620c2437380f51742038495154ef9b6a3b2419f94c780d6426aa47c24b0542409406b866f29e24f0218bc29701ea2e8418b824b19c21d1c37792a301ae1a14152515183c2366a18bcce11802323ca4780e1062e513a705d4f31a4919fe0328063035503d60c0829713ae275407a82b128e2382c12590010e3e1d1c9ac867f0b3608241514e0b980201fc4eb8321056239746db8e0b060e0c2c03391fa9c170ac40c08153029a382a07ac2971802275c4ea8ce100fe0c54a63824b1cba36dca2a80f5054a0a842f3904d80ce085207ac24b01ea03bc8c091508d07092c82687468cff4d6433f86832a124ac2a63d4ef1cb9382e8c39462852f) (q (ReplayFast.packedGroup 6 0x2064083826b04ca12c4014807f00f618d40e784ff093e1e7404d8748aae711e4087557185623382ab1c07902dd55762fa869ea96b04a497653a3864205ca3add55d0d9203d49d1875b16422b1ca9c8b1f0692091c1aa86390e4e21c443c87b90f6e1d64149882f905e040434d50afa15e073a9d1d55d03661b2407a875b16422b1c1a4824706aa4e8c58595632ae615641fe848b034e52d4ab8845aa96b0d54589911d25223d6c43883190f722bdca5a828caae71b2407a8ac7048e4e8c5858355069215649ae95718cde0a4c3dd87bd1fda221c394956989e61cf2ab1c6c9048e4e8c58580d70ab203a49ae83fd091611743529563223a4222ab1c6bb09b646929d1c3490e5a43ec9d154b18ab24d723adc1b32aba1d6c05983470d92512c1aa956301ae52c412387850f161ee43bc87b7051a041c13281ef00f201fc0e2823b1801558e364944b01d2050468d812920e61e143c48fe70f024b240b88d21063237dc670475b8d9203d43ad8c4eaaa71b243adcff710f61d6c8688c40a96b07bc7495341aac655c412380f506aa1d04ab482b12aa62a74a5a8b9f0f0a19d47f387b9051e1ce40f79340aad30d54aa98a9d296a2e7c5bb87851fce5362aa9d5692aa61e14a8a9494aae3558cab7cc8115b241cc3c28fe71fd62d6c2a783570342050489986e70dde48e4634556381ea2d2460787412ac555b62f58700aad71d6c444556783de0a32a44d56506aa5224ab39569aa2a2c7aab3d3c72aa61e12705ce0b174155965a49563aa2a31323dfd48327f207bc3df544ba8964f1aa35d53b17413fa6a5e8fe928d55586a248264aabb1b2407a955caabf08a47a85489a9122e82aaecc8f15b2512ca30555b8a36028c20192548f7f1efc1465559989e02cc590555789161184340859b273655562df842eaaa73fac9fc5551902e12c29b0c8010ef2106c08583f926c1553e2ed823ca55311cc1aa8675255149ce9398174aa9b14bcaa653ffa1d2001c86c52cfa30200dc9ff52b3a5663d049678e66a7df129427352b3a56608941158f34835306a40a9814d27dd5536094818caa97018c03382a0aa87156480553f386660b5c13d52bf85020b6c0cc4f8d81fe397217cc6ef0e2d03d607a82f903a63e3412592bf201a09ec15a865d0cc21cbc172911b22ca0a94150801d24653e3607a82f903a61d0438e8f8d05624aec16e92bf0dae1b64398872f06720704127828122763a4c18582030b36274437f896720160d542ab94f3121d3e3607a82f903a61d0438e90ef20363e3432e864b0cc21cbc95d942305ca0ad4806803f22ca004400e859b29de4fa487185e10486023c9f98c6919be333433a847321120f9c7ba4f8d81ea1c7417c90ef2036074c3a08db904f6366c14082dd28e21b5c36c80a9273e048401f81370042004c2cd94ef27d2438c2f0954318d2337c33a8f611f1a1c3c7c25543848601e4aa183191ec23d7c3478f5ca7e70c649f955439a322c7c18c852f02ea49cc0c554ef847a08ec301808ea9b30d349875463a3ca536404652b39cae087c72c50b999022b646438e4d82524022285c38b108a010c13c42f981ea1c7472690ef1ffa406c80082ab0a162f64377831906a235b4a31866f0e7222143e882f91a530504819450b81ea39343a0824b0e3a142c0e182b51a524acc0d69463053e179c10a801700e242e40d592330a0653bc13d54638e3a5154125904728021634a3152b39c9a03d43a08d290e3a142c15a81c328aa092c0d9853f298a4acc2f38215002e53bc13d865d246553be15a81e105ae48cc39a54c583be539a694c24b054203ec694546381de077c13c827b018e446ca4952b38496411ca00858d22d934a612590251a523b0c9594ed183be0a5a694d0b123de078413d450ba8aa092c19f8025214e18ac9e5827b018e06f40f0850b1a52550c6964d29a04a42c4694450b8a16019c1ba82148a170094315850b030a092c81282a10896018c9c280229d570c645ec4e69801e008409b4e4d81ea39343a08bbd06aa2ffca798b35030219d449880f50e3a552c158833f28e20914a628e6903de4fa4aa1828f1f0a1ef444387390e1e3d82734c18105620cfc1848e93034e05340ab815328c6459c86a8e691da200fc07f8eaaa98b0ac4a7794c51d25552e5de8bff0cea2f64aa4c6ef063254ce7b2912b1ec144de8c38039226d3b3ea418b5a9c9b3b3c72653e98bce1a2a767c07f064254cc72e4e4d81ea1c743a081b302fe3934158833f27d253bc84095431d9e50bca8dc5f706423d729f4c2b11d265314aa04e4daa2e0c54880951b1e964fa47265545a8e21a2aaa1c5e12a8554fe008820ea907153c1ab82b106123a4c3738141290554e658f867515b154be05a818aaa0714b439254df8696225aa5bc66f264d503ea078794a91f1bb49514ffb86963feaa45c39b08bd52066349101a7662d6a765d2ef1a6750642cd4683893604e218bc3570a9e520499340f59d9606fc07a824b0d0634cc0e981fb201a07f40d983171ac7262c9d9890e9a671a0c07a8ecb037e06cca77817f2202081c10490010e8e4d646998d62a8e71bb466c51018d063b2ca7795411ad9358e6b1871f0e42166a696d1011a594ace5cf8b770bee4aca9f9c6ef1ec934ce498807f064234ca341c68301e94b6e1d68e849d9703d47659024a173001c00881e104f6) (ReplayFast.packedGroup 6 0x4f9c1a48247108e037c3df8b93171614b436692910a7a122c43b8199239e20640908369096d1efe07087be81bf091c423834906aa0ac401480f50326513417087b30f6e1b2443c872909e63f9c158819305ba0104ac081e9037a49ec39d890f17161b9c06f8308a7cf0d5415880f5169252f4070948324f61e5c0f788710f7a0a3419293e68eb70ac407a8c0f16b60d2493d88710eb549ee2a7835728fd3fa67f48c8f17423384070946a9fd303d4a4083551fd2520412388471c960ff424580290a7a49ec4bd8199239e1a8c355813325be54dc38184ed211149ee1aa8029032649ea98ec871252149ee1a4931d27661bbc18c927b17254c76123834916ee05e49fc931d0f25037e0bf81932b020b7411a80df273a47cc38f833e81bf0ff424588550d66144406f547f9fd63f9ca3f558185ba1704170557f8dce139aabec55908be556c22d557b891e13c2abcc4030cd551360548193289955de2e086daaaaf0ff424584610cfa555aabac33127f1099e16f833f038a0914133542986aa3f9c3dc8ded0e720a3ca8b86e7285155c63c98fed0e5614b4640556faaca303a198c7990661559e16f85bd13a553b61a49290a9cb07bc120546180fe300291ec23d0486019c82951f187fe0cfa753c79729061ef4ab34e4b999a4ecc5c540dfa3e20cfa04dce4b020d00a67538ad901ea2b1c04d871d00521d0458f9515153a48f439a80df016e2c2c2ac818107fa147c56c867529da2bdc15882df05c24c96022930f822e04da06fc62b15b219d41aa8ac7048e037c1588af7261e220c44387b50f7a1d64134828f0d3207140f781f10be208f455940df8c56060456c8ac705be0cfc0e2862304ae09a405087b31fce037a91ec5210a762c2c05b863b255148d616f923f03b6188c33350b98a76195439a4ea782ee00a49928ea7068e02cc12390b928c248f2753c09b01ea48d4992871d00523134a8a8b491d4e1cd431594e51872196c32481810cea53b461482b105be0b8419f89d303b2095cab4c019026d53b637783191eca10947b054e58a665392753cc4d0a76034461c8473016a3a847568ea30e22125c75383e51d49539605a92a8a64b026c07a8c0f246a323401480b3068e1c74a768181284e0ad41588c690dde303ca4494e512ce258c992865b0c92166c18c8ea11eca109c21285dd288b3d647b086931eb9509ea13923ca64b034463c94451d423ab4239878b0e224c92ab0d2c92aa322243cc8dcca9db03d4ab78c0ea9cb1cd429d80d11d515226315863b0e6a14ec63c52358e82026a3ddd44904d51e760f7830881371e7456c80f5246a2b1c5908b1f0c720d24123948906aa19d404d82930f761ef47f688872ad21caa04dc6750692091c06b882f1fce37b404d482f8c721ecc42c882e9bdb0d543dc8deca46b06cc3ce8ad9164203d4563923529ca0d5412394ed11061eec964828d163207bca9cc1571d2553b61a48fed25222c4aa72c34929772bdc37794a5863249ec5895235836600a406b80e9294a0ac40a682df246a0b82a52c1b301ae1e7456c80e90ab203d456382471642211c58583fd0916117457b86ef06323d9426d8702a92b182c120534180d6056a3cec79d02ee00a407a9341189e55641a38247247a0aac85c9571189e091c1a687d2a1730d1c3c287b3031242e4132523d868e0b7c17081c5024248f29a0c79d02ee00a41a593410166091c9e387850f161edc13281c505be518615583550fa54d06014934105625184170547b864201fc0ba5461824203d49768c40a68303d4614831901ea0d2c37792fda4f63102143c34d1fce1f3414387d2a47b55840c450b9824251ea857c06301191e7607a8c8f28c21e3c43e879c9fe7010c878479d81ea303c1a4875ba522320227fc557035500a63ad80f5268200a45638ad9048e0d5427f87412a722c7c14987bd110e5364a76873915ee2c6431ac6e70b530ac4a7244ff95b22b1c38e818101ae156407487412a722c7c06f88870eb213fc34d846708f211cc5808b0b0a760ff4372839910d913fe2ac80e903021c7431d8b0b0a760ff443691271bee3d6c18c8af681bf536404dd4ed15ee37dc58c40298eb64d0436480f5057e026c06f84ff048e1d04014935b292a13cc33a83551fe64a1a014c0b3068e091c3c2878b0f121ee43bc87b71032042c083826b04ca00a403f80810b52073c3d187e70f3a18d43a48d188c6b14bc31a479d881e48f23a4c3550cea0a4a31ac129096d13fe62083550a5e04a43a08c4d0cea13fcaa6832505261eec3de8817110e12c427c928681bf03d406b80df01b618d43a080b3068e091c0bb81810e3a03d415f80e902821d249ad9495031213cc33a812106aa1cf444187b50ed20aaca52474981660d1c12387850f161e247f387b70f02206413582650b521d2468c94d929da334c6fb8d128e9314bc0da812902de12c403f807d06be127c857463581ae060438e8c4106aa14bc094855901d205043a08c4d0cea13fca97818b187203fc29d83fd02de147c3bf84992aa113fe3c287891fce206497e873c81371d6c9a081810db21b5c38e86c901ea0afc4b08965181e3204297812920e61e143c48fe70f02206485c84b10aae13e427f81ab01ae1d04646809b048a0cac93594bb0e7513fe0a0815702e20c64634409b81660d1c297812920e61e2c3c487790f6e))) (q (ReplayFast.packedGroup 6 0x9b6014868504d9100699383570a9e4a82136c9af035a358c07a9397005209b40e18333056a0acc16c82d7054a0a8ca25806d20a251442008e4b222616e47588e9902ce3a6a725cd9d006e090c30386da88030ccc15282a300da0acc0e18d630c5618fc725853d1e4648ec7078400a8a30a94151806d1ada500419085e11d423cdc7ae9181108f08ac72e426d935e06b46b180f5272e00a4423813904da04c40ca81931a7e4f74a28945d0b32161c36d545d82fe45240118251067e509c2dc8dcea8a318ac31f897b1c95100601182510802509c2df8436a7bb07f4a2e82a6908f03d40d6939702fe35b41908db7067e09144238e4b1e4643ec0c98d3f1d423cdc1318f5f0d5e1aac7ac8f5d0202087ca858f4aa1f70b74ac081e884db26bc0d680f5272e512c16e81c5037a5604014817f22921b241a4942727ba091439390fb04d9512e05480b7033214f472553dd805226bc0bf91492b020b740de942704a204e407a81ad272e18ac31f8e4b0a7a06640cb80cf09164f749bb542782fe4ff415181ff0b354e5e5a493b318514c0e8b682a1263e4c0a97ece5d29d63c7a942d28506660acc152916d0266525a942c17f0272452417082df0262076c8b6859b17d707fc15349af805203d497e8beb056206cc0c089af2ab22c84942939729123004a1381fb218e1c7c184815723494e5e10c9396a81755ac39e5285935e00a45f582b10366060407a92fd16424a14a059489272f0c849cb51498e424522a14c29b061126be4d78746a50b0b8416f80450166509c19d8d5921e20a924d7d2fd17d626bc10c8029036603d403f83211cba4a14a358ea0a83f059478f5397aab23a84a3092851cb935ae34386890b352fae3a381b3005203d45f58ce12ab20c64750947901a12fae014868525fa0d240d98beb1ad652ec01480f50166512c9cb80d72a9250bc878539784320604a1493969ad7507c97e4beba5fa0d2401481b301ea507ca9494bb016635ac750863f064251e45f5541f86921b24a0f944b28a116262c48664a85350a41525549a14e1b2405985351ad63a846ac88610c56509c23382b50d661804380870d1d5d54a6a1793e6aa2f55b415354bd85c20b7c02294fea95b054c0a68022a5fb00a407a8ac7189e52b4158910711064bf2a56c0f5189e30a418c94ad276a3d8aa56c0f5158e554c62754a58666526607d903328ff085403882a0935f00a415881b329120b8416f8045135e5264a3f5387854e4e1c1038022935f0ac416f82e1008a00a44d7949981aa431aa44c6c9135e07ec863940b0612055c8ee548183f6520a97ec1b329024bf4863940b02ae19bc3ef8c46a5fb03d46278ac706962eb419092fca9031b9c376830b02ae311aa05d0c7034e4d5a178c3510a9e44cc17881a0a72f4e5c15282a7270e0ccc19d942305c20114a40940b03fe076ca44859713161c0418c86ef1d65522601180ed0226045c0d595290d8d52065ec89d30dde0c642c1857f0e023acaa3fc6cd17e551aea3c8ebca8a3529457b53fd8e3e4ff2a17c03f00820b92a14c33304a2032c01f9498a83f507ca2586ef19c1507e3778af6935f26bc6004215842a0a929f3d0f1019600441289387042b0a842f38214a76b1b346204ebd9d7a2b1c05a8c38a4a70284929534980fe2aca942d181006e00440654e3d80fe2eb271dce3b1c7a03fc0818ea29d7b02cc75e40df81ea313c06f94aca20313c47324f238a7a5142767d187230206624d7d44b15651efe35d86170db51a0e315826687ff1bc494242ef894a147a09cc1332931037e090817480530bbc09c80f501be1d04ab280290a7e0d5438e817f0d061efc158833f29e6243c5c986751d9e2e2c1ff8f23135e188c32d8257014244047be84ed098e4ade2aa953ca203188c894842521924702791c17f032647cc77a8f611efa059c27691271e453b3e05b863b0a564aa24b1c1ef060d1efea8b86752a911a0e09c80f501be1d04ab2824706aa2e7ca1787bf25461bbca8b41398052037c8808c6905622d6c93d88590f661dd43a08c8d01ea303c09c92b718f104e68808c6916b60ac493d87b31d9e1c740bf833f2102153c1ab8c0f12ce258c3a08c810d064ed44d7872f0c46196cab393e90406166c9a4850d0aaa1b1c64386e70936051c09c534987fa14fc2328461236e4d229dac0a903264ed2341cc8121020ac45ad854f06ae3234607896712c614fc38e817f0c5652244d786d90326027c8f980c505ba07a4100802327ce14342aa811f190e05043768682a7cf0ff428f885508ca12949a4c4871fc54ade05b863b08e609a49be810f0d3e07145de80792691497e3ca916f8f0205c27f4c1931c170b84ac08deda13a1b6a4d7c53d29524f5c8b782de93571b240909008905f118422f8403256d1d6e4d589af00450bbe0d680288527560492f82dc81bf00a40d680f501be55bc3ad82ef05260d2412383550f7e2e7c5c986390cea14b4a1488710e550a4e149951685df0d54705429386aa0d2412382ef173e18e433a8ded105e21c4149872b0f7a13cc443928685df05e407093f925461e4c3cb87690f7a0bbc146475b81ea037cab78c8f16b632341a486390eb60ac493d8c8110e2507a3adc0df191a03d4ab78c8f0c720d24ab88b5b29aa31a206fc0f51fd2037c6278c8f1742091c1aa87be81bf3fa43ad83550052) (q (ReplayFast.packedGroup 6 0x41c3ba87771fce1ed4a26833186461cea130c2b100464e0c2f18eb084b702c415880df01ea00a40ad81ad21de1c7419f82512292406c149825a84bf520c487425b81be03d4158853f04b60976ab3873484b7037c29f8199026204cc158802901ea1b243978d3f250a35b412d80232706081c75885e30611096e190893082c7035487d415b856206cc74c90ef22921c7480d816304b6056c86381fb280d096e0079383039f0b8402282de82c70ac41048e930612069c2f182a682b70ac4a7f90fa816300a406f871d21de406c07a82bf02b608640b1853f035a4e5c12e87350c5609841558333056a2fac1c3819905aa36cc9918ea11d7a3cdc05b80b1075216b412f825b039e0cc43d1865b0c921f9c1bb8f5506c2166ca1381ff2a9d0e1e5f5826105660ad406f81630a7e09740d6815b00521c74877901b28d6064ca1782e503b60ccc15592d505420a940fe82331ad6414400e838697d70984159833302c6037c29f815b00521c74877901b1c7a2fac0cc813326052fae06f81631c7a098415982b5066609740ad80290e3a43bc80d8193285e367417281db1ad5098606f81630a7e097439a862b01ea06b49cb815b00521c74877901b28d60cfc17082df027248d41288193026207141308ebd1d420ff424384311eb20d848388101020a45b40448e3e84c3358c71e802303fa09843378e9a84c3098418c8b770a9e0d5c9939029111204049e142619d5a09a43da885b0e221a6212ec0f501be058c0d693970a7e056c014871d21de406ca3586c90dae1b643978beb05560b5c89b8e4b1ebe36cc75e8f370c76098412e916b066144de06f853f06661cbc0148e3d29952fae06f872f0db21b5c36480f502c606b49cb853f02b600a438e90ef203651ac8a4833f027209445f58e4b226e033c75e916b9ebe121c9c28f591ad61a447b04ebd89e23d6a5f5c0df0db214fc01480f51c7a4e0c0ff8beb033234fca77823d04764f7404491d497d7037c07a853f21de033c1fe8bea9c97337c5cf86ef29aa1c5c3ab879497d7037c36c86d7005238f46b5802901be38f49c181ff0e3a2fac15380d706322ddc95186ed22d6336271ec31913152fae9c1916d17d5058e0ad80df21de51ac01480f50366058c7258333056a0acc71e87330e3a406c07d855905420a9480592330cb6076c2d880d105ca090c01c93029c7b1cd429d80d11d7a3a846b18e3d1d5218ec18c8ccc9c97058ca5e802882c7037c014872f0e62058c199871d2036156480594ca82c7037c39886d90dae1c740b180289c7b0c646144d638632337a0b1d01b01f61564805949701d9056e06f80290e3a43bc80d80f51c9636cc71e853f035a358c0ad87352ace0aac19982b505664d240cc8ea105aa04cc05b8f3704be096c198865b02c50cc65c58ccd069e0cc4a6a53498326351c172415b81ea037c7258e3d035a358c29f80290e3a43bc80d86d70db21cbc89b819305263bb415583330566056c7918163a5aa0a9410a80171ad5056e0b195291cba056ca0f5137833234fc6b6429383260a4a71ec1b301ea392c01494a5226e397471e934901663a849f3803f05254b5606b916d121e262c96a940caa53004400380cea26f44dca2e4387870e243c4c5951928190e1e011916d03fa01dc15382410bca0e1aa85c01d001e032aa65c7350db21b5c6b582a303fe528aa5dc53b07fa4f5c1c49030a92f35ac5f554898a9e0d5c0d053c186ae4f02a35c74101bd518624785ff07360fc2a2ed0fb00760b72a28d10b214550364e385552015501e18481a702ae0534a0385990b1e1bfaa03d4070dfe165ca0693fca80f16342f194070045512e31f8d0ca85302dc08753b584a202fc8e553878b6e16cc172531d87324bf62aa94caa54303ec95052f3829205145cc52cb8cde035c15352a18d0a0a9a74cc15325e526be2dc866484db4b2c3c940df8e8e3a644d7802904da06b45d082b10d0a3ac4a41927b03f61df460094610642037c72e91811d413aae128931e9d3326bc13692a10e8e0ac416f81bd05c2064c0988133005206b40bf80f51d564c7474c86a90d4a4bf40fd90c703b60c2412092b10df6418a97ec34925fa4e1c8c391e525e54e1e71d944f053a0cfa74cc2b105be06f474c531d81ea4ed494252a18e8e00a44d7817f04da4a8498e81ad0d521a9436d86c9250a0ac401495810b8204cc0c9938703f608f29c3c349056200a497e9387040e0a7c0468e3aa70f3a4c8f292b2a63b0ac435d942927f94bf65f992fd26394a863a3802928024e1c9505401838206fc15153878b2e161436d52a1935e09b4158817f005203d495081332b020b7436d80410d764ff40cc83090532140c283846508c244743589088a5fb49ec59a52a185623a64098958121f61b6c0fd86bb06114a16158802901ea2d24a41927b03f61df44318bad1c7a0c84a7187169d63081c979806b054d3aae1588585121e52044e94e99a2da4e1a136c26d135e06b467093b3174109b613687469c970c847554d6d9ebe3cdc1318ea09ac72d2461481451c7a4bf2136c029135e09b434281ad1ac600a474c81c306660ad494282a31ada500419085e10bd6392a74cc1ad1ac600a40bf914905c20b7c0998131037a3a640ed942704a2008c0fe8e9ba2da0a9a74cc2df01ea274c6b692270b0615fc19087011c973d8c7b2870b1eb9) (ReplayFast.packedGroup 6 0x16ec3595491a9221aca6f6cded05bd589e29385290a462c5ab12c1bf0475588ea309052ac431e1c921561f8c160fdc4228242ac3b3f247e883b51d15586e3d082deac3316ec1c156179ef23dbc7a78f6b1cca3a9411291c6ac2b152413781a0ac2715142b04a1588ee11a450a56118b7e1b6ab07c043008e4ee27a8c5c70bf93966b078f4b1ea208b472c560fac1e399c1118e5cac1f08941108f5cac1701bc2f480032c160e9ab06c59b280256721edc3db211d530686d828104f600fca60560b89a2423ab04c06b00da3a4ab03c5270a4a2e3ab02c47719d9580e0bf9417a036505c19f5601a6ba118428384050332033ca17c25b285e444c2dc85b30d6557fe2c5857f0db550ee0de81c3287557f632c848b299957ee283845aabf34ff476555f78bf61c6aa1dc5990b0e50eaafacf6f1cca0ee47b555f39ef63a941318f3eabe33de473283b51ed957be0bf859127ca4ff2af6c353126d57ae48388f7260a2462af4d3051415579e2388bdc9a0b149c29285231a095796207830eabc706640118505023d578628a8464abbf13b4aeecf5b1cca05ac77855db85c21aeca1b55d99e4239940b28ef0abaf201c2b255d5810211dc1df55d38c16421aa1bd581286d5746238936ca7d700449f553558c7e0d249aa419d86a605e40ce55cb8b2e1614370515d817218ec8ae55ad8302572c0d5559b84121a241534edba162176c76d545b86961e1c7f68d8b28b602a4acd43878da60e1a142d287203a4c520cecfeb0f9a1f4c0ce828505e9508691b8a78a5e74bcca105599869e56b2acbd5992b2e32eaaccc6cf2b31570e8409162ab3b5674ae1859aaa3f018ca8f808eab9f16f40f655cda1ea07b42de842eab974a2c19f55c9ab8a4d02a73c1d529cd4a2e181928aab8f00dc86c55c58032004c07e46c1a0161b0428f55c381a6007407e55c188ae112c1f655bf857a0cfa945c1191fe31b0c15e41a582820692161d28b0e310b067f88290832305dc16082c30321501e0a29406ab7b01c482855bb8332496413c55b981c237429fcc35527f10a560938294aac3461c124c0392ac102b612480ad04d556de0228278a327055c81941f3836e464c0f942879fce52fc14353dd9fce4f7427e9282ab6b128c28f50b38bd242caad9c46d021d56c60969008ab5f535437795ad8f2a1f44a7055ab848e0d043b455a98a6240aaad3c65927a95386156831129c15586009813aa89715fc2de923ca8370d5cab040df8aaa037c9b2479da2521b82146c7930f2e1da43de82ab0f3a0a32626cc4d1a1e313c31d8d24989b313431b941a989b512c626559383aa564aad2c5bf0dc1568e0eb823cab4309e430f959f8b7a198a1c3c343070e3e32acec01b002a03f2378c6f10e2d258e19782ab12c60a32a4cd4990619566e3158280a4ff0d3493f55998d9a32b2acbc6d31a35392e1a58e4aab2b00fc09a5593818e09e2ac8c6c5094a0af2ac7c66104be4052ac6c2b90611562e1f38240a377140c8dd558983f64092ac3c4a70d8d561668380b51631560e38f82bb067d55c600c800b019955be7f58fe71d79409e36a852d025a409aab5c66f0e6d5596122929ca7bb0ab49ee555987320fd2aa9c7871f19553e7c69021246d526606b9498aa93112c07453c3865e0aac9e154ff8eea043a1c3c12f070d53be0ea80c70501532e01b80cca97b15fc34552d582924b52a52c2b7061552660f78290a7bb1bbc14352d78dde4b5a989c23d27ba090296bc35106260ab40bc854f22664a8c989888501ae09143e892d70541525e31586c90e69500e33782a2a54340cca0192a0a8e71b4c168546b8bbe166a3e0c53b0caa25ea161c2c505861f0413242c186820b02a24c6d309614576983944922b93a5e093831f1d2d51360939427863e025c776541f8d764dec3804e97812e3a5aa06c03f0dbd4cf60fd940d0f32222489993270dce19bc99e540d86ae153c9e081a101ae0504929d2531e35501e1a787cd1fd60bd40ce81ef01ae0a82929c333218d45be8b78788853b0a74929502f824e0c7c81742c18f0a1e2c3e987b705814f9e367831f1d354f7601d934ea7870c240f7828e85830cbc1608264a0b3416480f539783f647049a181a71e354c0e3e687d3048a40cc07d8141054207bc17a52d586a21be486f90bca0e30c6c0e39070a50b081c150523585fe0a82915c0410b6e07aa90dcfeb1fce49ec1998ebca2d7092c71e88830f263af214ac12d16250a4614a832b052144de2db8280a0e339749098f36a0b31e3c43e9010a05f3a8442f8eeca03f14d48c84f8d868614bc097818c9c7b0d2c29a87871fda38f275ec35720b13a6e3368f629c97537c81093149c7f21c48154e3d9b16407c3954db3849652626b1c78703192fae024921a8f47497408c90328eef16cc36e4387a05e0b42130c00b0026023212fc27d04f60104915425b808200fc16e415b8dde51ca07acea11f1a3b2206fc4650732125a058c62108c900a601480df0e3a43bc80d946b01ea02c41589149067e09440ad853f035a096c86381fb02720c2412f8387033204c4130802305be1cd4758806b00ca076c91a824123aa121c71d4387805207ec12f82b106121b9c09c90ef01be1c7419f8251048a452480d80f50152064c06782e10d924a149c182610bba17a42f1801304820a9c03c808f01ae121c1fe845b0a86))))) (q (q (q (ReplayFast.packedGroup 6 0x40b42e95617ac7e2802af3c47708e258fc5be5483a65a47ec91c54098a4a148c5365069a90627da596d40909cd285670595e5066e41a21edca152bce284a030c11f07b6122c35880610e822cb4b05c55b09e206cc0d39644abd305a47904b2d8ab60904036824303b2439c00181db09e206b484093fd0db62cb2abed5e913f12cb67bf86559eb61c447bc406187b61114358848b023e1d042ad84f100c206cc07d80f7034e1944109858b0ca918468338383212616fc17240619a0a156c87784f101ae06b4abe806121021844158963f1eb657c459640618506156c2788e591e9e57c40308f6caafb156c27895ef0c8a19560368213265a15fc15886db13a519162ad90ef0c8a5724328cf5b1e4239647a795f1223e3db2322c2b12c1203f405086119b8e0cfa1edc11f0ab643bc32a81b30e82156407d80f7034e50ec9d596170ca20f6c1fe845b0c221aac322824127ca17b49fe939a8c231acc21986010c0e4944b0c905304750f6eb0b8559275650ec0d380f701e203ec2a086110d561804303961920a608ec0ec942b28ee0f6cabe4611834e03dc07d86b30482090c308905303b60ac4185866b2afa1c84b05561985623a4c18582350f960b7a328c6550ab61d04b0b81b301f61564877811f09e21944b0c5617a85e43c2328c3fd08b648c49d5943b0d1a524435586510c8a4f949fe939b0db617141d195671bda10a4b0b5619ac5258627a6cf591cc608847a656198ab613c4b0c90878ab613c4843523f88d2478e9c08a568cab59242ad90ef023e13c491f8f2307fa14f48f186b30482195496f806d239e06b40c990e9210207ec9fe94372c9b4144aec523f8e8248fab25c60120a548feb24855b21de06b4b2586ab0c2242d4120824300da42040ec81db0cd61c842c9923f282e0ac40799052ac97156cb149649023e13c435995d32be9592608f964922273c8c1fe853d23c61acc32a865125be444c0c991ceac93156c08f84f10e8258a48439619ac3257d285ac5b9216a19aa843c6b3210e57d2b14d42f21cd583e2d985b705bd57d67b78f6b2bea39947528411020a298a9a9ca5726a629b2a0aca5514ca298c2959380a6a7148c9c052958a8e04fa508ca1714224a5450f51e38d564214217411f823e182c9c591e2a4af40dc39451e3823e182c247855b23c60fc41fa8243108a0ff4a9b84eca3c7047c305848f0d6618ac012855b06c60e6cb12824123c619149cd93fd05324f928f1c243108a495a22ac5290a4a148c58342b38092583a08fc455091e4d4c159811f07e21acc90791e2823f1d041599353091e115435585ff0c0a50542ad811f0365436e3778af4823f50ecb13855901f603c407b81a72756116c7f094770426008c28a83fd0b363a4c08f90db05b65074afcc6e71b83151c6e0856106aa0d444198c6d220e2b3aa0ac6050bfe1aac1599353091e11542ad94cd07160fbc27695370a2a146ca0a555b8eae1c62a0ac5551fc24eac3a086ab299a34140bf80d7035a57e4b0494152b92139c37385471b824a8c1aa835116a154b62928523134d2e969c0890085674d4c24784550ab654b45d283f12c520aca5d2d3532a5a123c22a855b0c0a0ace3a09113174a06cc09b80fb056655f2a96d353091e11542ad952d07e20fd424786b309da16eca9b83fd071554b630285ff0d564d4c24784552bf6156c3a09113287604c40c993d707160fbc276855527563f848b695ef0b354d4e22a848f26a6077caad83f10086011ca96555ba6a6077c3558281294709ec01f94dca8274e044f3535388aa123ca0983f10702011c024874126a5504e24784550ab617fc30294a3282603ec0d954a3801a003cb1681810ab2116c7f0859b056a556aa30d3830e69504e006800f091e57ec0bf81330332030c021946107e21aac3029413294650baa09c00d001e58b42ac957d1fc2504aafdc5032bf5591e2158540ac1b4e0450855e59bda382aae8c5471b815406ae8938117a5444e0f49112a85b3cfc7a7821d1cc941b629d842e9bdb0acca16464f8c9e19541c54455ac1a0e641cd806f08aa113c1b1848f0ab606cc877874101e2069c88e943b1bda1acc1fb85bb272641b4a3b838b28864e6c84e9566a727002c9c9804700921504a1682dc9bdb03ec918943b223a03c41cc839b00de11542278363091e0ea4355860522b637b4a3b84d907b614242a09417086643c412c82712bc920e64ef8a1f296a285a1edd43b08aa113c1b18e0b022e0f6c41c95009bdb002ca1794910a8250b470580451bd950b619b82b5285959167908e652c8705a47ad560d8ab64474b065641a8ee0b8416f81bd28695836b20839b06c6123cb2186b307ee41b42dd838b0caa510c322842d033204c40d6960d287645b4af75643ac820e6c03783630c0a57e2af2cf6f1ef63d3c79f8f6b1cca0874af256378a7a10baafcc7410d5605fc0d6943b2c6e426cafc5637a876489c8898131286a45b405095ef2c6d444e87d911305c959062ad911d2c814d4e9a982e4ac8304ccaee563f86ae24dab1ec21709b958ee1a99614ac7358e44fc5625837a5892b1cc9dd248628020cfc5490ebe067ab1bd4192c1918462bf861084df1524137819eac6b0a0413d90db0666096ab19c25b019958c629385290a4a2c3ab17c5270a4a29d2b16c009000e03f2b15d36d274e02d405b8aa2ac53) (q (ReplayFast.packedGroup 6 0x55e23f5c6b32226184485a93492be91d9e315855b0366141c22f91bb07520e641ce83f70b7607340cc950702660e2c20489d304860b6c3b384811edd1d9e283880f0ece3d6c76c87eb232e39924e9c55b0366274c5084e0b80c2117c2ef86ab06c646ec075855b03661d04a1d8e0b1ce2181c699813907123b2c0c982e12c024ddc2aa95291f453b2e8d595f49ce3018422f85df22b6444c3099387032657d2705c55b0366117c8dd8399073a181430589d302be5912699c333056a34ca4e9c2b113a60a4c3e581991fea0c2a415c5250a462fa2314c2550c5103ae0758e0b070b156c27840eb870a1a94075855b00c2382c35486a30ab2447437283f1108a06b4b1a42b385662114a60827b10564a5a705c3850d4a0184342868101d64e2c7058e591ce21aa45094e71870a1a942ad806101d61a0435483f707ea1134342938b1c1639641cc855903021d0407481ad272620e406a95072c8e5792737ce6f075a39c2353cf95075e3e62283cf791cca08b47ad44618b36093c76543858ab6141c278850700c215649ae80eb0302156c3a080e9035a1504230846508be146c20286af0d625244140827d03be06a41c2446180c215649ae874101d606b4283861101d2411c32884612716076a230c073287615649ae86a70d621aac7d18461029e1014011965d27c541deb2988a29b831c0c83b48a39d025954747450780c2156c247845f223a0184075855926ba123ca45845f08c2141c28d8405035a03a48238741073a0e64b1881812c3e5974109950710723964355828104fa077c19981a92826151c6e085611066441c3768a828c8715fc1d340eb80c2156c07592ad0ab6018407586430d461564357935d035a228a321c6a30ab21abc230840326ba1a9c355948b0c860fdc956c6a30d5e193e88e845e8c8716ec335872f0c9e2114006804727ee190a8bec3470319421e95688889b7b36f42b15055a0aa03a27bec40508b9284e7b78f791cca3b341de81031425382e969821302a603a25d2c1971bda0a4a328d0431bee3f8a075c0eb0916123c3588061035a194235ad17d08c919462ad84f10c2203447528f791cca3daca8383bb275103ae030855b01d6194435286850d02090412181d901d206b403880d520a637dcaef465181d658942ac818100c2156c9ae846108be1acc283851b080610142ef860b2ba6194488e81ad2cba57d2075c559030201842ad80eb0d4a1a1433e8741287603a40d686b509e24474276845d07e205540a78365080a095c01193fd07024e7235ac6850ab2156c35a88a30dca48c472c88392a0e44ecaee48a381a21dce30895f48d6b15640c083f707ea48142268399073a530c9c981610562058a075c55900c24d743a081ad01a2421c2ac935d01a21acc22f80e9221a50ec8ad85df08c2101420186a703360604302859b0d6a0ad49fe89d304ae1f2c1418e3b1efa3a947c08f6b1ede3dec76680eb0826173c1ac85a70c321dcc45188108ca3527439a4385aa0e57c4a0a41db854e3df47328f6b1ef23b347a783bb051608945da406180c21a8c35286a90d0a1a0433e81db0e824e2c802838508b2115c228855b036651042ad818101e2069c5d28e0b09e21942705ce932c4e156c1fa8e6909da0ad425195f909cd2e96a1f854129220ccc19d851f1c164c94140438588b2115c22894cd1a0a4e2c8028e592716533406b81ad2c5a551cb048ba5070a4e9c1c54ba587e22e92a20c1bd2cb150fe13d944104f9501629f873483b7018433e86810d0a1aa435286a30ab61d040ed81b32876115c22895ef2b3a4f3ca0296370a7a39a45b7920520ea47e2a02cd05287e116422b84510ab6401472c93a70c2213c4afa53a782fe0fc41b488450b7e0b9416f85470242065419b85610a3e20c4419849926c6205c2578b3083b71d04a1d8061053a19f4340845708a21aa435286a30302069c0d693fd03b639a4a0282430ab613c480286509cd30fc41b0837d0b35076e030829d27fa50ec22c84510d4a156c2a093a70482090c0ed920b273a0ac47348e0aa74f035c8028e591d264e9c41c5617908a0fc2b05d3811655579e1b19526a90701b4a4155278a22146c22d55018a4e14945f754c5a0860902a51c1bd038209e29d3d6312c56540423893a6a92303340ef94a2a85f4e044ff523f873617ba52ad23f270229529acc3bb1f7511260c090cc823f229423488a080c3018408f855b0892122c32c94cd0e8206cc245920f07fa156407d80f101ee069c9d5845b26b2074c303823b2c32410a9acd20f0bbe1964a488613285e51dca934ba58ab613c4af34645a20e20ca224d60b023e1d04030855b09e243bc0d98ba508921abc35884450c8a03e4079824b26b24064a6293fd0db6446c0cb964105c20cdc8054645aa8e01b43224ba5ac16156c0d990ef0e823414030811f01ae585c84d93fd2cbe531407993590db659049d58511200258fc5d2565f8ab6582c08f87411a0a585c278861121d257d2b0bc55b09e2035cb0495e79ede579cb0b84692829582e08f81ad2c155976a1780ccacb7151c2b15653aca63f141d78fceacb3070413d5657aca63a04b2ac3ad1d0d594e1da83bb1f6d31d6292852318e959467ad8e65044e3cfab27c5270a462712a02d2512c6e501421955e3a86a51dcaf14f319d163cc40b48f9aac9318ac0125629a316) (ReplayFast.packedGroup 6 0x3782716c363216538562e18de18e3e1c7436d4db18bbe09026d2cd891bc1361638e87052691352e2218d4a8e130d8c390871f037a166c2e08d7f1b4a1c242658d849b4b1c4471c4d858e3e144428b870109c135fe0b48d8c9a9f132c3844d2b876a0eec6f745d7a4a247321cbc3ad24a234e2174c1691a91017619b8307264a0864288851704824ddc17485c50c02176c2ef84e700ba3624716405d80ba0cdc1838db71b7e0cec15183971afe36b417684bb1a5619d466d43978bae1eac3f883971b0534ae3768c6685d306f419b8307264a09042db93770e421c7c96a859b04820ba4288851706c6139c19b8307270e36c46958d851a9e38541d78e029b0b37a417582f31b0934ae6958da5075e368a9c3c60b1b1137a637689869b131c742bb874685d30cdc1838de11b4e0d8c288851709ce362417489870dda38b26d8c5110a2e0d8c2738337060e25f44cd86f91bd236c41748d949a8b351470683af1bf14dde38f9520a6c749446f753498e1e3782995cdb70e1e376a992c2390e3a372c6db87111bae170438787cb1bb54be62f28dd2a5ab1c8438f81bd06c2170c2cd51cd9c2237f41d78d488b3f16842cf8e00890b103c2d391cd09094afe033803b04660242956c46f0c6e366a94ed29d151218fc539529d8c7618e453a439780be12ec1cb40018756103c2d3839300020dda91ac33324694a5e33a8462a41f0d2431c8d9aa3f340e46fd4873828a425c188925e8b5f16bc43951bd87ce4f228dbc2e70f4e4512867c5d9219d46a62a48563211644ca675c1c706363cda534cceb14d211a45394ceb88ee11c46754dbd8a8e36f2439c87306f5298e23a847b14c545062918545228240228cbc145069e58528b9c1d32771452e7fd914b0341102e15692d4864f1b34298849b0a8a4c2c4188833102e3fb425687290e4a0c9c20587fa9c1f0ad46b58e0ea2a31a6c3ac8836a26314a429189eca2274c9c85ad08b0ac94236324923aa1130d5c96447db848e1f6c9435077a46e1b5497c506980da246a3f5c7eb08bd4156a929054a08b0d54ae84fe98a46149c5fb4f998a6654ba3b1c6af0ec53e561a193949d5703cc7554ed98576561a765c687294139c619c929d004937261ab8dc89c1714fc8db4d9da8023672167c341059d37062a793629b37149c8224d3380e64caa5d2d11d226128560c19582942716cc8a84a1186aa23e24e9c547211a15821d3c4cd074d1e3674083b71d1d193e16f924b05b918461a487288c0b149c29488ee81d706fc8de40a58bba2cb204fc8e10d9a23ba030c611014a19f434086850d521a9404f80eb00c2156c3a08605223a46a427646058ab61814158864e8ee7144422e464fa23a13c41f888452c360b72302c17f0cde18149699053279e004406993fd2716095a302ce5904825404302461181d6479a302d60b08a715242b0843b90623f9c99343cf81c257b2159d021260909563c391071b160ccc3c641db81c2515a052c55b013e55ec2ad809f00c2193a04fc0eb0ab606cc03080eb013e0294245848f0d5e1ac43a086a9208e09549c584670c22341428385651062076c0c994332a0e274cb0641db9aca4e2c0cc83cf05624fcc15994c903b50f3e0bf8605286d0ace17082b10e06422212ad38b088210ec9188e592a02095405e80c30326065c1b1817f2bca382c1d294768423155426f40a5814a027c07580610ab61dcc35186850d020acc0d9938b02fe533422992310426084403882b106164bf48ee91a51b364ff492882712be90ace04f87730d460294075855b07ea47241fb839d0366533415993f30b7e0f3a3b9c0a5013e4e2c030845f0d66483c82392310c5600943b9845308be0d8ca4583f725de0ad49fe827305ba203e3d094228ee7006c0de81c32946459416e43cf93aa0e2a052c09f01d601842ad86a50d56117c8dd944106c6177c1e78773036605fc0c980a48ee752bc14081e10c2502969c3819908c20294302d39f27f90f3e2ad80eb013e018435291bb08be0d8c2ef86ab28820e641ce8605079e118405293fd036609344ea939f257e5902286c50d2bc10e9e03983a688a73964509437d8bda166a052c1c31a65027e04f867d0d021a1435486a50d4603ac030855b03661d04052837d07fa14f49bb842f12f649448fc437d8a0e156c0d990ef06fa1dcc8f981932a524ff4a1b82b120a2414c97e824107b637021bec55b036643bc229844d06fa065c0c98a152bb10df61b18d050a0e156c0d990ef2a0e0df412093cf21923f8c38f84a30a3e1d9e0ca95dc86fb48c440740a581d6156c0d98741287643bc04f867d0d021a1435486a50d4601841fa91c9073a0fdc229844d0732141c3b3853d014a0df49fe939c8ecf3414b0f8213174a0956a83880e813f1d9c247848b0c221ac4357846701d601842ad81b321de15943a0883328763fb4508824104864f3c0ec8255013e41dc5328a6b144e298c366872c813f541c067801d013e50649fe859b0bd6422212ad43b0ab643bc1b18441087617b403a8fe31a66382caee8195286a4c7c12a833b22e5382e0cb8fe89423119c2b288311a0a156c0d985070c222844b069507052654a419982a5041e076a508c2b10526541c4e9d27b13ed203e834960c8fd74d941d347678e82382c030845f01d61a342ad81b30d661d9c3f58241279e3f8c2aa936526ba))) (q (ReplayFast.packedGroup 6 0x402e82250b3e34ba316c7210e3a567a2ebc38d0442549a2d1c51b0ee5167e03191ae80b7016c8ca42eb8bb6549a000cdbb044234ac1ad81f900ba1c8438f871d037a000401985a30b4e175c2db82eb081e2f745f78929124a0ddc2cd87e10b8a176c2ee85ff17da1a443168e370dd21d2a175c5d70b6e168c00082211a5607e402e81bd1bc21c8438f871d1c42167c25582eb17ee24ac31b859b0bfe2fd22ebc5a3000200cc1108d2b03f2017438e86f50b821f942e585d71c4212ac5fb8be90c6e46fa2ebd0bf205a175a3f2ce1d1c62103c2558be88deb168c2d3800100660884695835b03f20174390871f0e3a06f43f28bd31c3a103c5f78929124a0ddc5f6862d0b361f8434885c50f4e38bc3a590c90bc636a471986f522892f4e3f285a3044234ac02e8395081e1a545f647e58b46169c0008033044207e438f871d0d1a1f942e585fd237e212c255903f217e2f4a3f2c68d0b46169c0008033044234ac1c681f900ba1c7c0de8e1d081e2f74494837707e21f9401d885103d209648bb939d1c5d168e00082211a5607e4390871f0e3a168c70f85bd0cc61a343558e1d0b9646fc2558bd38db638822d1c001044234ac0fc805d26922f4c69385a309562f7c4958dcf00ba1c8438f871d037a351c2de8d5f0b3617fc3314d278242017428480a9082206645f4812915592f4e1108d2b2692000402e8bd308222fa42558dd697a700041108d2b2692172c0fc805d0b4612ac5f491bf08e6285a414d0c92a4d175e2e586952315168e02e8e351a8e35822cfc71d17be1b345f3400180020e561108dc285d72fbc3668be880030004207841100ba0ba66ac8d471b9d00061108d2b00ba2fa41108d2b00ba1c745f786cd00010a2e28d851101760232000c28b00ba0884695871d03f2496439082e91c62172c0008e351a8e16f43318d610d1a471a000c5a10b961a542fe884b109240fc854800085d3379c02e89290e421c7c19b81bd0b6e166c2f085dd061236bc71c82eb17a50a2e1108d2b1ade0a2c38f871d0db608846b7838d03f20174390871f0e3a0cdc0de8d7b05c2353c0f5800f007601042cd8d2707e235449d885db1af10a2e02e871d066e16f42e095811aee35ec2078be917de1b545e34221851608843888db68593017490c42219a660e547198e2700ba1c7c19b82210afe1bfc38084cf1b1a0c1c1648d391a910b260b48de2844334cc1ca8e331bc6389c145805d0e421c7c1648045044217ac6b480d31b1a167c17442219bc607e402e8da9044248646a442218442175c2f18e2f0b46359c0b48d8d099e044c3eb42c99bc637f4364805d0e421c7c19b81bd05c235d40f582c90956003c01d8bc90b3635242f582211b510a2e1ca871f0e3a0a2cabb8e30851720a42d0859d051520a602e8d7d10921e9c8548d7f2692379c7008d451b4a35346a08d91105234e46d74da58b9649026becd7d1aff4d247154d7d8b961c7c38e957703f2379c6be8d45845a088c6a68d451b5d35f62fe868d0e09353e5f38bdf0daa2f12699cd330e1e36da6a2c3e7257d350601d83e7222d34e601d83e723a534ce1ca8dca8b3f0f9c0494395872a0f946e3439580ba1ac430a41f9875207e42cf83951a66419c6a28d4f072e34e41d983af1be534e66a083ab1a71353e2cf83a91a66419c0fc83951a8a34f46f783b9072e381a699c3950b3e07e41d492511a8a34ac1cbc5750e3a0e5a695c05d0a3614242188d47085d0e5e3588746872b0e5c2cf81f907291eb66958d3d075a34e21cbc1f90b3e0ea43d683971a791eb60fc83a907760ed49b1459f8752017404a42f39bf238341d58e1883f307e415483a905e649446fe44cb8552372a179c1f90752494438f8df905e6132c70142f38e1e3772145cdf90b3e1d8c6ff41f985160eec1d48d2f00ba44420dbc1b70d6e0bcc2be87ad03f11c1638e870491eb0174049428b80ba0aa41458d4907524442154c1bd0b6e4dda145c3b906d2387471380790752017419d83371bc635f4869807320c21334719913f0bda34cc2228e2f1b520aa46b3822105d60a2c5d942db8e3e17a46a74235a07a23d47f1405d85b636fc0de805d06fa170411a8dcb1b6e1c446eb4d7d9afe378a6b8c02b217d0df6390871f06c60df216dd3251a5e017411a8dcb00ba0b6c96a85eb1b6e1c443878e151c710b6e6db8da500ba0b6c71581691b221c3c71c8d69899e498216dc05d224a0b6c0b581691ae235a47d4870f1af944962e0871f0e3a1b8a6d2cda50e2237726d2c219076a172c02a91251b49498638f912c9b4b172c8c587110d1a3692896c5eb0dfd446638f84cb8bd2132c37f50cf8ec242a486784b90e05434e1d4886f2399175e38f86ff0e0212e417387aa80bb01749928240872b0ea42eb405d80ba144419b8517037a16dc9bb83950c02177418490d30e3a1d1c0d7815e9b4f1c746c487471b4715e470c4395837a16dc9bb93871b6e017499287210e3e4b542cd8dbf072a0ebc6d18ddb066e0c2410c913d1b4e182c377897c9b4f36246d350d39b1213726d1c395075e086438f86ff0e0212e426782e71b4e1eae88c90ce872b086438f8da30bb20e5470186ff0e0212e426782e71a8a45148969260872b368c2ec821921a61eac3f88df900aa1bb41ca8d8907661ac46f95387a64a34ba9bbc7210e3e0d8ca3553498b82) (q (ReplayFast.packedGroup 6 0x16342c2836306c20df42e38fb5076a12563098fbc8123125404889ba85d70bac7fd462d85624b92159c2b32485024624a84670aca20cc3c38fed1ff6362c7fb93bd024202a4364862b11524f1c4a38091125645cc3164091892a22a402783a9002e003c10c80830122086402783a90b1a161430985fb09e23a3a316cf9512e117a600b800f011d175e0dc81bb0ed1125623384950b9b15942cec8330f0e43422b8c5350fba4ef2027c04f0552132a24ad54f09010aa62bb85710552368c24a85791c2d12562b5900a85d30d8c00b800f06c212541f7837b07d90b261589106809f0aa42b2804f05d20b241b088330f0e3fb46c593bd015218ac9ef404f809e167441985c78f0e3fb46c5841527791676154856485d30aa42b2804f10660ba44d3404f8552167426585cd01520aa4027859d0996175c2f485c71fed17a6154859d06c2013c6f88df3030e1c8c2c685970d9a150480585550dfe26dc3768fc28baf0d84391858506c6165c219920d0db618ac33786a31f824ef43668879137e1d647c887110d2d013e02782a90b3a132c2e6cd8b0b8b1e1c4198564809f0aa42ce84cb0592013c24388a50b8a123c45a45c5869614d495693150c6e13ec3ee404f8152013c05a85c4809f0b2439185930b0a1abc02745c58592121c154859d099617140c387230a8117161b28361086e17142e3d5d710f517161a59291134d167e4548897134d16762bc83611be637c423f456d8b1a165c37f42a985da52d415489ba8ad315b42b4900a879b1e2440c84ae85db0bb423894b511510bb629a82ed072b20cc70d42ed88ce0d843c38fed07290aa60078187003a119c15480cd06c222a44d380b505da356c2b583cc89971204aa789ba855314dc1544481916200a44ba43cd86c235741e6447f8ad60f362b8900a872b362c9de80a90c5610cc86889a686fb0d2c3c38fed29a6362a1bdc60b01190cf64498471120d0bb6208840f0f210bae81093bc85d31e1c7f68ffb09563fda16dc6c90242514a164d4b513310aa61b28361270a10c431580a90f210a2e482909712f908d6255837a844b3e0425d8f20844355a48b241f9825a049c55741f7979204a455340bb869218e4293872a810f3dc41148f5880a7187ca5e8662804f0124000921724b500060138dc3000201242e1906e804f02ec0138053099636fa029c0271b7e00042e183610e42146c19e85110a1206f4859932a804f0e34233872100020d8438f85c3105234bc11a80270d1a014c0fc8dcf0c5a10246cf868d0e3a11fc02ec55b0e8d009e00092d503f2009c02e82351b96367c7ef87ef101a12046e3840907be419a02ec38d08ce0bac6a4402783ee34bc2f8838d00024b542f7805300ba07e402a8ed50442089411a8087004e0ba211ac05300ba041417442258ec246dc867422180a601746d58dad1a8e4ec46aa41f780024b542f1932a80a7014c69780bb88ce08d4000805d00920a2a029c1f700f2119c00092d50442132c02983f50175014e2ed8052844307dc03c846700024b542f880bb07360fd20fbc00125aa07dc2f380bb078e0f7c2e281f904421a542ce8ed50bfa21248548dbf1fbe367a110c00101760f7c6e541f7800202ec1e3805281774944000405388ce549a000c6f50552372c0de86f501760df42e0805d00a60aa400080790442119c69581f91b76103c6eb944f17ba1c2c1fb91191bb502ee6dd822100a607e400086f50552372c34a8d71207e212c3b940539b9e014c110805d1a8e36ec2088d5880a736ec37a82a91b96000401580790dea0aa41108467044a0fdc69581f90b42427c3f0903f0f4e212c05d80530c5a0bb43468f5080a702ec37a8001059236ac2e6805303ee0b9c37782db1f150b2637a81bd06fa170488c8e350e163e2a112c22108ce34ac0fc805d17ba02ee37a82a9000206f46e58dcf044a16f41be8d9e8003000402e82c91a7a00ec046822108ce146c28880ba85db0d8c390871f037a16f497c859a859334bc11ac05d007647aa110c235044200041648e1100020e5c70642c98552372c11ac395044208d4164859f1a950b260008d3d0592383211ac3950442000411a8e131c1a1aa43824235872a08842eb8443079a17c40fc805d066e379411685c720c208d41838d8f17a20bb438445d7872a08842218e288b8f17a43878e36872b08841ca859d0be207e402e86190b8e175c37a8dbb1a5e36dca2783590fca05a46c18dc7079a1334490886f17c2457c3798dda8fcb171c34786190b3a07e402e884b10a617f4955822d1b4245ec9184773a556367a37ac0011b7d175e000859f0bae0f9c70645d7807619bc02e851b0a22519c232459f807601a41e888f4872b00046df82a91b96110c02e833b0b3e0e5402e8d9f044a34bc1e891108b3f36ec2cf836303f21c8428d833d0a2214240de8dd31b9e171c2de918b21661a346c28dda8b3f07e402e884b207e373c6a38d590062174c20486af0c590e5682b92308443000470382a91c3a08840008e07055238741b187210a360cf42888509037a17048598e230e1e377a110ce210e16388c88c8e1880030e546dd82211a560e3402e87210a361c7c28881bd0bae00042db85db0b36003c913859f0d4a1a2c22e900501f6373c2078ec3120d167e390871d0d42198a000cdcb0bae08841c6851b0a22117402e90051b3e) (ReplayFast.packedGroup 6 0x15d421d8925118a04f422384670b3e125c47a87090aca14ec418900b030226ea2cfc8c50b26163422584470d1610ec3378487027a119c2c985850aca20c44198fe71fda167c33188b102fe06b48058be1032e4062458c8b10a8e1cf447588d911de0c8c98a459f827a1594419878710623f9c43781b30a8e1cf4191835114d2167c4704a69827a159441987872a9a23446fb84ec918b111c21d866f06c60d841cb88c50f5b0ea42f487ac918b04f41cb871d118a125c5348708918b1c74000846707ce121ca2782431a4e22c44624d278e3a164c2c2866317ed1eb63d691cc93770d8c1b28dc1120911fe4dd871d124110ee693843b05e611fc695848711a934ae23f843b05e6013c6958487134534ae048813d0a5211fc29d871d0876119c048813d05e619bc2238487201606042318357120922c602788b108ce26d42a384630ac60c8c45d93d9106522fe1a3915c88ff16342c9868b0876349c048813d1162119c33785850042005c00785470ac620c47f387370dce11fc45f954902c2125c9cb808d0c1e472245fc091027a119c45f4d278876119c048813d05e619bc2c9858d0b0a05fc345844710de29a43318d272016065c0d6856520322f82693c091027a10ec223886f0cde0bcc2c98a690b0a198c2338bf7924206b45e9965b17c320c44198fe71fda4c9caf54bd380020cec13d4bd186c60d946e088f694d321bc233848711ea267c4d1833b0002151c907893f0de7032413c443b887616342c989d10d1510ee04885930b1a16141b18021002e0d8421d83ef07da183c10c823703661a2c3a3886f0aaa11642b6815d24a61bcc17983631e663c74797913d1e5110ee3378091027a0bcc482854908760bcc048813d0ac2148c4cc4a6386ca0d8429e80c90861275e191954c93a30d8c1b2855901f611724e3c66120d927162c9858506ca0d84a858431086626de29d8664917f22c42a384630ac60c8c1ab8833112622fc9ec8906905320a44db457b8af622d24c3c16b1dbd20a623788288de71bcc4c38147120126ee29088b102fe402a4dbc9b108e222d24d3c8cd009e25aa485c90b12be15241a98d369317262c45a8477133d262e23d8475114125f6534846f14c525c61b1836112e23ef41d68975876a39fa4b8c36306c23ed42e38fca92db5534094927292d3051cb0a46e387521b8a4b3d621106525462af90392a99239e47388be926323347ca895092574a6441949218a4e14944da4873825a21ca487c1ad112523d60bf853d2015239e0278918916314a429288d891470d4cadc487b8d16117a1b3c001243904f609e874106cd1d6e29d875a8ee73e3496684b08dc713c417946a790f61a9c73b44cb82760662240c36506c219643b9436789020afc4eb88a30b0a0084007859713761b8c09d86d51ded04f63a3813d11ce21bc2ac85551162243a09ec36712ce23d40c388a30b2616342c28021001e165c26589d10d1619d409e8ef48997132c3a089d686cf23d44ba81871146164c2c685850042003c2cb83671262013c4eb831d0e82274430785f7026a3bfa1b3c21911ea25d40c388a30b1a0d8c010800f0b2e0d9c49082e703f64cf44879397026a1bfc18f8ef90972155c0ab8ee909be1eac492c3a909e124864ba88a30b1a0084007859713161c0418986ef026a3c1a47ac2bf090122c6a0d89c6914726ec096848090f739bc1da83bb1f1d21be38e817f0a7e402a429cdb92575212e0e982e4905311ec45247e5809e04a44e247dd86aa274a3b9c53d019210da388c8331fda48da174c4710ac5024638882e901211d6e1b28361268d0aa611c81ea81231d0c3b9848d0122154c1b1836508ba16342c9868b01f619bc06b875b0b0a06c430787a70552100445f47a792324cf49d989948ee71d6c3b4c58d0b0a18323b0c017001e435c001475b86c60d843888753891a0fb2388c2f3036223543a182a913451c264d1804f11a915ee48a80e112d1147628e89b10c7e253228ec6370c72250a112c2251ed90bce00783a9002e023c179836106c615ecb2986b106c20d8c2bd851d2ca51bd68cd84ae8de705140a4890a8af70bcc2bd86b10de516be01a85ae8de70d8c1b088a28af70d841b196571d1e14762c2858d0af5125625582cb12e111fe1b1836724210bce1b1836105e63a0474383ab1d150bce1b1836105e60ecc1dc8fb685e70d8c1b08fbb075e3f2211ac6cd134d024e29b93848123154c9d5404f809e00bc2bb836306c2024423f85790a3902461b183610af20bca017c04f06c61bcc01783b907561254730402f8de60244049802f046a02a46c5878f10fa0d2c94889ba8b8f0eec96d42358122013c0108017001e0d8400e89bb06d61d6c219862b2a1e4ef2017c21906c2159441987871fda171c7fd8d8b1fee4ef401680a90b5618ac21982350fd21d4c0178f3d203e25b40e98943278e2292379c09106c23da41b183611ece013c1d9849506c2397a24ac3a90bd1024e02783a9002e003c0498091009e1bcc1d4858d0b0a0d8c1b086f51cfe3a141d684948deb0ea42c6858506c61bd41d583b70c263a2237ac3a90b1a16141b183611cfa0ec43098e828de7024402783a90b1a16141b183610dea1bcc419856507720ecc1de86131f711bce02783610f0e3fb43798d8b277a02a43158433010a24a237ac04f010a24c2379c04f0752)))) (q (q (ReplayFast.packedGroup 6 0xa2c9be810b1246035c9ab4235846a047c048813d0b1a16144c5860d12e108d6017811f03d2005c8bf41e986ca0d84218859f0865047e08f802f01260d8c0078361003a032c906411f805e00d447a854306ca0d84b1b862b023e1d04048813d046a11dc2f481e8846b22644b588ba83d31aac4b8411f812204f4017874106ca0d8449f89a30a8e149c1a4804f11aa58dc3158934813f149c2b0402f812204f40f4811f005e3dcc2c985850cce1aac2c98585013e19ac3a08666813f00bc0f4836306c23f347df8fd9075a265c49f800f003a033c75c88a0805f07a4017809f0e82231419e409f805e147422c402f812204f41bd87411242027c4a785470aba20c44198fe71fda4a0c815893d12760ac4017927b0876231a04fc091027a0dec3a08921013e26d42a3855d10663fb411a8610813f07a41bd87410b0a16343098091027a24842a3855d10661e1c048813d0c7e151c92188ef035a0e5c3d3809e86f707a43b4433d927e265c31d899e83d3164c2c2833d03d2199c1bd8f73121e22747b8490f81263dd244ec00f003a033c34789b1129a22d405b8ea286f716140f4858d0c1e003c00e80cf03d20cf4048813d0aca20c44198fe70f0e24a4452889906f64a04921889d111e4cf4487492983d20cf4048813d12524de475180b7136223642a39281035a4a1c4c08907267a2562494c1e9067a024409e894d12863a8c2a39281016a4a1c49e88c712721eb699e843b835a23da1bdc8a5113222d444d85470c764aba0f4c091027a0cf42c28363001e0d843a0837b07e2182c0f48f3d0876398c1138f5886f7003c00b837b0a3910ee2a3843a867b0d8c049845f01ae0d9422d8559012204f4414833d0e822484b1f4705812206ca28ec0930b26161435987410cd500d604983632a4e1c740488747091e122c01a82f30e3a268c49f85930b0a19ac4cb863f1b9d0e5e45288bb0c7e2262115c48708b100d649483970a3a24a438e85930b0a00d42458664806b1474494850906c60d941b084371b9e1eb420483611b760d8c6e58dbf0b4e000404980170b9636646e980350d1e48b410c822b237a34ba28ec9290e0a164c38e85850cd6373c358851d07ce17a228ec0010e3a513c121851c92d7149c1a489358eaa1caa494c0932bcd24761d883bd1cf9239e296849b025a41da10fcf4b043e3d7228ec929126a18fc48e4093812604f4048c5770121027e4b589b5129e393c48c40938ab643bc4738547013e024c33786a30e822484231856306460d5c1aa8351106220cc7f38fed13a214740d68bf7136e2464480902b200223f228ec9210ab6003c00e80cd20321474017872b11b218fc46349d18a8e27444b581ad009e23324dbc921136d27469938a110e7926de5f08562892b3ddc24a8eee91cf19bc4738093013e2294342889b06aa14944e948e788e2027c049868512b219bc2a383550e7a22243cc93f9067a06b4238809f01262364027874111cd047e08f847108ee265a473c8bb08e226d2462c5e912e11f962a387368ec30d44231475b8b8a3e5228ec921136a23bc4a785470a39027e049836506c2027c46286a32c6d027e049809f0d521d6a04fc7610cde151c04f852908c6158c19188330f0e1f940c6409f8a8e1d8433788ef0a4e118c2b1832310663fb404f8728918b122c049476181260d941b084670eb61d8421796370a422314049866f009e1a143ee88cc918b024c33786850fba25aa3b0c7610126196431584670eb6024c46288890f32239c48c88bb27f21a144b548e7918a22243cc88831fda024c293872b069223dc44c93f90d0a24e2462c547012619bc993873d06aa1a1447c476188ce024c3ad862b0cb21d840d680930cde23bc46385470a4e0d24342872b119a21c41aa92d08ec3024c32c84670eb6156c017894f0a8e4dd445d459f8b2616144db86668ad323ac31d88d88a3b259c2ae44598a3a276c4a7863b136910ee48e8929027e24d2176c58d0b0a0d8c00b800f06c22312049c66f0b261634345859f13a21d8421d82ed08b2298c2b4813d0aa614dc049862b1b860094805456991d624541ab852908c51166176858d0b261a2c2cf89d108762454337836306ca116422e8553222604f2176c5930b1a167c1b2836305da116422e843b0aaa272434589d1122a0d5c3379551264d11663b0859f0b2616141b2836108b22714b1b886f0cc90bb62c685930d16167c4e8843b122a1d84176829f1d850bb653188eb06c60d941b0888108ba10bc2a98661027a0bb44ed443b8ec216342c9868b0b3e27442c2836306ca10ec2a9853701261174315829f004a402c38e866514c63b0c473443b88761d842c685930d16167c4e8866f0ad204f24ddd1510ac915a623d85471376444c1b083650a7a10c405496370c56298c2b488f710b61ed481489c786560c8c13549bb86ca0d844e2856510623f9c99389c711cd15a61b283612c6e18ac34d443b8cde10ec2c9858d0d16167c3b089d106ca0d84449932711121e642b4906d0cc227144378555283622b22b4c89306c60d942b4855508ba249606b93c08ad3224c2c68021002e165c37f88ad02ba1bb40a38d931b2a15a43a34761887615dc3b048e18dde37a23b0c7470ec2154c2aa84ed0875231630793ec9163506c4d447618b1a164c345859f0e3a1d84805853910de27440d9459f8876) (q (ReplayFast.packedGroup 6 0x1584191925686f7149c1bd4593807e49222c6d1351b8d161629690768adb47ec185820e8a8740748994495892a150c60b8637183d150e31f8639194d12566548c210c7632f2240c5b10cc50d962d8836488ff00046cc8d5904c6373a209cb8f06922d0a1b2c6ab0cc9092601c8249011d0d8e5bc863916f50d86047803903310bce2bf86fe85db04a40c54269801e09f413d809d20b507e6007824b05624004a2a81851ce2096c0119609250907de1d1935e8353071c134413d83f207da049c1cd2b4a1cd2048c00f0b7a48ca027c00f06f2000a01ac00b221100be35d958c803b00740178eb7081e3ad2017c413082a3eea00ecfd31d7e10447e34017856249ea007c091027a003c00e88a50a4a005c01a8481116a00bc04985470ac620c47f392872092226a00ec00f002e06b44478181009e22ec38e853b2a85005e0078893090222d40178091027a0d941b08017035244c4447804f11761984836846706ae00720d4c017001e224c24088b5005e024409e836506c214f40648a63086e119c33083571176149c00ecdc9252e226a00bc091027a003c4528525090220a4449802f002e00740d48dc901f906a6048813d001e22942928481105222d40178093208e226c1a9929681d70d5c8258dcc806b1204048813d01260d8c233919f105100862948502801f003c0178091027a0d941b080210a42149c29281ad006a155407580c914c6121c21b84ef0cc20bcc4d140eb9162241a01ac52102fe00bc048813d01260d8c00b836508ca402c23f909b00021bca010c00f035a12040178091027a024c010904701ae151c0758831106e3fac3bc8035122a11ec9c089012b1223cc08fc07f021903ae0488561027900d6049802f124a411a010c091027a024c2c9858d0b0a0d8c1b285972b3a119422f85430aaa119c70d88311fd63f9c010803501c2506c4af4035a49a242a010c481012204f417688f8801f02440d98091027a003c049836306ca06042ac846508b603ec23380210c0a41144d340218e3a402c290856510661e1c82295d1119a275c4ae400f8b1a164c2b685970b0a003cace86e701260d8c010801706ca167c232855511c2057491c400f812204f42b6800f09021b9c0c0859f20f6238408f85570e3a402c290853b092a20a42b288311fce17a401a400f8dce0604240802f012216340108017001e007482980eb0e8e1c742cf82b1089248e495d87310351167e048813d0b3e11ec2b2883110663f9c3c389310bd3151c943459f812204f424088eb12ee15ee2a391528adb00bc049904701f61c122b4c47b0a070d5494b4495a702254a240c0910e8212040d984950dc61c22240c02f012204f43a081ad0902151c2b088311fce3fac281824b10663fb40498017001e3af448c92832056240447e9589011a0182281c0930b2616342c2836306ca165cace845f08ca123c2aa84ef05e64a94964899a890300bc048813d1242120430242e98a8e0ba224ac09306c60d942ac848f08b508ae8439280823f18149c088d1009e2652017c22b0e8200ba067c77b0abd00be08f80cf111e231c048950b005e164c2c286e311aa121c33388d90ad250f208fc49510661e1c08f8899068e5534454411f812204f4294849510661e1c4188feb26b6047c2aa85591292147447b411f812204f4294802f08ce1254419878726b620c408f809306c60d945e880fb08c91256048813d005e119c2b24459868e5532113c55509cd033e115853f01221d042c9858508b2199c39a95cb0d9204f4a96886f0a8600bc2338021002e003c00e80cf035a06642aa856302420b64276815d0a0615b4418883306163f9c40b9009044d1166115886f0a8602440178467027a12542ac855509d60bcc2b28905133620c41ab8147236908ae048813d045600bc23386e30aca20cc7f6848f127e268ca76899884570244371813d005e119c2b288331fda11644a7893f128e1b3411590aa88b3024409e802f08ce159437188331fda164c2c28665001e00742bd88bb1346121c22c80cf287a26d22bdc0bb06924a444df451d86ae3732281c5930b0a199c4e489a9129218ec7bd4495890e00ba21dc5270c21089e9408984843f3d0473382271eb9086e832821f0436557a1cbd28121164c2a176c355250e24542bd893685170d543ed426f81c225020f4c17906ae55d208fc5470ac620c44198fe70f0e4de44a69287127100d69408992805f047c0178035012204f40f4889904de27144a688f508f6150c176856510623f9c048813d250e4a0449c87ad127909be01781e9012204f41b283610e82253c2938547009e231cb1b862b0ac220cc7f690ab0d9a251a0f4c09306c657ec1b0802f23d218ac22f80d706ca467c08f953703d2024409e828b0e8209bc48c852706920dee9db8e1a84df09bc4e6833d8a4e58fa137c1472c9e09ba145c09306c600bc1b2919f023e54dc4e4941b122908d606b936c83d300bc08f8091027a024c1b1836503d211eca9b919f115a506c44941e981260d8c1b2845b005e1a340f480a906c20d94281842f138a064c11a8f3d0516572c1b084951ed10a2e89082e4846b18ac048813d038a159441987b504d1047e0178035012204f408f81e9015208d44e288a1131623d42a181ad120a0a2c048856502790a2e41b828b0ef252ac4aa428b812620c441b8feb0ef2) (ReplayFast.packedGroup 6 0x25be1a795ae92d716c4a2543ff86320ffa4afc5b1142525761a794e08ed30cec3b4452192ba20ac7f487410a462fd423d8529155e05fc00d871d09e614841fe85550a3e12941ab94f31772257c06b87ad1ba202045ef848706fd257e29185211fd225742aa882b0e822fd42948aaf07fa11ec0bf871d0d5a2f7c04a8565010220c46e084c71cc925767f487410a462fd423d80eb17e1256615c86c692ab11dc23d8be492a705049af48dd8496569a398c71d067d006e38e88dd001a006c4a087310195253e0308028929b043c3bc8949906e15924a3c343112d250e27492b491a30e644684941838206f413c890e8a270604289493f88f64a5a49ec8f701c2403a49dc675062d24e616f82db05b924d681b96129263152484b4929a7824b2c993409f8a92027a492c6ad0951233e7728e9504c63bca458c8b1119d248e29f819892433d8c79b82cb1dd9243e49085870b32243c38e86dd1232375a490c90f0e3a50ea487c1c10386243c19f4919923225e436989c092331b3c366896e843b3d1c7a9821d1cd5245679b8e5d043a3d2a487c00d002a006c0bf80cb000523760e081c32882592419f43dd801a07040de801b07ba510235ad06b0d69233e46e812712dd22c6094812d119d1cc60bf85138e3a406a21bd0a3061910be12582a502fe0cfc15b82b9012202f4061802286f307ec83d42fd8dde2972114d29d145228c431b8a3283f310dc73882fd28aa092c19a825b0e6208a417082dd03a649941bc954b085e06f40fc90ed1bb234b4ac090ed0cde05fc2898519030222c48768181121e1bbc595490f8cde144c28c831722d6050427389152776243c5ed491597fa243e36b886e91632a2c55483172a3205042738ab0908f211c7288f2702d63b72423c8471c8605a477d484782ce05947394709854a1c241504437886e08a442388b104ee524a458c847086e0bf48008ffd049609ec6dc93f30e6a010480a853f121d211e21b82fd1ffa406c125884704f6078402088b0921f43640088214908f08a421b827705ca16e412593fd0db510de17e90011ffa092c806827903be10dc45080f3042914463308746819f033c08645098052299a21bc24b04f20bf480c85bd27fa406c437904700da4092114c24b05fa08a4a198e71067d10be0378075054108a617e803f28aa448a10fc21f085e08a4423442f9cae08b479b42fd866e1c7438f800105be0bf45e985b90db50bf617e85771b8d0bf619b800105ba0b7c390833b0a361c7c284871d086e064c2c980d1054a0a842cf82fd0b7e10bc3548746886f1c743a3833700020b7409082df0e3e1c7421b813300721b6cb0785b9289e090c48a4437866e000416e81210b1a0b7c38f85110e3a10dc0098131022606cc36d81ab2c1e16e423f8919053e1acc48793cf07ce371a487c71d011a513c4874919847a086c4874437866e000416f871f0e3a1b6c19b800105ba0b7c19d851b0a12161c2df960f0b7204dc23f8437035a2464aa5802301e6029a48cc0010676513c1218a0d174e2ea45d68b250a8e11c4985956f1061245623f890f975e2ea49768aa28023004400380cc8d5b15541cc86ac921719849ea490584a64232479c4770ac923ae97e845f028219bc18b47cb8b661f2a1b6c1ad16f205fc4c781b119be297c2a4890518d60d5c479856510623fac7f3956f278237340d09133264e0cec06b8cdb02821b9c337836d0aaa4d7c6678251074a14f41fe8cd50a3e23ac2528c991e46008a479c47111e6333a483c77b021923ce1ab854908ce11dc66288f30346373406b8cdb0aaa0e6437248f38a923fac41888f30ac124161a980e111e624da480c545119923f6252814f09c123e600c8013115923de2a481da91eb0ff429f8661202a03249eb9075206123ce2918cd491d7151c2918561106220cc7f58787102e3e3457c88eb035a2de2475c8ef19c604b41ab8dcd19b61b4c47548ef8a8e148c3aa923691d714fc38e817f0a4612c424c85550a3e0ff41b68cce8d730e641084633a33612c2048c24b0542406404882788977092c05e80f3263d0dbe25d83c086db151c2928a5f08e2158c419880110623f9c7f584090ab626444c688ef16f205e41ab81a127824c9c89980d901ba23ac0a0814301ae19bc37385cf18564d7c06f80b707320fe466287fb0832106c1b7836d0d7218cc97848ef8a8e1494238856310661e1c47781ad15f123be05a82ed19a923ae9e093f925264c9a470d25f03411dce297812f0ee52366139833e91ab1774361859a91a3425488145e58c3e17942cd48cd8a461582463c54f117523163c2887111890dfe1bf80c5086123166c593bd015218ac6c048bb86ae3fac7f393c10e7a035c3379082916b010c0e6838b0b7e1cd2007c00f1fdd22c60078e0e915b003cb2048a9801e4fd2230c00f08c1229600794609143003ca3b489d801e578a44dc00f282d226600796029127003ca1a488f801e52b2437c00f1ad520be00795569053003c41747db801e4e7226cc00f09b11eb6007916c8f4f003ca1540ef801e03ba076c00f01d91da600794248e63003c6ce4379801e0de2384c00f24650bf600782fc8e0b003c97746f3801e382a371c00f256119ae00793908ccf003c9cd4665801e4e0a302c00f21a9167e00790c88b37003c2cd4023801e008a154c03b0551165e29385472ba2))) (q (ReplayFast.packedGroup 6 0x20943cd94888f430f2c1df89b887970efc40f83cb11ca06b448646438a7e22d449180470f420e2c2dd940489d722bc096802912e50f2e2a584b9077e0d641ad852310060f2c6fa8deb09d60f5444f8d348797200c291854b09720efc1ad83cb09d63824321889f1a850f2e40185230a960d6c1e5889f8ac20d641af835b106220cc40e8817097e059425743cb879638241f08d3a87970f1c1e58d428793227c1e383cb07923a3a44fc89f1d0e0f7c744489f87c20f8c7e7464380d2190c27248038a46152c1af835d10151ff60d689168fb325cc1df8029115d12ce09684b28ae30c7c38b45018bea1c4a25ac12125c110661ac835f12590efe2bb83be882f0e9404743bf836214043fe84b50fb2105c2b88419077e1d0c4d044198e8622e21dfc53306b20d7405a83bf0831105e3fe84b50fb2234c4468a0d11da0d641ae8531082e0efe40187f7077d1ff625a87d9113e1ff4236874513391ff625a87d9113e1d1445944b5896a14063a2874313b21f644ce81af036215e448988b311d2153c1ab80810a6a0d2c28089c8896b06c44d98743035e12d43ec835f06ba240c46989cb134112d62bc87430fb212d450888b8896b1f64509852d096a249c0bc854f0ff9284e4538a11810211e44e449b383621d0c4d988d7096a2692506c63711db1d0c47644b38da612ca4edc8c7118927261ac835b1391272e0bb85350a9e1fec46249c99d163f248ec8fba877f0d641ad8081077d227e2358473113d15c61ac835d0ae11dce369877287030e64108949f25fa128c25286a52b8216541c0858692671e1ca6f47d98fb21d0c49981af122d24ce49981af0fb2242425ac53506b20d7c86881290f12206436684b492671f64493c1af036222f23ecc7430fb2249c40f89ca924f15e42bb854f06ae23ae47580d703464a8c3cc86e7111252dc246839911274564a9b47d98a9e06c444987d902f2272446f481f86b624cc40f4893924e1f640d8817929120c5ca0d87930cde224c4df85310fb6235a493c577124d1f662bb817906be0d7429a87fb0fb21e143c98ffb2912249e0b2816706b20d6c7cb8f93079639d240fc17906be0d742a687d9103e249a4e4c35906be0d7429686cd24d114060bc835f06ba14043cd878f034604040c749bf8732238a4a0c637277915c631b857091d70e64475493390ba208c844492d8d9a14b425647fd86b20d7c1ae86cd25121ff2493c35f06b6051c25f44b780fe0c6c0ba44b3896613d425b491f832656dc09d491983ae181c121490f8d921c6a478c029150d230e2b2877b26f922c612582b704f64064020801a914b5814687489d905e40e44a3489583a653ea174c53105d1224e1ae835f0fb1223e2448fe490bb13d427986ed09791866324802284631a7442e9326844301bc7d1403d807a0f8c84241b7807e0882086c5f700fe0c84961869d02e60434118822f0e361c6430c867300ae16b40db487ba18e4d0c0fd83330dce55ac151486f8eb21ec43bc85f700fe4df419092c304c608c2417c52505d120a624486e48a13142465047db8aa612248ce47ad88f64dc22f2c5e5024e04b457f45e595c204a464f40b18c3e02c2006c00d0bc910be006842e84d30034134400f801a003a3d3c00d26ed118600684608e0b003445246f3801a39a2371c00d11391b0600686c08dbb0034449466b801a38b2333c00d111d1996006886e8b3700344174599801a20a22cac00d0fb5136600684d88b1f00343d64587801a1e9a077c00d01dd0f760068704859f003437941c3801a1b8a0e0c00d0cd506fe0068666837b00343324023801a166a00dc00d004500563159468801b006c190800d002a006c10c808d137d007e0e382ce8037007c00d890f037e07040e181bd288218ac01287311d8e08f200fc90f0382070c00f94410c560094398401f921e007c0d883dc803f06fc0de801b0476006c2c78587037e06f411e860d07c60f5c1f489410b1e161c00d81bf037a08f430683a9121e16540e08599003e198c13d401f921e096420480c9003d16662c78587121e16542cc81af03f2567443d451386aa3b0200fc5870b321b74006801f026a06f445889191dce0c3c786401b837a243c0e0827b0c56006c2898933128202a43c881ad1185006e00d88f1126607040de890f128202a413d862b112a1e444614895921e07044a080a9036203244968895124e272423882e9127a20c4ab7891e8e93091c3a4487b8b2a163c43d49d18276248a4e6c547138924fe1aa8527127d272629393fa938b11ec90749c1828255fa4dfc1bf037a24524dbc1d725d526d60fe80f9054d26c644b9379187926a629d873485871bb416192c8934f4f543158d9a9347090401d823c933f019c01d85c106cd026617f833e800b015c04c800493371abc3b2c72f0ec9266615b932e930b01d44c249978a5e04bc258499584e2458a4c9c00b000e05822b9c57307ca13ba4c8d1f91f29263e1408beb0865021e0438f3c931b3bf40b28e7491b3000446c437f8a7a0dfa176c52f05d9262e0c08ffc8b8f0edc2e3440b8622102a4c2c001243d23560e188d4930300e48f248fd8aae23f247cc00b11f1016e1d8805a92f30db457c42a98b6e0aa24bbc0011b3106461a3819092c70c4c946434d8652258a143c34d050d25c619493c29053155441444618fb6118219ac3351bd9) (q (ReplayFast.packedGroup 6 0x6cc072843b11c623a44768feb111923b69fc94d518cd23a6293809f106220cc7f58fe71fda4fe4a44913320560504373923918b5238e0d981e90a8e03945ac83552bfa2e2441788311fce1cec37388ab01ca229c158894f2472275483d906323ca08cc16e443b81ca2e7464593f91fd620c441795fd1a1507a621d81e91a41235e65988d7188d07a6072802919662e640f488e311cb33640af92f306223c7a471c0291966311c99e88d797f201fc83841e9988e0d245cc80e5005232cc643824703d20ab446f8cd8916321bc4a44891973a322ca8a8d22887753e444888b106ae232c29388d71172027cae888330e1a10ea46bd21b1119232e45e8321267a2ff2448c0e511620d5c44888d7117a149c9d988ca91af235c1a488df013e0c7c418801718b5237e1ab817927f2038412392a30dce0a32448c8911819235e1ab8c4b19160c7c12393f901c23a9c65b48cba75e24da45ed3b319b922e69d98c269167149c495809e9163151c5ce8b4706920e6c5c8443b9fda10ea455c6ef16e9229e5ce8b67113f149c19a4891989609bc5a3488d9062027a43ac5f726420c7497d476b87ba22c2322d291203a4a022dfd599212d14d609694488513074c158893881cb0a240728a05035e151c53f428981ca281414481af14fd058608c8160802b149c1bd801513a50cd63aa902a85130cd4144439ba52240dc466433581ca06b4502428987362a0414489ef01ca28140c0833514de22cc8b08a2d10623f9c9438a3d077f092c81980fb0e620d6608c90bb246a05860388160866b0a2429a8a2d07fa14ec0728a050ab20e6c540871d13de0d641a18a4d077e20c419a8fe713164a1c51e453593de0d1c1acd13113de0d642b0439b8e820a221c4c6570ab2060480a853b0f820ff4245906d213a16fc063859508c20e241cd919e851327bc54182891fda4a3c53b435990661e1c1ac435d85621912144c83306b903960728a83111a28f41448a8126522224403854f077f1d0c45c40e5915621d412c82891502223451e8675062e4ca444187871fda22243cc93c101ca038c1df89ef100e153c45e43bf865a0d2c29a8ffb031e4c54088802d0ed50a264488875051227bcafe81b114de29fc298854f0ac20efc419929914990a264468a3d0a9e0d5c1a588a71fd63f9c9e0873d0512227c1788a5a914f21d42a78785106221c46c58ffb11963fdc9de80a902422934364862b28ca09f244fc8d320b2293243ac88d147a28b4123835702f221d454093290cea220c44383170f7a050414781ef114e28f45168e93149a56ac155830690eb21d4448c741150521d644f8a4d145a21d44f781b114fe149c448489f91ae227a178c35702f23fac7f382f10fa5235e516887513de06c453f85270a9e0ac493d88310ac121d61a4888d147a091c2a7835702f20acc53788751fd63f9c3e982f1055649ec52d48759062231443a8a7e91a70ac488383cc9197407c4f795fd036229bc53f85310ac122f60d888b986ba29fa453c14514b5223645388bd111a1d0454088cb0e8622e453f48cb949a28b41a092d714b64cf450c831b0bee33ac72d8f5c9173153c125890b2ade29bc4189160911b229c44688bd1506149c5268891a0563fb444848a7914e29fc4f788b90e862a0a45cc54f22d628b415988b914dd22f645e888d077e148c53b48bd93de07e4516834714ee4eccaa68a5b0f0e0f3245cc7451502400c45d8870877f0d5c9c096152ba20efc52d48b392ce4582457c19b0365229e0cd91e6913f4ecc52d4893838a0b4a448ca4d20b227bc419809f111b06c453f43cd8f26220c8999489077f1b9c1afc14124710d764668a7686b3553453b432d86b2151c196852906be0d740bb880a86b30efc4dc83bf065a0d641af852f025222bc0148973079a3e32412c1cf0ccd207e3c78f8c870f0ab418983869007197439a47fd87320ff424395348fb3155c0e081aa8f37143c9b244eb87321cf439d866f0dce224a25fc5dd08330f2c30741cd8fb241d40e68922817f02fc062801a879716cc2d8940486b70e94108432d865a13ac1e585270a8e0d6c29385611066205c0d6841912110f2e275832d079606b425f89090a46151c1ac835f119a4e043cd883311fe0484096881711f612b436492e0897f12fc3a0835b11ea148c4a289bd114e11eca8a93b30aca256c4c18837267a21bc29044bf897e0d6a1e5c32d09d606b448b83cb06b51f66023924b25be50123cdc35906be148c37a88cc89d70cb41df84eb063e1f62275c3bf035a24344dc84eb077e0d643cd88af005212cc4b9479b8a9e0efc40a881b1fd61e0c84b8175131222bc9fc807f12ca4cf449741cd839a5012295d08f09cd0f2e29189c286b70d7c1ae81790a92202a196c3bf11ca14ac44683bf11ca151c1e5835906be0d6c1ae880b0ac20cb40bc8831106e274cae888bd1fce1fe433786e72baa234c3cd88cb250e23a44df848f233e381423888d68f37238c0bc88bd0aae0d641ad89bf01f6143426e8deb07b2117a295c52311bd12fe1df84bf137214ac4d644bf8a4614944d243cb8796237c1e5879b097d1e86293893520551e6e0a381ad121112fe1e587a111be1e6c1ad835f0a8a12fc41088350ac2149c3fe835b06be151425f8821106a15940d688028ae31bb42b848038e82224423d89128f370d6c1af8545097e) (ReplayFast.packedGroup 6 0x3b347b58f5b00620f441f480571eda3de41c8911f0b421fb47a7879f0466429479f494982fe1b74a19824d0e6125167f991e88e371b4c38d48498e9621220b0c161054124e6093831f22dd166e1fe909d0b3524d69408c949267148c2928cfe925f233467f492d8496097a495c0c30035072e2918b10839307240e588288e2b17dc96194970e29249e2918d14922f04b40b849098da604b494d426b816e18ec13548ff81023992471c5290a4a2c22010cc5b00422b9a465c07f063605ca462c65d0c96008a2b9c5732b1522f6126931e8b4b1bbc66d432d8b4a0cb2174d4df20720ba2118c5f5046122ee2c191c491232e2447b8c76865b0cb48bb4397987e309c2a3839690a31f0c3aa48298e9e1d52137c35504dd20462fb831d0e351ebe1178b1a8ebf1bbc66545ff8bfe02dc05a8ac48bff30dc0598b08892b15243af88f6879311eca53422f963215a456b4107802a1d1424a80e5002a17fc4088d23035e2e7429b854f0aa6122445d8859020e035c84188290cde0e3418b814519ba4cf45fe807f0bee1a7434c84790c5633dc1e491e8820f153c45d87af0eea4f043cc8889264e19bc46588bd267a2ff403f85f7020e08bc0f781b1204a2c740598c4a90231254471801501ca1d1444845ff892a00542ff87451a4517fe24a8d0b01ca00544718b9d102206c458e8533016a1a3423985ff18960344334863b1d5117fe2ff80d70496411cab7866f0eea1e1418b810f02ca062a408cb9d19164fe43c9878703622c7405a82ed1a2d1ffe38f907c865b21443ff410d865a0432002c32d000907ce19681f28ea30cb43a847ff865a1ffa3aac32d102115f6196857c8e970cb43a5474f865a1d3a24ac7550929213e2fa8718892b005424a884f035e231446394b5172122e604095108c832d645cd8b810cea547224ac0150e8a03944278015121206bc47f916b0c824ecc82c87870f1e21f49de8495079a22e49df8cda9213039442780151212245c0d788fe922f4fe4a8a879312663422484cc891c9631da47fcb9b1c962e22427c0150e8a2c6c00a884f11c6039454d88c710e223fc56283490c721cac2968b1091ff545456b88c70f5e3b0c0f7951515ae4ecc57a933d156201fc19085f7045d238e0d78014909f2c6c0728b090c6e06bc54d884f16120394562866901a250f2427d51515ae092cab78871262a0d140fc8ae68ff70204ad947d5869e0514094914a8f5b1c7c3324765810255ca3aac1b1002917fe80793c083d33f4c3b28fd4802b238c3a380150f5a07a40d680e50a4e51e4a7485ff0c820e563c383948c834f1ca6f8c368bff2c24562854708e204fa25ac4b51ff512862a39374802b1eb40f480e50e8e06b42a384a108ce11c423b8641002a17fc2939373121117fe293875511fd005629387d5002a52d463f40158696149c1aa87fb19ce4e04822801519961b9c2ff860b247250e483d47fb8cb20d541a585470a4e15844e98015106619bc3c3945b1b16074c054843322b6467a3eac54715ae41142b086e7106a1e0449346418c82151c9ba94b5187d19062a38ac506920e6c58844a18a8e149c2b188330f0e3fb4250890911fd128629385470ac620cc7f68787122e128456b8ffb1fee4e0409086c925c2319a250c2590a4e151c2b188350f0220cc7f6878710623f9c346835508c61cec33b86e7124e05dca6f8d8b21a23fec7fb93bd0156048c2d286b70c82213c3ea84a10ff5249e9c08af5056248e40a0806100f205bc0b9812106420b740e98ab0922f151c48b8ad726e2303248bc5270a8e158c4198787122e4dc48688c3e922f149c2a3856310623f9c1aa873b0dce118c33788331fda2b149c093310c222bd4584870b0e1a48e4245919f1f3a44347cd491388f611c4684490b8a8e158c4198787121a140c485490d996a3e5458d490b95ae3e5462d4909a1a23e546554903920611ec6244903981a140c62447ad81ca07a44818d231212322c0d68d2308f6151c3d68b1d0a52158c41987871f2a07e465b490988f60d5494b85291215240e07281e912062424485c1ad1639242648585470a52242465b936f1f29242e23894791a1524262a3937503f2312a481c1e90a8e06b458e890322a632da481c0e5191606b458e85290ab20d542a39381208a274c2b08cdd0dce19bc41b92390ef2069c9ae80611a1601e405a8471021d18c61968349106220cc7f38fed0c624c9a420c32d06920d5c293856308c620c44198fe71fda18c689986110e561adc2e785a50c6221023d6cb1d1a461eb462548ffa0562b9a47dce3d106523a6064901891c73484072802927ce32ca453c32129f110ee23d904a83d306cc07281e9087634840148b991966229c68f951511c5229e0148cb31732229c471cc87049655bc43892371a25229e0148cb317324fe43c98fed205614c4afe8d06887707a40d980e50876229c12588e911f655bc41888e291f7092c2a38b9b11c611ec4198fed11f60d140fc8b6691f74c544d38b8891d3092c5ce8d232ade11ec4188564914f2244293888d11c620c47f588ed114e238e29385470ac6233423d8d14914f151c41888331fd649ec7f693f906660ac46448c5b08f60d144d3931518ed22365ac8569173510ee0f481b301ca10ec12588e3114e55bc44648a78a8e07e445348e391ba092c5ce8d0b2ade20c4417443b83d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xadc398475f8cde4d7a333cc8518e60dacaea46418a4614945c345c58a4a282423790870bd1169636992810dde258a1cbc605067d0e5613c82810b6249ba1c8c48f09d50e062478380858319d416085e88317156c01881b2804303940838743031600846238031163202cc014902f196508be37393968317039401881070e8200840c58743045e14a42508c49120611ec28185650a8e20c441b88351fce1de43d887590f021d5c0868bab03f606cc1c8887a845f062c5628b1b045e151c23d8565106220dc7f3886f156207ec99e887b15360e469cb81a70dce55ac153418b831614a41c8935b05b21e1423d8fe72502336a1c8d381184d0b6629485c526b5062e58d847b031508be58d8ad7039717a4049c47b2169008601081f90496041c3a0874300621c7407281b321de0cfc0498cb31632049c18f822f0ffe0adc0e58bf900fe3bb49d68e5c845f32cc18f8b19024e1c0c66c86ef1e0e1ea408a9015026a341c01f80b51d65024e125871d067e0a0c04987ff0396563c1c8822f0aca20cc41b88350f0e1de43d887590f021d5c3ad890d021a2f2a117cae715620c7c7ad8f5900fe4e8427741cba72e4694ac4409381261e8c80a418b95ea42d494040938722238c049856510621e7c7f392811995024e9c08af48043041c3a08743006203940d990ef0042062c04981cb1966513458c41cb845e072a049d0150cc214ec233809312e508be294890a8043041c3a1803103661d0407283910c8200841178d1f1966321c58c8675024e0c7c7b08eed1d423d64a069548845f0e44471890a8043039401881070e861d04320802121de06cc38e82b1219a0934b1982d90dce08bc91c42d985620b547579055060e08be33381df25ea073a010c1070e8643bc3a0803101ca0b6480a86c90316008468f8cb3190e3364377896329b100860728031020e1d04117874321de0b640c580210729024e2ac83fd23d2427404940218b4a11ec0104395845e14a43818f65208a23b2010c5a50eb60082117c70315ea436c18c8f6483174054330871d00524fcc19f8dc5015209c41e48121039614a41ca818a83972c6c0e5822e85b3041c3a087430062039416c875f0722238c3d783970aca1e7e41888331fce1e1c4a3893485b300c4072810705b200443a1879f0792074c8d795de8f3f00c40db43c9a9ba4af417242d98e821d0c1e482d90ebf32cc6438cd91a0e2c641a18947055a0c7c143c6ef050e1e12320d5850722238c3d780b5072d0f263a1874100520b6647182d90f5d0e5e684850318ed0b6638184ed1d4a3e0405a875e85ab074c80682810e5e508a131c565211617a2018c1070e8200c20f2c013000e04ea018c1e5020e00c449181b101ca098c1c880c905aa00a446b42d588f6229c5fd4263820e07940188923015206c40d680e504c600a45fc8b99111a239490d807f29fd098e0838263280a06b40f280311246039416a82d90c82259c07281ad020e079413194050062248c16a82d90c82151c0548565106220dc7f58779021e425c03f8bd685b307e449642d58152230c1e4426381ca00c40838923035a1cbc2b281e51a8e0b9431580a904c60b544b281070e5e06c44ad41e5836206b407282d903ca11ec5cd83572766336c99e8c8901c2249c49b41e581ca041c0d6803103620b640f2892285b300a45cc888d267a239216acb67063e2482131c79f127a316c476892083cb02a42768565106e1de408781339de205ac7ad40318062064c0d881ad020e14fc07282d502661cbc45884ed24b225cc0f295611ef63a9479f965104c62eaa0f2c0290c82259c1cb413385aa00c40d8810705b204cc0f2894892cf15944b2d21b1061252627695611eb63dfc79f9651058e2f2a099c10700620b54a0282d9032606c4098813309da4c644a442d983f2244a16ac2d501ca041c0d681b1032600c439784ed203234fc16c853f12e625941cb88e485b305fc38e82d9067e4524128896692e7119c8d58390872f57cc1cb49678a7e1c1436e81ff047608f403185db054d0b560838031036206b416a891312b625960fd8965048208ec1e5804503d925968318039262e0c1a4adc4ed12b523964728cb292b71c0c7ad8f7f0e1a3e02489c17f0496247c08a873085ab06c42768107280a18ac0188193035a05fc38e80e5005204c4099894905aa0cfc12888ad03fa259c4ad89130b1e0224a83495b8aca20c441b895b0eb225924b3d0c72c120194a8349658e063e9c34f495b9fce3fac4948b9a92930394a118eab0b1e22b4aa595069163092cadd464197362d1c4588b32806306b408380e50c8200c2489c47b08ee33d2320c1b1032613b40d8888d1d4a190423d8101173634541ab8523126d19061fe85651ede20c441b84871fd61d640e68641206223dc3158c892aba31ba448c019022a4952018c031032606c40d680e5111a151c1c884ed1266157c48188311fd6224405b8ea48063064c0d881ad01ca00c401c962d09da541a476c31f18b5223668f8c872a2a2e623cfc54717364abc5ac43c997f62ccca8a8bba8063041c47a8193036206b407283c90276004c089803087930e4401494330a8e24cc446855f10623fac93d88ec8063041c47a8643036213b4072839104b2064c0d6894902765714a8391870062023a1c8c3c91226347a018d507075208647528f6f1e42) (q (ReplayFast.packedGroup 6 0x182c3a084cd099e34d404484c919ce44ec45ec7a325ce19b476c845f24121d742ca44c98702156c27881970c16133469a808b178a22f20cbc3810ab613c469381971a2e1316100815901120e8403b41978702156c0cb911d1a65065e69383810ab613c487784cd032e339c2ad838121de349c26684c5099213c445ac8b50e8d34d6b0b8242916b24ac22f88b517c2176c1f84197899a13142648d890ab613c40d681971a6a0fac0449051067e09c4a7a845e9a6b017445a83f10c062f8422f4d27870236242ad84f121de38ec1ea80890116349c6fb81b31a6a34de2aa892b08be425427386fd17c134d6267815116ea41ec8e088ed17da09f42de86629a4f0e042ad84f11c760f546938d338aaa117c84a912b09cd349e1c0855b09e238ec0458d27117b22f45fe4d279c762f160448d328703156c5e283810cb253bc6938d2f818203245fe4d278cb20a0421986ad24a10e061c08bc50ab6349c68b820102b20c3437e8d349a4f0e045e287411a4e00dc697931d011e01a497e4d2f9a4e00dc032808f0c1623441cc94fb108a0fb2693cd2f0c1653146934d358eba0c1c323c2b908c10e068538e3b178a191c044808b07022c74199860502a20c2c18386fb0dfa08cc1ee8280963b09e413e87ff108a2c721c0c647263a38ec323808b01122f142ad8d33070206ca699c1ad209e0664495c3991101191e71d8bc50ab634cc6fb81b31a6a24ac04782010eba0c1c18680d30666191c13e492b807224aa69ace3b00ca46b4047892b92560662699cbc50e8234be6828cbf1edd34aead68baf09b9029e5fe81b3049a029c2ab900d0a3656b48ac4d2787de0fd40218d238c120e2a68bcdf703661e8c0c98d1582a22662689c4e30e8e507c80a4d0983aa31bc87e828098cf414c52d4c279b62296a5e2c55b0aaa33741cc83a51a1226f48bc8c2718ce45fc8218bc512d647545ef4cdd8aaa117c22e9159080633724acc6fb12b12f165e2828094b7090452d823a9a1325f47b74d07848208ec2db91d499ef18141344cf5a0562e5a673c5550d5a117420294ca99bb178c34549839306138a66cc4a50c0a2eba5d3d045174d32fe2388477270232fa50cd019143209ea111cf5b1ef2088c7a744ab89563dfa662c3a30bb654d265ac519173132ae8c98db2992b155c07d903317fa13340a7840508ba27bc24b4c8ba4623962067c07f019d31de0368063048131be0ea823c861f3cf41878f08872f03a40a782bd072d319e6fb81b298a70e64356884507e5312e28c8bae988f2f5c1ab89be987f069c0d94bdd9fe2493a555caab17ba0ba45f3443586660934b194091849610d404891cb03aa285400d4c3789fe06ca3d2c1830f49309e71d80c701822ff63ec81b297f749c41404bf983a6508c8064bf78b220af4a3846518aae06ac0aa865104822f7e11e8bc583aa023a328c557042e194426e420fa0864cb4969820f266a53425d3c56510623fac5d38549212e314c63288ef18d92e9e5d38b5691ff23fc5e28be711de2f7a5f8cef11eb6059c7904bed849e006c2038ba8816316f413e80b10cc52f869cc868a97b7162c2cc4bd7964e140c59b4bd1a1d201ac1d284e297975714b16813a8b7b09f42de82788eef42743bb4ab182762ac4a524bbb8ffe19325dcd1290d1619344ec4b59975e15548818b590b1a0cfa5d7c5172b220cfa5d5c51b2a6e16325d4c01b0f46029a20bc6b9082e08425d3cb5f11de2d3a5ccc4a32b2251c40114b8188f611c463d4b7582a2181404c4b67818658b471d4b59ab22137427083a520a12d1e2a3856310623fac47b85031729254623d847117d920f62818bce8ebb181cad1455f8a522542166c12d0abe0b343ae883c966707948274b1d8d5e4dac1ee459d8b3a233257cc2ef0b1d2ac60ac815112412a6e2aa84610b2a0e8c22d4a838732018424791b107012a061cc949e94ff2e342b48b5494ef177c2714a6f8b2a2152534c47b08e22c32531c53b0e0912ae77884ab1ed5296e2db860c949b092c398445b87fa122c22d4a3d8c0e1aca516d2371609286602090d89427128c230498f818e53bc4c74381891e0e642aa8381038203c47be4a119fd63f9c9e0948d264d283636989e4940b29ec2818a3a93df161c49042ef83060bba490c9210182006a026c04d13da049c52549d9849e09f24dec9bd2821272e3588e58939309f414080450c09270e035904e937f152469b49bd8a7a03241fe84309373231480c464b8c961604a0249b382b2054400d41e184fa0a0412681e103be008c0e086050fb2128c9a849ad902e24224d3c58b05792696022819893431414914465f8afe17741c583f28c9b197c32680229243248400d499d919a29ea4c5c5270a4629f2069c6fd0df6034a21ac24b04f110c62188d53086922a615886fd115117be37e85ee920f241c2b249898d9a12c24c1c4a310fd25d6000951292e71abc13e496787ce0f64025495b9f7a171c4ba8fb4929305540e08605014d24f62c384a5211e084249ac505094a132a496d07900720fca495c0c323761a8c45380951c75249e2528ed90a56147c273844d0b31248630291ca921b092ca73490b8186240e01c892291db04ec00d80bd1245239646294048d8f128c36348d788be22c688e879a914f030c0ea8280911b143410847afa63e006a3d1c0bd1255195e32b90188f3f) (ReplayFast.packedGroup 6 0x333a490c063011e075401b828112d62484a7b8a9ba0864e32490cd0918de0e8c811938c8c8f191c37d86fd08c1191e9c6830b0746191a416c4cd12424e320f2c0a70ab620b40f24919ab8a319c874909b0b164034adf482da1de22f432c8bd329de20b45ef89d1035a24643058c77271633dc04b899893a357f40d9491989e222f432c8bd321de20b45ef94ef12322742416c8bd105a13c4305944324160902416c843117a1964a778bd3123243bc41689d1835a256607b89ef129e2a6c47e8097240d22f645e89d1115225624e8c95921de13c4558962d13a206ca558c58d02ae1d1c29d866129de24f24acc4c9117b34bc0d944c9899213c455841e583ca029c2ad90ef117a24643058c7704860904000895917be080c62987ff067e0f7415b826892b3079445e860b0486211412080a718ee588a45ec55b21de07940538959115258b4ae281b317a2344c6c48747117a34ac3018c530ffe4334325959c9a5731dc9c588ec917b0f2c45e4d1387321ae427187470a2e190cae183f31d260c1c304864b11a92f46ae2962d00d6531c874900d173323b43a348a9a1de055c0d68557073203dc59984d9094a266410884e7012e362437d938b12be22a2599c1570016075412186030c12314c1348b1d8ffe23143a349598ab643bc0f280a71086349c4ac81b30cbe074c11d806d174d197e32f8d8907321554ae28bcb142643a40368c770476180c304827117320cfc537cff109cd284e49187468cbf0e6435c84e31aae197c1208b33047525660f280a70993210c0d685571a4e0e6426c80f7094a2e9c10884e703a6075c6ab912b012e090499783e51fc22352052c555099a1324036806b18ee341c0528a5a8993133463390f90bce341a0f2c58d014e156c87784f1163a24640f2895917be284c5e881b30aaa253c2648515094629bc49a4bd192322f7c509874117a1309e629827c9427075412184c90c02284a5efc06b034e426caa380990d5609020f2cb1d0e82156c27890ef0b1a029c42181e5105a2f460d68541127920b648c95c5129e0d6c5cc8baf0c0231dc84d435b8aaa13841ad8ff110592c762ad84f1014e25f424b8ab1163a2f144e881b321b21d1c16a80971332161a4e8c4f1156206b4ae2874717a20b544e84bd1a1d22f4403686fd14b52f160ea962d048608ec0d685e10c1a257c5b3c097108d2c76877858d187e01ac0d38b6701fa2dd40518c271a0e54d2558c4cd1086138c490cd570482177452d44c98aaa084427083a30df61182249c1591a2d09265af9333169d079600381d50486592c11d4197800e075463382430bc208ea053c55b032e13240538df703ca06cc1e894110492124c3a3424987aa34ac32c94af0491079626486ad03c90f4633094ef202a37dc1ea81b328220b54325828126f62ac40eb8bde83cb13242ad83d509e2541a053c4c9032e156c58e81e509260f9c1e8808901160f540538921035a5044098904f1a25079658e84c9032e156c1ea84f11a56196435894ef295e2f1404780a703ca5042695cd2b186e34be47a87469a57428c28894ee963b13243568b1c9a4f001c0ea8ba6963b13240cb848b0992156c26685552a7a341c89585e718ce01c49c648a795ba40ac56644c9832e156c2648df721de06cc69388a707ce02240458d171a561abc58e8281066618141198151060d34ae3a3892305aa43ac49a8416914f13c48a186af0d52229c04790a300d2143420b4d279bee06cc877895917521abc358891917a6229c120820304022dd468b897318a70ccc127830b17bf1bec0114ba99bee06cc877855507322ea46c483e5048609049c581d503ae080c1008b751a2e24d427387470df6192c0114ba9873237dc0d990ef1752180c30487470e3a2f7c12790cd0c952f7e345802301be1bec8ac4ba998a6090a4acd1430e821ac448c894f0cda090410184610ca3128c4ac44c9832e156c5d484c907ce13c2264c19709921ac45d486a9091e2f142aa850d0ca2514426f4bc587a201a48218bde975313240cb86a90d62156c12090432af61db62aa84650a1a456410b84de8993156c8778197092e0e642648d8907ce0f941218241271607543a38397186e192c9f4935f2ada507c36188d928090e5e03890530b164dec2f383971aca414446c87348993156c0cb84970732155487783810eda0fa4044808b0e8e1c74264913b112a2ea4a189051094a1cc426e827129f52ea60a786051a55132605382d509911db62ad8197092e0e041cc855521de541c89d87470e3a2ea40d9864307e6180c30488950c962e6401184dd0d76085c3b69404975305545d3827103a634aa5d3c2430476180c8294b338c12074c5cc44c9835a2ccc49143818732138c35c912b0a19065e2ad83810992065a45ec1d7048522560e983c8899b410c61344c98d5a13c21eac0c71a5d089e7f687871b164ae20cbc3810ab613c40cb860b044e13241ea8d350112345c26686fb0dfa0f7414081d708c11336186830b046654aa1eac3a107aa345c71d44c99bee06cc266815902a234d468b808b0c0a403448f94471751089e1c0855b09e2065c3058741099230dc0d68895044e064c5d38d35011222f25d3c3d52989089e2ad84f11c760f54044808b044e1b8c126900c844f24d411348959a0a1b9c44a8ba708e24e048228c6289930e042ad84f1032e))) (q (ReplayFast.packedGroup 6 0x1a8e0848087090e123c1cc8467014e1a8c1ed856510623fac7f38bd72352522499386e702821d7a351c109010e121c2478467014e06b46fb86a30152159422a88330f0e1a9c35782ed0a062a92357d38117a91a9e55a82ed17e91a8e07481411bee06b40848087090e119c05386430d02077c14082791336508a340c565106a1e042ca813d02e119f628691028c8703a40a787d9080a252210ed23120d2520c10e46178b6244da1cfc39f0bba138a2bdc5dd230a200c3074521a30e46bc1724421a3ca53ac15889d487b714942908b2e867b16d485840f1873247d421040878212029c2ad80f1067a021c0319181235e15b419d8278810f021c3a0833d01e204241cc8555014e1ab422f90950cde1a8c1ed80e909ce3414373857b08e2274c822835716a915ee1908f58810f0cf40788109014e156c04387470e3a15b603190ef230217bc8d7822707d609e410d83330ad9021e2ad80a7021203c419e808708e211ec1cc86ad17020c84764810101c23a845c681ad19cd021e2bd87470e3a018c8d785ef07d6021a2bdc39923ea33741f58087235e0194210cd371a650cf607880a7067a018c8c386170e8246048d7828104f21964a6e857b0841185e07880a7067a018c8c38109084211ec4a88bbf0ffa50443378ab50a521f722f7c063073243bc1139181235e2a04271842505011086078833d01ae01e4483433d81e204241cc8555014e117c84a866f067a1d043518fe907b6139c2a386e70ef50f6e8e1922123c90cf60848399212a117c8fa892b0d5a03c403c8555014e156c4a88565106a1e045f087470bc6139c0a091e5130205bc01d890b079204f2113c1a70c2d08761f88beb043d03c6aa0821d02120e642aa80a70ab603c43a0894f044e11c419e86590ffa2f4c33e86a50d020fc43798beb09460a048778420844f156c4a78741044e06b40d38b6681e3087408480a70ab61d1c1ed895101e10f6e38e855507fa23d46e2853b018e0bbc2c381b281e3155438e80f111fe035c1cc855b21de06cc30b864310560fc43b683cb061a1bf430740f1873215540c080f701e206b40d383db108e025c4af860f216217748d0953687b70fc44238097008e226c422880e843b04241cc8555014e156c22e845f1c76146c2f783db0d4a08722f7c1090732155422e84051c761ab4053855b043a1d044a7950d07e2010c3ec82270af711c419ecbef178e23bc5f4421d873242548fa86ad0aaa22d2084c0a7043a025406b858d0ab6155419e8467087e04243a08615092e23d46e2853b013a031c1778587003601b472c88a48213087419e844508ce029c04a855b0e8e253c357848b0212551c113806d139504262ad87470d621abc23380d7035a069c9c6952513962aac0408109015225cc140833317d60c1c2ca86a6867b0cf43a0857b12fa19846e290150a7647a4063883e8af7029c10e85ef067a1d042bd48a5947a311a3b6cbd7092a26fc1a88bb28af702542aa88ff1e9a15ea30bd62d1086531c03590cd2a8e43a496345ef867a029c10e80950e82156c0d3876d0af7156c2b288311fce15ec04084f11d1515ee5f285e917690cf62f7855b014e087404a87470af611dc23880d70ab62744452833d16f915ee2ad894f035a069c2bd8659131e161c04b84f112b2266499782bb0c2e23f22bdc47708e22bf42bd8c9c8bdf156c053821d012a1d1c4a785550bde089c7a688ffa462401403690f88edb3d349189525271917be0d3855b09e23cc21c2c5830c2d08b66fb94cf0fb1087605380950439089e2a38fe904590876053855b0bde1d044a7821d08ce1aa42458227139648c41c2876c844f3fa41138547045b158c4198fed045a4ccc5e08495167108b65d884951651089e0d680e91bee2aac0a08565106a1e042ca883a843b156c2f7894f0e8216340538e3b015208b42388477044e0f6c352950d0bbe48aca3692310c26229464e85b30d9e08721edc5551a5a396410f9231041e4254249899509cd089e1ed8fe9176a2f9c4de946d06aa089c2a3866f23ed08b62f780a71eb223fc7a6822d246254347b848ff8ab617bc4a78741014e156c27888fe8bdf156c3a385ef22860f546e245ef814e18542aa85ef12a928f62948521151525562ad864789e23dba2f7c97d12aa322c372422d845a398a2cac319063e2f0a1add0e320a60aa62f3935e852f075414b41e5975e0d6a053c0a703ca018c2ad90ef0c8e58b4a8f95c50366430caa390e90aaa0e642de900d04f208cc15488d9147a1ffc476874707ba16542f74a3d90862ebc53746478ab6029c0f281ad034e2f4454d864709b3022c3a085570732136424784a509ce589c37386fb0dfa11841ee8a3d0cde151c3bdd37f0e6d04262b2877b0211191e031808f03aa00dc14086530c8d2a6e5e88741014e069c0d6855b03ca018c54d808b0aae0e6426c84a509ce589c37385472ba24114191835118ca0e6c6364a9b811e075401b82810d5631bca7d8a9a97a3029c0d381ad0ab643bc0f2806317a22f7c695ccf7011d344e37e830c99ef2f7c2ab839909b2129415b8999082e139ca3883071b120f9c8b1874727d2025c8cf843505a92f7e0ea803704f20a0419983070e8e080c32e8c5297a307942ad80a70aae069c490808b035a01e406b839909b2129420b84e707ce44ac8cf8455120e2ac623d84712702) (q (ReplayFast.packedGroup 6 0x58b4a9b805311da06ca061c087042e430c03190e9201a1a04aa3896b009e1554ae2855b092e0e0406185418b160af446c438181fa028c340804f2a8e57141d1854117ee198a052c23b03a60e04052454180021554aa3804f118a1cccada4381842e021c2ad8380899327ec2e28a0087035724b1690ef0cbe06ca061d54721e643e2052c217010e156c24b80a4810f085c2ad80870186410c9048233046e53dc033923d0afe0e040458375072f155422f8d6501be4d7c1f3851b0d690e06033855b011e00dc01c81b312462fea061c0870186085c2ad8089011643bc0d9838107ce0fa411e800103a6336488186b90e024a2c19f827114250e061cc85a3073202244958cdd01e20fac82790510ec608f21adc3cb0c19030e2ad8497010e085c06194511a65030e2ad8087042e0e941d181b3011e030c6844205a90e179c1cc8555290e24ac84a8be0810f13241cc8555042e156c69380870a82119c87781b31b4e0e5c1c0835b07ca004c1028243271604ec0eb8cb50e8e139c5ee8922872f349c1cc8071174e1d1c0e983968a830e642aa9487125647d484a8540810f132469382170ab608ec120800103ae074c3018cb50de60f9487781b3010e0e0488190eb25161d8e92781988de708ec0e981d7099209043018cb507321554a43892b0c8747d45f046179ec605ac77b44c98ab6125c2aa84c9208647d4440909508be15069cc93e88993341c37942178ab6060410b84c902ae06b42a0861700c634aa30bc4c902ae085c2ad88a909e2125c4be8f308a8313240ab82170302156c0038bdf1666125c4be8bc48993085c2ab8181008e156c0d681a72262185c86c84c90c8609f413c85bd201a2ebc00088d90a821ccc29586e7208a18869c08a368a83198c2c88621057a1504177464380c6023c1998605094a4cbc1cc84e7082e025c6ab83eb28bd13262ad84c9042d185e30b808b1241185e693882c842f156c10b8557035a37dc30b8bfd0356053c0c087470e62190c20280df225206dc44a82bc8c2f0a5c30b42178aae06ac0aa814f1bee156c12782170c09185e6938196842f075410b8c6f047600dc14086170ed5085e10b904320a64fa43b185e104851dae0ea8c6f04761a5c045849717b618323b1c45f0a1a13741f391428ebf3b340818e648e0302241f3904f082d1bce24b84cd08bd1b0e29493808d5f0e6482a86a307ce138a353c39f0c1d1a8e2aa905524622cb234bc61f0bb61a843454681a13643a413c453589c6137488589348a3315542288af88a17081c29a804f067d10be85d8207085d0f6e1048d1283c7092c50c40918496411c1ea81ab02aa024410a4047808e092c2ad82cd195640cc0f18155029e564c4f742cd83f243bc0d984bb059a0e6428583db0e8d142e1cc85550496123c34295fb2a6e411c8128bab0a2a03e419f853520a21464361852a87b7092c38e87310a7e244c49180c307b615541258baf0a3e142c07c84510b1e1a04812450b8aaa411c85d86892b7a45d427342cd897607e4125858d067e142c3a38685208e409407c853509e20b32340ca150a3114d615c82090ed5142e0fc850a8a334144ab684e68a17092c2c6833f122613c449180c3059a0f6e15b858f0f460c3e10390ba859b15545ac8baf0d864a2c38083a309bd078e02381f90ab643bc2aa824b035a53a465580fb232640cc8248747175e053c337871d0e6256b4155925d057a160c0f1910308aa142c558856510661e1c18783e707ca090c0e281d50c8602a41ed938105da2b7c2a389d3063e0c8c16644bf8632245a1edc45527022bcc3ad8c92861f025c1cc83a90432155412c892b08ba1cd41fc84050c561f640ea808b0096090c05485f108aa025c2b28833106e20043ac841b0d2e340c5868129061d078e0239033029e464c0fc824b0ab643bca7487470e620af42c18155209232ac0d6849712fa47547b78c9503aa0a5c12141098da62e5a053c55509c6137c44683010bd61464aa24087873214146b2912b2205011e0438047014e035c23383da814f021c0848047014e0f9caa040a7814e042404380470ab6123c3a390ef0a6a06cc0f1853f0e3a0e6425f821109c6223425186fd084a3e84a028c5324d512fe2ad81b30926056425f4595892605644d28b74897f3b3ca8341e38a7e1c742478555041e078ca758e5907ca12fc1e590b10d6914d60748df702aa083c0ef8e5907ca01fc1908e7487b701fc48341e3891e083c1c083e707ca39620efc3e9235e086a023c0870d4610fc0848487091e0e642aa8467014e011c1ed8565106237045eb4047810e04241cc86a308ce029c07b81ad034e159441a8781008e01e41f39181230e46bc27182792a4a0ccca6e8307027a16540ba4047810e119c05381090d46069c0d6855b21de035c3538467091e121c22a856510623f9c2ad87471b4e03dc21f83990aaa011c0ef8587094a0bbc27387330dce549413e8333060e4a048228bb283bf123c23385650ab61d1c41988171b4e121c22a83990aaa1abc4b381e303be1a0437984990ebe14d441e8bb08ebf2abc3ad8bc88de7147c27387330dfa309a357c00b012e50cc4e48763039d1a064b381df0b2a04f477640478732084427185050946549449e8047060e1bf419983f3918a09f2023c7010afe17741f98049008e142ca6e86810b2a2632353c0a926d9) (ReplayFast.packedGroup 6 0x20c47f380fd0ab6283c50b8a1f208a081436686e71efe19bc10b40538aae06040cb80fd00121d0402381ad1072014c355895f17a6067caff87cb27e61b6c3099471067e128c12681ab07a6139c0e0814f04b607820d5cbd303020cfc12694710aae23f427081e104b607020cfc00901fa065c2ab819f00c1014e00480611d3e155c0d580530435067e33f8520832f011c00487411316156c3368547218215840cb88310dce3f9c0cf82050cde3dfc6ea821789e2155488e848f21f22eaca9b94872bf601ac106c5150a55067e0048741008e430433681ad009a025c77b40fd81fa00243a0855b036608340cf86ab295e064c9e9419f83a606cc9c5823d00ce1a040cf95ff247a0ac468b82dd201a093436e419f83a64e2c0cf823d00ce22b405e8bf8841b156c02380090e8219b4860820d0c16084e2788f7e841b011c0048741131603f42a3856110623f9c102866f2182065c373866d0ab607ac2788555223a123c87c8c7708bd08164e9932706aa27ea0f5cfa71fb5065e8228597148503f600487410ab603f4278911d0c16123c0cb85570302011c0d681df00c2019c04581eb241253dc82994872a4e57ec2bf95ff1086249c2c341eb8012055c26c41df8cda013404b90c11ded065e1d48047097208644c581ad047a074c336804d012e43049c08eeb0f563c3a07ec741008e06b407e81d300c2065c03382371506023c0cfc03929ba3b420cbc0470e8206b407e8061032e1d74355860108c2128ca5793d3006e035420b4197835a08f40e980fd8cda013404b90c11e2d03c60438357032d030e33a89d2814f4e04061846f14ad01c6960825480a737dca9f822c8013093c2ad90ef00a60e643a380f100e2019c8fd8213011a46042f380091b8a0e5c43486af01f901c607881ef0ab61d1c38e824f0732155410b804721de014c03880a701ae089c802806d20d2549410e94830ffa084c10f84e708ce50242bf8499140a15940f588332c5a1e1c40b81ad009a12c45068f8d14a20b0451a40a7841e1c741cc90ef040a37dc1f281b3043e067c0538007041a077c180916311b2314c2e0940483bf4d7c91c8fa103d5029e8fd82a9042501c6107850720d2246c03880a681e3156c3a3871d042e093c8778053052e077c90c83eb0ada03c20efc0530ab643bc12782170e8e0a5c38e822300c6077c2f7422380a6156c877824f042e1d1c14b839919ba0fa411142978e3a0e642aa8e591db60a5c1f2953508be57ec28a82270af614aa14bce59073250b42db860f073e1774113867c81e303c410dd2250435085e0238053042d093e023855b00a6185404a84f10a0e085e50b8523143a283c0f2c6750fb9067e918820f02fe1654a1c85e71ac9065e4df808681874e0452f40b193f64ecc51b40879412140c4fd40538ab6014c04380b1018622f403181970a22551a0cbc8bd21de06b40d38cf6818702c404380530ab622f403181972b8a430c87481b3201a030a0cbc8bd1086022c2ab87fd0b0e0e6489593ee8163021c029855b0162065cb1691a71179065e0d388bd00c62f7c04740c3923e5042058c0870162156c42189208163163404380530ab613340cb80b100da355c63383750bc224649c58557034e336427340b18476296c3a381d326f64052043c0530d5a014c2ad808707a21d1a043c0872086014c2ad92b70bce0f545dc40a395124ca450540878aaa014c2ad80a3010e00ec0e980b1074654f42f190a309ce141425283d5099630da058c55b00a6028c043803b07fa0f540478bb92695021e2aa823d010e491480a8746814715541208a5b010f0e8c2ed953c80a7156c10b8053010e028c058820300da4204aa38681009e2c72058d5c52c5a02c403190c321d240345cc81b281630e0411d824103ae074c30180230e8e030c32593fe8147085c04380530ab6125c4be858d014601b48408681009e026486682331796211a051c08700a6085c2ad80a300c6430c14b90e90b7a1bf40618746814725f410b808701ae014c023823b0482075c811830d0a8e0504a04819f0991021e029855b010e028c045808921de345c0588203046609e4140833b16ea079462940b18112345c0458381060a075c1cc80b10dfa0c248e082b70f5d02c62aa83810186008c12780b0860b08f414083950c06231214bd1c1061a0a5c85140a3810e014c2ad80a30406080411983f322fe0c145fd43f3a2fe0a040f2c65d0e8d028e2ad8497010e014c05181d700760e042cc81e50dfa10da1c0c6fb2b1907962ad80870aaa125c345861f0c4a093c13e845d074a45fa051c497047a028c37e9023248a0e02051d1c1061a124c13c408780a6156c04380a303c90c1613c82810666314c39788c5060a1b1a051c203014507962ad849700a6021c10181e5248a18341c0c5b11f421d1c8dd873483cb16342ad8053010e080410182170486075c0ea804f16ea314c3ff833f00460adc5f681b2814b27f47c689dc810f014c2ad823b0482075c0ea80a5010d030e06186fb004623144ec40c3ab1a47041f940a58482180c051cba9073215544959487212a190a043c55b20460c248e0830d056e124c0ac87ae80a7085c04395c500a601b4840954721d21a04829804f201a1502029c217010e57142ad80a500c6430c8748681009e403400080c32b92014c1f381e480a703f405195472b8a)))) (q (q (ReplayFast.packedGroup 6 0x41146118c170dce48e40ab81b2849f0dd44f585470ac220cc3c3824e841b0024182854704de08341ae84a1270241142b08af10dce20cc0ab8fed24724ccc571435d89422a5a106c49508ce0832137cac1270209bc82c904518462d0c31a8c16860b27ac2a391e320b215841ae8a4885671fc43aa424f88b229b2106c52706aa156c182405798ae4644569404b849e015c238804b0a4a083452182b3260a278c7f68373035a27ea106c24f00ae11c42348467009614941b88a6b073215541aa89d3208a07849c0866f0dce282c1068a60849f015c238846908ce14940048a21144e0d542aa83990012274c82281e1270219bc37389f9144a08365d594872a6e57ec0c08157041908164778b6a80af012c02b8205082e10dc05b824f192218ec64885250ab615949b688331376035c400866f08360fe406f424f8a4a093a21bc417040a012c94a8a42882f081402b80090096304460986370aca20cc7f690ab0d9a302a102c04b00ae0812202c8490bf90d7e0d6957c840b002429285470a06158c4198fed040a125411a835f26624dc40d68b2286bf314417481ad1591081654493051461015e025800900ae08142a385250ac620c44198fed06be4dc441b87f9027e2b740d68b5f01e20e341cc866686bf3f9c9408c13052e301c9998c05056249ec0d68b3a852f2ae41748c12840b0a5c521411185da3112071c56510661e1c21b4067944a04fc530405780ae012c20b4057880a002402585250aca20c44198837106a3f9c7f687790ff21e0402b84950a8e0d54822839101c6019c16b40e3a66202dc3fd8b8480cf1b9c5a68b4126662cf491c8141168a020441d836b0e1e0f0a02bc56510663fb440b88311fce3fac004804b0a4a151c82282050dce1bbc2e7867700ce0d7c09f8a0b116e58ec9e086e90282015c0a18a7d01c648e40888a5286bf28cc4fc93332c760d7c51144058096101420bc1ad0012105c2b288370ef220cc3c38525208a1b9c249845f26b64cc49c08afa8927055c6fb923901ae4f842498acb113a3082249cfed0f0e537c9998aba88bf149421082e9270230b2210c22b1579105e2b288330f0e00242928547208a1b9c115841702ae48e42108437a48604fc4fa442193c21d6c5114417944a298415989e6880b14941aa84630cde149482286e723ce05fc2ad821685af08ac59f406780ce4c14512423597464c145a54227873203c210ec65327e1012e3a0804b12fa156c24b864681b758f4108404b8e82149400485470096119c237847114820d542b081e1106628243c381ad0995012e02585250732151c2b1883101e2021c00480db043a2d72078cfe71fd615546e0948901e244ca10ec5250a8e158c2aa817b09262cea0bdc5470ac620c47f585551b8246a4a4480f18a2a270206dc5250a8e158c41b877900120e642aa855b06aa140c82284630dce173c337867701e212545a58911016e1ba44a68227021601ec03e863d01ae036c2be80df0ea20fe40bd8b47093e202a078c5470ac620c47f580f1010e035c4a99488809714942a3856310661e1c00483990aaa06b40258417043a108421b863b08bd012e00481ad01a214942a38563106620043c383990e3a156c1aa8503208a118c373866f0992132c81a84cd07ce0f6411a81810e3a37dc07480df1aca053c0aa83f90806101400d841b04ae18ac19f87350f52497416b804a899b0e6488184e3034e1432265c9f3248628c2264c18107321554a4395372bf614540d3852a892718ec05b845f88be26ea230c63b016e271a22fc66f044d10de55c82ed1815087610e89e28843108405a80b7157110866c389e2882f290456d93751821101e369899687e708cc4cf42ff85fe56f21eac00900410f4603191808743092c78d439fa42e26121cbc5550d690e5618c86f086eb002451443738a9242b21b8c3490c7e0dea0fac35703e90c164e989372c2a411433780d702821b9c46b41f5873215547f58fe70346068406b8141290e425433781f509cd078649b89d301ae0782166c31f0e350b0629285231a050aa61b584b2822312cc1b98371105100160888004852f288494a8a38849f04fc982863f09f649d2116c081120d08ae2a3822a844f20cc9b08836844729cc33a8a38843b490c510421b880e18a20f6c19723ad06ae36e8922833f07b402280411245065e01b89028263155494f40fd847a488c12040a78496142a048c6ef13cd002604880090ab653a416640a5814a280a048c00903f200242ad82cd008e1554004855b035a03ec8c99049012244c433780a70aca1d844198a4514b2554c4f340719fda01c2069ca43266628d2058c9fd2666282a033ca0b27662982029c5df09b9002602981970012156c87781b300ce1aac4af8bd301620ac44ea80d302a204c44cc40b180121ac4029819701fa011c3a0898b0162411403086e7012a0faca9188d081a70ac486694710c0a056406940678ab6014c0d9819701fa00243a0819f03561084a9180950aaa0e64247892b212a3b3c27380671d261efa0cfc55b00a6011c00487411316151c2b088311fce03f40cf84f10356548c90c820503c319bca4341ab832e018400440d381a648e20cfc55b21de067c02981b3032e03f402380090e82262c2838095084214841d0806709c63a4c37390450161067e02380090e82262c02985470ac2) (q (ReplayFast.packedGroup 6 0x104e5868a7326ea30ea0f0c009019e012c09c854723ce05fc0f08b8d168628044e2847b171e159438e853f09b220c45978fe725022dc40fd887b070210fc7b784d5099e449c228933e83c3033c287841308ce11ec4be940903c1104e06784128a1f104c233897d05820782209c55b0aca20c42878492849f027c81b80ba83bb2d0c22c8b86819f093c0d681dd019e04e49a9856d0a46104a2b6c467027215b40f08cbe83bb1d04682854703ba1582127c0cf009604e43a0963123ce093c8c991db197d07861ab81e08adb4e045b844db93d646445244421952e46445b144138c824ecc664426f84de2b020ecc3490c89033e0ec81ad0e8258c42a381d90012012c09c824f019e08ae209937104562bc2209c22b1845033e2a396310ac620c47f388331bee055c06b887b046a4dc40678aac846b3fb461e8ac126660b2460b41d98a8e04e43a0804b0aca20c47f581d90a4e581c84b921b19a1076609c87410a8e15944188feb00121a34025828303ba076484b823483bb20c409c80090e82012c90d81dc846b33444bf8841184507765c7841306e507661158b708273002409c804b03b20774233846f08e225f42a380fb232606b4a438a5f099619bc1a8940a83bb07740d6813883bb07640ee82350272012c05b85250ab6151c4179371106220cc41b8fe710021de43ac92e30ada151c55a822b0afa25e211ac1dd09b6076400480d10e3a012c09c8525105e20c441b88351fce1de43d887590f021d5c11a857b0a8e0a0c0868421154615f60ab887a8af720bc41b877910661e1c05a8f99021e05ac750423595921d6c1158c1f0a4230aa0eec4db03b204e4292804b03ba04e402580090a4a151c2b18831106620dc7f387870eb2132c921863b046a4b0c0ab887b13bd077638e80090a8e158c4198787086e0774290c1811bee055c86682991d25136e02e81d983b211c409c85250096464c8ed8a5488cb155c07d83a308c9117e18c8341055a04b4a3941d9827206b43a081d8846b08ac4f341d983b208d221bc9e12322288a11ac0090a8e14942b188330f0e08d409f924304562bea11ac45f0a4a07761158a2483b304e48c9804a82f707141214139886e136c23888370eb21de44198801027214942ad81dd0af607740258009027220dc3bc87b10eb220d43c0875702f6136c8f3817f0a8e11c44188fe70a4a0a0c2ad82d70a2607ec43d83811b4e05443a3853f03b107760258009027220cc41b877902f6136c8f3817f0a8e11c47f688311fce149411a8b4b0e3a14fc9c092e316f2077459b4513821a2c9226dc17b106e1d644198fed0f0e20c47f38139001214940258a090a8e58e44fc957d08de05fca17863b25861c7429f89f703bb07ec43d838102a2076621f84d50b1e065c11d81dd03b2067a26ac1fb2b363c6c28984db238110fe2aa8521087e112c28f84d5267d14860fd8f1b0a4247022bdc0b70adb18ec20d810b0a831a6c1fc80d70cde037a26dc6fd03f63c6c15392530ed246340ac84cf09b616ec1f680fc8a4307ec2aa82a724a610f484844d9906a1d5c41b8759258617dc190862b09b1144ea028ecb037a008c1e593128a2319bc9ab44939fce44cc37393270cde3fac9e080d729120504249450f844e125a0bdc139106205ec2a4846703ea25f20bdc8310a4a3fac7f3855b02f50cee4668a02827310dc19d88331fda002409c84710e8255f209cd1e700960cec41a87570f0220dc3bc88331fda20c47f3874100121494abe854702724e0426e41398a8e142c158850510f607ec1bc813902a20564373801b0fca0944a01450585621414971807f168a2d3419094e325fd142e2a385250a1604fc9718b6d16720c7c0fd887b028205cc41d8079292a2e12285cb4d20562cf2282cb39027e2c9219dc7410676479a27dd18728b90cee02588311fd63f9c2ad9489278224a4899956f0282035c14d86e706660cec128921b0aaa03c41d2903d223a1e6c28789a10d620bbc00d8139104e19b40f544e193ce02dc55e44378a8e10da26ecb3f027e2dea26cc90f280913364898922899300040534493916203c2234d38116e510de2928560882f55bc71f4375a4ee40aa1b8c6cf26a906962aa83992a6e521cafd81a4841b15541cc820d290d069628a80d7034a14aa1aed24301721eea10bcb3725c62d2a106c29d1fc24f92025c20d18ea012c1068a39042e2e040048c090ab6151c2b1937110622b4c0d68feb1fce29fc0bdd3c1291244cc99380d702821b9c33780df02f6098e88e850e842f151c346804b001208346048a3912ae4dd42b08ad3035a2d54318874118f908361068217281211540d686412a2a0b02111c529226229a41318b0c842f083422a81ad041a5024320804b0012083422a8223048e05fc1aa852309e6156c9fc80e11fd61e64951851310622224373866f0aca11dc67282170721088e2918c34841b0d74106804b06aa274c11183cf035a29fa1aec04b001208341aa85470ac2274c41982230cea1e1c61d935b16190836025820d06e20d741e781ad0e822e3a1b8c04b041a0d743a08a7486bb0d741b883490a8e15844188feb03b606b41b9c54707362e1a1b8c3490a8e0e6c536435d8a8e00241ba856110623fac0ed81ad16850836025820c84df464460b420d841a093c13784a10e822c3a137c5470012156c560938122a6) (ReplayFast.packedGroup 6 0x32a462b80a9277a18ac80c826f278e136a174c04b00ce2c242a3856110661e1c67f80e507aa17fc17642d7860a2a5a14bc81d200d09c6337933e84d7012c0c5422b80fe4e8a10bc149028e27fa0f0c6d32b6104fe15881d305ba26ac95d40e390623f9ca3a40a7a1d6529409d4087832e0754121406780ce06b409f8087014e08ac0258031105e20c47f390bd10661ed42388525060a038c16b827116f1038e02580310a4a0c1441788311fce20cc3da947503c2151c3ef92c90cde038c191832b105e20d43ab8781106e1d643d8877910661ed4238821704d6144a0f0c1e116ba09c623092c8845704fc0258087014e00c441788311fce42f441a87570f0220dc3ac87b10ef211c438e8525060a05fca3a822b16f2133c086824b0fbe2cac398866f097624348239025136a163c0ff889905762314a0289b70dc108ae38e803102fe08ac125842f0e621ffc15b87df0cde4094036820904931e8c4dc422b860a51d485e871d02fe2d7411586ed021a1f7c339867104922d3c16a81931129092618f87170e321b4436585f10bea07cc7ad8f591eca2d4c7a583e72b86458c121827101e908ae5ae810d17ad04fe3a080a681a72dcc0969140810f06b4025852500620c1405380d30a8e15843a088311fce42f441b8759141227e44ff846f0c76021c3ef92c30cde27dc071c87b03f626d401a82a71fea439c49140d3809600c42a385250ac220c47f381ad217a1d0438e817f0a4a28244ff846f010e092c0fc842f0e6203e415b87a3099902f637c92e881630db42f48a36814f06b42ad87470a4a012c01883050a8e15844188fe7217a02c423880a709ba20d43ab8781106e1de44198fed017a142c158850510f60de437387370cde3ac47fa95da817b149418285470ac220c47f38471106e1de44198fed0ab602f44a780792852078205ed4750491029e0d6805d0162012c23880310a4a151c2b088311fce42f418280d3014e2dec1938b72814f092c4188fe702fe1ffc3ef866f204a08241ee901917a609ec05e80a681a711c42928547006215844188fe7060a51d45af832716ad02c62928547009600c42b088331fda0c141af804b0062149418280310a4a151c2b081ad10663fb44188fe7016251d40fc89fa80cf019c06985470a4a1584419878701c611bc23887410995038e29085250a8e15844188fe7217a034c06891e70096038c09f822b09c21c0c3768eae8457038c29285470ac220dc3bc855b0e8208ac97188330f6a20c47f387df28ea4b24337832b064609ac55a829715b508ae29285470ac220d43ab8781106e1d643d8877910623f9c5648503157203ec55c810d0fbe1444551413f8a4a151c2be856081c714942a3856110661e1c07189e10e82132c115863b01f620c47f390bd13ce20dc3ac87df258619bc9ab89de81c71e1c9218a2b102e1e1c292849b02520bb49c7840d095d019e06985470a4a15844198fed00ce11c407189e102234c144fa40e38f0e0df49218a3280cf148429285470ac220c47f390bd01a6019c07184510a42034c08885470a4a15844188fe7217a019c2ad813f159602dc46187df156e19bc14bc87b187e4d5a09fc547027e0c9c56141118a8e14942b088311fce42f403394750a8e0a5c09f8adc81c714942a3856110661e1c05a82e926e20442033c5250ac220cc3c3806701c610dc4f082c91465034e290852501a60efc237847113e637ec41888331fce1e1c8c88a5103f2168a1dfc56d23ce060402583bf07b10d6607d835920650f668f3852101a615ec2a385250aba20c47f390bd10661e1c1ec8599016a0bb466a850318c90f668f3852101a615b42bd85470a4a157441a87570f0220dc3ac87b10ef21c742dd85c50a060f645668449086a0b540868aa487b3140c2a3855d106a1d5c4188fe711921bb43ef831f0ce619c438b87190da21b4c36585f51eb61d545688f5907ce0f643f391551cb917162a3855d10623f9ca3a8ada8b77151c292857d0ab915ee29285bb0a8e14942ae88311fce15ec3ef45bb8a8e15744188fe710661e1c115850f2a9a28122d1d475148116664bc8503159d15ee33790488adb034c02e422b93e6140c4f140d38e82034c29091e708e2151c2928561106220cc7f394e90ada0df42bd40d38e8214848f3804b01a653a4115458b84964b243ef83230cde0dec152862b03c508ae2a385250aba20c47f3858b10623f9c292822b0afb20c47f3857d1065162e85e9475146d034e8f381810096034c12587ff0b16194c1ee81c3041240922c5c1f90496060480c8bd303c609ec0089571067e411c1d0804123020d6409a86a9108d034e29085250b16151c2ae883310623f9c06988350f023fb43769475114e2b742cac2b10b2e1b2497092bb024251ec552458b8a8e14942ae883310623f9c069857d8f0e143c44b40d39fda034c2b680710af751d44f1456da8ea290a069d47501a5148602580208a1f0c8c96444d58e0e20c2267d0bd28ea2d42228cafb027e2af2182c35712d108ae9c08acf28ea2bd20f0d475167504e63769044819f11d42b2404b809607840678139060a06b4228847b0a8e002411585291582159441888371fce21bc9408aad0afa2bc2115c45108f6151c004919304550c160f081ad0272012c0f0854713d644c4182915323c629d4524871d0a4111462a38009035a))) (q (ReplayFast.packedGroup 6 0x27ca1c4c74107120fec2918b11162a024e049947487f715a482286ed16350e261c4852303962c521c4c569208a1b9c37785a912f10be61d192b685b30c6417c417d80ba06b41c4800905b20d5402b817d00c2589c03c89d30cde11c4a584389820e0cb6376962720890b662a389f513c20d241cd89ec82fb119c1aa854708ee0ff4b1389d30ac2411433788310dce54dc7f385a925062bba091c51b23e102ae0558056815f151c294856110661e1c9ba94df0a8e14a42b088331fda274c0bb834b06f61ca42eb832c815702bc055852906aa05f44e990450cea1bb41ea8c48815715640c083fd02461c7429d851f093202aa157c47b05b102ae00484090a5205dc2a3835502fa0abc4e990450ac2202c33b86790cea20cc518894b0f0e205c09482ed096212bc05586b70b562142091c0090a52151c091817d0b3a0abe6218569145505f61aa85470a5215849ba89d3106619d43c3845914f5048e004852902fa15a40918c5082fb0d540618a8882470d5429493790ad21e143c38fe7106611ba057c18702fa02bc091417d8ab206041c484d48247041c2948138815f15640c381810012135405785290a8e41149c086e702460d2c1cd85a91849048e2d48c2c815f10241238347097214a40bb854706aa274c82293810ac219dc374883110661f4c3c3818f031a02bc091874d055e0fec405845902f913ae2a3859c89c309348e544df8a4628ea26ec5231909136e37695d089ab14ec3e090b900c2166c267c03721e1133637c90bd104649b2265c8cd147511c606b890688df23cc2a3873d119a19bc3fe8cf088c319bc3fe4455919a3212228d45924f5112645d84a8869b035c1a6443b8f1a3a2a1dfcb49077e2da221bcfa51e2a05ac748435d868e0d7221ac6ef2a651086158960f0c1e34c42ee907a8827258c39d44118bee0b0a131c26326bd10360a3831687b34a9c44343bf838e2cd21bec51f09a61b920cfc53f2612067a1b9c6ed251a51d215ac333056a1c221b6c72f2acd0cae3538614864f0ccc93d41bba6f641fa0dcc1b903761f4a174c49b13110b2623982c885b7176c1ad424983a640345fc82db29b907d62a781f4840f092c13587ff0412081c12442d79bee055ca4c42c9a55e13cc954426f89be138c251887f2a2d09ae125879e846b3d547ac84111d41088e367831d1ec5078605a8d730ace251a0eec48d09d5047e49c9190817b05240a38b708177151c1a886f9017a13d4ae84057823e06b4025806703c2047c02b80bb0a8e077411184f50a5202f4578422380ce584c41888331fce1e1c85e85e915e2318c96487df064619bc0c79049064d077666786c3161902ee0d68ccb11c64e0202bc521023e02ec0f081ad00ce07742a3805709ea14a4898822315a611ec37685651062207469484c080af019c0ee871d0a8e584c4188837106a3f9c40e87790f621d643c087570bd2015c224823504d61bb48198141200e2c1c5369375186909ae5698a3926ea302211ac06703f210d451c82d508f604345db4057ac2620c47f385e9106a1d5c3c088370eb21ec43bc88330f0e151c02b84db0fbe11ec337810d01f6411c137937526ae2ab20eecb0d0a5237ec41987872322329c5868dfb10623f9c2a3841303f251d463d411f80ce012c08f81dd00ce151c11a84f50a4609ac05e8b7084d754646644235860a584c26a8b7083bb151c5c48ccb212e3fac418892e823f02ec0f0811f04d6019c0ee82350c825024160c43b0a3908d62a38067060a584c4188fe70bd22d54500847b170e20c440e8fe70dda13648038b2f028221ea0eecb8d05820c1208fc1e100ce09ac08f845505ae0c14b09883110663f9c3c385e908422d540fc81dc823f2e345868529060902ee68280bb035a047a05dc04b00ce0784083961310623f9c85e88331fda1e1c05d8af119a2333c6c59003277a17a40548c230c56406463140bb80ce078402581072c2620cc3c388311fce02ec5878d1123220ba42f48ca903f231f205dc0672c2620cc7f688311fce0b242f480bb2c2620cc19582b1046a07e48838ad28657584c419878710623f9c2a3826f0656454c2c58c5685931e1c58691910592329a08fc06703c2012c08f85272c0e3444685851d1fd620c42b2847b2c5d047e03381e106da0dcc1828b8d060a019cb0988311fce17a45aa8b8f10663fb405d8b43049642f45b888370ef205fc2a3804b03f228045b1847b068a366c3158bd3085e0cfc06b82b7023e1f5c43d8b2e86e7012c018836dac620784033836d05ae0c14b098b8d171e20c44198fe70f0e3fb42f4842120062d540fc8b4286db151c033804b16120db468541e183c206b41b9804b1266506c32040bda17a052405e43738e820784033804b0062584c18288311fce06b45c792c906460dca1b6c59d19fd078622a81e0852f0a5c3c2432794ae02cc61142e9987a4d6c53a41e180ce0ba43a081e1064e2c3c37685970d9a2c1a1afc25100350c9eb09883310623f9c7f68787217a4b24a3a8323031a063c09080a9064e31f40fc89b114e90c9e1bd8ff70c561b249708c632032308c9e38a5683c30c9cb0988311fce4b2419194751066205c3c3854509b60d7c57181e1160d0d7e8c8818f26ea315c0548657182d0c9eb09883110663f9c3c38fed06564644654947506960c9a195cb0f0f422b8a193d191031e) (q (ReplayFast.packedGroup 6 0x299433a847504610e262a481db1fd620c42b2847708f633c2198c5490d5a1ff406b866f29e2068a196c04b0e3a156c0d9853d21de00241a98549079e585449b8561028220c40918fe7208a1bbc0584327a32e289215ec54703ca28245a59375153d099e00b8015057a099a174c3490c220e6c3648a99096a2dca15ec015002e012c3a0855b0012122c87781ed05d24e0482287dd057a2cfa174c01505d2005a17cc4ad21f50ba602582e906920be40bec17d14050be602582e90a4e0be433787dc85f3012c2ad946d0ffa547c4a742e9891600243a08a0b169a151c9ba8aa102fe07b49c090450fba2dec15ec6e70cde0ac483d946d17565422133d1e704ce002415e8b4b169a24fc4fc42bd83da0abc23881e51745099e157852304cd0abe5ca81cb1405099e38e804b0a7a05fc2ad855507fa147c1aa81e52ba2274c37386ef0cde2de43fe90cd247241ec278815909a642041cb90f8849f149c2948aa0843714a42918a9883db149c2918b96818714a42918b14813f14a42918ad4802f005c00a8b4f013e506c62d409f802e00545a7805701861d04630809f10623fac293835713a651bc9e040c3802e030c62d8017002a506c5a740c3802e317c00a8b4f0972030c630824f07aa3012061c017002a2d3c02b8c5f0a92156c0048a35180a11ec9ba8565159a0ff42aa8831033e13642498dc11762121c1d181ed06b6090a055c9d328de24da00bc01500ae156c0d980ab018657f410d809f1062005c10d8527232e152460383490736319210dc7410a924ecc63682b124f620c422a40c38156156c02b81b30e822d7c06195fd1675030e1a4854707362d5a055c05723ce02ac06183d52822151412a81210ac220c44198fe7102e42245af82e916ad030e06193b304360ac493d8831013e1594521847b1921095629384dc843731b4603824f18d5030e5af89fb16ba273459d40ab8ab606cc0558549018623342b28a3b031f11ec64140c3815605fc38e88311fd624c4061852318ca0c9c86640c38156506c1ab80c3006104fe37e820320f5048e06b82b1219a48e474981230df6135c95b8fa10c4e167a061c93701ae58540a08f230a761c744e995d10cde1b9c1fe855503ee4d2c17782cf037a006c324821a815727ec5ae847b0aca20cc3c380ab151e4de409f8b3a81572d744fd847b0aca136459380c30a8e02aa061c0c905a902ae5ab852316ba27ec23d856509b22c9c0bf88370eb220cc3da8831103a1c7459d938116a20ac40558323018600c499c814124723a4c101918f0d065012061c32302fe0ac4091871d219a2d74791853b018626a436c855529760bbc8f980bf2c124d2a061cb3b0e3a18ac32482670d3606f49f2866f05f102ae38e817f27022d4486689fb08f615944188fe70a76274cae892c90cde1b9c018923907fa155483d851f2102134c28640158156030c00a806718ad005600a855b0e8e02ac0618a35002a317c23d8565106a1d5c419878710623f9c2a3853b035a2b342949375180a0f54330901525921bb436483230a02063c9e88c54831b2b6c55c89cd15b9030e055801500ae095415781ad07aa06344f191311bf6136c41983230185063615e813f87aa20d43ab8781106e1d643d887791066205c3c388311fce04fc294832d0562441c96483232a9a06340c78c85024202a429d8661295247f2196c8330f0e20c47f380bb2592275c632413f95b62b5405d847b0a462b3c086813f15490abe1578255144203940d689e31bf620cc3c3845914750abe12a81ad055e0af62b2847b15b637ec64442af906220cc7f38787055e4de46058c0d0a1e5532157c833102e20c440e8fe703020abc56a8ad70a8e4a0456e852326722b3c38e8141219a03a41c4864927c909560d6800904aa28844f191310a8e0d1c2b0883301871e1c0614255801209542a3852926ea1584608832d181620c423d85a90abe3f9c373833084ab06040d682550e3a002456d8ad50a8e148c4669381106e2b3c3bc90cd1bee035c14e88b90ffa2b4212ac009035a095452189e3296a28ea12ac255055e0af423d94b519050af62b288330f0e0abc9bc85cd18150abe56d89cd157109566488c13055e2b7200ac0ab002a151c3a08c61035a2b342ce8c58802b015c2ad8741057a005412a81ad15ba14a46fd84db10660c8c3c3954d19090956293855b0e820af400a81ad2c2620cc250865904aa149cb0988350f02278c05d86ed0b2a2b3a256c12128f51286293961310663fb43c38545095a3fec7fb81210d924b84310937506590af63a08009035a0af45218add0942304a15ec009095a0af42a3859d26ea302a256cab915aa11c61a4817c865b4e0460342bd89d628ea061d54d147502be36282bc815702ac05781ad07aa030c8988138818706b41ea832d06aa072c0618aea865b06b41ea87410659030e29484da815f02ac05781ad06aa11c489880c314a111c62a381cb183e4dd457540af815606b43a080af13ca294ca5a8a4a815f0d542a3868d08de149c3ee86790cee02ba237caed26ea3082057d5d10dd2151c2b088331fda11bc05786cd15c911be3088ff715750fee11e89a32b9d0a5e14b954c82fb151c1cd40ab815605f21c4c3fd0e3a060429d85590a3e12644d486c90dae21b425684a901d20da400590f1206105f60be874106aa06b41c491310186) (ReplayFast.packedGroup 6 0x23c791817f057e028c0258611027e1b24018847511f21f7c128801b0cde3ac2025c04b057e028c5a289f90d9a165c373923906f205041158b24827f20d43c088331fda02c403982bf01460ac40478f2300c2012c1a4813f252205f417c8b3081630184293804b0a8e158441888331fce3fb49408b7329da2cfa047c08f00c201cc15f80a30a92149c2b0883124361524293856110661e1c8cb8741016216746c58c2501662962058c5490a4e15844198fed232e2bcc36681aa811f01840398741011e0b9c15885270096151c2b088330f0e3fb488382e91519023e02581d9296a023a030c061016206fca0d8030837f01cc03080b1037e15243a082bf01462594466856514fa11dc67986850ff906fe3a082bf014606fc29181bc837f4ecc66b41bd8a9215844188feb1fce55bca0d93c1125200c406b829b28d902c603080730e820afc05180b10a92589c4b285608163018403987410161018603987410096093c0df804b173a0ac42a38073057e028c0f68b97037a20c47f3881d0fbe4ce433781411d62431c03041bf809601cc3a082bf01460894505824f0562151c7918b4d03da158441a8781027e0be459c413f85623c8c0bf8741027e07ec1bc90c70702576c0a889b3227606fc9da847f0429093e5bd81ed27010896025824f0a8e15844198787064d088641887fd11e633ca0dec8cd2c262e42039c07300ad06aeb1380b1232e184455e40f3a7022de2047c21b08d101de10586ac80e7156c3a3853b03560084065807705620ff4025854709da0afc05181b321de3c8c8668251011e07ec1bc8e930dce05040399609053a22b439791d12a0a52045ca900720762332039c2bf014607ec74983790ab643bc86682510562452402581b30042151c27682a72b3646948ee8583115a4b84360807300ca04840c984471a0e541c1f7836901e60586a0d8a0281e7148c466849b0de9023e791853b06da097414986d9297501de2ad804b03663c8c877874701960afc051816104de012c2ad81ab02be1c0c010816103663c8c3a380cb057e028c03b80f301f20e2436e88ad1142094c14e82dd037a08840479203247d08862ad84ed02be1c0c0c582410442089203bcf230a760afc05193b5054e19bc34486870e0a06f432d88ad0cca507403b8069212a119c2b288311fce1f7a03bc077073a341a0b0c55b0e8e14ec0d580210e06012c0af84ed057e028c0d98f2302c20a8481e822482c303cc07c816085430a9c15086890d0e0ccc219426f83fa07fc13793b5071222b412981bc83570afc051804b0ab606ac0d9853d1e460ff407980f904161b74450871d0e3e1c84000858d05c6121c4d795550db509be840829f03fe4ff44828396842b58241af90cc841715541fe8af88357156c3a3853b01960afc05181ab21de082c929855507360df2105c2bf0146156c02581ab03664ed4791820b115a23e40fe82a7042a50c4034808909e2155413742158d5a341a105c55b0e8e0afc05186d90dae082c15282a703fe1da2105c55b0e8e1b6415f80a30dae19920d5c55b0e8e0afc05181ab1352196c15a95668357156c3a380cb057e028c02586d90dae082c15881b321de4ed414980ed035605641ed420b8ab61d1c36b86d9057e028c02581b31e46124c10a8665054a0a9c10587688927156c3a386d900960afc05181b31e461cbca3f8333052652ea23ac2b1219a000416f44719ac620ca230c3b31f9d11563af8f6e80c313ec030443386da1c1210ac2150666094414986e28097012c02b423384660b7a025c04b057e51e405143899e4622620b1c6030c12008a025c04b00ad05860d588a10525012e15f80a32066069c02540cb8e3a1d1a025c2bf014640cc0b182bf0146012c25c80cb05624e5c0fd8f1b054e09448ee88248197012c25c82bf014606b40fc899327d60354065816105c2448416e855b29661d1a0c5c1ff0c0609020b1c2bf014640cc15f80a303f20e240c582b1035a05340b1825b039e448421990cb240a47f20c5c2bf0146012c25c81f9035a062a1c4c2bf014640cc02584670aca20cc40b82bf014607e425c855b09da06b40c582b108423a640b184fb04b6141c0e79507142e277c36491311c99062e4c9816302c30ccc0b0404b8712062c15f80a3071251e402543898a42008402e82bf01460e2407d853b0e3a155c0c084ff06fb0ff41be4389857e028c2ab8181071213fc1cdc53b0e3a0ff483592b70a3e1a2434384a3072f298c32d802287130afc07d80a2866309448e540e3930e394a051c0a3002e0054071432daa32335a193caa1172e11645a640e3a836038c09cc74103da04e2157c7230e8d038e15780e31201062e3a0810680cf102403340a3802a028c0c54267a7022af2088d243022107665468aa11532076454940a38146099a058c5492c4e15844198787232e335c616845915f5028e00b80150162028a178c3fd0916155422d8855074608c60df897a8163012c3a080170a921554058898b0ac2048e50888308163012c004874106a615240ed80e10f2e3fac3de8831079e1594466852708ee3114679846121ed028e025823106a6028c291898b06620e22051c55b036608c4025853d21de00241a98549079e24dc2b0961501ae20c40a086ad1fce16340518123064e091c1a482f1016108c60258353065a148c198838914f6))))) (q (q (q (ReplayFast.packedGroup 6 0x57401885550a3e12642ad84f10162151c0258015270215844198817121229f45018a2b14b2067c99e8293142d032e02b801502ba00c429e855b07fa121c1bf80cb00ed05761c081608163015c00a83d5025e023c058832d02b906361f584f0811f05fc12587ff2822032413c85bd000201143d2808e827f035c373866f028204fa09cc55b09da0a4a01ac87b03f608ec7b7803521460fa411e412f8192198480c412382fe048a04fc24b0ffe070c04f412389761a1404fc24b0ffe409410484c907ba09ea033c55528da03e40974017863e536a00ac017002a151c8a98017013e1d040918067002a2b544778adc813f005c2ac854700ae0ff4091813900ae019c00b80150302027c0e583d5031e20cc3c38f95031a079438e853b1ff1063e03388cd031e158a0f2c067013e005c00a8ad5025a233406788328397019c00b801513220e0456a4139802e048c2a38067002a278c7ca87871066132a091c1ad002d019e0338741002e015c0d696270ab2048c1aa8547002a15844e988330cde1e1c9ae8f9501ae04e408387fd03ca23bc0e58afe83cb2c140e5c477045904e63a0962709b5019e00b81ad0246151c030801700ae06b41fe8559002a060441888331fce1e1c40b85e91f2a030c58a88ef025a019c38e853b0a3e1264a24412f88b6122c29e83fd17560bbc1d1851f017e128c11841238a8e005c00a8123035a1d04898914f13ea23bc4f641238a8e005c00a81ad02463e543c287871fce20cc2f4899c824744c40f289f2819f205ca2440a3825a0f6a049caa113222e72033d62703ca2c8a00bc0a300ce005c0498b5f11de2d5a033c06723cd02ae29385470669019e03380a300ae14f41aa817f015600c43a081ed0916274c33781ca8157019c09c80a3a3ce024c03380a300ae02ac00b80cf11663212067c4090d1a08540188549119a155409140ab80ce024c051835700ae14f40bf854911ee1e64444873d0cde02ac0678031025e149c24a846703970ff42aa8bab2b6a0bc2097c8f71fd60882067c8f70f322224a3a40ab91ee3fac41885491199028e049806700ae0d5c05180e506ae262c05540a3931625a2049c74100cf033c0498b9500ce2e8c051820480cf033c0498b950a462d741aa8067057a2e5429184db07a9019e033853b0e3a033c0498b950a462d741fe83550a8e05fc0258b6b119a20cc40b84db173615542324067819e019c049c12f019e024c1ea85470396005c5ab8b3b119a20cc41a87c70f021d5c09683410da6117c18f82d116a205c438b82ab2131024e067812f0126005c1c08b5683ef26b4419412f8a8e033c50489fb250e2224403833a819f012c1e781f700ae033c12a8c8906ae005c641852311de574449b89d32c2a04bc64886e701ae19bc0a0813f15b509562048c83042b0d5c2a481790a46126cae8893713a6202c37b80d9042907de1e780cf00ae0b041ea81f7020e11ec2a482550ac620cc3c3840d031a15241ab82550a7a05fc23d85631062118c33789bf01ae0ff42aa822701e24d2c2c684c708d30bbc05f81992312541a206cf95002d07de02b82c1019e11ec1e7840d0a46027c63f856507fa1c7429d817f10623fac7f380f127824c9c26b866f03ed103623d83570a92156c2b18dbd137e118c41886e70cde06cc0fbcfeb2912050406b8031027f05fc29d871d07fa15543fe81f72696147c17781cd059e02fc09f947c85830b0406743cf819e015ca8a83cf0a4623dc3cc8889264e19bc7f5883106a6030c4798cf10ffa4b2401843cf879e033e02b80cf09be10340728a3b0aaa0ff41ab80170a9223bc09688cd025e290c4e995d1126e585441989e30e3a14ec33786e701ae050440b817f03ee147c16784992699103626f8304819f015c2a48353081a2944943867511120c5c3cc88070346035c0a380e50d5a033c523440d80ae10341ea846914620d0412383530a9205e453d88cd025e21cc418845112f111a61a98549250e22243cc88070346035c0f2852301ca1ab40678a64881b1034182852314f5103633a840c88cb147c24c89088867294c9078a2287b7148c480849b0c650e764778a2a873707ec7ac85731eb50e5e12590191ce22eea112c9ed044a277a1b7c081107617d41b7884e82bb1e84505406580ca0572033c06717190e265cb83818a8a233429186d3233656c21bed3c10cde53c2103c17f040d0de62a5933886db1a24232426b830609aa1afc18114990c9e00b8c5c81470afc05140af823a02ba17cc0c109c10ba648f809685c7060449e42b58aaa14aa152c92d02750a8681986a2853b060c4484293838e3cfa097c343025d020e23d808284df0c74afb42539406086c5b28a9926f21e1c3c7883310fa33d412987411729094e23d8564825f148c097825284bb1e144388f8d145902c650580b114c1020e04185f90781094e2a484710ac1093e9408b7284572e5c2d28b7a824b1b4c24f81252535007e18e801e844b1b4c40842158c3619ec3e1885683b30ff409841bf8e2224020ded29116d906ae57d923715e505f678882cb1fa9052e5708a4726f2305209fc5b9026102c60a584cc811f19942c782a480e72dec85e8b9c80c315942b0847b0185012e02582bf03f2028a025c05700c2012c0478073057e028c29381bc8097018429385470ac220d43c088331fda20c47f380b10562) (q (ReplayFast.packedGroup 6 0x54004805728f2011a004c00900c2149c2a3805f006a158441987871ff601ec02693750b3a3062030c009006a479c0c080570a52151c2b08831103a017c01a801501f640cc2ac806107aa01f48c986ad0b1a023c26980770a76020a047c05707fa14a42a3856110661e1c02f92b708ba19bc23389d30ec20c8caa68c9280fb03949ba8c1a80c3015c2a3805f006a00542ad84b90176018403e808388de294a03ed033028215641fe81810e3a14ec28f84990dda1302030c0fb03020d6485d835f00c2326a004c05f006a2b94575807d006a017c291801500122a448c9938115bd002601a805f0a46279423d80090a8e158c41b87f910661e1c4188015232e089c0788adf02960e3499e8083154d01f602f80350a8e2b9429189e515d611ec2b18831103a3fac00a8ae70a3a2a445738ae5206605041bc407b802a0f5447d8dfa80c3092c3ff82090c9a2f4c03040678e3a1984030c0670365017e2a39153006a017cb1385470ac220cc7f68061270206aa030c03500be589c2a3856110661e1c7ca8547006a017c030889f162d018602f806107aa00d4b1385470ac220d43ab87811066205c3da88311fce015c20488ef00f627d2030c03500be01843d08b1680cf06041259019067e031c06082b701de0c3c00d4061897200d4b1385470ac220d43c08831103a3f9c7f5801511de126c4fa851d025a024c25b806710f64bdc9cb405f8a8e015c02f807d22a60f5429d871d006a023c27b852322622c445798ac30e820d44156834100c220c47f587d329aa091410d8c4b030201da047c03500be151c8a9808f27022bca047c5470ac220d43c088330f0e20c47f5803500be01f48a983d5002a023c01a82670682151c2b088350f0204b425b812d0a8e158441a87570f0220cc3e38035063e0b349c086d302ea17c455482d300f205ea047c9e729aa12fc69480a480fb26442a3803500fa20c47f390bd07022bca03ec035120227b43a0806080bf151c8a9805f0a8e00d404791310e8201844188833106e20d47f387b5102e1de43d887590f021d5c03e408f80be151c2b08831106620dc41a8fe70f6a205c3bc87b10eb21e043ab808f0e8201f601a83d50a8e015c2048015050601f45888ac3162a11ec0868aaf267a21ec0ab825280fb0f5403dc12d096e151c01a8015063e0b34369890909660494a6d817102ea1c5c2e485a1093a050403d807d2c5221ec2e988c115461f843f4875106821d2c31780ac811f017c1ea8547006a005402689e10e820d044f989ed106a1d5c41987c7044a283418f889302c1017e4c880350a8e1d040478523018644c446d847b00c220c441b88351fce20743fc87810eae13d418f85710fbe1bb442e836f0d961b4433986710982017c1598392811f015c3a08035012e151c29d85611066205c04785470ac220d43ab88370eb212e401a80150ab613b40518b15063e1bb423d884f0e2a2bfc1cd8aae8147151c2b08833102e126c09680a3095e1b241b484aa811f27b450695b080cf00d455781bf156d011e8f38035835a005402b803511ba011c025806716ca2cf43a08547119a2db441983491fda06f2033c067006b00d405580b1002a012c02380350156151c02b8b6b138a2cf41ea80bb011e2d82058c5470a4e011c02583050062032c65780b11199032e2a3852708f6158c058c15d106102ae01a85270e46011c02580570a8e27f45288357060a274c1ea8031126e19bc21983fd26d101de1fe9168806b02ac023804b006a32f45b6847b01d601dc65b4035815600d42a380b110623f9c38e805707fa151c023853d009605fc00a807716d611ec94084d916c204e45944035802a015c09785470ab600c405884ed006902c6023804b119a159423d8cae806b02ec025819f0a8e011c00a88311fd63f9c28e8b6b16c211ec26c8035165102ae023804b00ae27f45258a5306ae148c4b49615126e114c06595d0808f02ac02340738d6203f2023c015008e015c02e8047006201cc3a081ad071101ce0238067802a015ca0d803100bb05fc3428066808f011c391805c808f06b409f80b1002a151c0258073008e034c5d18b95033e148c09688cd106a1e0425b8b3702c203ca069c0b1027e01cc069822b08f615944188fe7049e015c1fe855500ae14f40bf871d0a3e12640fb856482c320d43c088311fce21ec0fd81412ac608ea069c0b100e604fc2ad87470e3a015c29e817f07fa155428f849908f61594419881710623f9c41b80470a8e00540698139121221bc598413990f610fc8938f6e81a724245a24073827e01cc0188381172901ce018840b027e02c423d807301a61b4c5b94073816204fc018847b002a015c2b288311fce01cc0b080b108f600c4025855b0272067c3a341398ab613b42b288311fce151c00a8139006a0e04598416187022d12039c12f011e01ca09fc0b1027e00c403bc54700ae14f400a83fd02ba20c446688f30aca119c23d8d1d19e21c741bf807682bb155402b83fd0a7a05fc7f5822701e24f042c683a5098e035c234413f802a102c18280eb0a3a051c291847b0f2a33543c0933d11962fd2058c057002a02c4477834514f60dec315863911d20e72058c1ad0161032e09f80308163156c06584f10162012c00a815d0a46262c5018a2b033e4ecc1498a59267a285a0aec0570a7a05fc1fe80cb0b1a) (ReplayFast.packedGroup 6 0x440f28253018602d42398229232637dc19380d706aa19d408587751fce1ee439c86e705ad08a600883bf06a20c643778229206603ec823835f028219bc15590df0e7108a61df86ef01860c9c33a9532836f00440db874104a506de0db812700221d04107c09703e311bc3368ef6836f1d0420640e781ce05c40d681cb002209e4aa7838081cf004413c81ad03961d0421f83810da6207c445886b10360b64203846509f2464c943846280b306dc0b84011805200440d681cb030206dc0b8871d0a7601dc24c81f107fa06040d681cb036e05c41c081290a5e1d0421f853b0e3a01dc25184990336120c1a3954d0f0a1e2c3c487b90f6e1d6440c84af09621b24114873509420db42318355048e19d43a49307051e1a6434d805901cd07c63a0843f035a072c80a866107021b249f9852f02520d7c2588463102a0d5433a8fe729b21ce431a846480230bf40d680111956118c1978465035607c418a820f1e9506dea5a83808023072c0e98249015255c4008825b0c561e440b881b70791096e0e9827b1b72096c302424984920b540b8432f835a07e46fb8157056248e4a9c80f723f618b40e992bb036e453414042fd87ba06b40e5824f24861e3c43e82fd2326118c45f843f0e824c1402542fd88ca093c18c81ad0396490c3c7887d260a05c417e8463117e1d0421f42fd88ca0d440d681cb24861e143e6834702ee4c0c197835d087e0bf4950435d8c760d72250c65b0c310fee1fd8f5e850b18ac347949b280900161a582850a9e001224fcf9f093e3ec434a8fac893f3e7c24f86931f55127e3488f9e893b0ec47474461877a1182249c49312b6171c48e42858a9e0a1224dc0bd028a2e22249c95b09260ee41d58e8889273a0c1d98fb8827f04fc8208493199e126c688813f0a9e06c458687d51a05124e09f81af171a126c688849511a6124a24dc743027d1256061813f0e8634440d890591619124e0d88b0c887f10fc24981af141104ee252813a892710fc0d889f30e862a2453d834b2a9e4a4406188711fda3f9c1e692d914bd00160bb86370009120e014824e83ef120c54681af03ed02be057851e817713a405d4483890607dca0d8ac509d2124a241c1f70aee120c56493b3157a2afc2fa89e12a2a020455c933d012a1854747449386ae07dc05dc48d017512162a78357281e0682241c74503ed11fe0df81ad042908a6315824f087e08a431c89a902e111f60878567031111ee014832688eb122429b89451b010ce62bf8588866f14dc8f442dd85ba3b84795816b1ca90b7616e8f0102ca39e216ec16902ce391a071c0e31e5108a6114874307ba093c31d843e8007060c001858e804b051c0a48b7880070094315817f0302001c001804f27124f2a027c003009e0ce4012862b27890a5619b800105b906e62328279035a25bc15e41a388ca102c13c402d9fd613e40d1400586962504175879110e200b47f581b9034200140d14255877211d2061c255018606bc5b540c381862942004c009052911de004850885fb002417e447580121212238c00925e511be004959688d30024626446580122972231c009147d117e0048c0e88bb00245ad445b8012323a229c00912c1113e00489ce887f0024542443b80123492219c0091a1d10360048b2087bb002453843db8012120a1eac00918d10f3e0048af6877f002464b43a1801233321cec00919850e6e0048ce0871300246774381801229e21bdc0091a010de60048b9286df0024669436b801232021b1c0091a350d660048b188677002468f433580123482196c00917050c3e0048a9c860b00245c542ef80122dda169c00916d10b060048b9e857b002450342b380123072149c009194909e60048a4e84db00246564267801232ca12ac0091971094e0048cba849f0024517423f801230a211ec009189d08c60048b48845b002461c422b80123102112c009179908860048bbc843700245d6421580122cd2104c00917b108160048c0083ef002456341ed80122c020f5c009161507960048ae883ab002458941cb801227c20e1c00917e506fe0048ab2837b00245ff41ab8012286a0c7c00917c505ee004847c82e300245434161801231e20aec00915b1056e0048c8682970024646413f8012343209cc009163d04be0048d18824b002466f410d80122e82084c00919f503f60048cf881e7002467440ef8012299a075c0091941034e0048c708197002461840c381862bac0658129195d032e2a780c315d6032c3c287891fd61e04a6a81db1932317c99e947b179d032e0048cb91ff61d0c65e40c3801206c465c40bb8a9e23aa04fc09f2b12034c05d409f87420274061817f01d6032c4db809e81d7030c0d8874681a71a14ac440c38742027412580c3019609ec02080cc819718ac3298025013d030eac483a103f6092c04e80112ae24364a65826903aa46cc2d8823e8177092cad09018816316c48d940ab889e131a052c0a516ca1b345b640a58d9e0422051c363167d024e0f586c9104e3e9c7ee408f8876023c7e883b91f89023e1de9358810739747ac81051d4101f600483be80f700245279421150d01861a286cf0a6209b49fc405f8aa6147a02bc6ed06ae4c42026cca919620dac651404b801223c2014c0090051011e18993dc806b00240ad40158ae2218c4328fe70f8e4c0439d40098096))) (q (ReplayFast.packedGroup 6 0x2bfa0e7c74503d9072e0d781ec83430e740d0839d039606c457741cba96a33020d0c743198d04ae0c385e51ff6328a06ecb8521a22dfa06cc1cb0e4606b42318747002f11ec22e874108b60d142a7835702f2114c9d9941b07aa056c2aa81cf10e221dc7f58fe7044e03c450887810fee4f040d093272266034c1c6816101ba03640a185cf0dd202042368017078204ac2f9874f0eaa187422841cfa46e0daa0e5d05902b906e60dc8058829706cc02c814b002200a41df831f0e06068e01a8f64829706cc18c86ef00221c0c7b240478dde0d4418982ad1fce1f3402387d30e720bdc22e8245266d01660d9814b03961d0402c414b8702068c23280f7000e072c2978129039e220c432928708c608ac13c81f9049e1d1c8be92cd029508ae18f86d310221c5c11781aa839f072c094852f0f0e205c7f6928f02e208ac0a5c1cb0a5e073c36490090295073e158871d03024b840e782df2272035409b8e93247217ac00881e10dfe0d9c2c881fb25760a720d1c14b01ee0d44377873b110a1d5c3e882e7000e12e438184b906a21bbc17381a306320ffc17d83950292104416182ab03de1b240d585f104823cb43b882e08457464413c422986aa0f6439f41bd8dde0dba07bc54b029502e607b80b9045903f607e80070e8204341cd804b04a6102c0088334829700440724139846206b40fb413585a606b40f24125817202dc0d6830481fb001c3a093b30735001e003812501fa4ecc160412f869e05e43e98245280d03f6003812501fa102c008833a81fb0924061403f80d63fd2003c0070492030c21f812f045604b411481b2800f06b421f8011027200a40618127000e06f401f80fd029600a436f8eec81fb0c7c061403f836604d400381390052030c12c831f010203f403c81bd0052030c09381a71dda011401f82431c760f94a834259800e06f409c814b8052030c19d814b11061e1c7c6812e8297152ca3a887b029504d601480c3063e04e401480c3068625b40974007827200a40618127063601fc0d98029043204d40038e5d230e3bb209ac21904b204d41308e5c84b30864a318e40849300a421f422b887e00a4061812d087e00a406186d328f61df43bf87830f0e21ac7c6857104de04e401880fd035a089c1604229835a0b0411493b3024908a60de81ad0582153c01480c3089e4cf40a580e103b64a8c20087930f2a1bac3748677102e1e043ab84b3002e0b342d0840484275874230849d1d0d02f624d80bd199507862c182f283b347fc7a041c185664c1414941b78d9e42820c4c6a50e8d05de18f83210449055e7c186911f09017e29b83fd00bd05568c094d6817305541ee80b90395055605b80b303d5030612c80c1275202cc57e410b99da18ec61940c181ee4ea2020c0eb0d9e0422008c1ad00820304008810b029f52d4136410b8022030402081270e4611bca2940e788de19b410940418082030600881e50012509a020c04101ce0304219801105261d0409f810b2326092433a81608217004414983a1070e0dea060c01101ce042c060944d04a5042e81980fb049632ac0a7815505f2564c00d40c18022060438e853b0e824054330937b0b02076434585c10ffa0a0427880c70182070417187d881cf010407380110302042c059823d056608b438e853b00ee08ac24c8772821701040088181021608f4159822d0e3a14ec1a1812700ee06240bb822a82170104008815705260344085415781ce055c0db836320e61e143c587b90ef21d9408486ad01ae03ec3a4845a83af04a413641b783021c7429d80770932039c00881b704da41cc3c2878b0f721de43b284770d5a035c07d8749064d06de0738347024e06243c2878b0f121ee43bc88190eca101c1c486ad01ae03ec3a4836a82af0d1c0088181036e055c21d80c30e3a14ec0938077025e06240bbc4990f122064203415780221d041299479068e05dc09381890f0a1ee43a0845b048e0d543e9927f073637dc0ab834c836f010400884950e8210ca020c0e7002210240db804101a203dc0eb81e104523a5c0614229a4861e2c3ac88050a661024239863b10c2150420d41e181ce010420480d101ee075c0088e970565075e073804101ee1024068801103ca042e18f8ea081ef02d405b81f6808306dc085804101ee035c07d80e7063e07840eb815d070e0daa0ebc1e104520ab40eb41e1879e078409241d786860a1c4a340f7836e042c020874703ae096c074814101ed096e1e78311079e0574114c1390cea10d20ebd033208e0d7c85d81410cde0aac0f780f7079e0d4418f86ef29fa0bd207bc533023d010608581b701ce37dc06b8041081a078421d40419bee03dc06b80e702ae464c20480110aae066c0c082490cde075c19982b70572010446283a30dfa4e3427184e7061a14541148009012e54dc1f3825b063601fc720425b88fe07840de41d78e3a102419f8307061647ec37d86fd118a314c0eb828122364364ae3804305ba090c3048497108e0024278840f1e15092638e8df701ee055c8c9818104921bec37e88c500820cfca38830718a61a2c8fd81d70502446cae38243086e1824278404186660adc13d827d0082161a124cdf701ee055c8c98011061a0c2c19982b7057208a49189005271a138c15083e7012e00247818e4902d23b8a114c203118a09a2085c0e7036e) (q (ReplayFast.packedGroup 6 0x3c01380010092170c00c838b242e01d421683310096006c2a9841f094e00348414019804e012c2e180490716170c0248001242e49441cf800f00320a6c332805f0d8a0cfa04cc4a70cc900661e2838b0142038a007c00f0b8601240009217004e0a7c00c8299108a48ec2f680990045028687280f302ad02662c784a700be012a00cc00f108a000402492170b8617b4214908f0b1e129c08e80ec801f49441cc80010092485c2e1839f24a221140078099211e0f1c2728075014200648ef84a90d7a024a050c01b022e576204cc3c5078e139429b842908ae1acc003810b093d003e8218049242e49441e385c309ca57740248001001e028404c40f3a1ca1a4c34a8f8681c71acc8418006804f009c92883c71eb5009e92883c5078e170c2728455004e49441e285c309ca38ec0418049242e49442e184e5078e577408581a721d642044ba40278092170c1c580750092027400d8001242e49441e380270b861394215812b01e6038c08d908e825702742e191650b26074c93140ab8ade02aa087c6a105b5042eaf48e64821308ec8c1830c811f023c1fb801e81ef11ac00f40f382ce05a472240ef84721852074c53900ad036606c845a81bb1d0405a81270052061c10740b5805202d4191835706aa0b4c19380112066099c0a0854b0dda0a5c13640b5805203bc1298741005203bc129818702960374169801104ce152c96486ed110622143c38821016a0c9c07d9033246a05041af84c1056613d49ad40b58052004413392c9110e1d643de8779110a208444187870dda152c0c3814b000e19d4a8e801f01d20a4c23980b5112e404c34e810f064a08942f8807929ca0a3a074c2830ab21c740c0853b07fa121c28f8499098212f40a0838d01d2467c06b916729720a42077c029029d03760c388ae81a71bb407240a78d9e0792042c085003d01ee1fa8213003d01661f88493003d015e014804b80b206b415e8057014e0374003804b08c652040d584212a35012e02c805701ba001c053817f01a6012c38e90cd048a01ec0d682bd0cea0c5c0a092391d261b9c0f7822881bb015c06987410095034e02c80dd006206b415e8057014e0ac493d8871055e0e0402c80d30e46015c05382b102fe53b4127947113aa09344d992390dfa1becaed802303260872069c72300ae029c158805902fe43343ff8001052a0b7c0c986db04fe034c1c040dd80b206b4a0d82bc81a753b4127407b8a9e01ea053c46500b206b49d982bc810f152c376931080f703dc15e405784f201640d681b9057a05e4053846306a601ec1278341048e015c228808680af015c3a0800680f7015c003874100f6015c0038059014e118c4388fe72bfa0f740d682bd264e19bc89986e704f20c7c3a081710d9e0dcc018854f10ee20647f5835302fe0e0433682a9003e375c24781a4814f015c0038741037201640d682bd2436021e438807a80af1a343a3827903720e04369812d00b206b415e8357063e153c98886e701a6093c02b80310a7e037433a9329110a1d5c16688110be217d40d5801f010e100405380d70332345426287a281bb01640d682bd03da118a069c059035a0af41a088750356034c99e846281a7153c0bc867526520a2c44387bd12e1015e13c83810da601640d682bd063e153402b40c184620b4c030c31f1ad901061a88412802b0c7c376854b0029007e02081af00821d0c0608061003e072c0958061003e072c80f8f8d19e5030602087430182007c0e580d32766234c0d040d394d633cc030801f03961164619804103f231cc3a2951519f90306030801f0396034c06e406181a603bc0608787003e072c07994b516fe018464f40f381de03043c38ca300c22e12077c1af0081034e3a18040818303bc3c7887d0f161edc3c28fe71fd6010400f81cb0e86404467e80d3034206bc5c293c122664c9c99480d70dce19bc6399047267e231c060810b186606a45f340d39fd6034c02040ef8e8a0102069d4d5035e2e12065d5712b2901869d981da808311dc18f8041065a00442778f5a808322bc00fc1b1035a0cb407980ef003e001c0d68477065a5454069933d00c1007e00f81ad08ee1d04084834501de0cb402080d3031e068446f95fd0195063e0d693b3065901060d6832d008203ce9d981a0808301040d6933d065903ae29e934f1a7e4d9a020c18f01de025403f80ef08ee063c18e80290e8201043368e7a80c303bc0c7809500fe0c6c72e401f8362018406981ad065a03cc23b80eb0a62007c06581d78496105a00fc0ef00521c8c020872d10e23fac7f3801e81d703ac0eb800680c303ac003806101e5075e3a0810880c306b419680ef08ee1d04030810881d706c40eb81b101d603cc0f481ad065a18dc31d8109019603bc4b795150342034c0f6c2071d8507a60d880f30d1a03bc24b847307121b4c27881e883b70f340d0410b821618dc31c8c2e83af00a4077401f8a9e03bc0ed80d3016e11dc15f81d700824b6443b8879125206843e487b703f6007c0c741d7821211dc31f81b6801300240eb81e4818303049d241cb83962c143a181ec839f494432741cb8e46073c581822b03ee18e40e580d10cd2030475441cb839e2c0c11581f70c721c8c98d81cb152a07b446388710e5614b457f422b8396073c4f48a95160654545688723049655bc0fc8ae104ba) (ReplayFast.packedGroup 6 0x29e1f78d2300f5021e094812d1521019e09380b480c3052c0d98061037e012c014806703d6079418d807f1cba3d6c967809507ce0f8411a406780c206fc025807f00220d6401481e50dda019c0fb81c70056079c90981e11cd9019e0088359009600a40f280670e82021a033c061037e012c01481e5063600441ac80070e8e17dc161806706aa0572043c087081901860088359009601840ae80fb206607ec9cb80291e36054c0a682a70dce0794128801b0cde268c2a585f10e6e221418f955a80c300441ac854b00c2001c94388850eae015c0f285710da60752043c8e703a901861aa801106b21d04206806100ae029c0434061863e015c0f240558e82008e00380550046501402b806101620b4c99e817701be0892058c007280a0184025802f01d60d0402b819f000e33ac364854f06ae4cf40bb941b00424dec0588419025a3d7498888e101c61b9c0a082270f8a0b44155830a81d7001c02b818702720acc18f933d0436037e2fb81bb1eb90186a02800700ae067c02580c1005e01849d9823e81830efc9d982d280c3015ca0f806110be0c7c7b28eed016704b40de405580ae008c0cf832708be0c7c6b6885f1dda04b41b540238e82015ca0286c900460c9c22e941b063e153c1ab93b302b60f5447a836b0c964dec096868b11c24c440a086e700aa551c036830c80ab098c06f4023a80a05fc765824b00ae1c747fe80550d7e26dc33291710045009e02b82d30206015c16982ef003203f40868319004e4c8a00cc6ef0d9e0d1400c402f8462046c0868639022608c408d810d0c720d04364872710f21edc05980a9260e00ba059c2310236043431c8125057e3aa4059830f01d6030208dc125046226a408d853b057e0ff49eb9031249643d44678d6d058a00aa08dc125135208c41a082bf0152046c0178283048e0d5433a83fd02624a1c44188870f6a1ef43ac8265051e07140f79313047617c434e846703420f8c836413187fa14ec15f84f30a9600840b2813102fe36d40c8830e82cb1a347d085b30ffa038c7c2412584620c14092863b1d520b24017c02f063e3d7a017c45d023608c41a082bf0c7218ec086830513521b24017802785de052c1a8802706261bbc4318963050a1ce2017c1fb005e451c989411b84620afc10a90ff19d5044e7c486d50081040e369804081db3de47b581171ed9036608d94308133163c02f80990fb5032e21686ab011d02c60e1933d00810156397825e807b0364193403380d24602015cf3f00aa15dc01e803307ce00ac014824302f5016e0c980ca80ab00cc2ba804a806715dc019911d1e7500ce276805500560e3402c8f391e7a00f47a084b903920864044808b0096016c05887ed207e437474e809d0036155401940b18b9606aa019c4a5007a00ac7a085cb071a16844bb87ed0fe240fc42681cb0d1a076434a84731e86427c0198ee50226139c21287470e66146202dc04b00563d042e585a1007a3b1402d876f00ae1fb43f891e1207e213477281cb006611cc84f4055807a0f8472b8f3702d205ac78c8ee500ae480201ec02b1e8225dc6cb803d1cae05c40d380ed1e763ce479e80551e32443c1d38443218a15fc22084450fe60e0a02ac03d00563d0472b80ed1e7a069c79c81711e7625dc6cb8055083a108c263922e80ab00ac7a0803d1cae069c79c909302c900f6923802b1e823cf40c0814f1e723cec85b91151e8e1c2c7a4402b840e3cec0158e5707d6015479e80f3007a3ce202ac5750056063472b402b80563cf41f28055001e012a02ac20f005715dc1038f3b02ae084c30180b107be3ce40158055000e012c081847300523b1410e81b50fda40fc0dc85a70b563d0c8ab8f46843b25dc6cb85d50ba217647a48f451e6a0a7c905868b0602189c19f42138aee072602b817b82ee3cda058c2071e76055c1ef8f390d1a182c0588ec5039249043f7880d02f6103c3558f42839317442ec8f45200a3cd2058c68d02ae015408180b103923d0c40486a121523d142e881b4841f15d479e42078aee081a0b2c1651dc9081e1e984f083db1d1402541e98362012a0eed237038501c605a813480830de40f681e9172e0de40d88a99008207745a2905916ca01c414481f911062dcca6c8b5683d31d0c1bc41dd86f207a41bc81dd03d901061bc81e906f201040f6c745172901060208b4503bb280c0ee837880830de402081e98e862e5a020c37903622a6459881e9172a17dc190905916ca3d7402081f924fa2dcca988b5683d31d141bc41dd83624efc54c41db86960d240fb41cb875217f20e4c3a907b506e61d48376836b0ea41c941ab87520e3a0bdc3a902f5007e1e0801e83530f0c00f41a78776007a0d2c46d003d068623c801e831f0ee400f4181876e007a0b8c3b5003d055e1d9801e829f0ec400f412b875e007a08bc3ad003d03ce1d5801e81db0ef400f40e98bf6007a071c5f5003d02c6015825481431a84058408181d21cd2024c1b50391011e27481dc808310847ae402786a21bbc7f394bf008d006602084f309fa1ca40238870801f020400f400d801e009c02485c300960034841838a801b003400c93e90b86006442280270096154c02490e1242e49441e3800f073e11342cd866b0125006642280270096154c2e1804921c2485c92883c7001e13942c89399124a045c08d95d8801b)))) (q (q (ReplayFast.packedGroup 6 0xae09981932a0d008e0998023001e06c41cc8555005201e400381ad02fe064c0ca89c30a6a1ae493385150a2e1294251907917960a947fe83ef0eee123c8a4846f08d219a40b181771f65008e0d88079000e003c24387fd0312556200acb2916720d143678014803711bc93c4011800e06b40c38135021a01f43679278800f14fc38e81ad02fe1d0c02b801b00460a0c02a872f000e19747fe824b01f2004440987a304d60aec08e811911ca199415181ff2ada17841e882b5043e0084a0d82148023015c491811505d1001e3a18057035a008c14180550e5e1d040038187002204d40a681031ec500463a18741000e015c0d6814d0e86015c0cf802b035a008c14180550e5e18ac00d8741000e14fc7b185ad005e018c0cb8011011a01247a583fb07c60fa41eb8f551eb21f8c7ab4049853e08dca2283e70ca900be0d6874300460a0c02a872f1ec6015c0cf802b0c56006c06b8741000e1c740bf8e5d005e0a7c14c8f61067e0bfc78f8049261a090c0ff80c106b60b2c776819301060f947ad404980a201fc0a192a30ce255bc339821b044a1ba43d98341015a0122017c02b0b5a08ec7a58915044a1004a9d86710d9619cc0f940238e861d040038057035a061c02d872f004602bca8a802e815f1d0c3a08007035a006c47a8057015e11cc02d872f004605347ac844b0cea3d8202dc53f00b61cd2057c3052a2a058202dc1ad0e86015c3a0800700b6006cae2814d015e02d407a806d01da01ac32e874300ae1d0438e817f021208ec067861506560cfc1f282750105042602b827704e60ba449140edac5a31dc07640f5ab8a58b447640eda58a087c07640b580b602bc0d6874300ae1d04003865d0036571429f871d02fe1f5c05a819921d2204c13a806d067e08ec06792b301db0854a8a8220819f08ec20c8109134d02d602b8bca815f06b43a1805700365714b16806311d9016e0d6801b0e86015c02d806321d202ba02dc1ad003658b43a1805700b6439c057405b8e821d0c02b819f035a006c38e817f0cb619249f2833f00b602be5e5892280b70ff48748427085a01ac037806d00b208ec34b810911aa05dca9a81a280371d0c3a081ad0036008c02d80e100ae061c09a80070506501433a831f1ec2015c7d0879c80b706b43a180570e82016c003402f805e04d202dc14d1d91006e02d874311ea18ac3a0800700ae06b40c3814d003604d41828473015e4abc164867509e613e4054869b1246216c0208121019d02be3a180570a7e1c740d6817f08ba3d648238ffd085e10f422380ae803706b43a180570e82001c02d814d0e5e197447a862b0e3a545400d821900fe02d42178161283617dc23980211eba1a7c30a822710b102d6076904721763974344904c80371d0c05a80ed0976411c85d824b0cde199418b8a15022624340fe801a81db4ecc1ea40b586ae153c3a180570e3a10bc193822128360084328836b11ca04b410186fd25ba238202dc74300ae067c3158741000e06b4015810f01da05340a993230596016c05480b501ea450c1f383e90ca9054e3a18741000e015c0d682d301820acc1499515016e0c9c750933d2a520554112414d82ee0c7c16980c12a2a4cf4193410f835a1d0c02b8021021e0c7ca7c4111a8360082087d41b05a503b61fe872f0e8614fc38e817f00ee155435682cf039a13c41d180ed021e143204dc09b278103ee0938111026103de07b80fa827f060c00d41398c2a00748114129800a07b421f4005800a04c431b804b035e0bac094804081d70c7c075400582620d5c00241318262280409f8a7502724ecc52b4139827229240f489eb0262234c5004139809606c44f581390e8629d209fc743009504e6aa78a6c826306bc025412ba2724622093c04b024e1d0c51941279456012c0d894b503ed039ead4822c809b1244025848f01ce0494233804c824b066c00b40e781ce01cc24780950922012c007910080e71a1424781fb136a01ca073c49100ae124434680fd0e46123c0734113828a082202dcea100b63bb2008d17f06c1002602b81ad012e002400884ed1de104063a08029035a025c00481f081bf095c9f29198816b3a847ac81011d91019e0338060810306840d2813e809b153c00788a2803b182400e84f10101007600e80df0b6215e42bb8fd2803b182489a80810af216dc06f8f3d024a16cc30485b5003a02042d88337016a3f541638fbb1c2e1634089870d1fae0e1402694232199044e31c86370d9a16ba05ac7430103037c2db85b10b66181c304874701020f2c02581131e7a018404b817d0169049606f85b10b66181c30481250e8e044c7cd412581be049a00ec0df0c0e001c00e8125024f15e47cd401d8c0e001c2da85b10b66049409380c310a615e40d8833701a2007409f41278c0e16cc2d885b50b6e037c00382bf0af23cf419b82c7058a04fc7e08f13082a016c75d41258aee001a08dcfbb1d1604ac7e441139352125a075c6cf06e9037e06f86070c1203ac07dc13f034a10fa075c5b10b6a119c30380df066e001a06fc0eb0c1203dc0d085f101be07a44f5804b14da1b34947887110ee3f9c3ab87130dce1bbc52b81af14024ca499382711471037e30481a10096119c06f40eb8c1203dc0d084670b6a16c40258743066e29d206fc5b50b620cda058c45700b10216190808502e5) (q (ReplayFast.packedGroup 6 0x174005806100c6133c874868901310186005845700ba10b400d83ef00e5002e02e83fd005600d4008802d00aa2154037803f000601ac87884cf0b26002c04d809f0b621e9c030803d06ca47b43119149261a593204fc05d085a01540088035005a0ff442a806b099e023e00d808e80c30184847803d0891026e01e833880d701bc13a905f0131017601a801100ba01f4021809b21d201ac031801b225e576204dc00317a6163c7fe811d00bd026601a80c72136193450a858e811b01f46a380168027389400991de8107177c0034081810e0102012c02519b605145cd407f941604a44ee407d805600bc8f44037806e01e601f8018806f008c00d8f6e800300dc015805123d2018c87485b1009e0002039c11b00e63a040798e8680e7046c0ab818f1f6d01c64c1821080930124038813f00ed01c60158185202d014e02980070a2a3312029c049000e04e4029406d800e04e453b406780ce3eec7db814f1f89019e0338fc9022e3f42033c0f303023f3a000c09900010186055800080bf017c000405d88ea000202dc0bb0001011e023800080af276c00040558fb60002028c88f000101364a180008097231c00040498aa20002022c4e9000100fe3a28000807b1d0c0004035835e0002017c489000100b62b58000805714dc000402980020e643a94027891a0002011c579000100762ba8000803715dc0004019810203dc0984017a0ba0002008c1b100030004025400981c603aa003c615003a1832000c0090366008c00c802902ee0044011802902ee001c0008205044a1b3c74d4001803200a40038001056600bc11e4001803200a40158023009a006c0bb8001000e071c12983490182506c0838e5d11be025400b81f500ba21c40e0401b804600a40bb80070032006a011c02b004600b4013933d0249009e0288023006a00b401380190506038401e83330aaa4a8c20086e70cde0c2410680df2102080c10084030fd500f601680e106a60a0c028802b004606cc877803502f2012400c80290ffe00f42c6833f05564fe420087930cde00fc022823d2b56094a022cfed003200a40e095ab01cd00fe29e82f0807b00b4070828300a200ac01a802706fa015a01ac0510092041c0168051009200a401a803d27b61e644449088806b00b499e8022805b00a402882d3005a1b3c18f80491d35008e02880290182008c01f82ee804700ac34680fd0e46014401a81070aaa00a406080270032008c11f804510e23fac7f381f5142203c49e0932707420e941d180d70cde02dc0d2837107f21faa022c02b003208fc34680fd29da0dba011c02b0d1a03f4028814b005203041a2802300020ab402a804480a30404015402780560064233848f009a122c0168027035a018405c81db00ce003c23e402780560134016801904620d242458305266201440398026805b0024024802c80a3002422e4049800e06ca00cc0090366001c01580292bfa00640388305005a56a443b8781005201c4004831f036600040ba812d008100660158019001206cc0038029024600f4070804d009257f400080510526153c200948f114619bc01881a500af1554a4383990c1631dc87c40518032002401581b3000e00a4091803d06aa01441a280e102f2006400481b300024fe404d92a30f2602a43738fed051a55940db40518056006400481b3000e00a4091803d01c20134afe800104a610cca47854f27f2026c18f803111461e640548e5d034a222411a83e1072101260158019005205dc00481b3000e048c01e80010092038472e95231d9101260158029001206cc00380dd00e211fc016802f8cda088a00cc02b0d1a03f4014802f03660304afe804900a20064015868d01fa00a401780c1036657f402882ad068a00040118055828a01543be80b302d901560a2872300520674097803c80a300ac34680fd005200bc06082ef074214c481588711fd64fe40eb83d4809300ac34680fd008a0bbc1d085310a8640aa022c02b0d1a03f400c895d0b7e1f3c2799298806b00a401184b908e2057c01a87031e5900fe015868d01fa4ecc00c402f835a052a016c009021900ae0228009036500060158079005a0124015807902660654000810a805b00ac03c802d005e1d9c000402f805601e40244001805600040d6802f007e0662016cf1f2c8600ae0d8800109d9008e18f8319077d00060d88057000206c4003846f0cda3b4c07f8ead0326185a000c001036206b400380d700ae05dc03f8215044a08140e1812d204e48dc2c28329005a21c2000c1b10052008c03c84f10056014429e800103260ff424387fd16de0dfc3d68518800314f40cc80c5000101460d8802309e20144247860b036201e41218845174901460d88045800e1d1a015c1b10052001c336846f035a2f2c30b40018a7a0004a0883fd090e1ff4ae6920b0475008e00381b100fe008c1028029044a00ac0d6821501ae4f043c98fed03b9008e0d88029001e00ac0118079035a0144099804503f658b42aa83990276036a022c23b0482011499d405180f2008c015800f036200a40008007035a027cb168399014e123c3a34001835a000406494111796062c1cb40018a7a06b40bf80011a2a066405f80c500da4d1463b400180a20114000813b00ed014611d81fb179500ae03c802a8093064caee402f80f2541a011c0790046) (ReplayFast.packedGroup 5 0x3c002407788aa001203ac8df000901c69fc8004805b00b442a406d81c2001202dc1050009015601f897880a300fc6714049807e2c52018c03f0061011e01f8ba2806700fc0614019807e2b6a009c03f1645003601f8a9e801300fc6484005801a00d4008803d00fe506c0728043007e00d40068011007a01fca0d80e50012001421f801901c6004c0a0801b00da0182009c03f087e00340988533291224ec08f87931486294c3c38fed03f203ea004c005007a27d2002c03f001a04c421f8723000a14c403f83572836153c072801313ca40ac4388fe7008e0022009c03f087e0034391807f000a4ecc4f381310a6218dc1e68fed0e4a1b344f6400d801a004a00bc04502b25212006c00d01ca00d4008941b00822774a5a803d14150036005803d0066004401a8017141600344ee401785620f343c3804913ea287c53e845905da049c05481d3002e010c32740499fda0ac488389ed0d9a540c3158043039e01f2019c01103bd004e01a807b0066004c02a801b00e1004e01f803500f600f4017839901060e942c6801100b6004c0278074802700fc21f80e30986004c7ee4033a21600cc1cc83a509a616340244033a216015402895c9268201dc25280330b1a21fc039405b80b61bbc04894b514c101ee069802480cf006c03340498056012203bc02b041501d6015807680271344009406787da019a014c0450051016602286b8804f009c02c4073808a440a018c031163501be01f8c0280d700fc55a4033830600ca034c03f0c29018e296831f025a40ac7ff817480c3008c7e8405f803600bc74540258042017c01e80110292051c549821716f641645b080610242059c43386c900c600fc01240639c964efc05e8b3f0016212c595406196f641645b082eb28a63fec31586c90f121e04a3d8b2b10a600fc05140018002005a02fc15f0e063c9202ec26100c9016e3778a5880b3011498e404386ae016a019c71f094e017a006d4b50081002e019800d0432456c0058e5900d246e2019c00d005e00ac10c91cf0066010c017808e8087086403e800d0bbe0742006c21900aa010c03e91ef0019010e00d8051043210e40178055043201ec352833c801b0144017802b239e0f4402c400b8432002c006915b04320034017802b00fa473c00d85b1008600bc0658d3080874854005400d843200340058075005e00ac10f91b92302473a006c00b001a0232005c051200a0152001c09d0022002cae380cd0086023c00580112b8e00d401f93ff01a200f404e80cd0086078c030805d204a000c125911b0b621e9c00d833f05fe5762030c02d2346120402c405d814202c2005c0350022))) (q (q (ReplayFast.packedGroup 4 0xf4002800b0f961aecb0880288017003c38186bb0016004c8968e928027003c00587030d7600d41819063007a50da007c035001e001c009806500ba418c0c182b70612080c1f991fd0015004e01a800f000e48e4005400f801e00140268035000a0364039400f800a005c01e866d2bfe48e483d81510022008c9e6804f07e647f2005c03d0cd9001e01280010dda22aa002c011007a000401a8041001a002c0958005000e01ecaff82e516da52d4548400d800200d400694b5008d002e000812b006a010415f831f025a1b4c3368f048013006c78b40018222010c00080050046006c01f4005800a038c00d806080030004008801d0086003c00493b300aa4cf400c801f007a004a004c06b012a01a400580e9001201e4746401fa7660154007806d25461b9c00f8141247201240318032803f01c43ca8781276601540078485010a05bc18f806b024200cc31681f703b601d200ed41b0061000601e80010086506c0834001800200da004c01d1d1d0006017819b00ae012ca0d87f50042010c2c6800f00120014071801f0352017c1c683690002019a004d41b0042010c9d983fd001600bc01e802b033601bc028933d0012006c036803f08024a8c3378ed7005a547c21895dc807f00fc0294007807e001a03dc03f01dd00160d08004801f) (ReplayFast.packedGroup 3 0x2c01e8007003202940048001006a002c003801900220202003c035001a00440059063012e001c15882331d250036130800b000a00d4007800d00264b840039431008a138c1eb80928027003c00d8016801b000401a8041001600f40078011001a004c00e9105003e029400a83210bee3eba00ac001006a004401e8013003e008409e8014803f003c009800b25c21c0a00ec00b006a005c00cd2e1000d005e0008011006a0104005803d002d004e000800f002200d4020800b007a00140228013002f02940438f168027003c00592e1002600ec1724013806a0984a188005215e009a007c2610072004409b400b801e)) (q (ReplayFast.packedGroup 1 0x403b80031ede016c75240018022003400380050002022c06a930f00b1001e0028001008a00d400680890016005c17092e120a22fc2000c001006a) (ReplayFast.packedGroup 0 0x8c00d80011cca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40827 : (runProg 6 (evenMask 217) (s40827,get4 s40827 0) p40827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h63 h64 h72 h76 h80 h96 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u128 (R u96 (R u80 Z1642 80) 96) 128)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s40827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,(R Z4775 u72 72),Z970,Z970⟩,⟨(R u109 Z1906 109),Z5410,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2661,Z6560,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z159 12),Z3881,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4890 u72 72),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2053 u39 39),(R Z5567 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2819 103),(R Z6841 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z357,Z4208,Z357,Z357⟩,⟨Z1401,Z5152,Z1401,Z1401⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5797 u106 106),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7243 u92 92),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4480,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1754,Z5271,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,(R (R (R Z7671 u24 24) u44 44) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,(R Z4799 u72 72),Z997,Z997⟩,⟨Z1957,Z5441,Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z6620,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4012 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1195 u88 88) u95 95),Z5071,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2107,Z5612,Z2107,Z2107⟩,⟨Z2867,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z459,Z4273,Z459,Z459⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5185,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2329,Z5855,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7336 u24 24) u44 44) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4583,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1800,Z5305,Z1800,Z1800⟩,⟨(R u49 Z2525 49),(R Z6408 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,(R Z7708 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4822 u72 72),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2008 103),(R Z5489 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2757,(R Z6753 u92 92),Z2757,Z2757⟩⟩,⟨⟨Z283,Z4125,Z283,Z283⟩,⟨Z1309,Z5093,Z1309,Z1309⟩,⟨(R Z2212 u44 44),(R Z5665 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2933 113),(R Z7019 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4334,Z512,Z512⟩,⟨(R u29 Z1505 29),Z5212,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u106 106),Z6000,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R (R Z7506 u24 24) u88 88),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4666 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1843 u44 44),Z5338,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2557 113),(R (R Z6462 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3559,Z7745,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1113,(R Z4847 u72 72),Z1113,Z1113⟩,⟨(R u103 Z2027 103),Z5519,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2780,(R (R Z6820 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z308,(R Z4164 u106 106),Z308,Z308⟩,⟨(R (R Z1356 u92 92) u94 94),Z5117,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2238,Z5700,Z2238,Z2238⟩,⟨(R (R Z2996 u106 106) u124 124),Z7183,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4401,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5235,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6092,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3351,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z927,(R Z4753 u72 72),Z927,Z927⟩,⟨Z1859,Z5376,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R Z6508 u44 44) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R Z4780 u72 72),Z980,Z980⟩,⟨Z1924,Z5422,Z1924,Z1924⟩,⟨Z2670,(R Z6573 u44 44),Z2670,Z2670⟩⟩,⟨⟨Z177,Z3885,Z177,Z177⟩,⟨Z1164,(R Z4899 u72 72),Z1164,Z1164⟩,⟨(R u103 Z2058 103),Z5573,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2832 103),Z6850,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4227 u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1408 u92 92) u95 95),Z5159,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2316 109),Z5803,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3051 u127 127),Z7249,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4495,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1762 u106 106),Z5279,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2511 113),(R Z6268 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,(R (R Z7679 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R Z4804 u72 72),Z1004,Z1004⟩,⟨Z1967,Z5449,Z1967,Z1967⟩,⟨Z2731,(R Z6640 u44 44),Z2731,Z2731⟩⟩,⟨⟨Z247,(R (R Z4024 u72 72) u106 106),Z247,Z247⟩,⟨(R Z1200 u95 95),Z5076,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R Z2133 u106 106),Z5623,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u128 Z2874 128),(R (R Z6977 u24 24) u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u12 Z472 12),Z4280,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1473 29),Z5195,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z5978,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7346 u44 44) u92 92),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4600,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1818,(R Z5320 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2529 49),Z6428,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,(R (R Z7716 u44 44) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1050 29),(R Z4829 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2012 103),Z5495,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2768,Z6760,Z2768,Z2768⟩⟩,⟨⟨Z293,Z4133,Z293,Z293⟩,⟨Z1323,Z5098,Z1323,Z1323⟩,⟨Z2222,(R Z5673 u106 106),Z2222,Z2222⟩,⟨Z2946,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z522 12),Z4348,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),Z5217,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6008,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3317,(R (R Z7510 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z900,Z4680,Z900,Z900⟩,⟨Z1847,(R Z5345 u106 106),Z1847,Z1847⟩,⟨(R u49 Z2577 49),(R (R Z6470 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3566,(R Z7769 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),(R Z4864 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2041,Z5527,Z2041,Z2041⟩,⟨Z2784,(R (R Z6825 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z323 u39 39),Z4175,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1368,Z5122,Z1368,Z1368⟩,⟨Z2273,Z5756,Z2273,Z2273⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7216 u92 92),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u12 Z573 12),Z4408,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1712,Z5242,Z1712,Z1712⟩,⟨(R u128 Z2467 128),Z6172,(R u128 Z2467 128),(R u128 Z2467 128)⟩,⟨Z3361,(R (R Z7644 u24 24) u88 88),Z3361,Z3361⟩⟩,⟨⟨Z932,(R Z4758 u72 72),Z932,Z932⟩,⟨Z1863,(R Z5383 u106 106),Z1863,Z1863⟩,⟨(R u113 Z2615 113),(R Z6528 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R Z4787 u72 72),Z984,Z984⟩,⟨Z1937,Z5427,Z1937,Z1937⟩,⟨Z2677,Z6580,Z2677,Z2677⟩⟩,⟨⟨(R Z190 u72 72),(R Z3983 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1171 u24 24),Z5060,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2064 103),Z5582,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2843,(R Z6865 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z408 1),Z4237,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1416 12),(R Z5172 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2320 109),Z5812,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3067 60),(R Z7265 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z696,Z4499,Z696,Z696⟩,⟨(R Z1787 u39 39),(R Z5292 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2515 113),Z6284,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,(R Z7689 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1015 u24 24),(R Z4809 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1972,Z5468,Z1972,Z1972⟩,⟨Z2743,Z6664,Z2743,Z2743⟩⟩,⟨⟨Z259,(R Z4032 u72 72),Z259,Z259⟩,⟨(R u93 Z1281 93),Z5082,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2159 u44 44),(R Z5636 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u128 Z2883 128),(R Z6987 u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z491,Z4296,Z491,Z491⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5201 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2337 45),(R Z5986 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3196 128),(R Z7370 u44 44),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4608,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1824,Z5327,Z1824,Z1824⟩,⟨(R u113 Z2549 113),Z6444,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3512,(R Z7723 u92 92),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R Z4834 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2019 103),Z5504,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2772,Z6771,Z2772,Z2772⟩⟩,⟨⟨(R Z297 u72 72),Z4144,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1330,Z5105,Z1330,Z1330⟩,⟨Z2229,Z5678,Z2229,Z2229⟩,⟨(R u60 Z2961 60),(R (R Z7114 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z554,Z4372,Z554,Z554⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5223,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2409 109),Z6036,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R (R Z7572 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z908,Z4694,Z908,Z908⟩,⟨Z1851,Z5353,Z1851,Z1851⟩,⟨(R u49 Z2587 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3575,(R Z7797 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,(R Z4871 u72 72),Z1127,Z1127⟩,⟨Z2045,Z5546,Z2045,Z2045⟩,⟨(R u63 Z2789 63),(R Z6830 u92 92),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4190,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1376,Z5129,Z1376,Z1376⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5770 u106 106),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3009 60),(R (R (R Z7231 u24 24) u44 44) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4444 u106 106),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1729,Z5249,Z1729,Z1729⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6208 u44 44),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3385,(R (R Z7661 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z941,(R Z4763 u72 72),Z941,Z941⟩,⟨Z1867,(R Z5397 u106 106),Z1867,Z1867⟩,⟨Z2628,Z6538,Z2628,Z2628⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R Z4793 u72 72),Z989,Z989⟩,⟨Z1946,(R Z5436 u106 106),Z1946,Z1946⟩,⟨(R u49 Z2682 49),(R Z6604 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3992 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R Z5066 u106 106),Z1186,Z1186⟩,⟨Z2083,Z5594,Z2083,Z2083⟩,⟨(R (R Z2862 u24 24) u64 64),Z6912,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4248,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5178,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2324 109),(R Z5843 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7308 u24 24) u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4564 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u103 Z1796 103),Z5298,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R Z7699 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R Z4817 u72 72),Z1031,Z1031⟩,⟨Z1976,Z5476,Z1976,Z1976⟩,⟨Z2749,Z6704,Z2749,Z2749⟩⟩,⟨⟨Z267,(R Z4043 u72 72),Z267,Z267⟩,⟨(R u93 Z1293 93),Z5088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z5643,Z2189,Z2189⟩,⟨(R u49 Z2907 49),Z7011,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4316,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1496 93),Z5206,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z5992,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7502 u24 24) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4655 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,(R Z5333 u106 106),Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,Z7735,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R (R Z4842 u72 72) u106 106),Z1095,Z1095⟩,⟨(R u103 Z2023 103),(R Z5514 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2776,(R (R Z6806 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z302,Z4156,Z302,Z302⟩,⟨Z1343,Z5110,Z1343,Z1343⟩,⟨Z2234,Z5693,Z2234,Z2234⟩,⟨Z2990,(R Z7152 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z558,Z4388,Z558,Z558⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5229,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6056 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3335,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z923,Z4715,Z923,Z923⟩,⟨Z1855,Z5358,Z1855,Z1855⟩,⟨(R u49 Z2591 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3595,Z7803,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z4884 u72 72) u106 106),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2049,Z5554,Z2049,Z2049⟩,⟨(R u63 Z2805 63),(R Z6834 u92 92),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u103 Z345 103),Z4200,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1383,Z5134,Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z5779,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 Z3018 63),(R Z7239 u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4462,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,Z5254,Z1736,Z1736⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6220,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3395,(R (R (R Z7667 u24 24) u44 44) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z962,(R Z4769 u72 72),Z962,Z962⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨Z2647,(R Z6544 u44 44),Z2647,Z2647⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3674,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z971,(R (R Z4777 u72 72) u106 106),Z971,Z971⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5413,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2664,Z6564,Z2664,Z2664⟩⟩,⟨⟨Z160,Z3882,Z160,Z160⟩,⟨Z1148,(R Z4892 u72 72),Z1148,Z1148⟩,⟨(R Z2055 u39 39),(R Z5568 u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2820,Z6842,Z2820,Z2820⟩⟩,⟨⟨Z360,Z4215,Z360,Z360⟩,⟨Z1402,Z5153,Z1402,Z1402⟩,⟨(R u109 Z2313 109),(R Z5798 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7244 u92 92),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4487 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1759 u106 106),Z5272,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2508 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3439,(R (R Z7673 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,(R Z4800 u72 72),Z998,Z998⟩,⟨Z1961,Z5445,Z1961,Z1961⟩,⟨(R u113 Z2714 113),Z6624,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4013 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1196 u88 88) u95 95),Z5073,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u109 Z2121 109),Z5615,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2868 128),(R (R Z6974 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z460 12),Z4276,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1468 29),Z5188,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z5858,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R (R Z7339 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z748 u16 16),Z4584,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1808 103),Z5308,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2526 49),Z6412,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R (R Z7712 u44 44) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4824 u72 72),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2009 103),(R Z5490 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2762,Z6756,Z2762,Z2762⟩⟩,⟨⟨Z290,Z4126,Z290,Z290⟩,⟨Z1310,(R Z5095 u106 106),Z1310,Z1310⟩,⟨Z2217,Z5667,Z2217,Z2217⟩,⟨(R u113 Z2934 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4336,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1506 29),Z5213,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,(R Z6001 u44 44),Z2382,Z2382⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z7507 u24 24) u88 88),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4667 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1844 u44 44),Z5340,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2558 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3561,Z7746,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z4859 u72 72),Z1114,Z1114⟩,⟨(R u103 Z2028 103),Z5523,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2781,(R (R Z6821 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z314,Z4167,Z314,Z314⟩,⟨(R Z1358 u94 94),Z5118,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2239,Z5703,Z2239,Z2239⟩,⟨(R Z2997 u106 106),Z7184,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z563 u76 76),Z4402,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5238,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6122 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3352,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z928,(R Z4754 u72 72),Z928,Z928⟩,⟨Z1860,Z5377,Z1860,Z1860⟩,⟨(R u113 Z2612 113),(R Z6512 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R Z4782 u72 72),Z981,Z981⟩,⟨Z1930,(R Z5424 u106 106),Z1930,Z1930⟩,⟨Z2673,(R Z6574 u44 44),Z2673,Z2673⟩⟩,⟨⟨Z183,Z3886,Z183,Z183⟩,⟨Z1167,Z5057,Z1167,Z1167⟩,⟨(R u103 Z2059 103),Z5575,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2835 u127 127),(R Z6856 u44 44),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4232,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5160,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u109 Z2317 109),Z5805,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3054 60),(R Z7250 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4496,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1763 u106 106),Z5280,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2512 113),Z6270,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R (R Z7680 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R (R Z4806 u72 72) u106 106),Z1005,Z1005⟩,⟨Z1968,Z5450,Z1968,Z1968⟩,⟨Z2734,(R Z6644 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z249,(R Z4025 u72 72),Z249,Z249⟩,⟨Z1254,Z5078,Z1254,Z1254⟩,⟨Z2156,(R Z5632 u106 106),Z2156,Z2156⟩,⟨(R u128 Z2877 128),(R (R Z6978 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4288 u106 106),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1474 29),Z5196,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z5980,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7348 u92 92),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z776 u95 95),Z4602,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1819,Z5321,Z1819,Z1819⟩,⟨(R u49 Z2530 49),Z6432,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,(R Z7718 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3794,Z87,Z87⟩,⟨(R u93 Z1070 93),(R (R Z4831 u72 72) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2013 103),Z5497,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2769,Z6766,Z2769,Z2769⟩⟩,⟨⟨(R Z294 u72 72),Z4135,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1327,Z5100,Z1327,Z1327⟩,⟨Z2223,Z5674,Z2223,Z2223⟩,⟨(R u60 Z2950 60),(R (R Z7110 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z531,Z4353,Z531,Z531⟩,⟨(R u29 Z1510 29),Z5218,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6016,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3318,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z901,Z4687,Z901,Z901⟩,⟨Z1848,Z5346,Z1848,Z1848⟩,⟨(R u49 Z2578 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3570,Z7770,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),(R Z4866 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2042,Z5528,Z2042,Z2042⟩,⟨Z2785,(R (R Z6826 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R Z324 u39 39),Z4176,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1369,Z5123,Z1369,Z1369⟩,⟨(R (R Z2290 u76 76) u106 106),Z5757,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7224,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u12 Z579 12),Z4416,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1723,Z5243,Z1723,Z1723⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z6186 u24 24) u88 88),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3372,(R (R (R Z7645 u24 24) u44 44) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z933,(R Z4759 u72 72),Z933,Z933⟩,⟨Z1864,Z5385,Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6533,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R Z4789 u72 72),Z985,Z985⟩,⟨Z1940,Z5429,Z1940,Z1940⟩,⟨(R Z2678 u124 124),Z6588,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z191 u76 76),(R Z3984 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1172 u24 24),Z5061,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2068,(R Z5591 u106 106),Z2068,Z2068⟩,⟨Z2846,(R (R Z6889 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),Z4239,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R Z5173 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),(R Z5838 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7269,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4500,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1788 u39 39),(R Z5293 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),Z6286,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,(R (R Z7690 u44 44) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,(R Z4811 u72 72),Z1018,Z1018⟩,⟨Z1973,Z5471,Z1973,Z1973⟩,⟨Z2744,Z6668,Z2744,Z2744⟩⟩,⟨⟨Z261,(R Z4035 u72 72),Z261,Z261⟩,⟨(R u93 Z1286 93),Z5083,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2160 u44 44),Z5638,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2889 u88 88),(R Z6990 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z502,Z4306,Z502,Z502⟩,⟨(R u93 Z1493 93),Z5202,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R Z5988 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3198 128),(R Z7381 u44 44),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4615,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1825,Z5328,Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R (R (R Z6449 u24 24) u88 88) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3527,(R Z7724 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R Z4836 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2020 103),Z5509,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2773,(R Z6772 u44 44),Z2773,Z2773⟩⟩,⟨⟨Z298,Z4151,Z298,Z298⟩,⟨Z1333,Z5106,Z1333,Z1333⟩,⟨Z2230,(R Z5688 u106 106),Z2230,Z2230⟩,⟨(R u60 Z2962 60),(R (R Z7115 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z555,Z4376,Z555,Z555⟩,⟨(R u29 Z1567 29),Z5225,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6046,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3328,(R (R Z7575 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z920,Z4696,Z920,Z920⟩,⟨Z1852,Z5354,Z1852,Z1852⟩,⟨(R u49 Z2588 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,(R Z7798 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1128,(R Z4872 u72 72),Z1128,Z1128⟩,⟨Z2046,Z5549,Z2046,Z2046⟩,⟨(R u63 Z2792 63),(R Z6831 u92 92),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u103 Z342 103),Z4192,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,(R Z5131 u106 106),Z1380,Z1380⟩,⟨(R u45 Z2297 45),(R Z5772 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 Z3011 63),(R (R Z7233 u24 24) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4451,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1730,(R Z5251 u106 106),Z1730,Z1730⟩,⟨(R u128 Z2478 128),Z6210,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3388,(R (R Z7662 u24 24) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z958,(R Z4764 u72 72),Z958,Z958⟩,⟨Z1868,(R Z5398 u106 106),Z1868,Z1868⟩,⟨(R u60 Z2642 60),Z6540,(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,(R Z4794 u72 72),Z991,Z991⟩,⟨Z1948,Z5437,Z1948,Z1948⟩,⟨(R u49 Z2693 49),Z6606,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z218,(R Z3996 u72 72),Z218,Z218⟩,⟨Z1187,Z5067,Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z5596,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6927,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1427 12),Z5179,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2325 109),(R Z5845 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7323,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z724,Z4568,Z724,Z724⟩,⟨(R u103 Z1797 103),Z5299,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,(R (R Z7705 u44 44) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4819 u72 72) u106 106),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 Z2004 103),Z5477,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2750,(R (R Z6719 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z270,(R Z4044 u72 72),Z270,Z270⟩,⟨(R u93 Z1299 93),Z5089,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z5645,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z7013,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4320,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),Z5208,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z5993,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7503 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4656 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1834,Z5334,Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3538,(R Z7741 u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,(R Z4843 u72 72),Z1101,Z1101⟩,⟨(R u103 Z2024 103),Z5515,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2777,Z6809,Z2777,Z2777⟩⟩,⟨⟨Z303,(R Z4161 u106 106),Z303,Z303⟩,⟨Z1353,Z5111,Z1353,Z1353⟩,⟨Z2235,Z5694,Z2235,Z2235⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7155 u44 44),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4395 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5230,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6062,Z2435,Z2435⟩,⟨Z3337,(R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z924,Z4716,Z924,Z924⟩,⟨Z1856,Z5361,Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3596,(R Z7820 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3878,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4885 u72 72) u106 106),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2050,Z5555,Z2050,Z2050⟩,⟨(R Z2810 u39 39),(R Z6836 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z346 103),Z4203,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1384,Z5136,Z1384,Z1384⟩,⟨(R u45 Z2303 45),Z5781,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3041,(R Z7240 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4474,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1737,Z5256,Z1737,Z1737⟩,⟨(R u49 Z2490 49),Z6224,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3399,(R (R (R Z7668 u24 24) u44 44) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z967,(R Z4770 u72 72),Z967,Z967⟩,⟨(R Z1894 u39 39),Z5404,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u60 Z2648 60),Z6546,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R Z4778 u72 72),Z972,Z972⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5418,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2666,Z6569,Z2666,Z2666⟩⟩,⟨⟨(R u12 Z161 12),Z3883,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1160,(R Z4894 u72 72),Z1160,Z1160⟩,⟨Z2056,(R Z5570 u106 106),Z2056,Z2056⟩,⟨(R u103 Z2823 103),Z6848,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z366,Z4216,Z366,Z366⟩,⟨Z1406,Z5155,Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z5800 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),(R Z7245 u92 92),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4488 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1760 u106 106),Z5275,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2509 113),(R Z6252 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,(R (R Z7674 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨Z999,(R Z4801 u72 72),Z999,Z999⟩,⟨Z1962,(R Z5447 u106 106),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z6630 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4016 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1198 u88 88) u95 95),Z5074,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u109 Z2122 109),Z5620,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 Z2871 128),(R (R (R Z6975 u24 24) u44 44) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z469,Z4277,Z469,Z469⟩,⟨(R u29 Z1470 29),Z5193,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z5864,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7341 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z750,(R Z4595 u106 106),Z750,Z750⟩,⟨(R u103 Z1809 103),Z5317,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2527 49),Z6416,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3496,(R (R Z7714 u44 44) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R Z4826 u72 72),Z1042,Z1042⟩,⟨(R u103 Z2010 103),(R Z5492 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2763,(R Z6757 u44 44),Z2763,Z2763⟩⟩,⟨⟨Z291,Z4128,Z291,Z291⟩,⟨Z1321,Z5096,Z1321,Z1321⟩,⟨Z2219,Z5668,Z2219,Z2219⟩,⟨(R u113 Z2939 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4343 u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1507 29),(R Z5215 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R Z6004 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7508 u24 24) u88 88),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z883,(R Z4668 u106 106),Z883,Z883⟩,⟨Z1845,Z5342,Z1845,Z1845⟩,⟨Z2575,(R (R (R Z6466 u24 24) u44 44) u88 88),Z2575,Z2575⟩,⟨Z3563,(R Z7748 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),(R (R Z4861 u72 72) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2029 103),(R Z5525 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2782,(R (R (R Z6822 u24 24) u44 44) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z317,Z4171,Z317,Z317⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5120 u106 106),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2240,(R Z5754 u106 106),Z2240,Z2240⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7203 u24 24) u88 88),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4403,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5240 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6124 u24 24) u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3357,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z930,(R Z4755 u72 72),Z930,Z930⟩,⟨Z1861,Z5378,Z1861,Z1861⟩,⟨(R u113 Z2613 113),(R Z6520 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z4784 u72 72),Z982,Z982⟩,⟨Z1931,Z5425,Z1931,Z1931⟩,⟨(R Z2675 u124 124),(R Z6576 u44 44),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z3979 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1169 u24 24),Z5058,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2061 103),Z5577,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2840,Z6857,Z2840,Z2840⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4235,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1411 u92 92) u95 95),Z5161,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u109 Z2318 109),Z5807,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3056 60),Z7254,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4497,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1765,Z5281,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6272,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3456,(R (R Z7683 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R Z4807 u72 72),Z1009,Z1009⟩,⟨Z1969,Z5452,Z1969,Z1969⟩,⟨Z2736,(R Z6648 u44 44),Z2736,Z2736⟩⟩,⟨⟨Z250,(R Z4028 u72 72),Z250,Z250⟩,⟨(R u29 Z1255 29),Z5079,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2157 u44 44),(R Z5633 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2878,(R (R Z6979 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z475 12),Z4294,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1475 29),Z5198,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),(R (R Z5982 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3183 u61 61),(R Z7351 u92 92),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4603,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1821,Z5322,Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z6436,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,(R Z7719 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u93 Z1076 93),(R Z4832 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2015 103),Z5499,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2770,(R Z6768 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R Z295 u72 72),Z4136,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1328,Z5102,Z1328,Z1328⟩,⟨Z2224,Z5675,Z2224,Z2224⟩,⟨(R u60 Z2958 60),(R (R (R Z7111 u24 24) u44 44) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z550,Z4356,Z550,Z550⟩,⟨(R u29 Z1564 29),Z5220,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6020,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3321,(R (R Z7570 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z906,Z4688,Z906,Z906⟩,⟨Z1849,Z5347,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R (R Z6474 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z7771,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1120,(R (R Z4869 u72 72) u106 106),Z1120,Z1120⟩,⟨Z2043,Z5530,Z2043,Z2043⟩,⟨Z2786,(R (R Z6827 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z325 u39 39),Z4183,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1370,Z5125,Z1370,Z1370⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5759,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4436,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1724,Z5245,Z1724,Z1724⟩,⟨(R u128 Z2473 128),Z6194,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3375,(R (R (R Z7653 u24 24) u44 44) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z934,(R (R Z4761 u72 72) u106 106),Z934,Z934⟩,⟨Z1865,Z5386,Z1865,Z1865⟩,⟨(R u113 Z2617 113),Z6534,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R Z4790 u72 72),Z986,Z986⟩,⟨Z1943,Z5433,Z1943,Z1943⟩,⟨(R Z2679 u124 124),Z6596,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z3986 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1173 u24 24),Z5063,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2073,Z5592,Z2073,Z2073⟩,⟨Z2852,(R (R Z6905 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),Z4240,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1421 12),(R Z5174 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2322 109),(R Z5839 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7274 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u80 Z710 80),Z4508,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1789,(R Z5294 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6288,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,(R Z7691 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,(R Z4813 u72 72),Z1019,Z1019⟩,⟨Z1974,(R Z5474 u106 106),Z1974,Z1974⟩,⟨Z2747,Z6680,Z2747,Z2747⟩⟩,⟨⟨Z262,(R Z4036 u72 72),Z262,Z262⟩,⟨(R u93 Z1287 93),Z5084,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,Z5639,Z2161,Z2161⟩,⟨Z2893,(R Z6994 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R Z506 u76 76),Z4308,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1494 93),Z5203,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z5989,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3209 u94 94),(R (R Z7489 u24 24) u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4616,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z5330,Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,Z7733,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),(R Z4839 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2021 103),Z5511,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2774,Z6774,Z2774,Z2774⟩⟩,⟨⟨(R Z299 u72 72),Z4152,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1341,(R Z5108 u106 106),Z1341,Z1341⟩,⟨Z2231,(R Z5689 u106 106),Z2231,Z2231⟩,⟨Z2965,(R (R Z7116 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z556,Z4384,Z556,Z556⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5226,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6052,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3331,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z921,Z4702,Z921,Z921⟩,⟨Z1853,(R Z5356 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2589 49),(R (R Z6482 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3591,(R Z7800 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,(R Z4874 u72 72),Z1131,Z1131⟩,⟨Z2047,(R Z5552 u106 106),Z2047,Z2047⟩,⟨(R u63 Z2796 63),(R (R Z6832 u44 44) u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z343,Z4194,Z343,Z343⟩,⟨Z1381,Z5132,Z1381,Z1381⟩,⟨(R u45 Z2298 45),Z5775,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 Z3012 63),(R (R Z7234 u24 24) u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4452,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1734,Z5252,Z1734,Z1734⟩,⟨(R u80 Z2479 80),Z6212,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3392,(R (R Z7663 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z959,(R Z4766 u72 72),Z959,Z959⟩,⟨Z1869,(R Z5399 u106 106),Z1869,Z1869⟩,⟨(R u60 Z2645 60),(R Z6541 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,(R Z4795 u72 72),Z992,Z992⟩,⟨Z1951,Z5438,Z1951,Z1951⟩,⟨(R u49 Z2694 49),Z6608,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4004 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,Z5068,Z1190,Z1190⟩,⟨(R u45 Z2089 45),Z5608,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6947 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4256,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1428 60),Z5181,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2326 109),(R Z5848 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7325 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),Z4575,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 Z1798 103),Z5301,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2523 49),(R (R Z6402 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,(R Z7706 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4820 u72 72),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 Z2006 103),Z5479,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2753,(R (R Z6736 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z281,Z4123,Z281,Z281⟩,⟨Z1304,Z5090,Z1304,Z1304⟩,⟨(R Z2210 u44 44),Z5648,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2927 113),(R Z7016 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4324,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1498 93),Z5209,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z5996,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7504 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4659 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5335,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,Z7742,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1102,(R Z4844 u72 72),Z1102,Z1102⟩,⟨(R u103 Z2025 103),Z5516,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2778,(R (R (R Z6818 u24 24) u88 88) u92 92),Z2778,Z2778⟩⟩,⟨⟨Z305,(R Z4162 u106 106),Z305,Z305⟩,⟨(R (R Z1354 u92 92) u94 94),Z5113,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2236,Z5696,Z2236,Z2236⟩,⟨(R Z2994 u124 124),Z7180,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4396 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5231,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6064,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3339,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z925,(R Z4751 u72 72),Z925,Z925⟩,⟨Z1857,Z5373,Z1857,Z1857⟩,⟨(R u113 Z2603 113),(R Z6496 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R Z7821 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3879,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4887 u72 72) u106 106),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2051 u39 39),Z5557,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2816 103),Z6839,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z347 u72 72),Z4204,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1385,Z5148,Z1385,Z1385⟩,⟨(R u45 Z2305 45),Z5784,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3045,(R (R Z7241 u44 44) u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4476,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1750,Z5268,Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6228,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3432,(R (R (R Z7669 u24 24) u44 44) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z968,(R Z4771 u72 72),Z968,Z968⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5406,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2651,Z6548,Z2651,Z2651⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R Z4779 u72 72),Z979,Z979⟩,⟨(R u109 Z1917 109),Z5419,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2667,Z6572,Z2667,Z2667⟩⟩,⟨⟨Z164,Z3884,Z164,Z164⟩,⟨Z1161,(R Z4896 u72 72),Z1161,Z1161⟩,⟨(R u103 Z2057 103),Z5572,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2829 103),(R Z6849 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4220,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5158 u106 106),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u109 Z2315 109),Z5802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7246 u92 92),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z671,Z4492,Z671,Z671⟩,⟨Z1761,(R Z5278 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2510 113),Z6254,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,(R (R Z7678 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,(R Z4803 u72 72),Z1003,Z1003⟩,⟨Z1966,Z5448,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z6632 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,(R (R Z4023 u72 72) u106 106),Z244,Z244⟩,⟨(R (R Z1199 u88 88) u95 95),Z5075,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u109 Z2128 109),Z5621,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2872,(R (R Z6976 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z471 12),Z4278,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1471 29),Z5194,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z5964,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7345 u92 92),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4596 u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1815,Z5318,Z1815,Z1815⟩,⟨(R u49 Z2528 49),(R Z6424 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3498,(R (R Z7715 u44 44) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R Z4828 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2011 103),Z5494,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2764,Z6759,Z2764,Z2764⟩⟩,⟨⟨Z292,Z4132,Z292,Z292⟩,⟨Z1322,Z5097,Z1322,Z1322⟩,⟨Z2220,Z5670,Z2220,Z2220⟩,⟨Z2942,(R (R Z7095 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z519 12),(R Z4344 u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1508 29),Z5216,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6006,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z7509 u24 24) u88 88),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨Z894,Z4676,Z894,Z894⟩,⟨Z1846,Z5343,Z1846,Z1846⟩,⟨(R u49 Z2576 49),(R (R (R Z6468 u24 24) u44 44) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3564,(R Z7749 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),(R Z4863 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨Z2783,(R (R Z6823 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z322 u39 39),Z4172,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1360,Z5121,Z1360,Z1360⟩,⟨Z2241,Z5755,Z2241,Z2241⟩,⟨Z2999,Z7212,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z568 12),Z4404,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5241,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6148,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3359,(R (R Z7643 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z931,(R Z4756 u72 72),Z931,Z931⟩,⟨Z1862,Z5380,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R Z6524 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R Z4785 u72 72),Z983,Z983⟩,⟨Z1936,Z5426,Z1936,Z1936⟩,⟨(R Z2676 u124 124),Z6578,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z3980 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1170 u24 24),Z5059,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2062 103),Z5579,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2841,(R Z6863 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4236,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1412 u95 95),Z5163,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2319 109),Z5809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3061 60),Z7262,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4498,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1786 u39 39),Z5283,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),Z6280,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3458,(R Z7688 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1014 u24 24),(R Z4808 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1971,Z5464,Z1971,Z1971⟩,⟨Z2738,Z6660,Z2738,Z2738⟩⟩,⟨⟨Z255,(R Z4031 u72 72),Z255,Z255⟩,⟨Z1278,(R Z5081 u106 106),Z1278,Z1278⟩,⟨(R Z2158 u44 44),(R Z5634 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u128 Z2880 128),(R (R Z6980 u24 24) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z478,Z4295,Z478,Z478⟩,⟨(R u29 Z1477 29),Z5199,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3195 128),(R Z7363 u44 44),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4604,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1822,Z5325,Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z6440,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3508,(R Z7720 u92 92),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R Z4833 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2016 103),Z5501,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2771,Z6770,Z2771,Z2771⟩⟩,⟨⟨(R Z296 u72 72),Z4138,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1329,Z5103,Z1329,Z1329⟩,⟨Z2225,Z5676,Z2225,Z2225⟩,⟨(R u60 Z2959 60),(R (R Z7112 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z551,Z4364,Z551,Z551⟩,⟨(R u29 Z1565 29),Z5222,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6024,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3325,(R (R (R Z7571 u24 24) u44 44) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z907,Z4693,Z907,Z907⟩,⟨Z1850,Z5348,Z1850,Z1850⟩,⟨(R u49 Z2586 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3574,(R Z7776 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),(R Z4870 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2044,Z5545,Z2044,Z2044⟩,⟨Z2787,(R Z6829 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z340,Z4184,Z340,Z340⟩,⟨Z1375,Z5128,Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5769 u106 106),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7230 u24 24) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4442 u106 106),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1725,Z5248,Z1725,Z1725⟩,⟨(R u80 Z2474 80),Z6204,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3382,(R (R (R Z7660 u24 24) u44 44) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z936,(R Z4762 u72 72),Z936,Z936⟩,⟨Z1866,Z5388,Z1866,Z1866⟩,⟨Z2626,Z6536,Z2626,Z2626⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R (R Z4792 u72 72) u106 106),Z988,Z988⟩,⟨Z1945,Z5434,Z1945,Z1945⟩,⟨(R Z2680 u124 124),(R Z6602 u44 44),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z3990 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1174,Z5064,Z1174,Z1174⟩,⟨(R Z2082 u72 72),Z5593,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2861 u64 64),(R Z6906 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4247,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1422 60),(R Z5176 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2323 109),(R Z5841 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7275 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4556,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1791 u39 39),(R Z5296 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2518 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3464,(R (R Z7698 u44 44) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R Z4814 u72 72),Z1025,Z1025⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨Z2748,Z6696,Z2748,Z2748⟩⟩,⟨⟨Z263,(R Z4041 u72 72),Z263,Z263⟩,⟨(R u93 Z1292 93),Z5086,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2162 u44 44),Z5641,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2895 49),(R Z7009 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4314,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1495 93),Z5204,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z5990,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4652 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,Z5331,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R Z7734 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,(R Z4840 u72 72),Z1091,Z1091⟩,⟨(R u103 Z2022 103),Z5512,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2775,(R (R Z6794 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z300,Z4155,Z300,Z300⟩,⟨Z1342,Z5109,Z1342,Z1342⟩,⟨Z2232,(R Z5691 u106 106),Z2232,Z2232⟩,⟨Z2979,(R (R Z7121 u44 44) u92 92),Z2979,Z2979⟩⟩,⟨⟨Z557,Z4385,Z557,Z557⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5228 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2421 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3333,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z922,Z4704,Z922,Z922⟩,⟨Z1854,Z5357,Z1854,Z1854⟩,⟨(R u49 Z2590 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3594,(R Z7801 u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨Z1140,(R (R Z4883 u72 72) u106 106),Z1140,Z1140⟩,⟨Z2048,Z5553,Z2048,Z2048⟩,⟨(R u63 Z2802 63),(R Z6833 u92 92),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u103 Z344 103),Z4196,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1382,Z5133,Z1382,Z1382⟩,⟨(R u45 Z2301 45),Z5777,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 Z3016 63),(R (R Z7235 u24 24) u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4456,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1735,Z5253,Z1735,Z1735⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6216,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3393,(R (R Z7664 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z960,(R Z4768 u72 72),Z960,Z960⟩,⟨Z1870,(R Z5401 u106 106),Z1870,Z1870⟩,⟨(R u60 Z2646 60),(R Z6542 u44 44),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,(R Z4797 u72 72),Z993,Z993⟩,⟨Z1956,Z5439,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6612,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4011 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,Z5069,Z1193,Z1193⟩,⟨(R u45 Z2090 45),(R Z5610 u106 106),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6959 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z455,Z4258,Z455,Z455⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5183,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2328 109),Z5853,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4576,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1799,Z5303,Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R (R Z6404 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,(R Z7707 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),(R Z4821 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2007 103),(R Z5488 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2754,(R Z6737 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z282,Z4124,Z282,Z282⟩,⟨Z1307,Z5092,Z1307,Z1307⟩,⟨(R Z2211 u44 44),Z5663,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2928 113),(R Z7017 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4332,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),Z5210,(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨(R u109 Z2365 109),Z5998,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7505 u24 24) u44 44) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4660 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1840 u44 44),Z5336,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2556 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3542,Z7743,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1112,(R Z4845 u72 72),Z1112,Z1112⟩,⟨(R u103 Z2026 103),Z5517,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2779,(R (R Z6819 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z306,(R Z4163 u106 106),Z306,Z306⟩,⟨(R (R Z1355 u92 92) u94 94),Z5115,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2237,Z5698,Z2237,Z2237⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7181 u44 44),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4400,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5233,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6080,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3341,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z926,(R Z4752 u72 72),Z926,Z926⟩,⟨Z1858,(R Z5375 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R Z6504 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R Z7830 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3880,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1146 u94 94),(R Z4889 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2052 u39 39),(R Z5566 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2817,Z6840,Z2817,Z2817⟩⟩,⟨⟨Z354,Z4207,Z354,Z354⟩,⟨Z1400,(R Z5150 u106 106),Z1400,Z1400⟩,⟨(R u45 Z2306 45),(R Z5796 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7242 u92 92),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4477,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1751,(R Z5270 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6244,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3433,(R (R (R Z7670 u24 24) u44 44) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z969,(R Z4772 u72 72),Z969,Z969⟩,⟨(R u109 Z1905 109),Z5408,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,Z6552,Z2660,Z2660⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40827 ok40827)
