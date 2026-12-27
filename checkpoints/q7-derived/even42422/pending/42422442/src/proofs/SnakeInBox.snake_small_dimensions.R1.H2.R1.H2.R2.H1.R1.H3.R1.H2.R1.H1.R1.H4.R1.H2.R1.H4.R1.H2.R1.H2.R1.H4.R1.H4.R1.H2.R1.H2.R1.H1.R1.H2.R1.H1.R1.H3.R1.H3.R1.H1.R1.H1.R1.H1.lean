import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658325027) (lf 57349) (lf 57349)) (node (lf 1044936279962452104) (lf 7526983234382605828120) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 936859236700815496) (lf 137998239137806) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 82466593570838) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110511187370119) (lf 1134996726899245086) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466419) (lf 864777995108745246) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 138002668585008) (lf 123159329734856) (lf 123159329734856)) (node (lf 974903) (lf 140751447654432) (lf 974903) (lf 974903))) (node (node (lf 84023517546404981246148614) (lf 138546787287107) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288604825) (lf 918828887621337132) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101305037) (lf 140754334695542) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 936856480001851440) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 112161863598126) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 918844280381472840) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 130851011411976) (lf 16443580645) (lf 16443580645)) (node (lf 3424597) (lf 8781587036667273412678) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 12080144436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 7895990173451506008088) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 1130533258775068692) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 108861718052886) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 918828892922937388) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 7379472340983537303592) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509764628) (lf 1130537659237564472) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105719864) (lf 828752495148138532) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 31337759301653) (lf 10201235480) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 7379562416274619760686) (lf 1548467) (lf 1548467)) (node (lf 778271) (lf 1071931485487104008) (lf 778271) (lf 778271)) (node (lf 3506477) (lf 1108016358136594480) (lf 3506477) (lf 3506477))) (node (node (lf 8412526040113556504708) (lf 138550545711156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 1135019264605585484) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 7231799294908138962958) (lf 7449927719) (lf 7449927719)) (node (lf 3408225) (lf 17181573200) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 639043) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 918817894384107544) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 138002668584992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695729) (lf 882795691481792544) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9961593105863866925062) (lf 98966985687092) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424767508519) (lf 92366493368360) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917328870719638) (lf 1130531063107223622) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640652350) (lf 8707908128071660404772) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84122707067016) (lf 123155906297886) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 918833285130797108) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 9076545756577952743432) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 134152767569976) (lf 3391803) (lf 3391803))) (node (node (lf 31338833174565) (lf 12885819456) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 1130494775062216712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 9529851918) (lf 7584161895) (lf 7584161895)) (node (lf 3457387) (lf 134156257230956) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11208302727) (lf 734173610880778264) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 7379472335485979164702) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 1130538757407031332) (lf 1712209) (lf 1712209)) (node (lf 8389566579) (lf 12348489760) (lf 8389566579) (lf 8389566579))) (node (node (lf 46732801155093) (lf 109964249645128) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772715033) (lf 1134999473396285480) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 16846323828) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572064459407374) (lf 95669054717996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 1008911876090232886) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 8707745983091911983112) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 8707800059272789360708) (lf 3162439) (lf 3162439))) (node (node (lf 57727649128457) (lf 14362001486) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 9003083042754686468110) (lf 15906726091) (lf 15906726091)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 13087473688) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 711652311524687896) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 1130517865209397262) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598604) (lf 90170020102166) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 110512261243017) (lf 92369915920424) (lf 110512261243017) (lf 110512261243017)) (node (lf 16308936883) (lf 900806792127774750) (lf 16308936883) (lf 16308936883)) (node (lf 5704933395) (lf 138004682096688) (lf 5704933395) (lf 5704933395)) (node (lf 135805928259798) (lf 16375513120) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171548823) (lf 138546787516483) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716906541208) (lf 1008900882047959084) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810637) (lf 7231763262812585050120) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 13959299120) (lf 3195173) (lf 3195173))) (node (node (lf 29140078370853) (lf 123156980039726) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922744) (lf 109956800561224) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676933) (lf 1153049057083326472) (lf 15906676933) (lf 15906676933)) (node (lf 3408215) (lf 129755660517446) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483101701) (lf 1597494) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 864774695634255896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 1130494776001740822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 1153035863883120662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1206988890263601156) (lf 94568939651116) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103916265447573) (lf 9297933724652820332584) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 1130512371275055172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056427) (lf 1098968476816900132) (lf 2056427) (lf 2056427))) (node (node (lf 18143619751945) (lf 138548666662936) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564843) (lf 900815590502498350) (lf 1564843) (lf 1564843)) (node (lf 123160269340830) (lf 6789140484234552836104) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178801) (lf 7674728341350577111096) (lf 3178801) (lf 3178801))) (node (node (lf 88859811084653856798556166) (lf 639030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 7516880974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 828740400520101902) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 9003074071839315427408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 1597524) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 1134990677303214104) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232238784583) (lf 138004682096672) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510795824) (lf 828753594659684384) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 86871016292486) (lf 1135006070465912884) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123407855654) (lf 9298023796645367906344) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1130538759688732742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224555201) (lf 828753594659766310) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 253979) (lf 95668786282536) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 864790090139303988) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1044909887320358920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 9003074058645175894072) (lf 3375425) (lf 3375425))) (node (node (lf 26940786663433) (lf 13422461000) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575462789314) (lf 1130512367248523272) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047028777) (lf 8707745986390446866446) (lf 7047028777) (lf 7047028777)) (node (lf 3244399) (lf 135255903092846) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13355835527) (lf 1134990677303123992) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 783713201815928862) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434569) (lf 1130512369261789222) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727329169461) (lf 140749836845088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268876933) (lf 112155421147203) (lf 10268876933) (lf 10268876933)) (node (lf 35737953542169) (lf 7379508371979579588652) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 130853024677926) (lf 3211529) (lf 3211529))) (node (node (lf 122058542669974) (lf 109962706092076) (lf 122058542669974) (lf 122058542669974)) (node (lf 516127) (lf 109958679560246) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 7674737322161552801800) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 127556503011396) (lf 3457353) (lf 3457353))) (node (node (lf 128104447402149) (lf 14362001492) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532530700077023300) (lf 1130512367516958732) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9224444023324234301610) (lf 828743699055116308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 7379472332187444281368) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 1130538755930636302) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 9076545764274534137878) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812294652502150) (lf 92369916166184) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 64325255864371) (lf 963857187447881758) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309182611) (lf 17181925424) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259798) (lf 140753326932000) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 711652314142883974) (lf 94568200896536) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 499763) (lf 900815587817996334) (lf 499763) (lf 499763)) (node (lf 6510338127) (lf 675614713043927048) (lf 6510338127) (lf 6510338127)) (node (lf 3211559) (lf 15972810800) (lf 3211559) (lf 3211559))) (node (node (lf 99517413531813) (lf 105565196386356) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 1135017065582329928) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845)) (node (lf 3359067) (lf 17181491270) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 7527136356769936703512) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1130512368188047382) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 134150485868566) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988677) (lf 810743601377476654) (lf 11610988677) (lf 11610988677)) (node (lf 134702322458773) (lf 783718701655769128) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 1130531062973005892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436585662906428) (lf 107763145932836) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10330428900450345598996) (lf 98966650126366) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2056363) (lf 9298077843139431333934) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348640) (lf 8781388844198808289288) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391797) (lf 108863999754296) (lf 3391797) (lf 3391797))) (node (node (lf 127005338427527) (lf 917558) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 138546787516500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1071934784021987342) (lf 16577847527) (lf 16577847527)) (node (lf 3309923) (lf 1153055658985029712) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 9298122867041077215256) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556295) (lf 137999715532836) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 1071947978161569824) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 5637693494) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 8265042157312772997160) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761883) (lf 1130533262801600592) (lf 761883) (lf 761883)) (node (lf 17248813248) (lf 1098969576328527910) (lf 17248813248) (lf 17248813248))) (node (node (lf 14765162636) (lf 109962437656616) (lf 14765162636) (lf 14765162636)) (node (lf 16980091053) (lf 7896107282434980642868) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 101164197019656) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 7674737355146901635140) (lf 3506497) (lf 3506497))) (node (node (lf 31339370061861) (lf 138551887888456) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575395639430) (lf 1130533257969762312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542600) (lf 8707800029585975410702) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457393) (lf 17181884534) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7305658333200028598407) (lf 810737553727979550) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 7084360459103108497438) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 1130533259983028262) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135041812513980596) (lf 1071964470836232224) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 1135019267223158860) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 918828887084285996) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967398977738) (lf 1130534364192292972) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3244301) (lf 9076897053841562697766) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793625) (lf 117659287601196) (lf 53328528793625) (lf 53328528793625)) (node (lf 105565935485086) (lf 7516831798) (lf 105565935485086) (lf 105565935485086)) (node (lf 7047258149) (lf 114358336749576) (lf 7047258149) (lf 7047258149)) (node (lf 3490125) (lf 135253084520516) (lf 3490125) (lf 3490125))) (node (node (lf 101716168319113) (lf 123159664394326) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 1130533258238197772) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478797) (lf 1153022669609173012) (lf 68726792478797) (lf 68726792478797)) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 783709901670432792) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921925) (lf 1130512368053829652) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 101165136543766) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 1134993975838146590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509879364) (lf 16845832248) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852597305) (lf 6789149506826970382372) (lf 7852597305) (lf 7852597305))) (node (node (lf 963857191877664902) (lf 105563317338136) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 516123) (lf 963865983540707374) (lf 516123) (lf 516123)) (node (lf 778327) (lf 74770012176392) (lf 778327) (lf 778327)) (node (lf 3375405) (lf 1062977062656868400) (lf 3375405) (lf 3375405))) (node (node (lf 125906229502117) (lf 12080283700) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 112155823816780) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 114358605185036) (lf 7047274567) (lf 7047274567)) (node (lf 3490139) (lf 129756331606096) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 13691543628) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 864774698855563288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1130538756467507222) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 1153055655092715542) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171471) (lf 107214061289518) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 8264952085320225423400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 1130538759554515012) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 129753378816036) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101715094462613) (lf 112160789856286) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 1135002771931168814) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490641) (lf 7231871349203642138632) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408183) (lf 1153035866164822072) (lf 3408183) (lf 3408183))) (node (node (lf 1035920284480454790) (lf 12885540928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834058006599) (lf 1130481580922486792) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 90169483231246) (lf 16577781927) (lf 16577781927)) (node (lf 3211625) (lf 134155988795496) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617434119) (lf 1597552) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 756691602441043998) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 1130531060825522212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 114354578391072) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 105558753960000) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 918826690477129768) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 16846225512) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 8707745999584586399782) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1008905279020630068) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 7305793433487435923464) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 8781541999571487998020) (lf 3195205) (lf 3195205))) (node (node (lf 57728185999397) (lf 123158993305676) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 140754333794312) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108407095464) (lf 130851414065166) (lf 128108407095464) (lf 128108407095464)) (node (lf 3408249) (lf 1153055660864077932) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205152082650513412) (lf 86867056287774) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446953) (lf 918821190502891550) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556937) (lf 140754334040102) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 140750776483872) (lf 2023543) (lf 2023543))) (node (node (lf 47830433718279) (lf 13087146062) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825541145) (lf 7527172396562072010796) (lf 3825541145) (lf 3825541145)) (node (lf 8389402717) (lf 1130538762373087342) (lf 8389402717) (lf 8389402717)) (node (lf 3490073) (lf 12348489776) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 98967723868206) (lf 303139) (lf 303139)) (node (lf 11806208975238779568160) (lf 105558754050112) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 9002947931467330224136) (lf 7852564517) (lf 7852564517)) (node (lf 3178833) (lf 1153051260133146692) (lf 3178833) (lf 3178833))) (node (node (lf 828755251310133384) (lf 138553498501216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455598217) (lf 1130485979371716622) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 17181081620) (lf 62129722466349) (lf 62129722466349)) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 10200834072) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 711652309242986520) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1130504671069667342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 828744798566613014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110512261111943) (lf 1134993975838007326) (lf 110512261111943) (lf 110512261111943)) (node (lf 3691421747) (lf 864777995511398430) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 2056240) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 15570108448) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301523) (lf 138551552344148) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845361676440) (lf 8265060173910305767468) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980386013) (lf 76974940848136) (lf 16980386013) (lf 16980386013)) (node (lf 3211553) (lf 13153894448) (lf 3211553) (lf 3211553))) (node (node (lf 1368227) (lf 11677581358) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 918844280784126024) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 134149546344456) (lf 15638241477) (lf 15638241477)) (node (lf 3473749) (lf 9002947965552190685254) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 783709905562746904) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 1130534358286712852) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 114359276273686) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 918841537910636588) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 7527046293573482151976) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1107986671322202139) (lf 1761367) (lf 1761367)) (node (lf 206715971502136) (lf 11006246948) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 18143619768329) (lf 117657945423896) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548459) (lf 900815588220796974) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 140746615422984) (lf 15101321431) (lf 15101321431)) (node (lf 3408175) (lf 140753461166128) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 12885426230) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 963882477960216652) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 82472901722126) (lf 7986798663) (lf 7986798663)) (node (lf 3440993) (lf 8707908152260916215888) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 1597518) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 83568521494552) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 2056224) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722499121) (lf 11006148640) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96217938911371) (lf 107214463991860) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508503) (lf 1134999473396039720) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 1130533262130511942) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640521278) (lf 9003074047650059616292) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 101165338640532) (lf 10604118046) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559213) (lf 1008905279020384308) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 828737101985349640) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440955) (lf 135252279214136) (lf 3440955) (lf 3440955))) (node (node (lf 22542605918217) (lf 138551351017536) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768159698950) (lf 137997836484616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161893) (lf 1071934784022118414) (lf 7584161893) (lf 7584161893)) (node (lf 3178861) (lf 135255768875116) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355786375) (lf 756694357796782104) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 774706002561171486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 137999849750566) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566549) (lf 1044936275599491104) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268876947) (lf 109964249694280) (lf 10268876947) (lf 10268876947)) (node (lf 3825655849) (lf 963862686750916648) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 16846340214) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 8707800042780114944038) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 98967589650476) (lf 105014031999119) (lf 105014031999119)) (node (lf 516151) (lf 1135012667535654966) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 8781532959386884407304) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 8781587035567761784900) (lf 3227975) (lf 3227975))) (node (node (lf 57728185999369) (lf 15033172046) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 137998104920076) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 82473304375316) (lf 16040943819) (lf 16040943819)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 10940039198) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 9297870665461944008728) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1130531059349127182) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 9076536757075279380502) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 756688309476966532) (lf 900812295390167080) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1089970077883973778) (lf 918821191039942686) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 7718232147) (lf 138005084799024) (lf 7718232147) (lf 7718232147)) (node (lf 16577872102) (lf 16509747232) (lf 16577872102) (lf 16577872102))) (node (node (lf 118207768879239) (lf 138551552344176) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532782744) (lf 9298167914032467279916) (lf 105565532782744) (lf 105565532782744)) (node (lf 2072797) (lf 8707502788712033533960) (lf 2072797) (lf 2072797)) (node (lf 3227941) (lf 1062963868517138480) (lf 3227941) (lf 3227941))) (node (node (lf 55528357404677) (lf 11677859886) (lf 55528357404677) (lf 55528357404677)) (node (lf 140750441906360) (lf 109958679609416) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676901) (lf 82472767504396) (lf 15906676901) (lf 15906676901)) (node (lf 3424599) (lf 130855172161606) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 12885426211) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 83568118644760) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 137998776008726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 127553416003606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887797121270128132100) (lf 107213927350316) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 783718697763455016) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 1130517868833275972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 8707691955289546227748) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188949) (lf 92369580261406) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056383) (lf 9298059828740921819182) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 7231862342004387381256) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 107764488110136) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120682653817520134) (lf 688182) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 138546787287118) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 882783596853854222) (lf 16577798375) (lf 16577798375)) (node (lf 3539297) (lf 1153051260938453072) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 83570400591896) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806791) (lf 138005219033120) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312605488242360368) (lf 882796790993436704) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 95667109314694) (lf 1135014320561684532) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 7527172394363048755240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 140754334302278) (lf 778333) (lf 778333)) (node (lf 17249042656) (lf 936839987327270950) (lf 17249042656) (lf 17249042656))) (node (node (lf 12684796045) (lf 98967321215016) (lf 12684796045) (lf 12684796045)) (node (lf 1548469) (lf 8265006135112823734324) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 1062924286098276360) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 9003083065844430651448) (lf 3408193) (lf 3408193))) (node (node (lf 57727649128487) (lf 117661166649416) (lf 57727649128487) (lf 57727649128487)) (node (lf 963880284776317062) (lf 1130517864806744072) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807456308923179341512744) (lf 108861181181966) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309935) (lf 17181818990) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11208417415) (lf 756694358199435294) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688749) (lf 8264925058224903012382) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 1130517866820010022) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664576181) (lf 936856480001851424) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147957909) (lf 112163272900684) (lf 12147957909) (lf 12147957909)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 1130537662458789992) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 135251071254566) (lf 3293449) (lf 3293449))) (node (node (lf 122058542669966) (lf 112161729380396) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575599) (lf 1135017065582231606) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 108860778528776) (lf 7315726437) (lf 7315726437)) (node (lf 3375437) (lf 129755526299716) (lf 3375437) (lf 3375437))) (node (node (lf 101716168335497) (lf 15033172052) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614661) (lf 1130517865075179532) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 9932505108) (lf 1941613) (lf 1941613)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 11544059948) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 774702704428941336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 1130493676355878932) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413527748780) (lf 828744798566744086) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 900812294652502148) (lf 107213658914856) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987412517) (lf 86868935426078) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771729391762) (lf 1130511270958104632) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913385) (lf 1108016358136594464) (lf 7986913385) (lf 7986913385))) (node (node (lf 7895918115861830975622) (lf 95667712540696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499755) (lf 918829986595913774) (lf 499755) (lf 499755)) (node (lf 794719) (lf 675614714117668872) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 16375513136) (lf 3309863) (lf 3309863))) (node (node (lf 95119098552453) (lf 109963242962996) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 1008916275210747976) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 936825693676109836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391835) (lf 8781713137456840015942) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 13423108168) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884109) (lf 864774696573861912) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 16845553686) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 135249997512726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758472325) (lf 95668450803758) (lf 13758472325) (lf 13758472325)) (node (lf 6936804533563976614036) (lf 7084360464600666636328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 1130533261996294212) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585126035516) (lf 108862657576996) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10330428896601853558792) (lf 10603642910) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004373065187498) (lf 963865983540903982) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12986944728738600452128) (lf 9002749773083725561864) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424565) (lf 1153030368606601272) (lf 3424565) (lf 3424565))) (node (node (lf 783718705347707014) (lf 16912449590) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026930679425286276) (lf 1135030259722092640) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 140747018076174) (lf 16040911047) (lf 16040911047)) (node (lf 3342691) (lf 1153056758496673872) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 1008889886931681304) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 1130511269615927332) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662547) (lf 140748628738080) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 117660831105078) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 900812291967615016) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 1130534362313244752) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 1107976775717486630) (lf 3187075) (lf 3187075))) (node (node (lf 14765490324) (lf 112161460944936) (lf 14765490324) (lf 14765490324)) (node (lf 2072765) (lf 8265042163909842763828) (lf 2072765) (lf 2072765)) (node (lf 1876131) (lf 8707691939896383438856) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 108864805060676) (lf 3522881) (lf 3522881))) (node (node (lf 26940786647049) (lf 13690847308) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 128108541542568) (lf 8781587005880947834894) (lf 128108541542568) (lf 128108541542568)) (node (lf 3482023) (lf 9003074085033454960744) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 89620801306654) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 810734799580200990) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 1130534359494672422) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554908754100) (lf 140750642249760) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 17044108140551) (lf 1135019264605519939) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737953443865) (lf 864785691690139692) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 1130537662727225452) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 1153055656166457382) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293663) (lf 123156845821996) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 138546787237942) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 8560226073697495678984) (lf 7315693637) (lf 7315693637)) (node (lf 3359055) (lf 17181474884) (lf 3359055) (lf 3359055))) (node (node (lf 128105521160357) (lf 14362214486) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 1130534357749841932) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722662989) (lf 1153029266679037972) (lf 62129722662989) (lf 62129722662989)) (lf 3359103)))) (node (node (node (node (lf 1597579) (lf 11677491246) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 7527055291976643887128) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162635) (lf 1130517865612050452) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584210991) (lf 8781478923887937257494) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 810742501865848876) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 9298122870339612098590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544200348022960848916) (lf 1130531062167699512) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716105818216) (lf 91270471270436) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 1008901980485500974) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 828737101985218568) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 140753058463792) (lf 3391789) (lf 3391789))) (node (node (lf 6641602578041397330052) (lf 117659824472116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 112157702864972) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 8707800028486463782924) (lf 7047274535) (lf 7047274535)) (node (lf 3539291) (lf 130855843250256) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 13690830915) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674252) (lf 9298023787849274884120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 137999849668640) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913457) (lf 1153056754604359702) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43432789794827) (lf 1008901984982138926) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424645268) (lf 864783491727278120) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 140754334285892) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513899808129212) (lf 130852890460196) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094462601) (lf 10603839518) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 963865985285799982) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 7674593206973476683784) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424567) (lf 127555697705016) (lf 3424567) (lf 3424567))) (node (node (lf 1035923583015338118) (lf 12885590080) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687899719) (lf 1130484879457419272) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 7231871352502177021966) (lf 15503777959) (lf 15503777959)) (node (lf 3228009) (lf 135255500439656) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 7084306415907579953182) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465358) (lf 1130533259848810532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 393248) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 1135012667535679552) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 9298077839840896450600) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955020955674) (lf 16846258284) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3416479) (lf 8781532975879558823974) (lf 3416479) (lf 3416479))) (node (node (lf 18144022421519) (lf 123156577386536) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592287) (lf 9298167918430513791028) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 7674728314962298044424) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 9002902928456405270596) (lf 3227973) (lf 3227973))) (node (node (lf 57727112224777) (lf 13691125836) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 1130484879725854732) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 134149948997646) (lf 7449976939) (lf 7449976939)) (node (lf 3424633) (lf 9076897093423981297774) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205152083657170950) (lf 963857187447791646) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11216124826914795126824) (lf 86866653528094) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14027423944) (lf 138001057775664) (lf 14027423944) (lf 14027423944)) (node (lf 974963) (lf 13959299104) (lf 974963) (lf 974963))) (node (node (lf 47832447000599) (lf 138546787237955) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703145) (lf 900814488709169196) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 1108019656671526939) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 1044936275599491120) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 11677384750) (lf 319523) (lf 319523)) (node (lf 11806208975238779502624) (lf 105560633098304) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6778560549) (lf 1153035862943596552) (lf 6778560549) (lf 6778560549)) (node (lf 3244369) (lf 114362497499206) (lf 3244369) (lf 3244369))) (node (node (lf 1044936279962468516) (lf 16912449648) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 137998239006734) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1153049057888632852) (lf 68726792233005) (lf 68726792233005)) (lf 3473791))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939990040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 711652309645639704) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 1130511268139532302) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590573) (lf 10066591766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 92919001325701) (lf 774711505823563816) (lf 92919001325701) (lf 92919001325701)) (node (lf 92487031301390908245950482) (lf 8265006123018195828766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 138004279394352) (lf 5839167571) (lf 5839167571)) (node (lf 7986896951) (lf 15838576672) (lf 7986896951) (lf 7986896951))) (node (node (lf 118207768879251) (lf 1135024762163740739) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532881064) (lf 918828889500385324) (lf 105565532881064) (lf 105565532881064)) (node (lf 1843421) (lf 6051171642093026263048) (lf 1843421) (lf 1843421)) (node (lf 3244321) (lf 936857579513495600) (lf 3244321) (lf 3244321))) (node (node (lf 1400995) (lf 11677630510) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 918844282663174216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 135249057988616) (lf 15638241445) (lf 15638241445)) (node (lf 3490133) (lf 1153035867104346182) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 1335350) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 810731499434704920) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1130537656821645332) (lf 59928551661581) (lf 59928551661581)) (node (lf 110620845065368920025317422) (lf 8781587010278994346006) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 909820592747806859) (lf 94568939421740) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702322573461) (lf 8264916056523206393896) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003847) (lf 1130538758749208632) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072827) (lf 1044925280483147812) (lf 2072827) (lf 2072827))) (node (node (lf 31338296188951) (lf 123155503644696) (lf 31338296188951) (lf 31338296188951)) (node (lf 2056381) (lf 900815588623450158) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 6125057697579801018376) (lf 15101321375) (lf 15101321375)) (node (lf 3457327) (lf 1108019656671526960) (lf 3457327) (lf 3457327))) (node (node (lf 30239724216359) (lf 13422362678) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042021381) (lf 1008918474234003532) (lf 55531042021381) (lf 55531042021381)) (node (lf 7986798631) (lf 1153003977508569102) (lf 7986798631) (lf 7986798631)) (node (lf 3473761) (lf 1153049061915164752) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074183301) (lf 1335380) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 963853888912998424) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 138004279394336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 140748494503968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938911367) (lf 1008905283517022260) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258007) (lf 7527136365566029725736) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108003719927611542) (lf 1130534361642156102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 210014103650366) (lf 1153051257985663012) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101165338640520) (lf 138549069316126) (lf 101165338640520) (lf 101165338640520)) (node (lf 1581245) (lf 7527136372163099492404) (lf 1581245) (lf 1581245)) (node (lf 140752589668560) (lf 936823494652854280) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522875) (lf 17181376568) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241189) (lf 112163608428616) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 1130504670667014152) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161865) (lf 1107963581577953294) (lf 7584161865) (lf 7584161865)) (node (lf 3244397) (lf 17181802604) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10134610055) (lf 774708756306296856) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 774706002963824670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1130504672680280102) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566517) (lf 1071957873766367264) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516071190675) (lf 109964249923656) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655833) (lf 7379481350381815316524) (lf 3825655833) (lf 3825655833)) (node (lf 1827027) (lf 2097403) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 1153035864956862502) (lf 3383707) (lf 3383707))) (node (node (lf 104464276177038) (lf 11543167020) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228243487) (lf 963880277192015926) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 9002893888271801679880) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 9002947964452679057476) (lf 3293511) (lf 3293511))) (node (node (lf 101716168335525) (lf 917582) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 1130504670935449612) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 9932374036) (lf 16040943787) (lf 16040943787)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 10603749406) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 6641584554839210524696) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 1130533258372415502) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 747680004737122326) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 900803497552822404) (lf 918826688060915747) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482805) (lf 7896125284738862252062) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 135247849455643) (lf 16309215443) (lf 16309215443)) (node (lf 16577872086) (lf 2097184) (lf 16577872086) (lf 16577872086))) (node (node (lf 118208171532435) (lf 86871619387416) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845361676440) (lf 7379508373079091216430) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826911) (lf 666607514862911496) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 15570108464) (lf 3309861) (lf 3309861))) (node (node (lf 88255274378863047984037892) (lf 138550143057966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1135017065582280776) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 828739301008474124) (lf 16443547845) (lf 16443547845)) (node (lf 3473751) (lf 134153707094086) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483134469) (lf 12886237248) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 83568521297944) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 1130504671606538262) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040935598) (lf 129752439291926) (lf 16040935598) (lf 16040935598))) (node (node (lf 11610988683) (lf 1135001675037114412) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025317) (lf 7379481348182792060968) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 13153894427) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436585663037532) (lf 9076626836764408348708) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 31337759285257) (lf 94568603549726) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 918829986730311726) (lf 1466539) (lf 1466539)) (node (lf 53332555735073) (lf 90169080578056) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195187) (lf 1153029269094957112) (lf 3195187) (lf 3195187))) (node (node (lf 96218610196615) (lf 14362001462) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026932878649893058) (lf 117655261069390) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 891790796242812942) (lf 15638257863) (lf 15638257863)) (node (lf 3162467) (lf 9076870055333542608976) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006706695) (lf 14362894422) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 1134990677303263256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 17180131355) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 936839987327189024) (lf 1990771) (lf 1990771))) (node (node (lf 95668115988618) (lf 109962102112310) (lf 95668115988618) (lf 95668115988618)) (node (lf 93696104703966975552176150) (lf 900812289685913640) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 16846028880) (lf 761939) (lf 761939)) (node (lf 17249042624) (lf 11140464678) (lf 17249042624) (lf 17249042624))) (node (node (lf 14832279693) (lf 11274731560) (lf 14832279693) (lf 14832279693)) (node (lf 16980091061) (lf 9298023803242437673012) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1098953083654111240) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 9076897063737167347768) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999399) (lf 123158724870216) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035937878814244998) (lf 16845438984) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608430249) (lf 114358739402766) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375473) (lf 135256305746036) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13355901063) (lf 774708756708950046) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 783713204097630238) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 16845684774) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461493) (lf 13153894432) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925125) (lf 112161125695564) (lf 12147925125) (lf 12147925125)) (node (lf 31339638497305) (lf 864785690750533676) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 1130538761970434152) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 17181229094) (lf 3326217) (lf 3326217))) (node (node (lf 999903581552427150) (lf 11543363628) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 963882476215304246) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 8560181037701221892104) (lf 7852597349) (lf 7852597349)) (node (lf 3391821) (lf 130855037943876) (lf 3391821) (lf 3391821))) (node (node (lf 128105521160359) (lf 917588) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147973) (lf 16845471756) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 140747420860436) (lf 68727060930667) (lf 68727060930667)) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 11543273516) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 7895981166252251250712) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 1130494775867523092) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 10066722838) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1134999476013858856) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 963857187447930910) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 1130512370469748792) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913337) (lf 140753461166112) (lf 7986913337) (lf 7986913337))) (node (node (lf 963857191877664914) (lf 98966247473176) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499739) (lf 95662746550318) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 82472499068936) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 16509747248) (lf 3326247) (lf 3326247))) (node (node (lf 125906229469349) (lf 112162266251316) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 9298167929425630068808) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 9395634188) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 1153051260267364422) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 864774696976515096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 1130531059885998102) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946257) (lf 17181098006) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13758734477) (lf 107214061092910) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 7379508369780556333096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1130534361507938372) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088509751603462204) (lf 1153030367264423972) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10330428900450345582600) (lf 105563719991326) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362575925) (lf 95665028448302) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457250336) (lf 747672308155727880) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522869) (lf 114361557975096) (lf 3522869) (lf 3522869))) (node (node (lf 1035923583082487970) (lf 109964048269376) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1026932878448541828) (lf 138005084799003) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 6789140487533087719438) (lf 16040911015) (lf 16040911015)) (node (lf 3424613) (lf 129757942218856) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2617368583) (lf 1335408) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971407) (lf 1134990677303492632) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 1130512369127571492) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 101158828245024) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 123156241842230) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 9298059825442386935848) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 1130537660848177232) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 101166210285606) (lf 3195139) (lf 3195139))) (node (node (lf 14765490316) (lf 11274928168) (lf 14765490316) (lf 14765490316)) (node (lf 1564735) (lf 900818889037381684) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 8781478916191355863048) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128485) (lf 13690896460) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453701) (lf 1130537656016338952) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 127552879132686) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3252619) (lf 1153056760107286632) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098481635332) (lf 86865915330590) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695672361) (lf 810734801861902366) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396644407632502292552) (lf 1130537658029604902) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 134706416615604) (lf 13288128544) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 30238650343447) (lf 117653516173379) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543145) (lf 864785692092792876) (lf 4362543145) (lf 4362543145)) (node (lf 6510321749) (lf 1130537662861443182) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 882806686598234160) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293657) (lf 11543642156) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953509409) (lf 138546787287094) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693605) (lf 8707800026287440527368) (lf 7315693605) (lf 7315693605)) (node (lf 3408207) (lf 8707908145663846449220) (lf 3408207) (lf 3408207))) (node (node (lf 128104447385737) (lf 138552827412566) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 1130537656284774412) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 108861583835156) (lf 68727060930637) (lf 68727060930637)) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 13087653934) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 783709903281045528) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 16845537300) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856700463) (lf 9076626829067826954262) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624254603) (lf 94568939175980) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1134993975838375966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 1130533261190987832) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693418338862825528) (lf 9002758795676143108132) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834534455200006170) (lf 95665028251694) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778319) (lf 936823494652723208) (lf 778319) (lf 778319)) (node (lf 3440941) (lf 1099008059235991600) (lf 3440941) (lf 3440941))) (node (node (lf 8412490009117514285188) (lf 123157382692916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1008918473160163404) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 129751768203276) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 134154378182736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 13691805772) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763625100) (lf 918817892102406168) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 138001863180320) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856716849) (lf 90163174998048) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 43432789794823) (lf 95668451278894) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772796951) (lf 918826688061030440) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 1130517868967493702) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 135250937036836) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715094446217) (lf 10603888670) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 864790088797044788) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 91268592222216) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522871) (lf 129754720993336) (lf 3522871) (lf 3522871))) (node (node (lf 1384489) (lf 117660629778496) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 137997836353544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 91268994875406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309929) (lf 17181769832) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 756691604454309918) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929432590) (lf 1130534359360454692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 135247849455648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 945853788350218387) (lf 918844288233209928) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953558553) (lf 92366493564968) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 15972810779) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 7674737338654227218470) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 11275206696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 532543) (lf 918839882200645686) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 114362363281476) (lf 3293509) (lf 3293509))) (node (node (lf 31339370061833) (lf 138552156323916) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453641) (lf 137998104789004) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355938164705535279146) (lf 1153049057485979662) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3449251) (lf 1153055660998295662) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152083657170948) (lf 1008895937332641822) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11216124835161333678120) (lf 86867056181278) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15034097868) (lf 138001863180336) (lf 15034097868) (lf 15034097868)) (node (lf 974951) (lf 1062963868517138464) (lf 974951) (lf 974951))) (node (node (lf 30238650327047) (lf 117653516222531) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288703129) (lf 900814490990870572) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 1130538762775740532) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 1062950674377408560) (lf 3440927) (lf 3440927))) (node (node (lf 352291) (lf 105564793733166) (lf 352291) (lf 352291)) (node (lf 11806208975238511067168) (lf 1135012667535769664) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 107598678076773038304034852) (lf 127552476479496) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375445) (lf 8560226107782356140102) (lf 3375445) (lf 3375445))) (node (node (lf 1044928033423917192) (lf 6346391613663047041048) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 1130493675953225742) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 1153052356423565332) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506559))))) (node (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 7895918115857467949080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 1130512367651176462) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 6789140491931134230550) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 110511187370117) (lf 783718705078321192) (lf 110511187370117) (lf 110511187370117)) (node (lf 12148170899) (lf 7527172388865490616350) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 138004547862576) (lf 7718215763) (lf 7718215763)) (node (lf 7986667575) (lf 15972810784) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301511) (lf 138549404860528) (lf 87421443301511) (lf 87421443301511)) (node (lf 105565532881048) (lf 1008900880974118956) (lf 105565532881048) (lf 105565532881048)) (node (lf 16980353229) (lf 6124958618387998687240) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 13288128560) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 117659421818926) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 9298077857433082495048) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 17180983304) (lf 16443613413) (lf 16443613413)) (node (lf 3359063) (lf 127556637229126) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 548918) (lf 1409359877) (lf 1409359877)) (node (lf 90671650296583557193433100) (lf 7084360455804573614104) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947140) (lf 1130493676490096662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040935654) (lf 9076734915458884042774) (lf 16040935654) (lf 16040935654))) (node (node (lf 1155085) (lf 1008900885470511148) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 774711502401011752) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 140754334187576) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 1062939679261065252) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301641) (lf 10201464856) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 8265042160611307880494) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 738665108900970504) (lf 14967038111) (lf 14967038111)) (node (lf 3506479) (lf 140753863868464) (lf 3506479) (lf 3506479))) (node (node (lf 88859811120685952419553314) (lf 13690830902) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 9298167931624653324364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 78068547059726) (lf 6912794663) (lf 6912794663)) (node (lf 3490145) (lf 8781713142954398154832) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 688195) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 83570400542744) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139655) (lf 138004547862560) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 91262686642208) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 783713206178758790) (lf 98966986162228) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 8265006128515753967656) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 1130537660177088582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720439936224313406) (lf 1153055656032239652) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 101165338624136) (lf 94569274638376) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980123837) (lf 864790089736650804) (lf 16980123837) (lf 16980123837)) (node (lf 140752589652176) (lf 9127198728) (lf 140752589652176) (lf 140752589652176)) (node (lf 3350935) (lf 1153049060304551992) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061863) (lf 13422411848) (lf 31339370061863) (lf 31339370061863)) (node (lf 118210990497927) (lf 1130511267736879112) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161833) (lf 107761669537806) (lf 7584161833) (lf 7584161833)) (node (lf 3309933) (lf 134156391448686) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208351879) (lf 783715955561054232) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365801) (lf 783713200205316126) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412361) (lf 1130511269750145062) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852433461) (lf 1098979471933243424) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147925139) (lf 1135017070347386952) (lf 12147925139) (lf 12147925139)) (node (lf 35737953542185) (lf 783720900679024684) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 1130533264412213352) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761))) (node (node (lf 122056462221454) (lf 105564659515436) (lf 122056462221454) (lf 122056462221454)) (node (lf 516143) (lf 1008916274136809526) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1153029265873731592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342663) (lf 1153035866970128452) (lf 3342663) (lf 3342663))) (node (node (lf 92919941079177) (lf 16912449614) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 1130511268005314572) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 140747420729364) (lf 15772246187) (lf 15772246187)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 13087522846) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 7084306412609045069848) (lf 11745452171) (lf 11745452171)) (node (lf 7181295691) (lf 1130534357884059662) (lf 7181295691) (lf 7181295691)) (node (lf 1135037413930401964) (lf 91269531746326) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 900812293645844612) (lf 918841537642201128) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638579237) (lf 9298077834343338311710) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 138005219033136) (lf 14430134419) (lf 14430134419)) (node (lf 16577773782) (lf 140753058463776) (lf 16577773782) (lf 16577773782))) (node (node (lf 118208171532423) (lf 92369177608216) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 810743595673223214) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 81372987424776) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 15838576688) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 12080037940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 109958679658568) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 140746883858444) (lf 16443547813) (lf 16443547813)) (node (lf 3490135) (lf 135253218738246) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 963853888912801816) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 1130511268676403222) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902830) (lf 130851950936086) (lf 16040902830) (lf 16040902830))) (node (node (lf 13758472331) (lf 1135014320024813612) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025301) (lf 783718699374067752) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248573974) (lf 16845930564) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1711436585663037500) (lf 7305793448880598712356) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 31338296188937) (lf 95668115193886) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056371) (lf 918829989012013102) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 8707601867903835865096) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375413) (lf 7674737348549831868472) (lf 3375413) (lf 3375413))) (node (node (lf 127005338443943) (lf 15033172022) (lf 127005338443943) (lf 127005338443943)) (node (lf 918844288368394372) (lf 1135030259721961556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 9529720846) (lf 15638257831) (lf 15638257831)) (node (lf 3195235) (lf 1153052360450097232) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543577607) (lf 15033720928) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122137102) (lf 963853890657894424) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 1130494776941264932) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986913395) (lf 11140382752) (lf 7986913395) (lf 7986913395))) (node (node (lf 95668115988614) (lf 109964249595958) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123407757334) (lf 900812290088566824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 1130531063778312272) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 1044926379994775590) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12617678988) (lf 105564391079976) (lf 12617678988) (lf 12617678988)) (node (lf 1548461) (lf 900818887158333492) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 7674674271766769500168) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 1153055657374416952) (lf 3473729) (lf 3473729))) (node (node (lf 57727112241161) (lf 13422690376) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 1130531058946473992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 8560226076996030562318) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408241) (lf 17181868148) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13356032135) (lf 783715955963707422) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688745) (lf 9297942726354516951070) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418185) (lf 1130531060959739942) (lf 62127843418185) (lf 62127843418185)) (node (lf 138554908754148) (lf 1062957271447273504) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 810731505810817156) (lf 112163273179212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 900814488306368556) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 1071986461069115419) (lf 2056395) (lf 2056395)) (node (lf 3195149) (lf 1153051258119880742) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749209) (lf 11543412780) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 1135019264605519926) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 9002902895471056437256) (lf 7047258181) (lf 7047258181)) (node (lf 3457357) (lf 134153572876356) (lf 3457357) (lf 3457357))) (node (node (lf 128104447402121) (lf 16912449620) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 1130531059214909452) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712141) (lf 9002839851673342902292) (lf 62129722712141) (lf 62129722712141)) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 13087637548) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 9297933715856727310360) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1130511268542185492) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 1107967979624464406) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885804043) (lf 1135014319756378152) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864357) (lf 86868935475230) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1130517868027969592) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 747687701318516772) (lf 7986815033) (lf 7986815033))) (node (node (lf 963853893275631750) (lf 10200989720) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516147) (lf 95663149203502) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 8781325793804024987656) (lf 6376054863) (lf 6376054863)) (node (lf 3309867) (lf 2097200) (lf 3309867) (lf 3309867))) (node (node (lf 99517413499013) (lf 12080234548) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1135017065582559304) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1153030365653811212) (lf 7449944167) (lf 7449944167)) (node (lf 3473755) (lf 127557308317776) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 13423370312) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 7896071238244798824472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 1130534358420930582) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946225) (lf 9076870023447705403414) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891447050372) (lf 900827139535339566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 7527082322370501181480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 1130537660042870852) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224719085) (lf 114360215797796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84122774184073) (lf 109961766567966) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 1008901980485746734) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323032608) (lf 6789149491433807593480) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3359031) (lf 8707800052675719594040) (lf 3359031) (lf 3359031))) (node (node (lf 8486285992611741450374) (lf 112163071557696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 7231862345302922264590) (lf 16577781959) (lf 16577781959)) (node (lf 3178857) (lf 130857453863016) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764852231) (lf 917571) (lf 4764852231) (lf 4764852231)) (node (lf 105015105872015) (lf 6420223629252828135454) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 16845668388) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880275) (lf 108856349163552) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 10939662390) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 918826688598081576) (lf 31339772813353) (lf 31339772813353)) (node (lf 778267) (lf 1130538760359821392) (lf 778267) (lf 778267)) (node (lf 3219847) (lf 107763280150566) (lf 3219847) (lf 3219847))) (node (node (lf 120958896734348) (lf 11274977320) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362592311) (lf 9298059832039456702516) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 9002839845076273135624) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 8707755023276515573828) (lf 3178821) (lf 3178821))) (node (node (lf 31338833158153) (lf 117661435084876) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 1130538755527983112) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541313192) (lf 129751902421006) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375481) (lf 1153052362329145452) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205143286557491204) (lf 900827138461597726) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446957) (lf 864777994169139230) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540220488) (lf 1130538757541249062) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 138554908639412) (lf 1071965570347876384) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 47830836387863) (lf 117660831105102) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 8265006130714777223212) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 1108016358136594459) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 936849882931986480) (lf 3424537) (lf 3424537))) (node (node (lf 1297089471455674392) (lf 138550008840236) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11806208975238779568176) (lf 9298077853035035983936) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 8781587002582412951560) (lf 7852564549) (lf 7852564549)) (node (lf 3457359) (lf 1153049061109858372) (lf 3457359) (lf 3457359))) (node (node (lf 128105521160329) (lf 15033303136) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 1130538755796418572) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930605) (lf 1153030366190682132) (lf 68727060930605) (lf 68727060930605)) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 783709903683698712) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 1130531059751780372) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960527) (lf 107762206408726) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476787339) (lf 900827139401121836) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 7084324435803647606824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308434414017740820) (lf 1130534360702631992) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716105818168) (lf 9076545771971115532324) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 13745439023113) (lf 10201186328) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 1135002771930923054) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 9127067656) (lf 6375989279) (lf 6375989279)) (node (lf 3457325) (lf 140753326932016) (lf 3457325) (lf 3457325))) (node (node (lf 8412526037914533249156) (lf 12080513076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 112157702914124) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 17181016076) (lf 7449927751) (lf 7449927751)) (node (lf 3375457) (lf 135253889826896) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 1335374) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 918817892505059352) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 138001997414432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695761) (lf 828752495148040224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43433863667727) (lf 107214061568046) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 963862685005824040) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 16845946950) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652382) (lf 17181212708) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 828746454143238280) (lf 117658348077086) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107757) (lf 900818886352879668) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 9002758780282980319240) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359035) (lf 130854232637496) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663461) (lf 123158187999296) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 1130493675550572552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 936826793187737614) (lf 1908841) (lf 1908841)) (node (lf 3342697) (lf 130857722298476) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 9297915704756752678942) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 1130537657895387172) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 17180262432) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 109956397858883) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 92366493614120) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 16846274670) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 138549740404776) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 105558753935414) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 8560172030501967134728) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 8560226106682844512324) (lf 3342661) (lf 3342661))) (node (node (lf 57728186064937) (lf 688206) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259986953) (lf 1130493675819008012) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 8781713106670514438158) (lf 16040960235) (lf 16040960235)) (node (lf 3539321) (lf 1153056760509939822) (lf 3539321) (lf 3539321)))) (node (node (node (lf 92919001325703) (lf 86868935335966) (lf 92919001325703) (lf 92919001325703)) (node (lf 11216124835161333661736) (lf 1134993975837900830) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15034097864) (lf 138001997414448) (lf 15034097864) (lf 15034097864)) (node (lf 974935) (lf 1071971067906097184) (lf 974935) (lf 974935))) (node (node (lf 47832447049751) (lf 13087146068) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973658265) (lf 9298059827641410191404) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369933) (lf 140754334679156) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 1107986671322202160) (lf 3473695) (lf 3473695))) (node (node (lf 417827) (lf 109962840309806) (lf 417827) (lf 417827)) (node (lf 11806208974138999439392) (lf 1135012667535818816) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906709733) (lf 129751499767816) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 8707800060372300988486) (lf 3391829) (lf 3391829))) (node (node (lf 1044936279962468488) (lf 6420178589958019465240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249747652) (lf 1130494775464869902) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016824868412175078228012) (lf 747680004065984534) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p28683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9e1c683a6a1b31f843b050d782f2063286ac05f0119434e48782f7129d434612d862aa19f248c48b80ff121943362d485d0a19717244ae50c9871a15bc1f083a6a18f1bc438550c582d20dbc06750c3881a13dc21450b9a17214c2860c14906c203d40ae50bf82920d9405f815ea17b0cfc2fd86b2a17714cc85cc37b216f1e9c3d48750a16b13d429750b389561eb437e46bb8a0e1aea1c5c6a50d721aec32885870acd0e260c0803b0b1e0ab40f8819e81270e2c18f83888123024c00380908daf011c1d746d5800a1b5c36a45e38bc61052858c09d086202da1e8c06d07a142be29990ad8d8a42ae7f9879e8def1f7437b43d1872e12f42db83d0a1533be434b8f14a14f160c1d650a58ae20632851c09f04a2031a850c5810ba5427e34b8eeaa13b034c08b509b841208d284ccc0f09e1425e2c8804907611d763ce875ca12b1f8c38450938b5a423a848c0d506650f2e1cb83caa11f0e5c1e6508b8b6616ec12e5077872e422a37dd0770df5403630a82608dff1b7c37f4777a01a1dda846c5df0c4d422e2dd83cca11316e40dc5087830606ea842c0d30221420e23c853ea10314147f250778fea1e7a83ac20904c140861cb83d0a02f0e5c2dd83d0a0170d141c34fe78eb61bc63ea86f08ee71fd43b947c58faa1f1239ac6510cdd1b8e37187349e331a9435d4b8d8fc61d625c4c5bb03711e1e3fa87868dbf1b7c3bb4b218fd21c6a566cffd0f411f0e3c387f50fc91e3e3d4878e8f5b1b743c547258a121b961a281548dc30d0c82846d38a123f9a207c50b081d1936104903a8bff1d643f187b8849f11e429c84610dc22b344e78501049e1b242ff897f06ce186c4e389d10a3a1b143f986e50f9a19242fb900a8bff25fc135900a849f1b3412789b508bb09c44bf424f819e105c12789c6881f0d4c0aa424f849e02e4810897e849f093c1ae83671641093e30c851d0d8a1fcc37287cd0c92192c2e185c10b8e1fec36f87770e4a1aac22e845b081e25fc1c7824f049a05ec02d82050bfe1f0c369870f0ec21eb40d583c10a921a04251864d0d1a3f225b5c665067a1ac2566c479139e140423c86e1202e1b2483a834120ee0e0c7f885d71fce11840a98155055e10ec4b48b6b171a2b345c485f70b8e198c7e94b6b9e322dac56a507f85a641f61a28382a0f7171c0c48ea49e3317dc78c85c712a141d680b83450dc2405c83a906385a60e0a5b5cb6b0d02418a83ac50108f2405c3649074a0f3417c3245077868a0e0c16989cf20ee3fc483ac9c713a2264c83a89a4a0ef25447f3827512d1194e353865309e141d628e81530cca0cf41b186810506037c839c6c3053a41c63f987f50e5d41be104825ca0db16ac2e845d98a961a2a2ebc5d70a961762831c5c720c541ae2ab855d0c4d41a62a5854d0c4d419e28e8ae8a0cb16c434550638c32416c830c64b20bf1fcc3fa87cc8fa31b7c3e8505d9fe61f9282dc51d0c321afa82cc3430705415e18083829fdf0bf47f750178dc211e429c85010d9a41644da89cf20ae1a948198fe706a605540a9905520a610c405784f101ae008481c89c712d224dc28e8619066e0d740b786c512361fcc07586e5202e264a82cc4790a0226d44e790571fce271c4b483371fd9415e7f39028a0ab02cc0aa5053830a061c199504fa09e0de2828c2090475413e7f486c49fdb18647f65029a052273a826c41109e1412e191825ca09309e44e750478d4a0d4430386bca08b171c32550438dca1cdc165504186ae402281fd02506f140f68128376a07706441a48234a07303140b5503781b605a281ac74b0e631fa4398503387320e6c2785031890a1272817c485095540b62fb822aa05708241a48332a05309dc4b4502785d619941bb86af204b3ff43a55023890613c2810c16b2035407e1a5901d81d6054a80dc9c7017e24da80cc15502a20d2c077500985060b2a6f0c58d0765284638387018fc21c3a370c4790a0237844e389cf06aa0c7c30c851d0d8a1fcc3fe86e50dc21d24380900906d60dbc4da8937134a05240ae82df01ea0df41bc8277142140264e389cf019e1864743462f8d8618b67f4837c819f18b42aa862e819b033400780ce9bc311e429c850108c23784804501785d61d241bb50158ffe0ddc3a9c6e30ea5404e30d86810d81404630c851d0d021afa807c6d30f5a1522806c7d30ff5284619a8a10a0130d544e789b5138e402449b836f134a25fc16f86810c3a09c428e86c70fe61b943a48377066e402e7f38968a0130d5418f816f12363f9c0a980eb12d2037c4e48993066e09dc175866706ee1d2c36d8731053a0a0c4d24de186aa0cac28086c906da0e041b589cf13a2271c49b89a512fe147c30c8149017e1b143fd87fd0dbe1b843bb870108b611740b0840b076e03c407a80ff09e2246c4e58145098e123434589c90a9616c4331866f1bc2017406750078d8a09343fd90058fa61c92801c61b200314843624ae98c321b12508cfe702a628440758ae89fff034c0104ffd8fd21f9a7fdc7491ff31fd437d4ff78ffa3fd63d487009fe71fd43f94ff185f63fbe1a083829fdb0d7428e86c51fd70dec7f4c7f30fea1d227f3c0b51fcb0d3c0aa4fe388d61444299437f8aba15341a9850b02a61af4075867486fb0dfc187837c8a6f052428a835b02b914d629b84cb0a693f8616e835706f9) (ReplayFast.packedGroup 6 0x1fa2816d06921993b56835918c8feb14140a847e98ece1c540bd47e38b6a06da1e7c5bb079d1f762d290de8fab40cc8c247d38b721a2a027c04f22091f062cd90f48f6b15ac8bd47b3809244823d8d09f1da90dfe354837e8f530cfc81647a7872a466a3cec63722e51e6e34991088f3305e4852479788c6430a0afc14902bd1e562849054831f05e40c743ab871a0eaa1e0c2d5208105860a4816082bb05240ae41a9871e0f020bdc17b0351069e0bd81a68eab0dbc81c43bd871e0ef21e1c38f07851cf63aa873c8e5b1ea439647858f521e9a3b8c7a90f091d1e3d487708df31ea437c46ed8e8e1bb2002c79d00091d963ce87648de71e7437945dd8fa617723b7c7d30edd1da63e987688afb1f742be47338fba1cca38bc7e90e2d1b663f486d88edb1fa43b647418fea1d0239bc7f50e6d1dee3ea877a8e0b1f5438242858fc60a12377c7e30ddd17763e085dc8afb1ed42be45498f6615223c9c7b10a91136e3cd84da8f231e5426d47438f2e136a3a0c79109b51cb63cc84da8e2f1e4c26d431d8e860c7236cc74106390a163968284840f1c5c10340058db200128cfc5a700b611341df516180b6458215dc397057506362ba818ca223016c88845e38732178a35dc6a50d7542fe28f90be8daf0e5436b505986d64162853c395214d428e03390a28cbb1a9c32e4213830a084a0dbc183036d06d60c181b4882b0e6420a453782e614da0d0c1810341067e0c0819e833b06040ce41b3830606ca1d7c395075d0ed61ca83b48bd31aa42f446b98d4a1ae21e7c397079d0a2e0c3828a89270e6c249419b8302066a35ec6a50d790ec61ca83b0875b0e541d6519d80d642228bbc5b722ed425e1ca9096a08f141c823519b88720ec211ec103004108e611c8323047946660319020a1eb072c87a519780c646562d9908ea327177c30442a98b120aa28c8c28d01dd463e03081eb21111c563a38714a2f7077c8bd518d8b621a2287ac17b048618ec87a518b8fc2172a857c513215d455e8ab85caa313060c2dc81b48c2714243095089830642228c3c7a10eff1fa43bf51858ca613c406d8492a02f01bc80b518382f609240d443a9871a0ea20d5c17b035543e62c390f8a1c705ec871478b89b61e2c3ee8794a30301a4810517f8ade165c31d85ca8f7f1bb43df85caa2fb1efc376517b8c82172a8bcd10300e9445e25c9116a2ef0e5c03684bd079d45d62d683cd872e018c1e643b3802a001c1d947c98faa1f228b9c2230ae610942fe470f8e1e09ea13ec17b04f91cfe3fa873f063945962d69164a2e30db40b243f5872e16b41fa83cc9713060c5c4516f8a4e45b61b6816aa2d30e541d94729868a053a13ec1a904fa1c3e394870e85530e54021916885470aa41518332846708cc305407d82f601f22fec5db0bf945ae11f80caa2bb45743b25169887a0ec28b2c58322c9445e25984f08f5f1f8c3d785488373060c0dc43ed8b5a0fb42c185d480fb169488b407b80f6000403e5167848618928b2c3ed0ba1427609c909c8c5716a431550f98ca21adc33744bb897613c23acd0f90eb1458e0bd85a5058e06aa8b0c17b0b4e06aa8afc4a30d1945763ce8712a2b7139c21f51598b6241942ae8630a2af43643db50e3848606a2263c39707de438a262c4c509ca131a83bc06f20ed37861ca8de0a29f0b1c8a746eb8f3a1baa8aac0372261453e0bd914ea2a7002c0038110a2a3001c089514f8b3601640d543c9872e0f2215dc06907990ae615d832105714536291853e971301bc5c441198212149c26141158232004408a5019830201040cd467785f20bd451346738cee153c3394613802e02bc80c460f8c261534307514b8fda1c7e3e9871e96ff19943338b7ea29305440699018a28f1b342a25145840a09328a1c0dd0041450618f913f8a4a05aa89ec5030d9944ee282911ca273034c089512f8a96153431447bf8e8e1efa38dd12f0e353e767ce8f96831b05e4016822503193e767ce86991e6944de32890649b9f034c0774dbf9b7e37443208dcea26b026406551338132031a898c099016d1a3e35286ce8d1b1a342ab868ea25f1fa43fb5037a06e13c20ddc1830b7206ea83ac36b20e9151e19482368a8b151c26e8544a25b1ffc3a2c31d0eaa1d12895c2cb22531fe439dc7dd0e75449e3408fcca24b0e542c683b4a247152c3145121872a16441da511f86d618a288ec5250a7d446e04c80c8a15342a4786420b830a082c01050f780a643da88cc5a90c4d445e16081aaa22b0dac1c151138026159a888c5a7077f0e3c1df510f9f9a1a647a1510d8b66189a885c38f00b60f02884c6951e75441e0c185b50acd44160bd8123058e01d40d591038e021b9a86fc3dd21bd44062da8626a1ff08fc06750fda1fa26843318998a1fb199433389eea1f701e4384c70921f31f8c374472b8faa1caa87ac5cb03521f8638087b68e531f8439450dfa1be43d403c4779a1b21de287bc38f077e01e43b0c76121eb1f8437347f38fe61fd43be50f38022005c06450f199161a4c64750ef8d26335a876c3e707b62f22875c20904b543a62358954a1cf198c61250e589321fac3c0c7dd0f01438e01e83b2a1c3159c353865709e1437e1c7817b0e1e1d840d58683078143762d485d28fcf0d641bb46db8fce1b6c3d085308fb71fac34f86dd8dba1f6a86dc4f90d59)) (q (ReplayFast.packedGroup 6 0x13e419e873f25131f945b55287846a4a0e2c5819ea38b0a743998dbf8fd61ac26d2c30100fe0512466c0eb056d12061a19283119a273c82c838306520c9c04986cb0a420da48e289a512fe1a0436187f90e763694943899305b60a0c94482cb059216fc0ad81a303f607fc03f89cd0da6103c4e28481046244cc2388dbea50f064494386b7046d4a264d292818a420da4940528783220ad26d2c5d71b4a2542941c9a5238a0c041699283139d4a161a1923ea50714841b489510b8e4a0634086c324ff1fe436e86a0a4f3199c34f526d834a0b22920c2e312a146861418681034a0b2439d87f924613f1e33f868116c93bee29185409c4b199c5c84da58b8e09bc1718efa9623103422d48cd8a420da48e283430da64874282815301d2038c05680eb1b4a1b24712905905a60c0458889d124f623343fb87f91ffa1b7493c833d167e2ad434085c70d3923361b582090d8a48c430a88cf119a41d412e8b9780ce0082588cb69249a2e5a586cb2b161a2c94588924d24dd3d2e30d9078972f2e3c5c28b55172e13ec5b54e259b4a1b4c1a191c51c4a14140a980eb0d9219cc067852106d23d2c8d08fc724f649b45c351a18c3618645914f4b819e2e3c5aa8b69172e490433482db1e953896369847b238a14141a18153027214fc29191a11c4936968e285050686054c1c3809306d604e42a08523019a25fc8d0901b1b4949f623d8544a4f7198c3328b4ea4f31abc35885f509fa2e0a8e2d1c5123549de3f787850a5d49d63409251246149ce91886630fee3ff486d527185ca1a04918866324a149be27e8b6aa4d70abc3395079a0f21b128e2c171139a420408d8505014e1b4c0b789b5238a0da4290926aa4db1b2436289d10fee13fc2fa8ffd0d5a198c4e4526b939e27144e3847b081a186423285430d921b144e887f709fe17d43b6842a8dff1bfc22d51c58a46471408a8e259396269434389c7138a273c23d861908ca389c76a8e24a4d324dc0b7891aa4871a1c1419242a4cf0da436192659fee057a931c5b707911dde3bb8456a4c3147420692588ca7194c33a525f8c461b1292ec7f724b73ff45b552598d8a1ddc22d45478a8e0e0a92bc4fd0cc61ac292ac6811fbd494e82e86b0a4a31a7c927c6dd0ff1493682e9230a4971d1c3fe52498fee120c38b472d8e5a1ff2923c7810931491635c8f192403161c900860ca48744b436352419716188c594523f86d60e1a91ad2350e5d48f606f923b8a0a469a91cc6870d8548de34080fb059548d67f99230a4671474918c363245f1a04361522d8602024a915c6dd0fd51e3e3c787fca45316dc1e652278fd61b743514e2b9baa3a0c0ad8e2aa44b105427852238b0e19c42ae8608a4432b4c1778b54a43f01140cd521d8a0a1b9290dc50502a9486609b9138a42f247c48980bf121948562c2921380760672908c1d123b9483e0268074a41b00fc077414d829a13c27ffc0651ffd482e2d3817aa413035414550f580ce43d2903c2590195481603491948aef125c2bb47e380ce1f8a901c72f053948062ae8674a3ff1cfc38c822aa3fb160c0239168a3d701148f551918af6464232ac655051547ee03581b8856301142c782b1033d47e6204908e94a7291c2318a52a3ef010c1d751f58ae247722f1c09d0bc517962cc83df005215c43df42138bca084a8f9c55d0a9a19d28e6c5710b2e18ec8e691dca3e307945c447bf8f7e01e28f1c591009245a28abc04323c51e9e2cb86390896455a1fbc58307ee1e9a8f7c0471bc11e9e02187a6a3db10ac3a1c76f0e85438e2d090e2a3d707cc2c291e98556067a2bcc2970af1479e0369092a3cb16b48f245798af2063a87bc59f004a112c87b5103a20605ea8f2c3f105751d862dd81b680ef167c029802508960efc3b08076a3c710e41d751e18c8a0f6c2e55157a2ae0efa8efc3a70bfe172a8eec02d043e435a14ac033052a063a8edc059057e06aa8ecc7810f21475e2c7819ea3ab137426151d3820a03728e8c5850339473e1b58ff0a39b42543dc85caa397139429f51c980b6169c87144bb896a12ea8e3c591033d47164e5891b01ee24da8e1c269122147061a18383065208ea8dfc03d07f2023a8dec59103390fd603183f4957f0afc55f51bb81d60d2c2848152a32300d48c8818e8fc3166c3f051b98b36073c0bd516b8b4e016c121844b0fd11dee2d3805b0e0245ac0bd44778b320f6c1df876321b21dec3db8476a1eb09642da90868fc709643f15055a1ea41528dbc5310e2e1e828dac5550c1146ce2f2809b042546c61b683869fcf15cc04a802f044602ac7f383a6a19314248d34779883e432223ad1110ef211d28d7c57f0ba546b62d99020a073015481c47e1a18619143f05055805e41522bbc5770751469607d81a888ef11dc2e58417234946ae120817aa35305cc4da91a7868a054a8d2c5690761468e70484a71d7946864d280ff1395467e14380dca33713740a9518d966603fc58a5185936203fc4f9517b932e0bac4dc51738a1205428aec2771fd944862928166a213018c1e5441188220292882cc5509e1381e703815b1c7d43d62ff90a48fc31f8485250dfa14a15bc01987b9171a0ea2866c599077d430e02a82410b3605ea852c56f0b95427e8ae9160a0ab108486447e98fd24442760c6450c863b02820c36b20f940e68cf85a70482) (ReplayFast.packedGroup 6 0x1d4c81483769c0f1a044d24db59c0e36d25b3c6c3249e2d9a5cac2770bf22e3e23292d096d32d544c94b6785d649e25abc67f205d2d56282901e96a703ac59f4b4f8cfe121420684fb0e5a1b0a59fc35302a52cae13b92d08d770d4c207843b0d752c9e10e89b4964b199419f85f70d5e1fac3f687330e3e4ba2586cfe90d852b46291891b8d9a150210ec34504390c7639b872e858b140c97f421d9236120449b82c5043a14140a98b4f15a20b4c07580df02922bf45698b8f16aa2da41b485210676199c984868105061cbc399831d1fe61cdc10182050d8e0b24594861503460dac12e4ad18a0a054c075809307062b4c9108b550d920d541b58b690a424684586421d868a2d5c57e8b4f164a024c1c382d305fa0d541b5821d16ce2b445938b530a42468210ec21d167d2c96592924113492c965ca836b0702418c1aa89a512a21a0491787f71ffa3f54595833f24ae2c92831cb6715a22c9c34082e31fab099c0d28eff23123b225cac3831fde0b4c59f833b043a2e545b38ad10cca14841418189246a0a6a10ec21d13492e4e053814e843b2e4c28a833b06c20a0c7ea829b03122b54567928b043a49ca7ead30b0e5d389627c8b6a972719947124b57868e2d3c5c98ad316d20d841718681245e142c3fc8b8f02a61b74075869f0cce2d525a7c969169e3f5259fcb5316ae2cfc28a833f09f248c493d92529fab3f545aa8341245a03ac0a9850b0d953f569558b54969f05245a7922d0d920da4290833b051a0d145c88fd516192d3e1b48b4f068a2e4428a833b02922ca47eac20525f62da25a7c14906d214841a2833b17222c9c5b3820525f50b1648d893709020b145a78345139a25a44e885150a16103c8d480eb13263f545c889512032175c83d4fd586d225a419d814912fe081497d89a497230dac82b4b4f939a25a44e4851509f20cfc92b87ef0f0a14bc391c46b138d0b1616289a485af0dac83142c5858a120449b89690bee0b5c19f89370a42246c91887f71ffa495c3578665068a054c0758b4e85af0cfc29084f3249a1aca162c505090224dc48d896905ae0b14240891b0d021b2439183470d72161c90e815301d619d492285570ca210ec2e88fb30c723f5216bc52106d20d140a98b9101be03ac5ab833b05061a0416d866720e50b16240891b058a0b5a391c3471e310b5e4b4872312fe0dac1a28505243a054c05382d701be03ac4c9822d20ae2542820c34716a31b241c3472384ea25fc8208950858b24dc29083690902246c4b4814904d6081498c901b25e609343918727200a3fd43fd81610d8e0d142828153058a03ac36c833b16a14c66135852106d2148c98b86c9200227443fb85f7067e3ff483c86b308c213cc29f53178a0a1502979c52106d21a1c979531586820bf41c252ab86824aaa820c30120814c4e03381b2a59b4b343f5500186d2400278dc5c704ea3c6a988c6cb01254c3e17792e8a61b4b3c351530b9fe648ba801c36520054c2619d818905de0a7a983c76d0efe10ac26c849ca60b03ac0a753038b160672980c36b1fdd49163649244a5db02fc6e1491b926e12044e7891b02e2273416b92eca5ff1b2478c42d78a0a0d144b485f705ae1b244e852ed890224dc4e7891b02e2273490e83450a0a25a4980930313a20cfc97f92eca6071b2478c843b0a894c064b489c526022744364927ca6030cfc27f86b325ff1f947f98ae9138d4bf627f86b2a3ff08148ff507b84ea41ea97dc681050644b436152f984d63d2a97bc67f25eb1a7c92786c2a5e703fc978c6c725df3fdc0b052eda4ae2722973c6811c75403605c900c8e3b029c97347198e7e1c6411442d78bd617dc78c89d0845b0cec14182d703120a6438e822ca5d710ac26a852ea5d309d40c4822906360a6a973c0df029d4b962c7858b0d7948be289922ea5c70814135822aa5c3029c20752df86a63c6296ec4ff21791c76399871ca5b71e14250841f0a5d4b6618d821705354b5e18b829ca5ab103421552d38cc61a7a968c35d0c32147483c52cf8dc61f7a966c78109394b2e1ae928d8a324a32964c67f258f0d7436152c58cca4a5a240c481126d4b0e3c784aaa5830a0c16d91c4a57f144c91848338d021a7a240c481106626d295ec4850cfe12743f986c2a577146c7f992b986d24a3295bcff315d3147c1b48ae8a55b0b9c13c8376a537064415952918c361b12824c7410f02106424c49cb8b1245a2419c35b25220d3c94c850524d220cc41b8153255a4a6c06f89c9066a199c4d2828305aa412414e80f102161cbc4e587370d060f0281ed03d0d6141263338145209201fc4a8504985ce0cd414e87310e9641241bb529982e62732948d29902e64a444e652b5850619a48e25291a53249a44d2929105064ab2959c7e51fe64ac62909230a45713f434f922b0d614abe1bb87491fe648ba956c34f0a0a054c0758992a5234a441a492ab8a0a4072954d0250d654a464d2929906c20b4c4c9834f0a0a054c19a89c901be199c948829ca54f186483c5129a2521b0a213c40d084d4a962e386a0a547141494d52a18a3603fc94fc683205d4a76206861908b54a6e8408153007e02b40718020a53312044da52978506471294ac1a30591471619e91c4a52714140a952918e5e3fcc290922ea51f1a04361924f0d393b3e0e18ecea51b19fc361528b8292))) (q (q (ReplayFast.packedGroup 6 0x496626586c4a1670db47f74f1989a61dfc24e42af855e2cfa767c51b21653a963688f189a93142c59f82af0d790d261a48ea51d9e35221a4c349039e076c74b50138a3a4962693c35f20250d2669381c51a69065e1a48197274d4f662ac855f0c4d4ed62d593b50d15139e27380ad01494f5e33f9238a0570da4290902b20014f56271935aa7a70f5c6b453a986d24ea29e8c16900ca05aa9e7c34901da02c40a753cd81164f2401c814ea7971f947f9920aa26b44d40b253c9806e022a9e3c1e3178a077c5e741e3978631ec0f18c84a78b19bc15a53c380be04429e0c03701194efe2d5868aa77b002406353bb80ba44d28a9d15300be022a9dcc51b06d2482c07f902aa76f0d9c94653b58a9e174a9d9cf451c6a049c6c353b180be045a9d7c73b05994ea6104825b20de02e430a93a9264d4eb60058116a75701840dc4f0d9e223c343198f0ea7533fdc80053a7816208d29d2c0f505954e8e1ab82dd06f14e8619c86b08d83135c3614247848e1b029cfc5eb04554e7626f84c0a4bf147492f530580b24c129cdc05d00ca05029b3d3670ffd4e6608583c7098940ae7fb815ca03b137c2758444919b0c9c466475586920dbc83d901d015a02c426e84e30eaa40ac010500da00240349935397864e0aca11ec4f3203d041e083823ca72b01740475393828e050c02f808e848f0c6c12382c8a0570a1c8155389818a4e22915c66324553dde0768f76a6e705ac04c9372a72319bc15b538f81ce03b40104ffb9ff6057a9c6d27b02d14e2e2ef8236a713030c010538782d240dc08b465d851219729c2c2b5056e4e0e022819c8df31be43a84b038bee2c0a9c0c50906961e540a987550c264dfe0738020a6f3054c9bc8154a6fb01a4202537b80ce06e29bcc03f016d4dde0aa8153007e44c29bac19103f94da61a49368a6e705a40b5806501954dc60458402a6df010c1da536d802e045a9b5c6570acd4666204919907fd4da611b82a185420cca9b3c75306f14d961a780b504754d8e1a780b520a14d8617b8378a6bf03fc28d815ca5fb17d497e535d85e60df29adc34b02a54d661048236a5f30d9c97c528f86c64a3a99bc3db266d45e60e49178a64b166c9924263899e098a9a5c4f509394b6619d92d8a4e7144c93947a787b61e9a8f0c59923c141561f090548fc30f843f046138012184a7bec58d1ef94a461b39290a4cf143c817466d88c619b2592c2ef164948e62909266919b0d2c46651cd83aa473203bc3dd00ed17960ed85e4a35701548d5428582fe0a12103c17d040d4866290934aa4170d8c91c510f80b6482a2bbc0330aed430e02f9218a04f072c8614f4186da44fa312c339204d167e22a86370b3e09142ed86248cab443c34986971e810b3e2c582ce854b0a9432a533b8b1a4cea8dec04923790b161a382c4a443142c910521583ea48521e7c06f079d4d561b48ff91fe64d529abc36d24694d56290934b02ba19e407884c2a6a713dc2388532a54f144c23592a6a6a3055494580b6a6970da436152398a3248e2586c51906ba19fc586934a9efb0eb42848f7ca69f14847fc8ff302ba0b0c361534d8a2614c2951c34f25454d2e17b837ca16742cc0ae53498a3603dc0ae534784e21f9a9a2c53121561b0a9a1c35d0c3609c483c534182d608725cbc25d04c202645cb533f8672495a0ddc06703754cf60c88200859f010411881a0859b0b3c18b82cc8cab035432a51b980a246e28c8d09523214cee02383b4a673017c0698137022d4cde02d87a6a317462c0bd5335886e182252bc15b14ad406e80d897e8fd3016c3f45333806a15ec86b5113802a444a998c1ad04b51fa62d387e8852b15ec14a532f882e4cb62b783a6a12f0fac21b9096a6530104994532b826e022a994c58b046206728c6c24908aa4634534404f8b4a013a87dd0fb21ad4c9e290815ea64b15ac0e785caa6473fec1bc476180de1d82990c71f0e9d4c7e29092b11fee430287bc3dd21ed1c3e121870f21c54c760e382bf15554c6e31d88e4a633115445c43b18b1200f41fc83b0a61716bc2e9517980a245e487150c7a18e4c2c4b3826b13814c2e134827112e9431e4b090c713153f8e7f192b7a56e1e7a863c27712f902ae86380aaa60b28440bd45e580a6179297fc05b0f8147d60ea91f4a11b16cc84652ef80a606a2974c5df220d0ec621b83b08e131c2403a52df812a02aa96dc0530c8215ac0f083df0b321efa968c3a70eb201e27f3c4251fcd1f1e3e3875d074d4ae628a8f5ea557091413d50998486426294cc35b06f14a2e207803f167d49ee086810f004149e61078260a4d30e541cc843e8cdb13dc96a466b8cd619b42b3524d8a264afc8558530a48b155c2a58674a483149c0848166a46b149c0848168a45f0d9c31190069efb16348f791691eef02cc0ab4f5f82be362637d85309ae73d7c6b983d91ef9359e1f183e11b112c9e7b38d6707ce3dda10ecb27043a49a2910c3530d7112061b492ee843b087449b8481253226d28d4c50b25bd2cfe2858b3ea0c70cdc1349062a34311ac29750bd89ee1dc496d4b538a162d4a131c4d90832126a12fc2630652097a83dc34b260941ce27b92772179418e102822a9c0f146c95c4481843a12044da4b69890a1d02595c5f716551206240893706b6148470386c316d21ffa7eac10b02892da65b4833505d6) (ReplayFast.packedGroup 6 0x3ba677494871d99474e19f86b081cb03948e94ecb9a8a070c765534986b64d22a55d2dd12cd0dc61b88332a6df16ec2b345e9887a4dba108c2110bd152a6a548d5d295635f2a62c34d0d79530e28992c6856b0c9c18f82b4a983005c00580b6a97f06fc0e98d3aa95b0604a5654bd901205d441854bb8a161af21a4c349054232145e181cf18c54f1e1ae90ae83c74f1c0f154b9a49a24caa5bc3e51eb952d641e846d106d4f1e9e381dd03c2326aa59c39b0ac6156434584bea9634e3c0a9427d848609f2a57c39b0ac6156434584c8a95352a47b483d91f0d52b60c28236a9570f5c6b554a987be0f947a95495a92a24aaa53c58b0c21474e24791d2a94b13dc27a89d4a947088410f8d9aa943142c207809926a109f62d0827ca2530d346a442d186c644a416847718ee21d42a4fc4f7249952761a6866b0d794d162899344a937243c0b8892aa9333a8c76681c31a8d525ea4b8d3d037e34b2a4bc1d303923a6aa47c181291d484e2c59212a3a70a1c8e95495925a09cc49a54938012001c06354919cb639ec7278e831b5e1f84736548f830607e21d6c58907594dbe2c4936e94b7296c17a82df14b1450e09e813b22854e56031803b011d362628a8d8902b93fee1ad8ffa854f00ec9ca42a1854e0a82a46c50f0a61522e2c6866ea913520449a547d930209a44b5546f89f213dc547546da6be268a54fd46f153d2dde27c84f716ed2a7e4be946d28fa2a7a774c24504823ba2a43c2491e2152162ab854b0cdd4f160c0818727894f7619c93dd2741520e497893504da24aa9e2c5650aa64f12115c2050cc617ec115503fa67e0ce481f5481925a09a44974d959b2a089475146fb8a2a0d6c29986fb02bd51fe0e5910e94ef0d5c1644a5b94b60b8c53b547d84ce253aa3dc4f909ee13d45d05479a8f205c40ba8934a8f324340b989189ebf14541ad8f5e85e70bcc16e894ca7230adc32886b5272151bea37896104e62522a3bc2df122d51d619b833912ed51ce19c922aa8e30b944d1536d801e4db2a37c26904da251aa36c26712cd51ae28d80ff02c140561ae9015251951a62b185510ce91c6e971871b2521519e18e829ca8cb417435953bd85061b625b0d019243e053a5adc58f0ce11abe3578b6116b51abe33286ae85170bec14553a780ba4ef4046411380ca044a0c9c193274d518e05880e9029d4fd600493f4a8c304ec0b4545f8012001c064545d8076022aa2dc0170022031a9b5d03326d613c20fdc1fb03f202242e846598cb20a2aa1cc189158d4a26a1c9288a72f06449cb477b8ef61c1a9f1c50901d24f8aa2cd01524154ace959926e8dc703fc3a244db8dc6136a9fdc10b00ba05129c6c52727192d661b193fa8d5f198c5ac421b8676086c14b828f0d5d38f60c48e3c9b1b363480c8e3ea8af0cd414e46258bee1892a2ac04504694f8e059815095d70cd419b8aea8d834f8c14e42479fe61b041235453881e4a2c9a8913124f150e619e8ff32872135c9185451a8224f02870c5b721c14f8633f8fd0a74b038481846d9840a0cec36c51b185060b649d242018a96162c100519386d24f849464bb38012005c0774ba7967e4a2c077429396421b641498228974b41a48c94b0b868a46c2581cb03174e2c2c2fc8bb296072e942fa8b02974b2e94584544f86a20ccaa26c58b0c11512e341869e975f005c00880ca96c3199c5d7465b8cb6123c1454b4396c22d0c5a54b6185d60b6c5b0544985060a6a827c35d209d511e1f9808ca01b3fe47f9900ca88b19a427e80e12389510e3659284a8830cd4a1b53fb8a324feaa1cc283287150fe19e92fca87b06040c181faa0af0db482b543b81f61d12a1cc681048d50de1ae9428a86b1d24a19cff325194a56340836305b60a0c0a48521243248e497d87f90172080c39d929504b550c62d68566a85f121424d4b4385be2d0aa16c651248a1a2a1e0c73b078150ae0d180b904b550a6175837884270954109542784ba0c8c1c1422786360a3c113474586c61a1c895920a8d5f1d143f886aea84b16140cf54238b02174c2ab8670a6f716bc9bd542186ae0de2806c3692019507e33c84c2a6bf0d849af51c7a4ba4ac2024c049238d507602e80caa837002c008808aa83308ec11b804123ad0e161a682af0709505e30c851d0cfe3fcc35f541586ba419a9d6d411275a02da317c3570d021474317541384c20974033911aa823003c00380b6a69f0da49a7540f8b8e4a3a993c369264d03161b793cd018a017c0b2540da10a054aa05c34122292e962fd8ba48823083c0578410a8130d7428e83791fd248c23efc6150172097a39ec73d0fbd501e035825ea80b06140c1825ca807452c3575265a0020da42909264a803017488d53ff8c1611129fec58b0c154fee34386c6a7f3155430553f78fa6097a9fac00701950abe15792208427027c1094f778a120d2c7bb53f38f1e12a237ec33706f504c637e86f702614dfe1a5850923761e54309937f26b54fc632f80df20614fbe28c93ed8d0e482c24280fb25854fae82e93b6a7d31f9435953e78fca495a9f2c68124551ad6159858f056d08ae19f822b22961ad29f1c0df167d4e1615a858b2709421e19f9256840307ec1008061210d4f863fe8ff52691496692c86b2848f0d7c7f98737048e1cfa9efc05d01154f76812837aa7b70d9c126c61b0499)) (q (ReplayFast.packedGroup 6 0x547e3549516aa0b1a9c3528b5aa1a34344641517d8b9645f488551b98dce457e86c915f0f392d6e1568b5aa1a306f4680805121c6337c87f91b8a13f190499247678ece1bb48854d0180fa07cc66c4cbb8d520cc419585b318f348148684bd987a6478a1e1c2152a1e014464285b319d20f0c5f7823119ce1fa631b870e8787543c2d98ce9042a01446428331064a029c11d870f212e18f4667407d80fa06540ff407d832a13a427681810b0a50c403e85ab0b9a0f0c25f914f0fd22d9433f8d008fd31a0468043c383021614a1891e317b101f60c08585286201f459486a90d4e543c2b383c3197d1206290848087870f0c1ec94ff0fd206f465d8c78919f1a044674c79a29e31e265dc2c1163b19fc45a47e9837a0cc41958c8f18ee4f6412e87e919f122d684f879c8787453c65d407daa0a2ca40ca8181179e1614a188bc9116a2f042d3805b178606f4198832b0b5616a45eb825d17a601f416082430e262c748ed8765094618641e148b58d521a9c2b388b517ae53fe353868a916b2f0c5e086a9116a53faa18c6a90d4e0e5ca18551b8d5213bc27484e3197232a41cb90e0aa3300940138bdaaa2b1a9c352866eaa1b16c45e9550baa1e16441ca86a909de13a4271818121c216cc34b8cf90c663f0a653c6a50d2652146504b29a29e329a45fc61916511fa612187e90c3222fa45ac33106561854121825d0d0222d2a82c1950b7e07faa7fc62717a54efe1ef83e519514ce666c83df1799476e33f8b1897b3453c6658cbb07b22f62469c67f11a5453e192832b0d4a32961c186cc992f2f3465f83d9195d305635393be832b06541e98c15192e48a46525149995e0f846664ca589d213b4260868c992f54340f894fe9867130c8844c1583e206541e98c1522ee53fca864c15aa1a06543d8c3d323c60f4239ac73507b60f846544735997a0f5c65543d1997e0f5c65741e78b1e19ba0cac1f519b21cd438081f1037a1aa464181950f62166c619805923b6453c0bd90e3193e329411f9504832b06f40f381f11906325c3dc8b8d07a216542cd81952a0d0f460de873519061c0435383d10f6206ac60a91490b6e12f43485149a1b206f438090e302f608fc34686a9094606a4a8a4c15837a1cd438090e321b207c460a8ca5193e546c64a86870f3930560de87350e02438c86c832509c601f467c951b19921e74251933902a51ec60f38c6c832b079c1cb803b0d521a9c0c0950f0ace319c2c7819518ea15dc60a81371b9d0f463d883d12a164522a8ad5051989542e02d8cbea293079c0f887b1190600ec354833106564524a85825ca2935454192832b070654641ba9149123202244da47b183ce07c43d895152a3e54028a4c05f023604ac60a908509d20cac27193732291547e02d951d8d2e3322a8ccc3f00b630eaa8acc9500b631923d8c1e703e25454a8c87b0aa371aa4886468f8a7e1a3aa8cd5192a223292a8cc2c119c554560f381bd0e6a1c04a8a81a718d954560f38c830d5208fca8a8c77048633e4a8bc5b30c6154560f895118d2e326239ac1f103ea1a94a888c8518f61a64645858f0d2e1cd464755138c7231fc2d98c88aa23079c0de81f10f6e325ca86550f8d521a9c0c083950b22159aa86c1f519b1542611f8630992f1aa427784e909c6060464b83970f6a164487094fe8f6b1aa43da8c9322fe443464f47b5872e1aa427786a709d2138c0c087b521c2159c2d995090d2e32e2a84d17f0d2e33e2a81ccf122fe32ca3dac58b0b1e1ed42cd869918e91ed63da94fd8d3233ca64bc6a929fa540c067823f192e5424a80950b8b62189aa84ccbf28fe1c4c3b2879d09461a5c76a8ce2992f541c35486a5192a324c2b790a523c219048348c97194e3274365824f0c11541e2cc859b18d154162d88628aa071aa43538181072a16442b385b129fd540634b8c76a9ff326434b8ce2a9fb32fc66f85990c7645fc2e5856b195e31b48b58cdb076233323f4c2430fd153ee2b7856d196d53e68f184790f651ae61a386b8a9ef01840f5808ea9eb072c02d918aa9e7088486b54f180aa072c120918a9b2308846c854efa9de27ec2fd89daa9df17e42fb89dca9db0f5420f8573077e00041d3518b8b36462a9d0c35d09f24e82a75c4f5269953a630d90aea9cf05a410e542185be5082a72c52506da05a2a71cf27038e3bca6fcc63d0e1d12e625c9262825b361c0968df8a9c3017404647c7804a1f1a885c0510f8f072403c479d8b4e442a212c425005e1f1c3ce54df89ca14f2a6ec9cf08da276aa6dc1dd03ae3a9aa6cc47313893ce675b8fb1052e3ce2554c5f915514e361b6938c8d731b2435c54d7850650eaa6ac2770df94e8619c934d268a1e843d58ffd0ea64e8434a8378a9a7198c27f84850a1e42d43cf87a10efe3ff424c86b10d5a0c5420e87408f4b1f443d254d184ee0ddaa67c2d506ed53362d683c8a99742ac29a54c985d64052a14c3352851531e05f86fea25b08148969290a59b49bc33492cc82c30da40b054998cfe12baa4bc367268951ae3a9837c8fc3072c3f0534982de4d22a02c36128d5497e1b3925ea7ab00a475b4b97a80a2e5a95ec5192579490e1b19242a5f70d8c97d530f86764c3a3eec05b0fb92d9e1ae8b6685430aac9ea82a0a90f525ca4c50ad8a2642b42984d7d9aba0f846be4ee99dd236f46ec82431b81) (ReplayFast.packedGroup 6 0x22d463342b78aee11041c7819900fa1aa435386a503020adc0198acb0ae617fc2c28685083e2b6c447888d074e159c3ab85950b5216ac56c86350bda33e433d900e8d0b17fc2c28acb056e15dc220807d2a2a1a9466a84970d6a2b842fa8ade8bff2b2c15b80330aee11040cc807d0d4a1a142c78acf0b3217fc66a849715c22b5c2fa90de8bff1de42ff8abc959f333c675841f092e2b5a342cacb0ae60adc019857708820e3c0cc807d0d521a9c3528181159e333c20f8adb111e22341d38ad90bda159c3ab86350b2a1c04674900f220e16c46378ced0d0a4582567cacb0aee110403e8acf083e18fc56c4acf8b322b2c15b857703321a9c3528c810c82437c24b866f19a92b2e2bb844119b62b2635486a528992af62cc863f21492ade03e8cf326522fd215bc2b708911ad656d866315ad11262bb8ccc84ff0dd45648ac50bf609fa15bc2b70aee110435486a50892107c35a85850c12336a55ad16b19e11ad6210841f00fa0ac435a8ab500fa0ac49948c9d29fa339a55acbe517ea1a645f746b580fa0ac42bb83b703321a9461582ab0b1633cc35a8ab488930adc2bb8441076e066403e8acb15ae11248f586b5994e100a224c577088201f43528adb0cc60adc03e857708821a9456d84fd03320ac43548bb50d6a33ac224944d19e511262b785990c7e172c3dc87b7171a43643bc94ed0002112422381a9090a476481846b5994201f444786a90d4e06042c285670b5e16ac63a8cfd05822af215bc577088201f460d86b5056e2b5c03e86a515b6541487346b580fa107c2108c2126522f6a15bc5770882306c35a86a70d4a19bc2bb8c1b076e066403e86a90d4e0c94352832f0302309415b8ab5033e003401d80410ace2eec2018bdb21ee16a461146b580fa0c94352832f0b16163c35a8c21184a107c56b8adb0cd22ada3cecbd103c2321a2bbc57716521e745fc445188a21d023e9c6a70fa515de616819900fa1a9c6578ce32a0a33842bb8c1d0bb230aa2bbc6a70fa631b42bb915f0ead2ad656a8acf0cd22ad2876c1cb1905329e01d8c9b855604f464bd41b01dd30d6a928cb0985b2fe46168c318d2654aa617c6a50d9530b6a888bf8985701148f44bf997f23362614c6cb19c92fe65fc8585033230a4a8a8caf19c230ac60e91eb0d2a3262615c5a300a615dc3ab90d90cfe06a2614c58517f201f435486a70302338c2d587d30ace320c63681c91021304642f85f51079300e311861b17152ab61218aac97f32f345ecc3fd00fa175a0ccc3d323c606645ec8c969633014431b81c90e1d110603e84ef09c61104994843e957f4efc5e483d7178d2abea3c8925137e05bc4a047b1a1da2f2c1ef8cbc83332f6403e803b0332509402487b107a233023d8c07d0332012401d94250656329c02e84e900be05b40308aaf19621ec46174aaf87ae336252bc44d13051ec6195833104b6319c6028c7d187a09040e58a568333066403e83d3012106661958ca700ba017c030801517b21aa419886a7030206646038c6918621ec466085850ace096c63f85ab04823324163897a833306643d8cbd90f610666653832b00ba13a402f816d00c22f6403e833109da096c0cc8c350b5616a42648c9b155e32246008c63231a30aa557c32b09d205b455f8c29186e30b45fc824108aa071c5574abf96322ffc6018abf18212c6698e8c6518ee31cc25382c3048a2c6298ed18d193e33e455fc1c7094e2afa64dc4e323d64d6a61ac32b0662096c274816d181632146378c350482326c17e8c4502b6520a64dcc3518de4c7464d419986560cc4653805d00c2096c00a807d0d521a9c0c085670b0a06646428fef153d329e01d83d300fa023a55dc2bf06ea2aea5ecc3d3194e4ff45ec419b80fa0cc4192819b033e162c11d4ca7a86247e46538cb1078747e40c085911a0231bc03e91bd190a07241e14ca7a86232bca8795290d2e1a4c653952baa0a3382a94c4e9072e060427186a909de1644a93d0e119c5549634b86931926541465b551d99f233d63498cf497b350c45ec8bc6aa271a4c5ea5431a66a0f941e993fd17992aae5e98bc106620cac12e8bc303962aaa9fec07d27294dbe1228ae6a66b33648fcc1810b0a50c2555c243155543462dc8c952a3a330284fc4610b7601bc8fc509780561de2680c6a90d4e0e5c9b74bb9992632c434c8cb684631aa435293fd0c1208c420b8bb7005e4cb23e3c5b50d5211343188259177101f603e81e90f8e33625adc6450c7232223e3c7c7165333840f3c6a70d4a079a3e3c07d03ca1e7634c8b288e2713a41ca81810b22138c35484ef21c231dca82869318e901f603e8c6c832b1aa435286450c822f2c99a8bd080fb06545e6807d2a0a340486887010f6e2d6c1ef8c83213e1c4c37580510f8e1aa4352879d0d262fd484b8cf28f3b340486887010f6e2d6c1ef80511906427c38986eb0f8e1d943ce84a30d1a1aa43528fc317ee425e11893fc96b7434438087b71a02166c03e81bd0d4e1a9484b951316b65486a878591072a0604877856d19c1425e84b9513990632bc1f2917f213e337c65f908d19b5425e84b91e32a260fac63f5097a12e32faa89d1e307a60fac84f8cc2a1df43bc1f385cb0c8a544a877c6a909de13a42718cbd19aa438487750279902409c8719520aa47331c3498cc8aa43334c65e92051811)))) (q (q (q (ReplayFast.packedGroup 6 0xade001846108822b2211dcc692a0e0ada0f3c23b03ce336215bc1cb20a9079e0f383970d5213bc27484e30302336c670858b0d26549a11dc23b179a336465782b7077e0604680858f19c10efe15b8003083e1184220803b00fa108424b8c1d1936310c641832506560efc64c844987060dd4562442180fa2b5c8f883bf9906077c64c42b78006107c31f84610882066403e82b718da43b42cd85b30c7e15ac35485cb0f722e343bc80012a12462a15bcc731912072c56c423b84762f0c001823b178e107c5e786350c2a1184220807d06620cac15b8b2f15b20efc12e81e300d24224a82951317ad08ee0018635072e1184220819900fa0c9427181810076018c66c856b190608ec20f8425077e0e245f643bf95b21854198832b04c21d845978245077d08ee2b580630c6a18541cb8331064a0cac271823b07120984602876129e2319a1c4c099011600840718152847717ac198832504762f9c21182231609000e0ce800326690a9e02f932a8007066c0018cbe836f073c028918a8007000c354910d19bd000e6418ccd00fa06740db8caf199a000c5e681990c6601f4352802b03c245fc3dc87bb171a1cac15342b7847e090c3b08bc0854f4cb44af85fb12aa188c13d419d833632fa001c19b033a32a40018cc28153463c1c49522805f1a4c663400380fa000c5e49213042a4ca45f4802f056e33040cc86a51592105c996875b0de24b7c60382a708f21b2c665400380fa4ca45f4802f056e330463f81990d520784001917f198a2b24880841718d24cb4011c7592215000e03e932917d200bc0cc87b90f7a2e3437786eb004601e410a800301510ade63f858b03321aa4353818117b22f2415b8c690b5e159c9ec884310b2186466242b78d520724028910b0dce1c048719119198906760cc807d0d521a9c0c0839723f206746588ce72652162c5f78d010ace32140178c6f0b2a16cc674824304fe06dc5e7427f83920144881910a833b1aa4886819c846341dc65d419d830206741188d010b1641dc1f9879c846301f41188c63039e06dc5e1423180fa072c0f08bc1036f0fcc9ca419d836e08c2011c19900fa4c0c0ce8023265d08c60cd81811966162ca92951a836f0e5c0cc86a909de13a42718181036e08c4a81917f0b16340487087b519f2541467a4231872e1aa427784e909c60604643858b21c2323c6189510836f066403e87b9171a06dc643932917c600bc9968417159106de66f87b9171a15bc0cc807d0c762b4c1f98cdb0b162b24118841700560e9a0cec6a90d4a529a0cdc4490d520adc88c82b704fe066c20f84210aee11045648ce7036e167a0cdc57708820edc0cc8ac90336339c642864307fe2e120cdc57708822b2415b819b076e066403e8331064a167c0db80a70476168c01d90690339168e3ce84030c7e2e122cfc6a906620cac31380cf0b6a096a0dbc19b0aee0edc03e87e30b3e01042d18c6303c206dc5e045a38082066c2bb83b700fa073c0e58bc3036f01740db459f97c6072c5f043bf981630040e58bfe877b017403e84e3077d0ade15b83b70aee09fc22086a90d4e13a42768181159233c420f83bd19d21614644864311de159c2d58cf90cfe12fc5d143bd84fe0adc2bb8441159233c420f83b70336066403e85bf0c7e2e6c5c2844d0806303c01d83bd0a96067402e807d06620c94274832b191208ec0ef911b193e5184a2e43bd8b7e15dc1db819908822e14201819b00fa13a42768c8903be072c64f8c7323f6463c2648c3719f2129c5d142b78aee110413f83b7056e112c0cc83bd1592339c31c83ff17150ade22586a90d4e06042c282b70ace23ac20f86a90d4a182447c863d190d0ade2c2844b0d521a942d78609077a0cc4195825d056d0ef620f863517350ade6388c870c7a0aae1218b3484ff15dc22086a90d4a09fc65885850cc209fc658857719561aa415b863505550ade2bb8cab0b3e32d422582b704fe32c40cc807d077a1f2c3b2911126f6319a2cfc2b700fa09fc658858503021a9c35485a90ace00340cf87e318ce444c0cd84e318fa07245e383bfa03e51721dec27f196216140c08c7d077a16542d485af196a319c2ed9166877b1aa435388f90acd0ade13f8cb10aee32ac0cc8c05089a0ef43b182b718f90ef602b86a7077e0ef42ca85a309461a2465c42b78d521f242cf82aba23232d213fc19b18fa01f40f081cb178e319c03090890bfd06de1ff808e833715dc220819900fa1aa415b8cab0be2305c15885ed19621664a7d819b17ce4ca4659863f0b961edc3dd90d90e5631f413f8c2b0556152c90f821504f608fc0db844b0c6232d20dbd111219a319c02581b684ff30f463e832506561a94649838304fd066e05385ed00fa0adc2f88c17056201140cd82ab177117b615b857708821aa435285850bda19863048cb28be30adc03e832509c6037c2f88cb32652055a2f8c2b70be2152c33094ff1971198615b85ed186917c62f682b7196217c42ffd525197117c615b85ed196215ac2bb8cab0d521a9c0c085f10ace16e42d88c67266e32d22f8c5770bda0adc658856b0b320664655863f0b961edc220838f00fa1a9c35288971002223c2f8900f0cc219bc65b45ed856e15dc220807d0d521a9c35281810b0a17b465c85ab0ace225c44785f5112517b603e8199056e161498586810cfe) (ReplayFast.packedGroup 6 0x155633f8e8a800706dc001883688ab23842af85590aa9000e2af855908f2000c47788eb0a0a11542aac6270c323122001c6ab08f2157c2a886090aaa0e542fd85f5115623e41a7850508aa0cc4001823688ab157c2ac8627072e00541cc839b003615b42788e791d2a149422a80c91b6515567488c470ad906de2aa81b7072e30fc1eb8475188906de746856d072e11d40db456d87320e6c29c853b09e115561ca8e6c898f28442bc447587a615642a885d088930f949e944419fe6497a210c7d10c8d0f0e1b78168877f15642b18688877b0d741bc43a78a22143c47b4389871223ac23888f88713118c23588ee86933c542538e14856f152c2aa860c834f0b0412181a683571c0486c91a503550aae029802921f509fe2b885ca847704ec9d841e7868a48fa0f1c33f0bee13e435941b79d0639ec1ed8e74804b15d4012419d8d2e3e3a0ccc09307060d1c36541958ae207548f040a98bbe448c304407d84de3d2a03cc035075101de28186b8804b08840e890d68047008c0128ccc8077093c2a0402580061a94a7c8c288047000c2c8803b0d520e54353910719be000c2c88023098e00942258cbe804b009400185910046131ca87803b0b721aa41ca86a7220e13a427684bf16b62eb45b8868719c500ee012807d06620cac01d8b5b04ba01e403b8c8280f32b74558862319bd01de0128049839631b201dc0030b22008c26380252a1e01f427484ed0b6212fc6418c6d19c619140e5867f15c50096011800300760fec66c40238006164403e8077004a30ac5e680230786000ca8785950332330460c85a90b5e009c63f8cc5015231a2011cbcd00fa000c2c8802518560124156807708c2543c2ca91bd042a0e540cc86a90d4e06040118cc7183215b40138c7f03c219140ef90ef18d21eec883872b198a09ec955823f2626301a011c1810006164468080250e26000ca87807d00922f340c085911a0216fc0ce84e9072a138c35484ef21c200941568077004611842ca819900a20d2403c86eb0f7a5482012c0770006543c2c8839500fa1aa427784e909c606040128bc9178a47e468090e10b662f3c5e08bd705822aaa012c0770006543c01285af0b764342012c07700fa000c8de82152a1e00941e18cc118fe325463485a903ba01446fc8cc4804b01dc01180032a1e16540cc807d0b7e078c0ca9329036e2fa463f8c9518d2009413f8697048633242d88cc4836f16fc001950f0b2a01f48de82150b220e540cc86a909de13a4271818121c216cc5ad81e7036e31ec64f80a918c906dea8080510d2e323c3878cf8832b01f400191bd042a543c6618c87193a31c42d9950b00a21c3c6784077836e000ca8781950b721aa41ca86a70b22441c2d7807703c608ec1558cf90d2e327a155c23b16b601f42258adc8477008c03e8ce719d24ca487b8bee80ef01f400185911856012415681b70d520e543538195220e543c2dc85af00ee08ec8784077804601f46738ce9183e3114994812900ee2fba11dc1b70006543c0ca85b90d520e543538591220e0784a8e8053004643dc3d3856d156d06de3548003072a1a9c2c88195220e543c2d78bcf17a62d6c22589e4832b000ca878591047606dc5e181950c7a2f3c2d48bd2836f08ec01180032a1e066403e82ab0c8a18f415b8ce919e231cc0db8388856f000ca878595033201f42d48ce718de4ca45f7802521fe09fa155c0530476008c001950f00fa01240cc8c8718c64ca45648be3082e00941558c8516b6067415b80788557318c35285a91912112c64884750a561b2a11dcc830006543c11d82ab004601f41d385a90b62339c6378ced265207240f387dc874f31b401180032a1e01f40cc81c922d633c46748389a65216ac1d38cf9004a1f72155c33106562f0c5e08bcf0b5209745e9844b055508ee0cc823b07122f0c5e08bd3039645aa1c4c5bf076e000ca8785bd004601f4024819900a606741c491b900f200941d39329156a321a1d3cbe322d62fca1c4c02300fa31c4639932921ee2f8211dc23b18da01f400180490b7e0674a8785b100460d246418199056e442a1a4c5bf0006164403e802703ce4ca47e18c210d2e30ac64e42b78dce1c0487f910e83cf000c2c8807d004a546461581e68477000ca8785b100fa01245eb8697178a0ab4a8941e797de2fdc34b8be4836f32240e48c72833b01cc198832b03c607841a4403ba3c6000a011c0030f6601f48de84ef09c617ac23080b50885000e0ce802323f200ec039909f0005066e0ba93a08047066c0ce91f90076000c0cc80230c7e15ac0f38c7d18ce01440db87c1047e547c65a41e78006066c0cc803b033a47e4011863f212e2e343dc932518d9008e6588c8518de00ac2b9841f00460e9a0efc1cf0b3619148be419b856e336a054c24304fd00ee00184610882066c03e8181015216148fc8ca9179200eca1281e7056e330c20f823b198a2e6c1de81de84771aa435385a911de159a0f3c19b015247e463f800308c211043218ac9198502a60cd81e71792000c0cd8ca919820adc661841f00761184220819900fa0c94271818118fe08ec5f480a918d2072c3f0888f180e01741c441df889e301a054c19b00fa000c6548cc1056e330c63f841f08c21104192832b015232540ef8449187d02a60cd80a8847718fc2b784251fce08ec66287e3180d)) (q (ReplayFast.packedGroup 6 0x3a2a00fc397003e005408884c50a51109695f8395a15642d2119c4250006214c1198394884b0d140f4800d0036103c2858b53016e10eca3486bc877f0d9c896423b827613120f4c1e9047617fa1cac85f109249cc41441e983d22ad41ca879d0733000c42987e10a4e1f8c9ec88591086213430c83bf08490e5642c800310a61f8c0f48ab50f3a07a42ff93d90abe15441cc839509ba10fc305888d1cfe22e400f836b1fe22e9a212c67f1f5907ce36d86b283d3000c4298425296a10942ac8551113e17541ca847511ba3d841cb8f7f113e10942ac856303d207dc6ba868b07b2233c7e141e9872a11d446e8f61072e3dfc44f842503d207bc6ba83d9068a39f41c1836d043907a623a88dd1e6e0e547b081e91d6e15ec0de93d91f4e0e5c7bf8ee300b607cc785824321c61c4484a92111b3645546e8825f263107ce0fc81e9a7b211d446e8fa7072e3dfc1ca8f61113e10942a8800d034207cc0f492151e160d047718d7504860f6488a88b691bb157c2a8860c913f157c2a8860d08ea10949ec8397072a3dfc7d38f611f460f5c98d8f0a88eb109423a889f11ba17e44724425956e157c2a8860d07a6003400d80b7084915ce112821f1e1510969ec83951eba3e647848f9b1b3215cc2124ab780060e244294ab580060c9419586a50ead2aae0118c569217008c75b82211901228e19888a292070f6c1f38d588cc3198430448f9903a02fc40748b98c36186445c48f79d6e52fc76548efa0ba4b72475c00310a5239e33f851916cd238e74c8ea1039234a20cfc36d0aa2007c00685631012082411b833326d20a2c0cf48e1864e3fba469c363215d232e1a19056918715bc01a81d523bd22be19f8639a8ca40022c7c6390b1d225e48588af1e36225a446c5590aa20e5c00a800d072a2232455c68111a5228e011823691270da4856488f9ace2c9a446c5d326e121de18786b2906f3ff43564811892a1c5a404c02306620c9411b423b872e0e5411d47c98f9220c211dc4010ab215441cb839504760ffa400c33925f91f8e42c846b10851f86407817110111f76a6e847129b11f2e1ef8d5a8f9305cc40747bba16e0de23dac4630a651ece93b8b6a8f3b142481947798d023f0a3b1c3970a4e0424a5747618cce40c2139c18904e63a823adc01b26a11d6623292d48eaf1b2c1c3471385f6024a387c35d0e1d055e1a981568e1f0cd4a1a94368de33aa474e81c91a651bbe0d286811da63a7c0e98d408dcf0ce481e46e38d4a142c81946398cc618e235cc33927451ad623190728c7f0d9c85646398cca230a2bbcffd24dd15b63618455a15614ba1cdc67f24fe4a32001c4550d4a15dc2b6884308ea15dc31f88590036005422a839b0192118400185bf0abe156431386190c7220c4a0a91a90ff617ac210463990b218641cd880f0abe1544162860d20ea207405f8dd88737140c3528399073618e22bbc475072e0e542bb8401106d15de23a88370abe156422a86270d6a15dc28183990036181c35c800303de005489d80c904be0e6c35284f10a4602242a286c910622024426880f218e05bc58646b9800615642a885d28d6b157c2ac862710b2210c35a86191f351ad6232883c88ab216442f88430abe156431384550dc6154430485050c321b9c29c86b50d7240ca373cc111fad1ae601183310c3233c411b86b88dc711542ac80030aa211e42e844558abe1564313855122761154371860910860e5c30c8c111f4e3e4c2268dde8dc7157c2a885770cc31b4c305423b8112174a001c5ff00060e5c1ca83ff0476216423c8831107a217c421833925fa1f947f994148477216442186190abe0e541cb83ff0ab2189c352856d1f95000e11d809308ea0e5c1ca86c90cc21404127911d07fe000a35cc6b911de17ec45546b98bea17dc451400391ce087400146618d9208ec33086b507060cac2b646b5864a15b2330c55f0aa2182423a83970ac60e541ff88e511ce23742fa88e30cde198c7ce8f1d0c8a3f4a31fc479106d08ee1698397003e005400683950bfe1014330808b05f618fc11d8523296518fea72863f109a203c41488230d0b0a0c371466186020bf409d863f0d1a204400a855903721544006819f072e21341a4866123463aca330c1d5037e3b9a1a4c3491e0d18fe1cb839b0c7b148c26045ff88ea20da2a3c3430a8d17b61b590ea8b7b149498b45958aea53ca23ac3950bda16f423a85948b7b11d42de45f184424cca2dec5f10bda0f4c2de83d70bfd16f62f883d30b7a3ef231cc52509e118d61b792348bff0e5423f856d1ee517c61cb839507a233622f6c859072e171423a8f868b7b15b423f45a3843e36722cfc2210c6e22aa2cac5951eba0f5c7cb459587b60f547b44591a30e126a2c7c9030cce232a2c5c43b081d08ce42c885f0bee205a0dbc6ab0d95000e28280030d5606dc73d855f0ab214fc88e86270a460efc2c582331d26112c47c863d1cb9162e2af85590c4e0e5c73b858b089e11546d6458b872e23e431e8e5684670e5c1ca84010abe15442c588f911ee129c7438e050c6a430c74281510466054a2c5c44d089636c422ac015003603220dbc1b70abe156447285050b16115431388e10c3239fa2c5c8e50abe15641cb862711c2186473b4455836e23941cc839b0b161154278458b8a4a238443b844d089649922bbc50124d1) (ReplayFast.packedGroup 6 0x60ef873502f6008c13d80270f3a000475b8ec118b21c4c5df4001804601ec3d881d50ae22a840fe81950f721edc84a90d90f3200040148bcb17921e9c86687c717a506560ea819519a232f4320859904fd06560ea8645032a09fc33e87d3199101ee6678ce7179e33042ba81d307ba0aaa013c7350d521a943ad80230c221f140138c5b19ce330c32285e4804f000c3e282650086008c110864318b231541f381e10ad647842cc805325b61edc3de87a708ee009c375862b089a304c03d8bfd013216d40fe8c4f111606ac7ff8c268b6b1aa42da82590c6109ee0ef817b00461e7413d87c50e5631641108ce68f8b008c5df822117a11cae0bd81df0f3a09ec30883e703c21914011907703fa2b4a308c90b19a109ee1db802304f61cac75b8bcb03aa00a430887988e5709ec01187350fc62efc0ea8645154e17f683b81fc84f71f243ce80230d5231646678ce7179e190c2ba81d30052435c38587c50e5609ec11f91f7082e17f4a8b8ce88f931e7439a84ef09c6110c13287c9199e339c5f7842312d51f263ce87350fc21f223f1c3e712d11f86132896907ce2f32132c0230fc2099462d47e18442087c5f847c9876e008c75b8bcb17d607548fa86118e0e1c043e48c6b030634042c686108f930144813479d8e6a1aa4352875b8b12182a39ac02306620c9411a82a911451b6e031808c83bf05ec66c81df1999184666a86930db50fb60018037065e13b404c9143011901e65e98023177e075401a856f0d521a942cb917f11861ee420b8b8d212a01e4999818f042a18442c3866717a9077e0ef83e10c8a273a0efc6450046314c2b88735043e2f9c1f68c670eb62f1c1f3802903bd1d6e633802318a615c419284e3006e4524a788c0500ba023409e815287db008c6298735043e2f9c1f6879d178d0fb60118c530c8a17941f647358046314c2b886450e6a2f1c1f3802903be17941f68c668e6b0cc419280230eb608d4629857103aa1914274832b006e1cd465a879d18ce4cdc6548063011a04ec8a494e718791e7601b94f68e6b0cc41928023046a00dc06794f70e691d8e046946122651cd6633802318a615c4198832b047e096c9028ca90e6a53d23adc02318a6075432286a906620cac3898bc715fa1cd43ad85b3240a2a9c31481eb04b51d6e83b8cb506620cac633825d04862582389c3e715f91b6e66b87d318d51a26333818e82f705ec0f685d687db41dc654426584462f7a0bdcce500461aa41988325065605ec2d6868907da47942eb85d104ca06f40fb857f046e320c36d8cdf18ae31b466d80510ec51b6e0118bc1177e2f4c5e882430c6e088457346898b5a31e21f6c5ad0d1246bc64183ed22ea0cc4195825d00460c9411b875b19be1b6c66683e317991b6e3898aab04421b6c5568c708e272a8436d8aaa8d13008c3548331064a13a427186a503ee1a246418cdf0046315c6368bcd0e26336a3b1c2210fd11d6e0118c6719662f1c6298cb50e27088458c46db837e074c5e0417b8d5244646728c1502f6175c35284e90662337c195825d09da12fc16986cd0d661b8c17d83010db51b8e37186230c322cea371cb330c362eb236dcc8307721b6c1218c6c8db7287458a94d7161d1ace60188bf164518ae0118c5d044233c20bdcc1518d233242d285d7004631543548331064a13a427186a5037a07dc5e48c7f005201443448cc30aea088486b87070e0205ec871823f0c563312344c57f0d96182c3048235087614fa337c68115dd17fe06b90370bab0c7c0a9459f8b3e283c1758a0c8b3f0bc417b8ab28017002c8a843a781d64a6a006d25f1fee42fa001c003074e003400a455f866a4ab21d3c003074d154633f8b66874f214c2a8835d001a1f242af8763109a0e9c424867f251a2d9c3fb88231ffa2d4c99f885e8b1f19fc228c519090a13d4297879f1fe61e1c36186bf09520c64228455f8abe23aa2b1c66309fa4af22afc00d1062157c9d0885f0dc6158c4268527101e210c42484f51fc621622b1c35d0cfe4d1427a88488abf0034a5e4551801a20c2294c33505d20de21ccc6232159067e23980c988aa4a4200fc6632579006e29285050a8500563688e8c801b00540018853003620f427b801f10b200349ec85130a661e7c7f987732522207483a80b9253a210a00ac0c90dc64f6400a801b003e2164001884308fa18641cc85630a523eb2064c0150036157c2a886090192207442c8c11003e000c9ec861b08fa3e9a064c00d0686067a00dc6d30019005642c800d0006214c9ec801500361f8c42180c920ea207447c861d1ba611f428480b50dc9067e0cf90588b17144c9484563a6ae22aa2acc36729d114a62ac856326ae1a2221fc36b20dd0e261198dc484933f6c77882431e4908ce76982491e4107a622a92be803f003400188530da60e22006c345001a142c3ad800d0a16000c1a2823310a607a435e9469003e1f846a4836d0331007e00686e3000608cc00f41e983d2162c006c003087e205c001885303d2118411987e10a6a1e847fe85590aa214a4365800d0ba6225a294c1e3067e495c47f400d80061b2c38985510ac619bc2af860b27b200340d0858f1fba3c9c763859f1fb111d623a8ea71d560774697447588ea354c0e98efc88eb536c0e88d4a887f1b2c58543978cfe3f2200fc5590ac61a2c00f85271156))) (q (q (ReplayFast.packedGroup 6 0x3fc4024855b0aa6174a024c1c500921f4a0e2c2fb2879012602483250d4a4f14169884c8093060c0c08049190a31440e28c628093060c0c0804903aa3162426c6a5112a22444428889067e4f92378c6f1120e17e447846f18bf617dc47641c38de2213476881c31a99217e4718d4303863b2242dc8c70cca241a42cc85b0cca207a429c36d068e414a426c1d3037e34fa424c849024604a46f148499a1e047468a4843825e048c70c47e7a4be3fa43f3483d864a054a418c65f053920a61ae926f204a14a2411c1490a3e10348f6481d84861b1a40bc4790a891f8635287e08897112c1be480f9136199445647e39ff60df23f0c35320a51f4e1a290528f93119458847238f921c8c4e747c988e6119c4f247c78d0226ba3e2cf3d0d2a3f023e0d4ef12d625d42fa89768f7b249c235891e8f6f14ac3db8a5314811ede235847114791ec6130826504b51e9e49d846312711e764fb846313c91dee1b690408ecf03fc16d868306c240223b1d32302b91d6e30393648eab10a426c849a8e6b0dbc89f472b81ee3622389c45524bd1be606981528d270dbc2d3468f866a5322337c2690fcd19ae33392bc8c8b49bc56690b482f70cfc2fd817a8bc30d14282921b0bc2054a318c0b128aa053a315c50f08851796333849c889742dc2984447888e112c38b87f70d7d1786a7282bd1e8116d619c92a906f516ce3039362826b04d437c83788b630dac13d45a78a4a44fc0018168826304c40ae459da74e368a2ccd4c7217d16361ae93448aeb169c3b392ee85870b0c15f8ed28ae3385c1608e0c810f021c04080208ad70724871456780ce481a23bc02b07c6014496842bd813200fc00142858a0614941a9815324364a2c89f81690132000a068c0d1057a0a1437a8100888713d429841a78b3a071c0d34043808617a41da858d0d79108e2f0809d0829000e0018ffe87db000c9c643db800652c21e8c00329390f3e001938e820f000c08343b180064dfa1c5c00327010aae00193888553000c3aa427b80062e5a132c00325d108c600192a2843f000c93d420b800619aa0f9c0030415077e00191068357000c1c541958006159a010c003004105ee27c851303e504ee242807b89fa4b3203cc6a519ca0c941958ca4805f48a4260400199ca00048a74027807a45a2000c00102f63362000c17b0046320c013800100e607f4017804912a100be1ef804906620cac6368cbf0462097403c8cde800300040bd8c83004e08c40178331065609740248023178207f45e980798c76090c558402f89d213b4914802f027630ca017c063064a138c03d4001805e338c0008cbf02f61a3403c933907a2017c09d803d011901e627484ed098100be0008693064a138c1e88ce123de054a000cc83004e0124000802306620c94274832b005e01e40ef8195189e30eca73805f02764f0411a81ab17c1077e0118331064a13a41958c55187e539c02f813b278208d45f481ab843e25a20cac6811906009c0248b1c80f32f045e4867f0d0222d2017c023005e2f045df8bd7179215c4a7f92ff2a1900be0248023005e065403c85710ade15ac62983b118b5065601186a709d20cac6278c3b29ce017c09d93c120ca2f848e68c7280f3008c27784e909c613b403c910529fe4bfc2d88c5c80f31a9c274832b00f230fca73805f02764f048328be9239a331203cc4e9065653fc97f855b0b623124a73934100be04ec1f6808d17e600243bd91dc805f008c354833109de0c94274832b09c61a9463b8c611992312c02d857129ce1f0402f813b19f24f040469069046a00f49ff847a804f320c00087d3032a41dc0138bd703561f4c5eb8023177e13a41958bbd268243d45e9863b239a2edc017807905522f1a017c02306620c9411b87c50cdd009e0009077032a1f4c01387d3005e13a427684bf16ca1a04671402f98860c94271832b09d2539c03584a3213a054a013c3df157e3324013802e83572afc0139512832b13a41958195035609ec1e894e7188506ae0f5813b012106560f58061237d01ee9e08154804f1a9c352948a8003320c0ef879d03be000401e83db00f653dc013407b807a13a419594610119009e155817b03be2aac39a833106560874013823f04ba096c30a80b9240a01ec308822119ce330c63885710c8a53d203dd26514c1009e0bd81df00022aac0ea83db055600f439a8027032a0f3c03d81ab048240e45728221198506ae6378c690c8a015c226847680f7423c0d585b300f61acc639419598162ffc0ca8574804f087427784e3004e110c1328af9188e31042118bdc8aeb08740ea8c0b17fe30246068c070ae21914110805b231629840068afa87b70aac000833109d20cac030805f00ba539c0b6825b20362fea0eac1d5037e31ba1e7cccf19a231ac2b8864129e10aae0bd81df00022aac39a833106560aac030806300ba0f3c12d83db04822584308822114ae330a1edc3db18150aae67281df055600021edcc0907b6301a1e7cc6f18d20f6c63542ab807a0aac04684e909c60c0434742ab807a023a13fc86b10de099c436427b89d213b48c784c3079d06ae6678ce70c86088463783310656302c12d824115cd06568ca807b80f606540d58ae7166a18ac110844f181906ae27784e909c613b41209098832b1844669936f181101ee5ad864119a1009e274832b0ec5) (ReplayFast.packedGroup 6 0x1e2241cc51b07260e3c33f8825095120b61c680770cbe48f424f48258f5a1fe470348198cc613f424c4789871a0e4c1c88663248e1e42250c7891031127e24f84cd094108be11782a0903f197c351481d899a132c40cc67f0951204e1a9850b28a5192e325905f2001203e16f82e505b6289a405c5030d7915cea518572875b10dc1d64805866e53423e7c4f924ba4afa2ffc5ff09e11f361a994a08d671acc74a42bd8f9a1f3c7f98ffd24b1004e00982bc810f004c043469380261a4a2d3c0130b4d178600985e08007004c00143ed80260fb21edc01307b50f4600983d08fc7004c9b543cf80260f3a083c013020d0ec600983b08717004c1c542ab80260aaa154c0130551087e009821e8417004c1054231802608c20d5c0130355065600981948043004c010405980b2458a0e8c4dd02d1071e0ad890c8307071c0e88d24830313e428884670f6500661b390068027004c0c186cd0302004c00c8f168fc314148a640138302004a10bc21725f51f7e22087488fa708149ed40958bf23f0a016c09500591eee593888f1f4a0f946bd47798d023a2a39cd33f0fca3fcc965473789fa1bee9298e068de30bac37346d9824e347a360c5070d790b3e8cd8168855b0ab416746718aba1832321c1e5185518be27c86650fb62daa312c353297515ce2b98d928c231464a4c44498a264b221f0c3e1089115ae16c94d6886b01442b542a780720a9a142c7e1050905862908160884710d4211460b87e6465a10dc2250435182616d92508acb4f449c3438ba3760e2a2b0d36d2759156e28c924287b70d2c1ed455382e63d7a26bc2770c4908062bf820087ff0b9491b42c985be18ba113c311044d0b0e1b091b084ff14d495d879e848f1eec29841858d4a513a0c0c18503020d3c11a80b5295a15842a981830c1102ae3408246805b00b405590d6849f238c0df81d31a6d060e42a85610ab615943f0818306d6209440c86290c36093c42786c90d164952127c2c310161f84290836b103220942c587fd1fea09fc127880484ff1f841b588190b161ff43c287f70586202c2908149104a0d545a98845103e0a0c36c88130da620e423890b4830721540c1882d09ae202c305884f04fe0ffc40c82c900321b4c41c847109ee1bec3ef93c685931f841ff881910aa20b430584d704fe0d4c1648813066e3fb441f42c9904a202c427851510aa0d540c186d3107252b472384710bd60b221ffc855105a0ffc305c82d09ae202c59f80df0fc20d54290860b100a2d5440f88450cce2094340838920e21b0a305c16f263e20922b8c2710c5a400a26bc82d0fc221542b0855b0aca0dbc40c88250c5209c430d868b0d023c821ffc40f014e213c1ff85eb0da246a21ffc58b0fee2c8428990632686204c23886d310710e2616a828328ad0b2683c861504be02e43f182c124710b0e352885284ff202c42781731059099e281911c84932b34a464233850651120fdc5152181061e28a844282af148c26141119ffa3892063c5130d89012620081f707fd00762858156803320b4409827710a9004e2b280490ab61a2c063801906d60db41aa8183002600740c382fb05fa04440fd827f0a4208cc44388630d0203d4708824104864bc2119c18303021a04119886701ea382c0df8e108467060c13381a510ca03d470841fb83f61a040c18ed31c2e069443780f510cd07ee43588630d0203d470b41878aca01242ad868b018e00641b6831f0306061c0c082b303f608cca47824905920b0c2b88e1285870b1c1618ec885933bfc1618e168493004c00e8137022108ce2ad85530ba642a20fdc04906d6215440c826b1025031e024836b113a22cc063826b11ad031e45985610ab618a446b861b1e21006641280190d5608cc024836b0ac2156c2a985650c521a2c33885610aa61aac30580c7113222f42fb8778818f060c3408248803308cc024836b06da0d54009801d003221b4440887110e621bc10282830676031c43581fb0222218416c83890d020b2439786c085933fcc39b873f0592135c40e438986da21cc16c828306aa156c2b2868b0d02323472e8e170e7e047490141fb8602156c2a98183030207ea063c1830302099c0d281891d2d006641285650092156c34581490a4218441b5801300320db4063835506e6060c40f88130d020b6c14186d90fee1ce469386c7059649b4164861501fa09f41c4461180920dac40c42938c4602fc979424f82e24302126c283077d08ce119889b0cce2292119c65f10b2012418f94bb10b21594024855b0d1617ac32f922106da0dac32f8077049e0d542b0855b0702447c289823311ae230443988b304d64a4419d8149040a0a4c3fb42338a26060434092bf0ff6401411982db19461842119c1831162231c102826b04660932308c68106760b6c97d8eff042e3ab2127c87d11aa22ec0e288c483ab05c498f41c586760524290820525f501263e986a5064a1d5c3e98325070e071402485530aca1f4c35286710ac2000430583d3101e1bc40ea824f120e184432188591915203e2a985650d4a19c442c8cf283ab154c2b286a50ce206042fb885b18be088464541c58092154c2b287d30d4a19c42b088ad101e322c0008cff07a6071430588a919e617d432188a1049e33520e2c0490fa61a94456889b114e13e42898b6b0fca3fcc918889c8093)) (q (ReplayFast.packedGroup 6 0x3041c281e713e61bcc364861713e11bce4cd89710676081a30bc36b0a4208243ad900d13ae1e7c9a943858182266c4fa833d040f0dac10342b986d608249b2900d0bd64fa2159c99b0f9e26b2103d2951359030610389f116aa0302143c6c90709081e29089f3032e26f410389710da626b44eb93530f3e1eac9a7946a840f065c4de83690dfa1d443c294eb13d1065ea0582fd0181025e13b897104f2256411f89ad012e266c07e80c18182248a07ec34f03224d641048197207603ac17f82b905660c9c14382890b0e4ea4132827a812f14841ad8149066a0a0c82792990ec6185c30c874901fa3fe439f8097264d030698f89ac812f025c06086f3040d164685b94208b130db4293883922dd05b6293821f02d9128681a8388893710e424f439186a60e447be884d00391166085840f072702bc0598020871f16042bf8624871b02640a0939b006e0082133c2050031066e250881d04ce212c0cd88070f1220349ab883f105d066e425819b09f220b4289880d0a4e0db48b78169108e04343ba8821071a037c076849b05561df4420844110350e36293836d27a2211c3ba8821076220ec27c88148337066c0ba882e8337066c27c85130719066e0cd88d8871b0e3c29842678942212c133881d071a2174422839308b221e427a924d10e91166422839310ae210423594cb15d10e4e4068171100d0e36133881d0a260e4c46d886902ea116447984f70719116628989010a1205d443885908727099c40e8513167e037c417885302ea201a1c8c04723de272c312438d85ee1622133c267103a12844258459071a037c28981490ed2211a1c6c513071a0e4c1c88b3f11b64d5c8d38729110613cc28480a7029223cc3a0876b0f19099e40e83730a26099c1c9839110a221bc59f890109ea46dc3678c4c90df144c06f8853908e16461c6839309ea16442214851903a12840b9884b08b3203491a836f10a2116440d4851967e217222cc38d0726037c423884109ea116492f47838d020b0e161873b0f05126e1c6839309fa126a426c5e90c491dc619a86670ee20de2422c52722de0db42078b3f1073004c0b448358a221ad23c4c51502921e24423482d87260e440a4851502e246da40cc48f021a039c8cf44a184ce1284428481590320e341c8852f20e61e8440a876d069e2e4c214481d84ce214240cc46310811e5e08383e88f1b1e5c47d477786de0aac0b2477589fa222a3b4c38d07260e4427a88868943128443784f506c623422c4c393072214c42c4879f062a1d02124c4f904922daa2c4c3930722091c18c91b6896319fc422449f86a6142c021801d008e4cec1da85890c49116625887f687d30db40e891a6871f1e843bf881884cf099c1f48519113214142f0883884cf1ddc27e84fb109a20d444c8267071a0e3c47d88e9068e01dc35d8f7d1ecd0e3e1f48519106a22641c78391093e1df43b9845908ae02e430c8f4110a621fa24fc3e90eee13f428c883511320e3c1c8849f0f1a1b7c22b8619105a242224fc3e9071e20721f4c83511321ddc1f4838d0ed214142f091a710f6037c43984fd120a01dc47a88530cbe1dd43bf849e90e70fa444c85e110f6052428291a701be1ddc1c683930722221a426c8990bc2224443983e9109a21ea448c77710e613f4250487391321b241f48873120920d6133883511222102250c4a1063221ba41cc8990eee0e341c9838f234e037c24d877d0f0e20e425481490d0e21d241cc393072214643a0477787d223f43bb883910f121ce41c88828eef17843bb88d8908b0bc434f47838ff248623b4c3e90a3214842f0887a89430e4c1c783910a3212821f4c76907d2118444c85231076211c28085e10a8620343648149108a21723b4c3e904ce21cc42b43e991361e0c3b48267071a0e3c41a83e90b8a215a44dc847113214148d380df071a0e4c24d849f09fa197c03b885c90330e341c9881890a7147c42948998eee20ba44bd001089e4c9a44ac5030d9215023bbc857112a1ddc42047718ee2127a44ac267106900ee280803b0a7d224623488568eef11a43bb488f800213c23bbc51d071e0e443bb488d869e4204056815301621a4a445c38d072649bc33490e491131a044d84887a3b2126a442c03d0db5220632f862490fb119422b487388de119446f486da29a44f42a2486185960b34188824106ed209e22f816884cf099c23c882706e6210428e886088bf14141a790810026054a133c45f101a117c43682672276220a438c0df01c24d6c464486f87260e3c33f928d0a324fca435c71710d521b6413883f907e211a427c4652025209e22f880d0bc220ba258c77f0935117e420886d109e1484281838f0722215c30c8ae90ff21fec3d686df08be209c0ad914d07260e3c425867f0961209e436884f0a06453442593b9104d21b6427886d0d92148423c886090db21b42a28479107521b642088570a420e3c1c8886c90c30e3c1c88841105e215c43087778eee5052436c46515d21dde30c87768e871d0c214486b8fee4a32433c4790fc1219617b8339253116d627f85f50b69218e33193dc90c3210441d846510ad216e3a093e690b31404841484f909e217242ac2bf1dbd214e1c7839108ae186442b484f82922114423484d829223f4422c5210f1120fe1c683930cc613f4872933e89431c5c250478989fa) (ReplayFast.packedGroup 6 0xbbc2e392268d3f00840438fd48c63144423190b489c314443ab435f80120d7c1cac173071b24f449786d31272144c49d837588c60e5492f435f80121b4c49a897d06ca26e405f8374840326dc4e186450187118c4dc40098a4e0d3c004836f041205ac0b480c30c62087a004c2010a4e0db40b4810d22de4d5c004835f0f2500261b693d101964dcc00480ef0e510d7e293836d02d204349e893cf03e64dcc372872909c60a8a100c2010da60d7c0ba8913123a13dc2708917069e149c0b58167065204340878921071a008494580b1279e24a40a789150cd2037c14182d5238913861ac86d3123a02e4406891e86bf246427080b912fa268c1af86d306e913864d1852702d6059c19489bb071a087c94593cf138608cc4c8438d815a02942708fe484670b64119437592fa26dc40689b88403490410093130a5604243688375071a0c121bad23506524904084852706ea0e3640c80eb071a41ea1bac6d3069e0dd440e90fd1e9e38e47798f2729c62aea100d235064e149c10046538cce3f3a100c52b0da61b4442b820105a60bfc1ba8681257e1fe436e90fd0d3d0dd6285840f2352488421186050ca50806369885706ea080242bc513294a25ec4d889a7074f162c238845486eb0d3c1d34201840219cc87e8f271e9e0dd416d89908403142c20791a92442108c100865290a71a0489592be8ce34de404d82a586660a9490486250a9e19c2428c2b304f5001e008800701dd213601c8c969097293c30c8a44908f1aec2a248418cce1a8a142c36f0509089e59082268ee30ba40708770907f42dc9a6483b8162008241cc61d228920de32b80db092520be3028601032907a628981e889cf0dbc104834f0f5e0b3c3bb82ab020e139c0b542cf8206038c167482da75e1fe2410c5010a7211e4447481da446506240dc5c50c36192a40ac31f26e51ebe1a794628f53452c3d44797815a1e5a0d9c51503650016002819a8f3313e42998acd25b91e4e1b6907c8f1b0cfc15c477d8d02476a397c0eb02851c0e07480b10e511bc628e904e8ddf1414446419b83361e4a36bc19b0f5d15260cd85488dab066c80740058336001235ac19b0da90f0605c80f122410e168fb86d70fe90bee1558410855b0bec99e429b85e218ba0d9c5111521030633286f081574c4c0d9806b22e1025e2e3930905de4c32018c03113360ab44de89e1135a27a428e868116cd00c60608b550062030415689bd012e248c0b7893f050a0dbc4d6868d130e1a044f982710c36033c790403193ea0e140608b551336046c15689bd067214ac04b835d05d6199435a893f02ee149438189ad212a0a0c34083c1130e02ac39787490fae0e2414d83770d3a00c4134826d0f310f06340836f13c205a491980f107821fe235ac6b513ea0e140608b551336199415689bd05d61414369834f13ae054c27f80df0ef91ad6290814913ea0e140608b551336199415689bd05d60d7419c8971135a4ac497d87f70ffe1cc43a992d906ed0e1615689bd12460ce417b89e9070a48aa156c0c1243a48ec35a89f50d920b1403b904101260ab41b582af135a261c3c6813d0d1a0c049228959036a1bba3c6c0c10d6a27d436489ad0bc224fc491811501ea1a3497346b5818248ec06f86b516aa27a44cd89ad0cd213f496046b58d6a248a3c4c6810c111df68e2828313591ad606085e1127e14844d6927113d10aa659f8013081d03064f880970f1a261c06089bd02e605d449f892306de0aa44fa86a5167e4a2c1a98b5301c60aac3bb8107041e49e419982b3a0d64822154c09713c205d44918513055225c415991bb0d6a275a154c09702e624fc4f081751246144c36982a913ae27a44cd875788c6191237fc3450ead03064f880c1133626b495f86810c12199c4f440c18f1a261c4f989f1018225c48e786ff0f11030640a89f50da6275c27b851313c2118c3be80c10a5d2056104836b20fa1a9459f81850546266c34689e9135a0a943339126901b188c2319260900f497c23184548f1b27c44f9858b0ffa1e14289878d12e21b4c4eb8471216a27a23c6c9f304d61e264d6868d0d023c523bec6d313ae0d1428989ad13d24afc33192730ffa49d485e82d305c6037c1c1939712b11dd615780928ed3495c3b1d05d257d1bfe13a89588de7144c231840d217e02fc31186fe8bcb03842f24097812e14744f04097812e24fc3b189f10de61dec4de828506de26b44c389f30ed209c494883350ffe266c3a98b531fc2248a3b4c35d04e23fac94846f3812e24fc3b189f10bc226f437989f48ec727cc4f087630c3211ac46989ac8ec713d44f4475b85ee091a30bc35d066e497c1348fea8573495c5668442840f09c41ac90ba83cf118c31193c6832f11ac30c93c681fb17d441b4097812e261c00689e081831e8492d899a812f030415c8097133603f44b8833b040d03f604b899b13e6079c1b58617208227c204bc0970eb625c204bc197135a26f44f9809704f20b744ac80fd12450ae606089f5057225c419f875b1336081e4f98277040e26f23adc9f304ee065c4de42b993ea03043ad899b067a27cc0f3820906d640343f292fd13ae02d415c921d09f227c23adc521032e26f4379c9ad067248c47f4942083cf26f404b82d51359030629083690182266c0f389bd066a0dec3a48ff30d860e1634089ac83cf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x497c54945e78bce105232ec5f50bf2285a2acc55908c61b6a105c20b0cb9156627b8559108a079a2f3c5e706651ed628887b483e7186453440a583e60292406c3671019214e1b188528f6b13dc3da472f85fa1cba3e9c26b0fa51166082845892130cdc8ae46d9824a1b62294c1750a51241e0048030910b0fbc442490583965242223c51d088d01f61b3807c920320249b448ff85ca512a395c1710e55084627c821091fb00244b5421186721d6a0f3c1e711fa08440ba891c8423079c4e9800911fa23fc4c041e783ce118c47e821102ea247a108c4f703ce118c47e8009130608444b68359066e144c85c47638ec64b7247ec0c303cd219627b84f5173d204613c935c884f109c40890da87431d4c432400587460e8400248f58ea623f244dcb6325ba2bb2430c9611302144c3cc41e791ea226c0f3898110c2274c47fc61712d5079e0f3898310c223d40f384f70a221ed43d5875306ba244c47f833726c123fe44d896083cf13dc44d88f510c2079c28985330f561d4c4b688fd86b209a437e41e789ee079a47dc2df257e3fa433747e786721f9a337c3370cdd218647a817302ea21844ff8a030a2228041ba8a0490c323d40ba85271226245c48f8861123918c699f8acd0c61218616f83590d02203492f80b90ff21ffc0b3873b0ea603c443048f9843e059a47ac9a3136e13dc0f448f393ca186c4c148f18c362dea36dc9a9293e274a209c51306e908464c1826912d906864e985fb12d9030e06189b6808b104c108404190f61b6a00ec1a1008a010400e487b806e21ea476d00d297123ae340897a91d32524311895491cb16b425f48e18caa3ee2004c009117b1b4c45e46f39cb6393c0e48d1e8c7f186c31f455991ca23842ac89e50de6276a472c9430ab224ba471c9fb20062512470c98b125e237e7f1898291bb0e3c2e848db81ea26c2456c8ad0989165e8fa859704864c12469c8d30ba5236695f8a2a841b08349c548d79a2238040e48dfe91ab186450e48d3878a16ac26248d189ba456a467c36d26ae0c241c145d98a9e1762456c48d0d1507fe90c89fe83f307fc45681f891931a045a048c7898a123483241cb9d06393c0e58e5a8cb30ccc32d8659098522c64588f12918b00f4892412d825a3d12370c20906864a1c37048c38a9646d2460d45b292603ba32dc4ed0cb60cca052c02110760292459c8b31d1d110629884410f3d22fe95c80bf137122ee36888ba917b14ac23e88ab1cf522ee295847d11563a0245cc5ad09890f4628383d0916f0d7412348b588d6267a459c3d71cf122c66f584971e0522b62c285d0915722ac235846313b522ae4f2847113a522367fe888c9153279c23189dc914f43f473348a5a8ee2462451c2f728e1227608581051139228630091f30c49203e451880f1141228e40782f705d62892450ca2905e22cf244fcb7f169a198c5a4489d9076103a44dc89b0da65294004924d294a26a40cb89b091371b4c4db84f7001249344d1489993aa118c4ef48919376270c9378990911f137c8ea488d927a24d499f89449117152c2d583b50809221e29586cf1d19220e27c84f513dd14a61ae85288f9735cc1f087cb1ea121fe05680b1043d064e104819290f700e400e487981de0084056801c802f005c247922483270d3c0c948758f561d4ca1444d58216135241dc0ad107521c61a784df091e3f940a980b101dd217603194468fbb1b4491047a58a4e0dbc0b58169021a0aaa38ec46b1275021e29787a520890026004808704121c74a3c836b250a41643ee8171036e217449447dd80121c74043947920b20dac10487dd10bb1a9459f928b030a035415180ee8fbb1b4c1a7885c836f14ac0db471d810e14ac38e92850fba1b2a42ec939128624f41c689448e3b0d3c369885d02e627044dd89b708e20e344e18b3f081e2d4c06f80a70e3a264242ec34f0da6002449c8943127a11c41c68945167e103c5a980df014e1c74498481da82a24ea3eed30106d61ebc1048b3f081e06143cec0e310a109ee835827a8e3b199c27a852b0a261b4485a91a90f4217ac98344d5820a00821c6c47109ee198c2fa90db0fd61fb43f787810ede1e1429784d509a610ac38e934a819349c449940878012021c1af86d3048a032423880e5928605c449340c980121b4c12284f70a260394064894286bf24bc0b8891281cb05c40724245923a05c449c40e590de247a043c35f069e1c0c072835f0e061b4c004838d0a2a091459f840f093e038c0568021010e1e744c2898b216a0da43cf8ff320ce260a3cec6d306be091424f8b3f01c6103c05687030042021c004838d0a2a52943ce80c913d91e76369835f048a127c59f80e3081e02b438180210f3a021e23087dd010e0f1c200479d80120e3428a90b50f3e3fcc801881c8f1314ac238879c848b1e24122898d12f21f3c4bd478993de26643e789aa848b00241c6851510e209144d089b30cce11b63c492be848b00241af838d06ca19cc28a87030da609144ca898f08da43f49399275043a17ac16991c110ae2172122c66924de1f947f986c51e2603341228dda90e321c4439c645084b10944d94871884a263a437c365017e2032434c513074d2176056869e90af04140718142903b497c4f240e5a03e2d4c07582fd01ca41ec26f84dd015a0084085813f00c6132447093908eaf) (ReplayFast.packedGroup 6 0x44fa1e0c4a30d061a34790431385be349c3ff87530ff640143fc873b0d024d1c189831127b60f04165469b943a0d7433bc40d0c32213a215c51716d1001648c891d000a2432214d28d0fe650ba002d081014e249c0028929067213fc2fa92fd0fda1dbc5124005924e247c33b835b0c32103480980bb017a14840a48a330062148c48f8677081a1864a0a87fb0dbe115c1db87f90dba1fdc4019081014e0d3c21585eb0bde202c32f89210eda13ec38b84290906122424384bf000a19e42e0869a8857247ca0a87f70eda103433b80a7085613ec4904a33941a2482513c5c50c8d27d64fa92e2944b1d6448f4a178cc640c2507c91d124e246435e89110bf22e3c48f4a0d89f621aa500c4fb0cd527ce30d840d08ca27ca4ffc623017e00624fad3210cdd27ce05f901293e3456474549e989fe4b12409c5210292204c9aa49e18e923fcc92f891e93af0c8c1079378937b517ca70486b890a21aa46ad0752826517c370472ba6ce4b1a35ec2771221181626084c5091a41949fb435186a218142c086bc8cef119448f459f8b3e0bbc33b4643922609c448c4559925217d427f891320061fdc7fe86ad0cc62482255c61b11a90996104941320d241ac1328643046d06a62e085c50351112e41d908083ab0bdc2254165834205940ea8175136d116e30c89d283ab0594295801482cb07541b6851303421cac4ed88ab13a619fc30c905b0d7e1fe43fd84cf099a1eb436f84ab08b603c405c816483ab06841de81d50a2606842ac8171137915662898559099a464c46c8a7883ab2a340ea8b6c93971ff43c288ab0a5d26f653c920b01f61a1c3fc87ad205e2a2a4d6c3610d063b3a46cd20b01f626f2395c3bd0061156639585588f1303ec94f47738fca41243f5458d84e227ea252c5e3204511c607d80f7126507960f29282834306840ba84f7077a00c433f858c88c711c4297879f0f423fcc3b984a51371068627b83bd034200c433f89c108e21afc30c89b88343068428584f7077a00c4395834508c61f349bc878909ee0ef4018872b081e029c4a1892d08e217e43a387fd241624ca3c4d36d22e1118e3528345077a00c459f846306da22ac3c4820920b242441518ba68f13144c27b852f0f3e1dcc7f987a113962364252898a88c7144c27b894308e214bc3cf87a11fe61dcc252893a83431e241de80310a2613dc4d6852f08c606824e5d3b7130526b63cf87a11fe63ff4905896525ba26ca3c4c3bd0062144c27b852b0f1214bca2189ac937b1a1c96149ad8f3e3fcc4cdd20b130f26c42c5897a92e315ac499495981be03c41f4490b877a23f64348030894b103430c905b20ce115c25283190e2d0a6e33f829a91b313dc40348bb81f638ca432d20b10c921be9458dcf167d21a634685548e570da43954865a76e299a3b1c67f292d0ef603e83bd1239109630c902a877b01f421282f7001205d41de833715e21d8c92643bd82ea0ef43a48ff3257e269a3b1c4f516011096122807d136d0916212807d04891096212807d12720da403e88ab13b614d43cf8ff320ce274a390c2751c7919b64ee88fd134e0cfc3b489d4884b211403e842511f915669268a78884f0cfc3b444258ab2277203ec4270a4e01f4004842506de05ac3e68762884b1c842128959066e13dc0ba866c9027120c3a04799866e0cd44b147218012109c2128463018621140d0c1a111511096213807d0f4a002494584f70e42144c839842513dd1c860f489648cdb144c1ae875a884f19b4213890c8db714aca214427884e19b40048911124e103c2fc80a70db6247a37fc45515d1109e39081730cda1bfc51d8a39146a109c51946ff80fa0dac37f47218cda1c843cf8ff3243213dc46c8fe311111c8628a84f70f6e14ca336c72101ca05c4004892d0bf211c428984f720e614bc4a287a1081e1db4053866d12751c86390879909ee52e23ccc52b11761e643cf800900fa3fcc800861506d6204a3ccc5150f423ff43cf8ff30012242c57484710f31207ea5589c2901b424407747278bd6190440f86248e43144c39042ed8b3e0bb433b41b786d606dc805472189ee14c20f3c7850e4d05ee2fc84710e8e1c84971407d80fa05ec0f38245848a247428989a7108a277493889d480fb01f40bd81e706be2184004851312c22114839898c8db72ba4925866c884f17d40a484710a2613dc2068ae90fee1db47fe842680fb079c03e86db22de02e400489270b161fec80287d312211b6e36d84f710d11b6e03e8a0910de291a03ec1e70db6144c8b780b9108a0db440680090f822794238807d25f2251c7f888648e8f13dc3c2874725d51b6e28984f7074e05ec0b884f70db6118c54946db8a2614bc3cf8ff30db524fe2fd897b24e62612432c97712ca258c119896e8ec71d8c49441a193be26a40d092728ec7245c3b189108d7f144c22a86be90c311c44c5476586ce4ef22acc33f0a260ae44ea419b8eca066a0bdc17b0ab22cb4597846b0a6a1e7c7f992bf162515662ac84f51732497c3fe87850a6a11ac432455986ce0e641b38b9b0c3642b20bdc97110c2156423184f702f624fa4b8c86112b3118c004896c927f49345b9490b93f64b744ba48618ab20024485886113191e664b6879913cd242e2ac80091215248e151907c921714d43cf8ff324be144c4b6907313cd1bfe29586fe8db7)) (q (ReplayFast.packedGroup 6 0x1eb495041fb92f202ae055801903f613e48dd892f029214544c0898503fe0024018897b29a61e2c20d927283ff260449f896083f726345a980ab803202aa0d2c4551c0d02ae1af892f0a2a02ac50f84430f3e3fcc0ff8681143102ae4978515015604fe2218984815724bc3cf8ff903f6069427a8b16803304fc00c80ab12f242cc4be424b8642262a055c01912f202ac00c824b077a059450d8a21144613dc430867f09561afa125c34d131600c433f89850496260a1a6c34107310696926897a8157006409f897c80330d34341813f13220064465894b001200c4346898f015619fc0d28eea80330d344cf856d0d0604fc4c893570062143c4b18205088e186c3fc80190f5a02e48b8898f01e21a1c93389988a931c542a44683869a04fc4c8836d068a24540b287250a1216263ca91a71b9e001c89a456d84d6258a223c58b133d10ae17192a4872f188c478434d869a04fc1cb4413888e12a21cbd0b316a646ec5bb851306ce0e5c0048031018619fc2b6439796a646ec83d851316ee030c2099241006214bc3cf87a11fe63ff4905889b16b90d3609f8589069a10ac42287bd019e0e5a318c62311e50e5e018868d072e28ac52184f503d11626215834d108a00c4067868d0b120e5e3118396869b2464215834d006216364dd89b90cfe114423589c0869b14ac0b28507001216341a6461785ca20ca2c6c5eb218e0d9c4e092a7137110ae21589190856144c4e189bb24e2268a2c4c8f313521e244ef442b868210ac122836d00622484494866320fe0cb2122c399048910ae1a0836d02ca1b4c1d88509234e05541cc93d101be00c4274868d0856188c1cb91b3124510ae018836713ce158c4ef43998a12469c2c4815486eb1444233852e840f0b7c10342bf8d1a1df4745424b88d6114209fc13f12f204fc15f824a864311ac4c142bf86e614ac5a989130642059419b82bf12c10c86289835d122605d43ad82ff89ea2612125c13f131a0ce44c2876912f504fe17f813f132e0c84288925f0c461fe43fd87ff0f5a40143a9899906ea092c4ca86d312c50c8648a82f702ca0c8430b8963120e411c32f832c85ff04fc4d0899705fe258c36989950c62266217fc13f11f6263a103c68328e504fe09f8b5306e614ac1038175123e033c36886231f95081e1b982ff001200c4287852b057e059448e88ab123e249c27b840d0f6a081c3cf83150856248217fc1d502ea244447d891683ab075427a82c083ab0d640ea8269073225b2160c9df0c2e25ba0eac5132172075419b8910857f141c303834c84235234a19879e827f084400480310b1a46ec09f82ff05820afc136873912ad0afe19c82be8b1b16349d081750da6247c49086311239163600480310a1e24a40ba88830b1a0752108d475042246ec83d82c1082649040188739057e1b9e134896e88274fd489842c193ce277420989ee84230d6416084f9042205d48e189210cc651dc373421186b21c6413491c3042225b238cc4f910c6277c49082118a220842160d47506b2279c494851102ea220c3ad42bf8e72405416f89aa8497144c1ac8269040a006405c9241049619bc018898f057e0b0493346d78d0e482c3c79266827f03ac83d935b016202b426e810702ce507409f4621a41626aa30fc9e10cdd0c860ba891484370cec1b2821a85231d9c39e944a851f187c31086d6845302fc41c421b840a17dc114828f04361cfa114c7190522500c11440dd86420372480cd7d1ae11e263c4878f16b11e2e242878b254123e619a8681289241c496348af86d227ca42dc06b0289212e96788408f1314643c44161817e3fd40b0455b867608142ad48038a4e23e23e1c7c3025e049468b47c39aaa048c70d47b186d22802304c6090d851d963b287f68e7f09ac8ff46fb85f2171c1cd467b8622410a1a6c34d1d4905760ae8ff90e92535207ec2eb01f90f4630183d08cc30cdc4fa401d86a6142c972801c865b19fc92893b685130cb414487b08ab7188c2ad465d8e621d2c33740d182923fcc39f92190cf60342314c35d28b118363a9860185d620120bec50b203e46a4900922081fb0bd455c401f82fa05fc39f4005924a00142f0891d003e177c493890d1242247c1b480fc8bbf148c98b40fd89f61b2483389290fee198c07e45598a3219fc81787c324ad099620686231095007e00f891c845f0da42b1420d8cca0cf437d401fa43a48ec01f80df0bc20d142ef8031003e15641b5865d20b2082413294130bda41a487980ef045e24041068660803f28245258a5506d213ec00f45598ab224322efc6c900ee0b142ef92850c02024c15792450c52200a2efc077058a161c36483470c1a177c91f88039006249a425c4fb0cfe121439686c68a87140c364854290071a342558fdf0cfe200a32ec60f1416197452789ff1411197650584ff0cba216c50a884b115e281a42dc4ff0a3219fc4ff8fc313fa280c5028ed5067e103430c8cef10b5282e5248a5114162934507c40d0a3a05241b48a0c93ff13fc1b48e0711de1fdc509877f142d216e242885a91df23bc946484fa29a00c2413c20504d248ba401c681145d1fce0a48b4e8d37081413483c18a4227fa002c91d123224945078927000a200c3f9836f0c86033c50e869b1432420430c80b9224221fc1e080309007001413883590626245a3f9c525104e) (ReplayFast.packedGroup 6 0x2cfc06f80dd0207006427a810304a6092a081c51309ea0a9206ed3e301ba040c17d810681bb0dbc3bb816901c60b3c27280dc854b0e2c297420f86de1a9459f850b06a64de410782a48717461c3b04269840a09a419a82d50cba19bc1c4874b0cbe2c849cf862485830b044dd43418e1e2662144c2d50c51094e1b3866a848f26ac3b28620847b11ac30c86be842722d44cb4199a4ba497a0b6c66705b60cb2006c213001a13d427b823d033205b40d0c92102e224f20ccc165147d05b611e8213001a13d427c84f30696054c06289ef03320a3422380e71eee1ddc035816d2762473c0d09383290e255a11ec23d0019030e17e9114801b00340618213018a08ae1de803102ca1edc490858f123d0316146844728f20e2c0cc816d1eee143400880310eee03c4062891913464fb44dd40c582ea154c49040c396a6003414680c300320dbc91a80310d1a14ac36793e0818700345a991bb0186144c3d382470a5d021e416920a801b021c0068341048a00c429580c50d961bf2062c341048a0a3422391cf018a2cfc945840f01ce1ddc08b856100d606849c1948708362572055c6810d41021e006821301860a3422391cf293624b44a18275051a111c8e7949b0a26250c49d834d0c32021a006c341051a0bf421e91bb084e1aac061828d051202ac00684a30a1e08ac12987a70a5d08ae1158a6285131aac2958288884f0bf41a0828d084e10f688a8018884f030c5a98944883743a40f4894c8823198c3ed91d28187084c20880c302e6270c20cc9bb12ce0cfc3b489a28823030c1098171082224a44888921084e245a208c28d0a560a2400680ab06ca46ec20882a90526277a208c965136623bc4d3428985fa0a2404942a981fe1b5a061c2a9042605cc0b885150292056422a8b3f16a6103c06f8a31077a28d405380c306d221ac70384290ffa106420e87468553084c1548b53051a111c8e78171124e243c13a85c707a3247c1c3c46b06fb186432542a9842605c45a9891084270a341098019001a143c1be82a90ada0e1c29842a9851a084c055800d0552005411e828d002a084c05583651b1203c439742a9855213d426789aa85530d942878d890a620aa407f87ab11ea268a1c3c79f1fe64edc05542a986ca362407f896484a71e7c3d08ff31ffa094c96e8a7924162a32129ca7f24162a6a123c88d0f41084e1be8213239e221a109c01516a6091c10982a904a6145449a42a9a6020052123c2a90a2a51d4441824705ea257c15c895685530dcc109949514b60dcc154437d96a60052123c51506b651d412342a98d060df2144d40b0d9d0966032940684a7106c4e1421386de005491a88fc83974afc4a64015917a00520d8c1b11cb5005600a890a837f2e249d585b9098906c672781cb0de606fc90a8e428343152c2a683d0822743cc08941998a12184c1ed40158a56005414681a106d60d041c3828d034206648e7828d03420dac20881b121460964a098724836310448798f7727be14ac3658c2f051a06841b5940b0e4a2cfc2fd82a9225210f499482a3042606c446b88f70f7a094c49d80f51351094e23588db128506c638a8e4d1a3a3adc73f8e6b1cb210d48c8871083330a340d0836b06820e1c14681a1239e14ac3658507185e0a340d0836b06820664360860305124e14199820f07b61c942fd843d04a6097c985806f03624eac201861a84a743741298904833314ac36586b7225214ac14681a106d6066238cc5f50eb107860ee81e11cc51c56874895c8dfb128c34693e08823104425188688b9b17342e781948cdb3c3433686370c763ed2336cfbf0c823eda30ec535064227b230dc7231cf517ee392843b2251166645684c088230a340d08031077a05b61b788191eee0aac208816c888f00340fd8019088e06822a9c6d7122d111e22380e51242186c33f84f50f7a1afa223c4a30d1a04540b889330cfe22ea0d0c1a1001a006403ec90d088e3fe43cf862b00f9133e9af80ff1ff21e7ca4684cd1359111e9af8916834300340fd80190341110654b81e314c906868c981a112790f067f98864834313d43b1407da77228b2006c031001a068420b807d05fa14ac988841716a601f20d0c1a123762d4c33641a1834207ec00480bf02e2249c488826b040a0f0448f40bf8a2a02fc26784f5088e277c30e846b0b3102fe1b292b9017e23cc44941a183f600640d0422ba4be1fdc7fe892d210e24f20eac20504d61ea40f141b38c46186c54941a1927a13d4075c93b0a261c4c23589428187068451b400d806208ac06181fb001a241c0d9817303a9030e0068441136e00241a583bd01d6053c5a980a712ce207c2fd87ef01861d1a220c3bd16a6270a20dc9670f1a26ea115c00d03f6006420d81b328de0ef449c8009069603ac0a780a7291224f4115892c883725140d9cb5307790036018801908aa00340fd91bb0365075644185150aa651d405f89df0572279a0d9c00903a900360d981fb001a13d420d400d801a2de220dc365117d06ce0fd801908aa106c54a84f5152206cc220441b88aa46ec20d4683911a1d2a20dc683083613d449e441b8012520441f841a8d072a0c27a83670d06115485646838c462a022b6c4f909ea2a6222ad1bb28f1111e0068ba888370d6437e837d05ee27f21afc43b0c490d3638e8942864311ac4ef41ff8ff2))) (q (q (ReplayFast.packedGroup 6 0x6cc17f41e7a6ae079a1afc35f048a247c92f87bd29950d7e29580cf08fa22ac3188e7e869b1c3c48c434186da14241a285890e490bfe4cc870f137502fe28980bf128624bc94887fd0f0a0d3429a40bf817e262c17f88de864351b449a431782e624c217dc50f0c890b9e13b896485af27b413b896e859f1af449342b9877a002400f429d803e2442123c24700610a4610488d4851f241c00f4249922a092449442898492251213fc0151229054680c921f02a1041e083816684e7136422b41b38a1e110c27a8667230e4e920cfc1b3033e29b2123c50f0f65069627b81a4848b1b4c00f40c5818a0052043c687010d086e4248de484330bc4420421389fa285a105c51911b1081627e92b483e71edc00241e7868a09120f1c51916ad076e2ab820a83ab0d141cc4181823600520b2c28d088d057e08d816481d716dc44540978ae63ada03dc7c51f85007e00f896f003e057c333846d12c9007e03d80eb127a05240068999003e0d144f680970ce627bc87e85f7164a255c1808b91130a09ac0ea821b014e3d24392860e812f003400e80eb13da266403d893d003e076ca52809706422cfc071834504fe00c4390895706022e440c08985139209ac40d4097967e103ca5280df067614540a483450a5a025c4ab8b91130a081497d89aa812f062404b8eb70cbe0d7a0edc0eb13da01ec49e81db13bd069628a81a483b7145423586fe839718644ef40eb83b6072c00680eb0a5619a433981f2839700340e5851503b6421c3f78785042642d20edc0eb001a19cc00f89a113f643f40ed81e30c1e1f047e041e3868a14249f1872502a602bc06f80e30042135404b8da512bd076e00680eb1342072c018818b1365072e00f84f500f600340e5833f0cc6078c3f587ed0fde1ccc38f878503ce076a0f9c6cb1f9d079e1a28943071a17dc987893912561c945c880a703aa24ba0edc4f5043229d20e5c0eb00f625120cfc1b303e506069f18725015e1a7a0bdc881093903ae00f807b001a2cfc06f80eb033e05ec333846d136105ee006801f030201ec59f80df081e029c075819f0676038c94584f503b6072c180866706d211b495e80310d3e02bc4d3817b12f5072e006801f00f62cfc06f80eb0396067a0edc00d003e01ec59f80df01d6067c1a38b91167e037c0e5c667012e11b44a6419f89ea267c0cf81fb03ce265a0cfc3471722252c139899f1296171c1c3899681d70d1c27a89311286199c04b892b172203ac4974181803e0d1427a807b001a060410e89371326145419d86670a620ae43d089d10e622cfc06f930912a22e444e7863f12fd060603d800d033e06040e590fd03b507a636e884083b71454439846d048d072e27a89a121fa474c3f7878506ea265a0cfc01f00f6003459f80df068a13d40cf82890e46145459f80df09ea14bc3cf87a31fe61b740ed81cb03d226c20e5c5c510820b6c4c383451722072a144c99f08e607a44c7419f89ea24c44a181db12562e440cf892e830324c44a281811275088e1448d9504463642144ceb90b463c3a139c275133d092e92286248433092c539419f8a2618fc0cf821c83b7199c17785c910964c220c5c66705b60a420c3c3e503b61efa0afc00d12c5040628988b681a31db43bf8754818f12841ab94ce817b154449e401f803e0a2405dc51301761e7c7f992bf134502ee22189ba803f007c144807b125a25bc28a835b0886003443a8962803f0a7419b8289001a0b3c251801f0176061c4ef40bb8f561d4c8bd9298803f046c006801f017602f43a440bb8a2a003422180ba817b09cc29a401f866e1e7c3d187ab0b221d4c00f80bba882266200fc51506b63fe40af8ff3018e114ca618149066e007c05d80bd06f64a6429b84f50e82122424381010dea1ad414783a50316510406886950d2e08642be42cf80624aec3cf862b06810a76144807b001a144c49894410ea21e14221893c851301ec144896702e624b2144c289053a27044dc89bb08d6145495b90b4853b0a2403d8934851301ec0b98943051225141a68b2b12750a2659f807b02e624f427a80df001a250c4988337069a144c29782eb0cce1e843d587310ea60a7418b860083c700340f186b1088219a453a42739ff23fcc44b422986ba419c30687fe83cf0d94135824b03ce08a2134c2e704e5092e28891a0848f26a423389a4841f0b6c141885282230cd4144407b848e083c00c807b13be26144f7925f02221fda123c20f003201ec289896f13be26141258031048e11ac4f6424b881e029c59f80df26ae26ec13489aa848f497c3fe87850a5e1344123420f80f60374006810312de277c4ea883513dd040e06e820e80f7092c16b8019020601ec018935707150806100926f0fca3fcc90593b716250806598816d16dd01ee24280190a260b3c4548551067a156403d89590401040e12587cd248200c459f80df02060b5e125863500620bec289841b0cfe15441008345084e22a416b862e884f144c322845113cd106e0068963132e265441a89a085f7092c006820e84970bec06e9357049600641c5c00d0a5619cc367865285f7092c06e80190a12144c27a800d00621214333855105f6469c06f807b257a0d9c4c642fb91224fac4be42cf8a2613d4322898d0e26279a152c8f30c4618644c5424b849600c49ab80dd0a561b448638f168497) (ReplayFast.packedGroup 6 0x524004851913d627dc4b99291067609ac33387f701770efc113832c803f006400f923b01be02ec0628b3914de1ec459840c58032007c05d923b01be0d9c0628a8f14022a62062c019003e02ec91d80df018a2ec45d088af175503161b38667257a13ec10040bb8d9201dc06780cd017624bc4c2818b12f502ee1469245245a06d4774401f801227e459f80df001227ac4c4801f13b1006600c86d3218e02ce0668935019e25f44dc82a525d900664e18b3f01be006203ed20906e1007e27d8252803326ec49a87b1136d005627d8822801b26fc004c019002a00340ba817306e6243400f80310572031448b891505aa002448987a501664a2c8b9892901be08144904009802a00340ba801906e6007c01882b9018a245448b82d50012187c488401f803200540068175027d006600c8015001a007c004803102e6139c49e807d0e72251203ec01f0032139c03e4019820202ec00c801f0da6057c4c1898509c226020afc01f0da6040427c80090062143c0af89df100e27520afc0bb003e040400c800900624fac9374101801a007c00480310892007c004800d06e61b4ca5280310a1e14ac3fb87fd0efe1e1429788a911322cfc9f887dc81f309c434740bb802a00341ca801e80fb00540068173003e24f400480310a1e2d4c2a88316801b003405d81b700f9039603585ec80fb003403e815f0da6106203ec07d123102ee03e800d0176039407c81e700320a6c01840f9802a03940b88165126224bc49d925f0fee3ff493781a081cb13e407289130332247a072c165122902ee05d8019001a1f3c4d140bb80fa51e400a407d80fa003400f800900621ebc36980e50176006407c80df0276226427c801f0012091a07cc7970e51039603e800d01f2007c98086d3001200c40808181032e007c00480310a1e13e407289310552263a072c48524de03943f283192865040600f800900620d0c88a82d326021b4c28784f90a5e1e7c3d087a31fe63ff436e862124de534c46492d281f3007c3698009006203e40c08101032f24e415489a68303007c3698898820303e403e801f001a1aac00480310a1e13e4242810103f606043fb877f1ffa065c32f90fd05fa23347f741978932107c3564181803e00249db80308203121493780e50fca05241e040f9803e003400480310a1e13e4297879f1fe6188417d93b703f5039693786690ee5035625887d70fb23fcc39892d70d8502ee273801e801b005405d80d5068a0394494815f02e21b4c3928795015e251400683ed134200c42b589b281cb27ec2898245020251ec4ee83a7131903564e180bb817603940f3803101f2003406a8181133e06162b589b083030604343856b0416265c266823c830326a433f846b08a226aa06ac1e70062035409fc9170f7a247c3438451124103e606a86d30455039606a80f90062002400680e5126224cc00a818108d9039606a801501ca03e40188009030a0d4c9458b3f081e1a94004800d002a05c448a829d0676245c0a4836b0a2604fc97d820320fa0ccc848827b051506160068b3f01be103c0538513030a24c4497890d126624b42c582d905060cec38d87f70bd61cc44188624830b00342898015029205c414e89151226245c19d824c8303199c0d0413f802a0394a4d85c7001205c414e827507a103e606a8015094603e4369800d027e05c448a8917219e083a09fc93112e2243207cc15f03e624740d2890c81ab007c2078b3f01c609145a9928b01aa0dac10488510309035600f80090062529428989cb133502ee00a928b081e144c03e94791232057c36980af12ce163401885270f4a087c0b3897d218e02e41cb826680fb2704289801f0da60024a5289b708c600c200ac07d017600540c0899f133213d40cb899680fb01f405d80150302267c4cc89910a26110c0f3879f132e505c01840bb802a144c05d85290ea21e1422180bf8e923fcc4f6941513bd02ee05d8345017e0dac00a815f0a12060408d88bd00fa079c8d387250f2a00c40038dcf072645c40b480d509d20ccc12a82511cb638147438e4f036203e413e81b3039501f6289807d0886187203ec79f1fe601f427a89ed127a2ba44ef407d8f3e3fcc95f89b100fa52e2080c6db003d01f67f189a8802b01f4080801504fe24a412485131c4a13e49d080310fca1fbc48c81e71ff23fcc3c2890d264e4004299844f123d040603e80bf003e0a3c2738211027e4c040808930827f02fc00f84e7051e143c4418531027e1e7a108c07d017e007c273828f051204061b48883042101f608080bf04fe007c147807d017e007c14784e70b6604fc3cf94a5269904fe7fc8ff3027d040608082bf051e00c4490891f03ce13d44868fe3124d0afe28982bf1242247c27a862b090a19fc108879f08a20c643c38412857f02fc00f807d89ce01f2080c2bf051e2464490833505d613d408042bf851a0d3417f862b0f3e3fcc7fc80bf003e139c09f407d857e091403e42bfa94a52343cf8ff3057e007c703890c857f02fc1b5820911d904fe2248320817f0afc1a08513057e0b0405f801906be14a43a88785027d0d7e160897c857f0d7c25182c1057d0d7e160828f12250b061af82c106830d0405f42c186be02fc00c851306ea241c1bd844305810dee3cf87ab1fe61d4c92f852913710d0608d815f00320a341a04375851a)) (q (ReplayFast.packedGroup 6 0x49040f38137011203f40628009150a05cc6da41e7881e4a2c59f80e30d3e027428586a5028a12ec0dbc40709361012062c009133a03144b941b5a442491446e41b38f7627320d8c8dd20da22e20d2c901034a3e5c1f18f68834b0f9ca5b418ba48a19d432883cd098905d604488d282e7002457b9439169505c6a6080b7013619620b6c00915d503f600480fd16960bbc563413f80122732080c0091685030e0218703003200c49ab834f018608241b58b91250a1b8405684d505220dac32d906b020241940ab4101985e1b2c19982b3167d030e02186d3003200c49ab81010a0a4534118810b1b4a11ec00c803102164e641e38081019a030a080c0430da600640189357001227644c4894113c622bc4fb40f9801226744df89af05aa0376004899d13f226bc10289ea8187462403840c1801226740b689f88177030405d8f3a8183171486540bb85d60bd44a540438176010c05ec50500322b440184043803200c405d8231069e14143d786d321024534291804311421a940078019006211ec20a9399078e02040758405071e1f8a05dc0090176139c4a08521017a27e44ce8665137e0d74175833513ee062c4ec84ff0bea030431c863b251e26ba05ec009001a02ec2d9801900622274273899d12820cd4175800913c6147c1ad89d90da227dc23e84650cee1864714815b209d02ee00480bb0da626744c489f902021f947f9925f13c502ee0048b3f01be26744c489bf13d6199c4f1925f0fee1cc41c489ae803302ec1a58019018602f405d8b55027e007a05ecb530177006405d80bd01f2178491d80df01ba2684498822f133104ee4ca899f12c62e544cb40f9827603e436980bd133e1e644b18277202a0b7c4c7413b817a264207cc0bd017604ec07c914708c226444d08997133e2cac4b140f98176006405e828501f104ee00c80bb0dde02f407cc0f9132e24c44ca89990a2e0d743f940f994e22d145a38a0f169102f605e80190176037491d80df068a2e442f080f9067a199409d89ab05b64a5c0b884cb152e503c52e417185060b6ca33876681f303e454e8a9914be29fc28c86670b8e0bbc94740f99c0e1fe439d86dd0ece26c45618b750b8e0bbc42040dd8d920b1403b9285108e480205ec0dd05d603e405e86650a320d7497b40bd8a32154400c80bd02e227ba07cc51b01ba0bac34281a481bb03e419e866502e600644d1893502ea037427f89b681f303e405d41a58aa226aa07cc0191346270c16d82850d0a24d205dc009133a06cc05d8019068a2e440d88b6101f2002435586af034a19cc3078b031d8606244ad41b38362006405d836b036603e606e80f8836700240d9817d13f106ce61786cb02be2cfa0d8c01901760d145c8836b04121c0c94286e1185e0ccc10486cb0f3a2cfa0d2c009067a2c245528b070eae495a0ccc67f06d24bd20c5c00913ee03744a0835b09ae1b4c4b9417189ce040a05dc0090a3202ea00cc01902e22d544bc818b02e217845aa80191262263c14989968317066400c817103160d645aa898f133e06861388312833305c45aa80191321062e0c5817116aa00644c887391331062e0b88b550032268449889910292146c1b289991c0e1fdc3bf818b12c61a6c4cb418b967e037c3698995133e283427d826304e210a420e8f4a82eb4f2c3584171803205d40c5813f02e1062e1b68fef022105c6004801902e105d600489eb001225044d781ff256104fe0b2813f001905c60888b5313f1059600489ea827f002410389ae822300244ce4019827e261409f801902e20444373818a8033128c00c811102ca17840b886ab051a1a3433f813f0ce6227c5af8af516f233ec2ad413f80320594088813f02e9065e890816903030c7c9bb41758a0a14943fa881502a505c600c811102ca1784355828d0da605c40ba818083170cf4a64418193aa26ac27f82d5251105d633f82eb28e505c6251868d0ce6227c33f8fcc82cb00244c48111001205949db416da4de27aa0b2c7f70aee27aa083c40f167e038c1c9928b0a4a02bc083805d00ce1b4c00e88590bc20c140fe913b11ba10ec125415f881e0d4c28586708223002400c8111131217844c288e712f9044608886d302da057c0b2411182da059428284a30d1a19fc0af834f02a6033c06f8519054a33dc0888b6713a9044628c835902e2044413889ed04ca27920b8ca011355057e00c85e102bd05b600c81650bc2268c0b689ba82cb002400c89f90a32059405dc0bb137d059600483670a3227ac59f80df13c6188c33f86670d8e1fdc3fc87fb0efe1eb4802903103c613ec07889d922e21b4c05c89730fa627da00cc171003202f628c80bc82bf431c347401982e224f400c817502be05920b8c01902e226144ef8293135505d649a801902e726ec0b8c4fd041905961468019067a002435586af1282002439b89ea82bf48ec09fc0df027504060048b6b24de13fc5ce40f9801225044f5818b135d0316134895a817700242a889ea8033006405d85190aa2261205dc0190a3202f407c851b0aa227b200fc00913f1006600c801f018a040405d8b3914de062c58f40bb8032007c0628101128a031400c801f02021c9405386d30292146414689fb12ee238c19d826b0fee43f405d41018d92211a062c019003e00240628a6b166e062c58d40c580121c9405386d31282) (ReplayFast.packedGroup 6 0x497c5d3805d00ce25d43fc87c30dba0c2c35085bf26e9056609a89fb02be140c09889431362103c04c8681050a27b474581bb22b2056419b833512ea267c36983db13b6127c02e806913ca0a9469082c91cee39c4728839f074615d20acc9b10d0206140ac418b8262250c31a8131128626c41ab815f026a27ec281914d2482118405c8681026a27ec4c5818513ca0a9428e8827202625d420689db208e061e32f92f482b3056428e89e4830b0b7c4d8415986ba1caa09ac135138227b499f87e51fe626c491989e4826b04c400189428263057c0ac8131124e04d400c803113da06244fd84fd238e26c209ac131124e05641468014826306140af81351382056409889fb067a0a34178923b243a00fc08d80ef02be148c4f68dcf283e48aa077c48f01dd04d609889fb02b205bc41489ec826305640c589c113da03ce070866705d205bc1ad83350a4251045b381310e961d343b881350cfa03cc39886dd00560a7c10c857b030d062e0c58185806206140ac418b82be0626291889482b326c40ac899f02be4c7c0c44159933e057c0ac816f031105664e081590316177c0af418b933e14840af86c913f6141480f892713da49c44d8415986d2057c01881590d9227ec91d80df0ac627b20acc68d230a00c433f899f02b2057c71d8b55022906265aa892683030af4323417d8a8a44f429f417586b206820a7c67f03c61e3c82d413b85ca1a041b186630c2e48ac33d87d6822f03dc703878f03c503969d5885b037103767f98ae901f903662a593f8813f036400f8111000604241a28b3f081e037c05380dd02da057c04f810301ca041c061830920b1027e0b88b91013d039619d817105b60a0c13a85c7031208b414c85eb0e6218943ec865f02e61a7206ec11101ba041c0018109038a05c206ec11102e2000c08480c3013f027c07140d982ca13f408881710006471c084409f82e60b0a001c5e100064d5c0ea8845000a027c09d801f02ca041c27f817102e60b94208409f81b20d141b680030a4e05a443f815509c6053c9e8916f0f26027c46740d9868a0db4001852702d221fc0a780df108a17847f8879305a6037204fc3cf013e0a8a001c5e1006200640718003006217840b8816d01fa188c0c0400386da0d1408b90590412036405880ad00061ddc41d82ab01c9045e1b683450f26045c06cc15501b213749e84117806200642f08175007e05f40738777022e096430a80e302e206063c4816482fb00c400c85e102ef038c0b8856b022105d60188019234e0fa4284856081b3053c0aa909d03a1000e1b6834502ea45b40b480d900060ccc27191a682eb0db41a284dd09d242448d3402787f6009a004cb55000b0024002417380121f1a0b8c009135d05b6004898882bf00244fb413b8012276208cc00902ed04260048940820f00244b941038012256a07ec00913c5038e0048924818f006401840c580ba4df2060c505203e005205fc67f0a2e1b1c3fc87fb0f5a1b7c13984a8817b1a9c354819481770bcc17089a2816709bc13689c0812b14149ad407f803200c49208181246901f6718815b1bb5005600a80bd0181007604a88e0802b030c00c8031081e005400e81032776490200ec0c1167e005409e80c5081e141400c80310a46453406180e3003a00ec21d839306fe18949fd807f00c24914313825f218e02ec059401d81822cfc00a813706a6103c28280190062148c352914d01864a2c85884f1091a1f349bc809b00fa007423d40958cbe1e6c32a8fba803b0fcc3024015803200c406085230a0a1a948a680c3081e4a2c85884f1091a120c0538b3f01be0d4c2308095003a0e3c33a880b0bd610ec15b88dd07e2057c345859906aa04e400a879902760bac05f811905ae1a043338f4c812b006401880c10186490408487cd020e051200ec0c1081e14141a980c3003200c48a68095101610ec29185eb167e03f409c82d30d4a4a2c85884f10906029c06f801d08c20c140b88355002a04ec3cc80bf02320b5c0fe86810506199c0d19457063a29da05fc0c706ee199c05f4015937224d44dd8015136d025604a80c1248a00640188523167e03f409c80c3003a0c142fe8598812b030400c80310a461414352914d0186103c94590b109e2150435b865f167e03f409c82d306a6120c06f801d10b206dc88b830502e20d5404a4101a0ce1ffc3a98804812b07f40d1816d012a1e6406382d7023204044ed8943133e279427d840d0292148426d8388820309dc4b1896b125a25b414186810cee14840ad82d0818f0ddc3a48ff3018e14748338889258d031e4cb80c7135102564b389c1136e040404a416d9d16396c080868102330b9c4d841018d02268a07ec0c10a0a0064018914d028a079c22c847a818b00640188b3f026e0e3c0ba81b08183031407e80090b7e267408080c113d607a43f540fd818a03f436881b481fb2cfc07180c3081e0d4c285801900621b44910924523e606ac9cc839302f9031600480c50ce61abc7e786cf018b031459f801900621b4491091a90b0e03f409b818a81fb030c36880c500120e440be86bb0365031659f80df01860d4c285801900621b4491091a90cbe49148f98587035619d42468119018a0034169800902da26744b98941135e052429080c7042e23e2062c40f167e038c94580c3003a0064018869f0132)))) (q (q (q (ReplayFast.packedGroup 6 0x9b604e826c84e735bc10e8d7884df3eec1138f70801f12cc25c85ad211e003c0a6826d88621052135c09922361e9406541ff83fe18f2032c0cd01960194a72426988ca019a133c373018200140b7893883631a040d84265a47a06aa131ce191e62129c7a142598a0a006477d803084ab00342918031003224644dd800d0a4600c433f8525126a143407b8825205d094e0cc806684a3091c09e824da4760032125ce75044e39b20afc5230a8a15041f9939c805f148c0ca802f02bd09260cc8e2a848f030400640b3929e02cc4be424587a6172a11ec3d3075100ee1f2803a846f11a401d423187c600ea117c3df007508b61ee803a84570f6401d422787ae00ea10ec3d50075086e1dd803a842f0f9c01d416ba11605aa109c2df2811067e0cf8e8682030d7408040bb837a02ea107c20913ad081e27f871883e7046c17641e986e600520dbc055036d076e2ae81da83cf0a1c00641e3896e20da013c583004d07560b894c4830b4424a66818483671b4c00241a387fa07520b9c479001904ce4aa8953128e2e544a740ff8bce13c2038c11b0062007c07b86870006128c08a868d18720d8491d80df0a0a0d1490e920b1c761fe43fe86c90dee1cec3d686dd1fea501405c82e507fe184447f8133010e387414083b700e6068c1c0833300e243f404d83da81a313ec068401f80ce247c30c921d000a007c21d82c508f200ec230891706c61b4c4888929067e17dc15e8a26803f019c0028505003e05cc01d80ff08d2247a07fc91f0006001436980670a0a007c0b9803b121a148c0d0861915d21fec3e885c50c8e24442fb8928803f245c018868700060454346890d01fe389c90580ff0ff21ff43d68ff5003e5014226891e8357158c109866309fa0c3c3c08dbe834b1404006406f8b7601bc2919020833f38bc0918d808333171401d4187833e03dc3714185834a102401d417788de00ea0b9c479229905c6281800c82db00ec4598e7282d7405c8c0825a82cb0ee401d41119bde399c0948d5682131494006410782d605a42b280131079040e001830a81fb434c17c82f505c628a2071c8a311490386201818500750376a54803a813f0e7c01d401f895e134c256400d801a059404f801f03c605c491887f71ffa49c484380e303d2041a006c1e3013e007c0b8800d24621fdc7fe933f02c9027e0b8809f0a16037480f80e3001a0b740f183630d021b440c3922081bb05c41b180670a16027c001901f0212038c0b980f505ca48643fb87f926b61b9459086f70e761b7406f80a705960c4430b842b0d4204cc32f81030b7e01cca6291cf055a17ac0b692e3020d027e03380dd01c2027c0068111002a038c174833506ba03f41bb855f04e2040c0b681930f4a05dc01840fd813e03f400640dd8222027c006801501c60ba419a8109155e4a643a480dd013e00340b28111002a038c079810881fb1d247f981e681f3146497b40e182ca027c006811101c2239c01840e18222027c006801501c60ba419a819901c203e40f1904f01fa186403340f9955e4a2c3d240e1813e0054071811102ca038407c4199820e05b407e809f001a044400a80e305d21f7c337413f8a36066206ac2f10cfe146406a409386c6081a01dc093043604fc001821d03e6148c01d41a18d921aec2a140938126273a054cda703563802049c13f0152024c0d9820f034250fc4c9420f8fda1dbc3f280930436487405380030152083c27f875915123fcc95889a4841f3fcc10d8003150e2ba45c041b38436141480f80050006087449b931f1349024e04989d08343083c35686631705024e0d080930d9226d2054c09301521b2410d40a993a217d44e24093834226d42828227063e054c194821700060dac10e809301523a440d9823723d6397c3208e8e815302a43594227a016086e0d089b4842f068410b821d000626d210bc1a1136a488404982af134a50b43bc41b3836617d42fb8af884230c0c68d420f89fa13fc5c141a18342273a100c67f006106860d086d312d2083c10041a183420d74107813f06e627444e2833925fa16d43f890290ea6010c1bc800505ba26920d0c13f134a0d741078211050a11740d082c91645084649b89a5041e04fc1b9931f01820012107c13f043a149489d803b08f5081e17286810c2e4bd43ec84cb1e310816053876b0eb1080e8c98030840324244e341ff89be537a0fec0bb129d07ee078813a80872d5402141f38d1a3f1c74541e98e06030c00c907b006202b426a872e83cf505407e41e38a3a03f2051c0a3066507560fb85d683a303dc07d8a7a838b120457441bb80ce06ec5548ada837717dc2fa8aa2836f16848c141b5823a37c20d9cb870bf22bfa0d8c8a313ba26dca3989d48357141422f9378832b137c8e5418b8a060d420c2c1850f960f84481411f9092086c68f811f1c0906163e5818507c60f546b641859abe0f747aa415f911e45320acc6c90ee904d61b980c082631e3c308406793da019c24280191362082c493406782be04d44fd81311286019c3bd89c080cf04c44a180311362057c09a89fb0a061a942928373050a4a2c207868100ce087c43f809d218e13c425b8f1480cf057c01881311286062c292816702b204d44fd89b1124e103c098894302be14940b3809901721a04142898b030a0dcc4f290c5054a2ebc065851d104e) (ReplayFast.packedGroup 6 0x8ac6a7402d8b0a3adc2c185810ad23d9c7728f39006a063c38385811f6215fc7d585851d6e05e42b4902d1f5e16842ed86d50c9e17647d9402b854a3c8a014c02900ce012c78b863720d23f2a014c5cf08f600a40f7800f0b0a160c2bf8581009e00b402685cf0afe160c2c2800f005207bc23d800d009e00ac016c00d005a019481685471dd22582027c00d0b9e11ec033804b005207bc00785830afe16042fb804f00ee00b4032902d1dd22632027c21503de0136006902d009e0a948638f10809715fc2c08fc10b9e15fc007802903de012c016902d054a3efa025c38f0afe003c79e857f005207bc366804b1dde3c7c11f8243225e3f5a025c5cf0afe160c2c2802903de152c1e681bd1dde3de47ca8ec50232443a014c00d0b9e028483b8583009601d42e780a120ee003c2c285830afe16040de82c30052019a025c5cf014241dc00785850b0615fc2c081bd0a76062c025806708f602642b3802980aa07e414d80290c6e014c7c5404b8b9e028483b800f037a16042bf85830316161404b80290096013413e409780ce41a402acd471afe18dc6c0402980aa025c09780291d6208ac759402980521c242bc4065805a01920fcc2871e0d062e68f8e6d045639d2050c00f0b9e152c0fc40658a02019404cc0a10132111208cc035098d025e6a88f2b04563cc203acd231cda08ac7c840559ede3e341158d8280a33d048a0880b0d99013e81686cd10160c7c825402d86d60e0c816904a8057062c366400f8b0215fc0078fc100aa06f42b485cf0afe07dc03a800f23ce025c0288d7f005600b41d5875f0dda483c0278e2c805b173c2bf8075001e479c7168055037a15fc2c281f7001e01446bf802b023200b475c41198e1a1bac907804f82463a12016c02b0ad21a22007c055001e06f402785f10e161c143838701044209cc14c800d0a76173c02882b9000201d48f281ed03ee15342b494cd23ce025c890802d0232383c6c591ab04da169488b8e32823306f40ad8119121a048c69e8d0300b209b488b8d848233046c08c404f801e0ae402a807503da07dc2c285cf0a9e06f46968e9b0056479c704804f02463af48bc90651d750ae603a800f03da16142a682b91c86393c1108b19221a3a1a15cc1f71a3d0a6614c81f71b0d0a662c28ebf001e07b477680750a9a088458c910d1f950146139807523ca36bc139807523ca15fc6eb827300ea47940f68dbd057201442e7827300ea47940078585037a479c6dc8da302460a6215cc05504e601d48f2800f03da07dc2c2857f0b9e152c0de8d071a0a342c2f887070e02423c02590e305820ae202ac05504e601d48f2800f03da16142c1857f0b9e06f41628db71b9236ec6d580510532048c8f38da0858b015403a800f03da16142c1857f0a9a0b147378e411c96088458c910d1ce10b162c1857f1ed601540268075001e07b42c285830b9e06f475880290532165409187070e02387c8bb8f711dae16948d5429980521c242ca405584e601d48f2800f03da07dc2c285830afe15340de8d2b1a723584684822100aa1fa48868d6280eb01d42c1829903ee35642e7857f0b0a003c1628f57037a3abc01485950e0e1c0421a902d1eb101d6007857f0b0607dc14c80751ac2173c0338637205a358a03ac2990b0615fc7b585cf0afe160c2c2800f05320b140de8eb10052088458c85951eda1c1c3808074858b07b476c81ed00ce18dc8168eda8587173c81642998b9e0b0c115800f03da07dc2c2857f037a0a6476f8eb30be21c1c3808435205a3e2a161c1f71ad607b40fb82c5058634f2162c707001e07dc2c2857f0b9e06f416285f11afd0b160fb8d2f058a40b469842c58c6e019a161c1bd001e016c380910f21c608fc15cc1f7225e3602139c585055e07dc2c182731d6e003c0f6857f0b9e153c0de82b91ae1025e04b800c85730acc7708f990b2a1c1c38084351f3648146e691ab0b4a41947cf42b39eba35c41158f7a85570ae47b0428985563d8a03ad10f047e44ba007c2af1e1216142e785830a9a16042bf81f70512479c70a8ea31a8e00a4a6691e503da3b340288c831e0606f423f82b31cb6448449e8123009e22c403a8f150dd2003c84a822326650b068f281ed205a097a144c2891e0d0afe88b9262812f105c0f681f7055e16142e781bd08f63adc04b821526661c1c38085051e120b0481682be85834534a6642bf857e35a469d91c91aed0afe11582ab086a3b7204bc585082e11ec04f857f0a96025c1c784170f810af66a2822b1e09025e15c908f2822025c4b742b99efe08ac6ba4299853235fa159cdc11c2a056c72d42af80ce173c11b817713a615fc2c18461001a1404468853e855b0c346c642ab845608c47c042179b023e6c10b8231045a3edc7b691651f150aa60cc837c837706ec7c18d7904563d92151c5d701b90a867da8f89045e35fa14fcd7f1ed600ec7da40a3814613c214ecd7f05373dac14cc22b1f1109ce75b93d5006a356a0ddc1bb1eb608b46b241bb846209ca03dc1bb00f50a4e16f92ae85233ef410b8fa0851f3dcc7d082311b0d0a366bd822b1f0908d600f800c83cb0dac104834320ea10fca09945f20a208d415081e48517190c03342899a8e0a1e1158f0285030b3c48c427f9b8e372c1138dd484fb371c01d822b1baa424c6e5427b8bb2007213ad4850039)) (q (ReplayFast.packedGroup 6 0x99c4ea804f001a030400289b705d60cd402189390a42413c22d80f2809f010c49c804f000a1e0c4d3404f93aa269c0218939009e4acc4ee404f801a1b2412c40438086000c4db4043801a14940518995008600c44d382d5050602843a280751301010e051899506e600344d382d50132277403f80050086013a051c00d01460022027c63528fa013a051c373013206c44d34099801a269c142809913010286006809982ea019a03fc23313a901ce1ad815c80d708e400cc00d003201cc00c896705ee0034035816f125a2594340896f28e625dc142806702ea2582035c06b125a4c7c4b2406b8032259c006806b12ee019c142896102ea2592035c01912ce0d7417b903f12dd006600c803100fe25dc035834716a2003203fc019006225bc04c892d12ca1484958905d00fd0266006935729ca25940fd891080ff0034938926f12222d544b1406b92de2594340836d125a14841aa807f12c601ac304407f86da24b4290896506d6258403390030fee3ff403b897709fa198c93886ad122246ec3e040778312003200cc07712ce25bc242807f003225941b5836d12c224b495087ad0ff2349c033407f801a1b241328976803300644b1931512ca082c488407792ca0dcc00680c112224fbc4b7407581e20f0a039c0c1122100660398019122101ce178806b001a01cc4bb877b027e24b2039c06b001a0cf491e80d480d7003432f866500ee25da034cf471e5a089c799405b8d920302029cb550185014636c8d50809b028c07f404b801a2d540028003009a1474025836b03ce014449e80c912890146006804b06d6079c033804d243a029c57487f70eda01444d3820713650146006804b00ce013457487f90e761414107836b16aa0014172868101ea0714a1582cc8097013428e804b001a2d54002800300a60d8c34080510d8e24f44c287fd01ea058202ac76d040d014e4d5805180a2000c026800d16aa0014033851d00a649c44ee8945115e2632029c9a7126622bc4bd405182b20032026c00d16aa001491d80df000624ec4ef8521009a279c03b865f012626a2026d2711351012e1528615001a48ec07380ed243a141410785b0802700345aa8005002605bc4dd894f136e004c006834b2436029c04a80df16aa001428283690096019c37d884e8097148417c84fb0292118403389b90b8e103457487f70ff2034438b86dd092a1a8a009c00d16aa00142828013125624d4025914d00620d7437d80668097004c495846100ce24ec2e38279002b505430c9060802700340098003009646ec00a404b8026142488e80130da601341d885090096054c3ca921b015e169c0598053216211e421d843900a2448403482a280a314942a08163043e1f54028404d8026142402581530f2a486c05786931b9e448400380ca8097004c02986d30a4a1424001831f06460c948a0835306964f440b4815100b60e4c03a814b175e04342ff84330606105c0b580e126f6097407e90dd284615a4025828121fa0442025cef71d92217c77a84771a85004e0018013001a010c282807e80270034026809501ce0d2c90d80050006014c081804b00aa1bbc41d80ad0026448405c931300d6395468c8127015101ae04c8d1b1c92380c0e4894d11d20b1c4f88e6480271bbc0298003002601ac03980991b52392412089490392346a04cc2f303f901ce00180fd1ca90156025804d012a03b41a5921b0006028472d404b8206014c026809501da0d2c90d80050006012c0508054809f274c4ee87e713010136027804d000a000c18680991ca9013e05d804d0006041c0068119129e01cc05086ef009d028654f91310e6901ce00180bb020e003403980b12516028208cc0a70006074c0ee811901620ab208cc1dd03a60c0c0f094251c7d041e02680050006003402982ed042102ee207804d000a000c339830d03e6229a059c50506560c942d38152809b000c026804b001a2a7c0298285014314140a8830d0c1e019c3e0847502650136025800d0142016c28293770296014c0028003061a0132050c04b001a14148a0815317664de204cc00303e5025e2828525032d01d62828525072610c4069810d0baa041a02dc05b00cb16f4006405b881e000c36640559df204bc6a3405380a6017c15393c90fe9014e292912102d2017418f93cc809b0134097812b1a1901366a181291bd1012e006804d00061b4c02180050176012c1858ef8809b1b4c0018043000a0d3c4a69081015a02c428281530b4e254c1aa804d0062087c89080b912aa19dc033404b80061bbc025894f009f25241388066809b4fbc4ab404b80061bbc059827900cd00b62eb800f0ba100a67b58fb5044e3e22007c00f055e16142c1857f0b02173c0148eb7005a01340f79077009e06ec155804b052e40b40298637133e075415a8ff10d99014e1448d76809b161415780291d6e003c2c1857f0b02173c2a581bd00a63cdc7b08fa91dc600d42bc87070e02013415d8dd120d20192026c00f055e00a42bf80531e6e16047d485851d6e06f42c18f61006a15e438387011dc63dfc02d910f1e12438c026405380a600a402a4065836e3e6a02ac2af1e11014e157802900ce18dc8348f9a809b08fc8978fa6805b0abc01485830b9e00b40f790770099013e15e8f00809b0a347b3402d8052003c15785cf037a00b2025cf291e5e) (ReplayFast.packedGroup 6 0x8746b54037856608b41188f52806709c4497402f818203ac0134029801e030407580ef019e014c033860f0cd9003e044800f076e03041fe8103276a12fa013c251006e091c06080ef001e0edc093802f08f61664019812f26ae009c033802920b20a940cc8fb68053019c06c8019203a00a42fb94010492251201bc10500be04dc08680c3072611ea019c8c7024d009e01e91691bc2009c00783b70bb208ec00e400f80660214044800f048e0c0401391691bc209ea007c00f021a00cc01b8061048e022404280c10602050c26a84b5000204fc23d40618112030409e824701de04b201bc00f006602240508066801f00cc00780890ba216b47a980330112003c2e885ad008616a4097813703de07dc0fa81bd1e0e3b7c7988eb31bea3e2c7c782951422069a019c0370066043201bc15504a2017c9fd806301020184920803702a63e1a01bc5bf049609fc7988e211dbe05740ad81cd14b100ce0198039006e030a019c08f07e60ff40958f8702aa3d4c12881371e62023c6fa81571dbe166c0e68033052a3acc34c8f8d01ba475a019c0330ade1c3484a875d0f7208f412284970d2e3e347c78f9121f244dc7c486331f15055e1288f31233a0672095c08f07fa0fcc128814302560ac479881571f0d04ae04783f307fa05647c3812b07e609440df8f31024e1234262906503b23e2c0ae8ac10d3218cc7c690f91f11057642a8e2082b30fcc759415582aa0944798802702aa00f47c381591bea04dc093810307f237840ab4159818205540138f87007a094406f939301d623140abc6991f19055601e806307de023a0a9c4c50b5603042cc4151846e019a09fc1a5209904d6004806708ca26e2099c0c1005a010c472412f805a010c45c412d879a48a413a400d826a003202dc05b0019014e029800c812f025c006412b82be0032094c1ff0019049e31e800c82330684006406f80de0032088c867001901c6038800c805f00bc006410d8fc20032083c77b0019040e0ca800c812b025400640ff870a003207ec6ef001903de142800c81e74c5c006401b80360032077c895001903b6436800c81d7216400640e7902e0032070d4f9001903765aa800c81b7486c00640d5a43a0032065d27d001903268a3800c818b448400640c38fea0032060c523001902e6364800c8167150400640a58a7e0032045c53d001901e629c800c80ab14140064041a302405c12f401f801a13b427184e909de1504410801f26ee015406786a50c1e010202ac32b0d520cc4353825b04c241a40ef401f801a01e4271815302aa00fc27484ef09da150441086a5015a02cc02a801f10122e940f24055819e0a9466f4041854a1f04678401f801a1a9427484e31235005e0068505069e054c006805500a6007c18686ef014a022c89c80170372167c00685b900a61b4c020800481170034029800701150296006834f0a0a054c0068053000e00342258055002e004424780d30372003429185b90b76132202ac00d002e06bc0d68193003e014c1a782090dde203c18380b90162015427584ed0666095c052848f01b61244348804080ab003400b834f0dde007c0d680b101821a3429180530a0a0154a0684c080ab00343468523003e02c40298307101e064c25e817d001a014c42e8054818300340298307101e0d3c282940d001a055c02040b9801a014c0c9834f04120c9c197880d0115010605c8030802f003402981b3001a014c00f830700821bbc00b812d2766001c8424017803e005c36640bda526003205dc0c5223502c600680530365010600680410dde0d3c28281552802097c05d80bd0da6005c00f8053174a4d640f880b0817b00341a78041003e014c3778303279a018c05840bb80c646b2058c80f01750106006804100a61414291808b007203bc260885d2299022e006834f252501060068053069e1bbc28286f92785005e00680530dde02c400b93c301a62cfa00bc00d0dde16cc05e808b0a4621ec029801700825384302401790f6020c00685230d4a014c28280168117003443d805322a6022c03188710c7902f60068053003e0c1c40785b3000a1bbc01881150d1a02e2058c0b1001902ee01881150d1a098a05cc67f08e2387200bc8a1002e21e2058c053003e0c1c40785b3000a1a9437785050162148c4508017174d02c60068053022a015204cc0990011028e20280dc80a3028c02840558146354200fc00d20b20b4c1b590412476037c3698053003e1bbc00480b100aa26cc3c189a080ab0034377923b01be0dac820905905a61b4c00480b100ce487405380b9131e4ac43fb8055132d02e600686d3001213fc91d80df20b20b4c033921d014e50fc3f6876f040e4b144d440b1928a24cc4f48930815302c475180a910bd02c612781dd030502be46191ae815307040eb8d3480430d14010405180a23452026c0fb01ee29fc0d58a7c804719cc85893790c1e11ec04d865b09e20cbc011804d097e0fc41e283eb0b2602f2026c5d901d602f434586570099028e4218e61024e3812010c72521921e5405780d31b9e008408580c6814306647c3409982ee019a03fc259001901d62a2800c809f453400640438bae003c8364009809e2654004804b136d00260278995001a2d540028009008624e498f89a68013013c4ca8043127200340b78008809f010c006804f136e))) (q (q (ReplayFast.packedGroup 6 0xd7449a4025817a483406d402382624b2a010c16f263d002e4dd813b1385001e00380c10061001e00380c1021200d2003c0c1018e001c06080310042030434680310cfe3a2c00380c10062019c005815b123e053c4904021a7ae001c060810900ce002c48f90cf0389002e0b78254800f001c060803102120954486835d05ee03e432f800b2442019c73080790079002e965888d0fed001e00380210182042406486cd08f6002c01481a30bae07b4089802a804303040848391004201e40c280250045008603a86bb0195001e02282d301820424185802701922cfc20785e900924234003860700764664810804107ea01b401c90c7033e00840c38d12807701bc064840f018200c408485b70b5a02ec12f8039218e155401d8f08800f17a402480c9018200c400d8047000e16dc021400781821394810882f000e1a340ed404781820adca089020804f01e406080310212045471a8f1708e2009a022c0450212030408a4045808a1b348948306807700ec033404581ce0014060803102120c1c04a912901be01343668e34808719fc7cf402b805640b403c825f054a085a015d02d04be00aa01ecf350077006c3698255021205bc49d8101125900e60338109019a033c25592170516370a01ac67f005f00d40178036806b003c08a868d1c6500b6206887c8053007c01a802d0052094c71a8e8f00720314a708109020900e64de803a805300b403a803d006a38d408d8091008601140f58039023602440de80290c16018c9e080471d1e394c72f8e451d2a165c6c74047823a37ec6f68dfd0c76019a014c16d023a00a46fb40398072217404080c101e5010e08d802d00ea00f401a8e35008600e442e8069024a05b2021ce35008604840928de6808706d4734403d80fe00f47d08099006a22140d2803d1c6a04a404580430061011600f81f10121010e7d0810902a20744095403d80fe00d401e94e1011a0244065843901aa036c18f83232662033c015403b838e377201ac035010a0a3c01d82911b0d00eea6680c10116069485340359c6a00b401d8d871f7a08bc7c880351fa211ec21b843920ee030c6cf8eed039e01643889095031a038475f40359b0e08bc7c88001014211ea016c02d025e00c401a80431fa100de0078234805b00b47c84035894e38d2005c0750016023c884803a804b024404081f703de0094816803506d6509a01ac025046a00c4040902d00860362012c091010207d402f8031004a010c002834905020a2c1a780b5213500960188091010207bc0fa81f7037a04540178e211c3e385470c8e091c1e087410d80350af6388c01b8711212a009490893331c5a362c10a843b28a100de04881bd221e46ac11f859c805f11c4018400b806202040709157075a00dc005802f075d002e01e80470016047a01bc0310366247c0b28f9502ca3ad46cb8225122100be74691a90da63e447e28165024e05bc49d40299be6089c6fd402783660a02011c401006d008670a81231cb5007e0078246803b0694052400f818e037400e800f025e04cc081802108f5003e00e800f004e007c17e811100ee030402a80d5068a018403f80530702008a013c0e90499007e00e800f028e03a400e80290b5616bc03b8111003e02bc00780ef00a64744013402980a6007400f85d30b0a153c00780e500ee044405780ef0d16009e054807a803f044403b801f00a6183a00fc053003a04440078147003e12342e680d5007e02dc0a580451722033a00fc10d003a003c0a3801f0182035401f90b10299007600e8027003a0d140298055005e4de406a809b049a04dc128885701ba007c060865906d600a200ec0a300d60074086824d01fe041c09c83eb0989028e096810b0282007403b80a300d60c0417e926b17120b4c004807100a6037c90f81c31296257c962894c825b007417e807721f9042e00e8139049901ae00f80c1034a0444027812d0282042c03580a3096a46542788067085e19b2035c1a5009e04448ab83ad23c601aa096c01d02220bf403b926b00ce066487e8fb8803b03740a28147003e01dc060867301aa018402980e9216205340f1801c820f011c2ec83b4803f138c00f804e81131b34059405d80ba09aa00fc325003d0206018868d0cfe0222038c4ff09f627ba00dc081020e24ec096800500361184038820302e2013a038c081020e24ec0968005003605c4230816f009e04d403889a8820f020409680050036118408380ed0062277c9f789a8810309a4004401b88c202040048269003604f45498461027e01540278202827b015400d813f001209a423089e7127613fc0a18135027a013c018414390020e843f8401b88c2000c00d413f827e000c230801b027f00241348461025a00144f3893b09fe01540278031027a05bc4dc413d809608344cb401b8d9a006a096c46100c104ae0a8891e80571b4c863802a824f2dec5be85f715e504160b3816906de4fd2077d4852141036608d811508e208041528e3680d7088c03540c381b20a7415083f723fa030a06cc0d9073a00b414f40d984a63ed406c8253005a3dd206cc5830766424a050c1a5085a0afa047c3cb0792152c1d9408984de3e3a042cfa11b0e08b47c8402d8b5a00b201dcd871f7a00ec7b9401187920f2c2ab8011092502060028061821a031a02fc00b21a900de15980371aba) (ReplayFast.packedGroup 5 0x1db436e86df0ea61d6422b8727076e0ddc00a83350b7e24c42028083079d00be59f80df081e029c000800505ee002404c809f01a21f64017893280530bdc01d8031007a24ac000800900ce24ec5ca8619003200cc014403d80ce20443a48ff3103900ce003835300021a9402a800909f60dcc0c88933006619349ac80a70bd603b42308423127613c4206851d0426120c18a91ec8067019c49780330c5a349a01dc485041624ca01bc001000a05bc10183730016009c01d8001000a05bc00582f7001213ec290931f25ea19e40038521029200040048067006e26a4078840d282a4924261403b800e00f401d8001000a05bc00484fb00ce197c333931f136625344c786250bd626a45ca840d0032204c102864c807b0004002816f05ee019c98f857112f500ee000800500ce09e40b78e5a80170004002800b003203f400e82010d1a0a940678fc8803b0d3c06d80ad017a00fc07e887f10060a94067805d033d002e0058011800e01541b980888017001c0008215012e015400480670bf209dc00282f70d4a0d4c20780f726f2029c2b0809d0cc213c425b88eb1e290006005806700020044058801d123e24441148914803b07a400540118002004436980070016069407580a508c2007406e8910803b019c13b800d121a0aa448f40018da60044033800b0002007400c8277066e00e47f6893b0a4201cc078803a8073019c0b7893b05ee040200ec007003900a649d8931066a1bc2008c011000e002c1b981a50111004607b8007002203ac00583730002228c08d8067054a033c79f830703323edc097810f07610046003800b06e6069407580b30d9a00a401e4001800e03ac0188067002218640a8816500160dcc0008027017d00460058001006224ec703893b00621ff47fa9349018e247a000c0310016019c01c804106ba0a9406785190d8a1fec36f8001130609c47884001800e00c428c8001034a05440b28457081613c40088f8a8083001c0d280b300160dcc07b86cc807b0dcc0718067123e245ca0a924f005d00ee0b98199025e3a0a01bc067126610944d4400b8016000c01b402f805e019a01bc01f134600e403389b920221fe436e89a3006e019a01cc00701d500de071802f833202aa005c6d3000e007c0338019001624d449d8933023200bc8088619128a04443fd85f702a20664210400b800e019c00581191232268c4dd93ef007200c408881988017001c0d2800b02e6013c045802f0d99002e00c800b006e0da40338199007226cc4d4833f0bee18640a8818080730b94940400b9232268c07a800a805f0804017403586c60a4a015c86f0053016c03f402786d2)) (q (ReplayFast.packedGroup 4 0x4600589b90002002403389bb09f600444e185f50696036c05382070ed61dbc7f987ed10ee419a008c0010012002c4dd84fb137214740338619081a04d400f800502e21a9459f840f2516127c06f80110026337400a84950126268a00ac40f014e2cfc06f8001001213ec8f687910bd61e040bd4013800e002c4dc851d00ce18640008009081a003401880cf0bc61e9427889350906052439690008023001c0538001001232b47b684a50e8500360058001003e00144dd93ef1345002e00680110d56002c4d5400d80421aac005801d06ae0004006800505ee019c009801905ae20143a787d10036072c324401380421aac00580130062000400a402186e60004006800505ee019c0048023067220043f887530d7205bc9f2893d0d9a019200ac00d000a008400a4023801627ba00ec001001a0014010800900ce17e400c85f50016004c0188015803a24f2009c001001a0014009806680170034005401381f60d5c17b820b28760e6c28c928d0046021c26c848b06360c440bf85c10b8600d43fd82710c761904a3f85dd0a91002e0058001000a0dcc0138037128a00a459f8001000a0dcc00a8013061a21340158050802b103c0538b3f0002127c00282f7001213ec033802f003600e449d8019081a505430c851d015a1fdc3fc87fb0ffe) (q (ReplayFast.packedGroup 3 0x142fa800b001a02e4038800f0006093406a834500960094053867321fa034ca6086ad002e1fb4460876f040e3a2403e893a800b001c005800d01720004007800513de000c1268345009600944d0894521fa034c06b82f106d2148408b92f5283e00c2006c00701e5002e000800b0012003427d89ba801b00040048067001626e430c851d00261fec36f87c9005a015c3fc86dd0fee1dfc00f8005002200344c8882b002a17cc2f789bb0bca086424381a90b82066a00ac0010012019c00589b900261fdc3b6801513864b843ac40138016004c0334015801600444c889b900ce0004004943f0fca3fcc009d0111345) (ReplayFast.packedGroup 0 0x800900ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28683 : (runProg 6 (evenMask 217) (s28683,get4 s28683 0) p28683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h63 h64 h72 h78 h80 h88 h91 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3910,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u88 88),Z4928,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1866 u108 108),(R Z6124 u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2769,(R (R Z7295 u80 80) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z176,Z4246,Z176,Z176⟩,⟨Z1254,(R Z5260 u103 103),Z1254,Z1254⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6464 u88 88),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7467 u64 64) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z536,(R Z4667 u106 106),Z536,Z536⟩,⟨Z1456,(R Z5474 u106 106),Z1456,Z1456⟩,⟨(R u109 Z2357 109),(R Z6712 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,(R Z7644 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4817 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,(R Z5753 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2550 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3710,Z7772,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3999 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z4973,Z1108,Z1108⟩,⟨Z1937,Z6216,Z1937,Z1937⟩,⟨(R u63 Z2804 63),(R (R Z7363 u44 44) u108 108),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4334,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,Z5317,Z1335,Z1335⟩,⟨(R Z2162 u44 44),Z6524,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7501 u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z568,(R (R (R Z4744 u8 8) u72 72) u106 106),Z568,Z568⟩,⟨(R u93 Z1485 93),Z5532,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6789 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3533,(R Z7683 u88 88),Z3533,Z3533⟩⟩,⟨⟨Z934,(R (R Z4836 u8 8) u72 72),Z934,Z934⟩,⟨Z1729,(R Z5800 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2588 49),Z7058,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3759,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,(R Z5025 u120 120),Z1154,Z1154⟩,⟨Z1972,(R Z6320 u80 80),Z1972,Z1972⟩,⟨Z2853,(R Z7401 u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z323 u8 8),(R Z4422 u91 91),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1369,(R (R Z5359 u91 91) u120 120),Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z6580,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7552,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4779 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),(R Z5589 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6816,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3591,(R (R Z7715 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z991,(R (R (R Z4855 u8 8) u72 72) u120 120),Z991,Z991⟩,⟨Z1789,Z5980,Z1789,Z1789⟩,⟨(R u60 Z2633 60),(R (R (R Z7111 u44 44) u88 88) u108 108),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3806,(R (R Z7824 u44 44) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),Z5212,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z6396,Z2030,Z2030⟩,⟨(R u60 Z2947 60),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z475,(R Z4560 u103 103),Z475,Z475⟩,⟨Z1421,(R Z5401 u106 106),Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R (R Z6644 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R (R Z7605 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z750,(R (R Z4799 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1565 29),(R Z5658 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z6843,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,Z7743,Z3642,Z3642⟩⟩,⟨⟨Z1008,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1008,Z1008⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z7167,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3976 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R Z4933 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),Z6140,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2781 u120 120),(R (R Z7313 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z187,(R Z4266 u91 91),Z187,Z187⟩,⟨(R u93 Z1287 93),(R Z5269 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2090 45),(R Z6480 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7471 u44 44) u80 80) u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z545,(R Z4715 u120 120),Z545,Z545⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5499 u120 120),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6738,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3489,(R (R (R Z7660 u44 44) u88 88) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z894,(R (R Z4821 u8 8) u72 72),Z894,Z894⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5761 u103 103) u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R Z6873 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3718,(R (R Z7777 u44 44) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4004 u8 8) u72 72) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1117,(R Z4991 u91 91),Z1117,Z1117⟩,⟨Z1946,Z6244,Z1946,Z1946⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7376 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4354 u120 120),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1345,Z5325,Z1345,Z1345⟩,⟨(R Z2210 u44 44),Z6536,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7509 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z576,(R (R Z4749 u8 8) u72 72),Z576,Z576⟩,⟨(R u93 Z1490 93),(R Z5547 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6795,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3545,Z7689,Z3545,Z3545⟩⟩,⟨⟨Z959,(R (R (R (R Z4841 u8 8) u72 72) u91 91) u103 103),Z959,Z959⟩,⟨Z1736,(R (R (R Z5819 u103 103) u106 106) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z7071 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3763,Z7809,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R Z5034 u103 103),Z1167,Z1167⟩,⟨Z1982,(R Z6336 u80 80),Z1982,Z1982⟩,⟨(R Z2864 u64 64),(R Z7412 u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4463,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1382,Z5371,Z1382,Z1382⟩,⟨Z2241,Z6596,Z2241,Z2241⟩,⟨Z3306,(R Z7567 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4785 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5601 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6823 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,Z7724,Z3614,Z3614⟩⟩,⟨⟨Z995,(R (R (R Z4861 u8 8) u72 72) u106 106),Z995,Z995⟩,⟨(R Z1812 u103 103),Z5996,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u60 Z2648 60),Z7132,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3821,(R (R Z7828 u44 44) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,(R Z5227 u103 103),Z1203,Z1203⟩,⟨Z2036,Z6416,Z2036,Z2036⟩,⟨Z2965,(R (R Z7443 u64 64) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u78 Z496 78),(R Z4591 u103 103),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1425,Z5433,Z1425,Z1425⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R (R Z7614 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4803 u8 8) u72 72),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5668 u91 91) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2522,Z6848,Z2522,Z2522⟩,⟨Z3656,(R (R Z7748 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨Z1019,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1019,Z1019⟩,⟨(R Z1839 u44 44),Z6068,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2731,(R Z7227 u88 88),Z2731,Z2731⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3988 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),Z4956,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z6164,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z7330,Z2785,Z2785⟩⟩,⟨⟨(R Z192 u72 72),(R Z4286 u106 106),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1311,(R Z5286 u103 103),Z1311,Z1311⟩,⟨(R u109 Z2128 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7482 u64 64) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4736 u8 8) u72 72),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1469 29),(R Z5522 u91 91),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2384 45),(R Z6764 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3500,(R (R (R Z7669 u44 44) u88 88) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z920,(R (R Z4827 u8 8) u72 72),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5772 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3733,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4008 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z5003,Z1140,Z1140⟩,⟨Z1954,Z6260,Z1954,Z1954⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7380 u44 44) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z290 78),Z4370,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1353,(R Z5336 u120 120),Z1353,Z1353⟩,⟨Z2215,Z6548,Z2215,Z2215⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7524 u44 44) u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4771 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1497 93),Z5557,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6802,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3564,(R (R Z7698 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z981,(R (R (R (R Z4845 u8 8) u72 72) u91 91) u120 120),Z981,Z981⟩,⟨Z1761,(R (R Z5848 u106 106) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R Z7078 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3773,(R Z7816 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4031 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,Z5045,Z1186,Z1186⟩,⟨Z1989,(R Z6356 u88 88),Z1989,Z1989⟩,⟨(R u113 Z2921 113),(R Z7419 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4487 u91 91) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1386,Z5377,Z1386,Z1386⟩,⟨(R u45 Z2301 45),Z6612,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7575 u88 88),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4789 u8 8) u72 72),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1535 93),Z5611,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,Z7733,Z3618,Z3618⟩⟩,⟨⟨Z1000,(R (R Z4866 u8 8) u72 72),Z1000,Z1000⟩,⟨(R Z1817 u103 103),Z6012,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7147,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3829,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z139,Z4202,Z139,Z139⟩,⟨Z1210,Z5236,Z1210,Z1210⟩,⟨Z2044,Z6432,Z2044,Z2044⟩,⟨(R Z2994 u124 124),(R Z7449 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨(R u60 Z1429 60),(R Z5445 u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6676,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3375,Z7630,Z3375,Z3375⟩⟩,⟨⟨Z784,(R (R Z4807 u8 8) u72 72),Z784,Z784⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5683 u91 91) u103 103) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2526 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3677,(R (R Z7752 u44 44) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z1029,(R (R Z4889 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1850,Z6084,Z1850,Z1850⟩,⟨Z2742,(R Z7247 u64 64),Z2742,Z2742⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3994 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,(R Z4967 u91 91),Z1099,Z1099⟩,⟨Z1925,Z6200,Z1925,Z1925⟩,⟨(R u63 Z2795 63),(R (R Z7346 u44 44) u108 108),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,(R Z5296 u106 106),Z1328,Z1328⟩,⟨(R Z2157 u44 44),(R (R Z6508 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3067 60),Z7490,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4740 u8 8) u72 72),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1475 29),(R Z5526 u91 91),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6781 u80 80) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3527,(R Z7673 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z927,(R (R (R Z4831 u8 8) u72 72) u106 106),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5789 u103 103) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3739,(R (R Z7798 u44 44) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4014 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R Z5008 u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1963,Z6288,Z1963,Z1963⟩,⟨Z2846,(R Z7396 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z300,(R Z4392 u103 103),Z300,Z300⟩,⟨Z1357,Z5347,Z1357,Z1357⟩,⟨Z2232,Z6564,Z2232,Z2232⟩,⟨Z3207,(R (R Z7547 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z594,(R (R Z4775 u8 8) u72 72),Z594,Z594⟩,⟨(R u29 Z1504 29),(R Z5570 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2469,Z6808,Z2469,Z2469⟩,⟨Z3574,(R Z7711 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R Z986 u91 91),(R (R (R Z4851 u8 8) u72 72) u103 103),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1770,Z5960,Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3794,(R (R Z7820 u44 44) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R Z5196 u91 91),Z1193,Z1193⟩,⟨Z1999,Z6380,Z1999,Z1999⟩,⟨(R u113 Z2934 113),(R (R Z7426 u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4527 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1416,(R Z5386 u120 120),Z1416,Z1416⟩,⟨(R u45 Z2306 45),(R (R Z6632 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,Z7592,Z3325,Z3325⟩⟩,⟨⟨Z724,(R (R Z4793 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1555 29),(R Z5633 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z6839,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,Z7737,Z3633,Z3633⟩⟩,⟨⟨Z1004,(R (R Z4871 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1822,(R Z6028 u64 64),Z1822,Z1822⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7154 u44 44) u108 108),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3859,(R Z7847 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4227 u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1219,(R Z5249 u91 91),Z1219,Z1219⟩,⟨Z2067,(R Z6448 u64 64),Z2067,Z2067⟩,⟨Z2999,(R (R Z7460 u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z521,(R (R Z4636 u103 103) u120 120),Z521,Z521⟩,⟨(R u60 Z1433 60),Z5464,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2332 45),Z6696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3437,(R (R (R Z7636 u44 44) u88 88) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4813 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1629 u64 64),(R (R Z5725 u103 103) u106 106),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2531 49),Z6860,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3689,(R Z7762 u64 64),Z3689,Z3689⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z4896 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1857,Z6108,Z1857,Z1857⟩,⟨Z2750,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2750,Z2750⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3973 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,(R Z4929 u103 103),Z1042,Z1042⟩,⟨Z1867,Z6128,Z1867,Z1867⟩,⟨Z2777,(R Z7296 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z177,Z4247,Z177,Z177⟩,⟨(R u29 Z1255 29),(R Z5261 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R (R (R Z6468 u44 44) u88 88) u108 108),Z2083,Z2083⟩,⟨(R u60 Z3009 60),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z539,(R Z4668 u106 106),Z539,Z539⟩,⟨(R Z1460 u91 91),Z5476,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2358 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3470,(R (R (R Z7645 u44 44) u88 88) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5754 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3712,Z7773,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4000 u8 8) u72 72),Z35,Z35⟩,⟨Z1111,(R Z4975 u120 120),Z1111,Z1111⟩,⟨Z1940,Z6220,Z1940,Z1940⟩,⟨(R u63 Z2807 63),(R (R Z7370 u44 44) u108 108),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4336,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1336,Z5318,Z1336,Z1336⟩,⟨Z2189,Z6525,Z2189,Z2189⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z7505 u44 44) u88 88) u108 108),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z570,(R (R Z4745 u8 8) u72 72),Z570,Z570⟩,⟨(R u93 Z1486 93),(R Z5543 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3538,(R (R Z7684 u64 64) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z936,(R (R (R Z4838 u8 8) u72 72) u91 91),Z936,Z936⟩,⟨Z1730,(R Z5803 u120 120),Z1730,Z1730⟩,⟨(R u49 Z2589 49),(R (R Z7061 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3760,Z7803,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,(R (R Z5029 u103 103) u106 106),Z1155,Z1155⟩,⟨Z1974,(R (R (R Z6324 u44 44) u80 80) u108 108),Z1974,Z1974⟩,⟨Z2856,(R (R (R Z7404 u44 44) u80 80) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z340,(R Z4444 u106 106),Z340,Z340⟩,⟨Z1370,(R Z5361 u91 91),Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6584,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7558,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4780 u8 8) u72 72) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),(R Z5593 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2485 u80 80),(R Z6818 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3593,(R (R Z7716 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z992,(R (R Z4857 u8 8) u72 72),Z992,Z992⟩,⟨Z1791,(R Z5984 u88 88),Z1791,Z1791⟩,⟨(R u60 Z2639 60),(R Z7114 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3810,(R (R Z7825 u44 44) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),(R Z5214 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,(R Z6404 u88 88),Z2032,Z2032⟩,⟨(R u60 Z2958 60),(R Z7438 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4564 u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u60 Z1422 60),(R Z5404 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2316 109),(R (R Z6648 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,Z7607,Z3339,Z3339⟩⟩,⟨⟨Z767,(R (R Z4800 u8 8) u72 72),Z767,Z767⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5661 u91 91),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2518 113),Z6844,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,Z7744,Z3645,Z3645⟩⟩,⟨⟨Z1009,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1009,Z1009⟩,⟨Z1831,(R Z6056 u88 88),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3982 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4935,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R Z2782 u120 120),Z7318,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z188 u72 72),Z4274,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1304 u91 91),(R Z5278 u106 106),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2095 45),(R Z6484 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z7472 u44 44) u80 80) u108 108),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z547,(R Z4716 u120 120),Z547,Z547⟩,⟨(R (R Z1464 u91 91) u124 124),Z5501,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6743,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3491,(R Z7662 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z902,(R (R (R Z4822 u8 8) u72 72) u120 120),Z902,Z902⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5764 u103 103) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3719,(R (R Z7778 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4005 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,(R (R Z4994 u91 91) u103 103),Z1119,Z1119⟩,⟨Z1948,(R Z6248 u88 88),Z1948,Z1948⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7377 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4356 u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1347,(R Z5328 u91 91),Z1347,Z1347⟩,⟨(R Z2212 u44 44),Z6540,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3158,Z7517,Z3158,Z3158⟩⟩,⟨⟨Z577,(R (R Z4768 u8 8) u72 72),Z577,Z577⟩,⟨(R u93 Z1492 93),Z5549,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6796,Z2435,Z2435⟩,⟨Z3547,(R (R Z7690 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z960,(R (R (R (R Z4842 u8 8) u72 72) u91 91) u106 106),Z960,Z960⟩,⟨Z1737,(R (R Z5821 u103 103) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z7072 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3764,(R Z7811 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4027 u8 8) u72 72),Z88,Z88⟩,⟨Z1170,(R (R Z5038 u106 106) u120 120),Z1170,Z1170⟩,⟨Z1983,(R Z6344 u80 80),Z1983,Z1983⟩,⟨(R Z2865 u64 64),(R Z7413 u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4464,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1383,Z5373,Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R Z6600 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7570 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4786 u8 8) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5603,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2506 113),(R Z6824 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,Z7727,Z3615,Z3615⟩⟩,⟨⟨Z996,(R (R Z4862 u8 8) u72 72),Z996,Z996⟩,⟨(R Z1813 u103 103),Z6000,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2651,(R (R Z7138 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3824,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4190,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1205,Z5230,Z1205,Z1205⟩,⟨Z2038,Z6420,Z2038,Z2038⟩,⟨Z2979,(R Z7445 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u78 Z497 78),(R Z4592 u103 103),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u60 Z1426 60),Z5438,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),Z6664,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,(R (R Z7616 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4804 u8 8) u72 72),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R Z5670 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3671,(R (R Z7749 u44 44) u108 108),Z3671,Z3671⟩⟩,⟨⟨Z1023,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1023,Z1023⟩,⟨Z1845,Z6072,Z1845,Z1845⟩,⟨Z2734,(R (R (R Z7231 u44 44) u88 88) u108 108),Z2734,Z2734⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3990 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R Z4959 u106 106),Z1091,Z1091⟩,⟨(R u109 Z1917 109),Z6180,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2786 u120 120),(R Z7332 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4300 u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1316,(R (R Z5288 u103 103) u120 120),Z1316,Z1316⟩,⟨(R Z2133 u106 106),Z6496,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3054 60),(R Z7484 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z560,(R (R Z4737 u8 8) u72 72),Z560,Z560⟩,⟨(R u29 Z1470 29),(R Z5523 u91 91),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6767 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3505,(R (R (R Z7670 u44 44) u88 88) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z921,(R (R Z4828 u8 8) u72 72),Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5779 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,(R Z6974 u88 88),Z2574,Z2574⟩,⟨Z3735,Z7787,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4010 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1141,(R Z5004 u103 103),Z1141,Z1141⟩,⟨Z1957,(R (R Z6268 u44 44) u108 108),Z1957,Z1957⟩,⟨Z2841,(R (R Z7381 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z291 78),(R Z4374 u91 91),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1354,Z5341,Z1354,Z1354⟩,⟨Z2229,Z6552,Z2229,Z2229⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7532 u44 44) u108 108),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4772 u8 8) u72 72) u91 91),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5560 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2459 u64 64),Z6803,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3566,(R Z7704 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z983 u91 91),(R (R (R Z4847 u8 8) u72 72) u91 91),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1762 u106 106),(R Z5864 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2613 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3774,(R Z7817 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4032 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1187,(R Z5047 u120 120),Z1187,Z1187⟩,⟨Z1993,Z6364,Z1993,Z1993⟩,⟨(R u113 Z2927 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4492 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z5378 u120 120),Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z6616,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,(R Z7576 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4790 u8 8) u72 72),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5612,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2510 113),Z6834,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3619,(R (R Z7734 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z1001,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1001,Z1001⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨(R (R Z2676 u120 120) u124 124),Z7148,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3830,Z7834,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R Z4206 u91 91),Z141,Z141⟩,⟨Z1212,(R Z5239 u103 103),Z1212,Z1212⟩,⟨Z2047,Z6436,Z2047,Z2047⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7452 u64 64) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z517,Z4615,Z517,Z517⟩,⟨Z1430,(R Z5456 u103 103),Z1430,Z1430⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,⟨Z3388,(R Z7631 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z787,(R (R Z4808 u8 8) u72 72),Z787,Z787⟩,⟨Z1606,(R (R Z5685 u91 91) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6857,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3680,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3680,Z3680⟩⟩,⟨⟨Z1030,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1030,Z1030⟩,⟨Z1851,Z6088,Z1851,Z1851⟩,⟨Z2746,(R Z7256 u64 64),Z2746,Z2746⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3995 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,Z4970,Z1101,Z1101⟩,⟨Z1927,Z6204,Z1927,Z1927⟩,⟨(R u63 Z2796 63),Z7349,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4318,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,Z5301,Z1329,Z1329⟩,⟨(R Z2158 u44 44),Z6512,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7494 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4741 u8 8) u72 72),Z565,Z565⟩,⟨(R u29 Z1477 29),(R Z5527 u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),(R Z6782 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3528,(R (R Z7677 u64 64) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z930,(R (R Z4832 u8 8) u72 72),Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5792 u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z7011,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3741,(R (R Z7799 u44 44) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4015 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),Z5010,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1966,(R Z6300 u80 80),Z1966,Z1966⟩,⟨Z2847,(R Z7397 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z315,Z4402,Z315,Z315⟩,⟨Z1359,(R Z5352 u91 91),Z1359,Z1359⟩,⟨Z2233,(R Z6568 u64 64),Z2233,Z2233⟩,⟨Z3208,(R (R Z7548 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z599,(R (R (R Z4776 u8 8) u72 72) u103 103),Z599,Z599⟩,⟨(R u29 Z1505 29),(R Z5573 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,Z6810,Z2475,Z2475⟩,⟨Z3575,(R (R Z7712 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z988 u91 91),(R (R (R Z4852 u8 8) u72 72) u106 106),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1773,Z5964,Z1773,Z1773⟩,⟨(R u113 Z2617 113),Z7097,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3795,(R (R Z7821 u44 44) u108 108),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4042 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z5197,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2001,Z6384,Z2001,Z2001⟩,⟨(R u113 Z2939 113),(R (R (R (R Z7427 u44 44) u80 80) u88 88) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4547,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1417 60),Z5388,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6636 u44 44) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3331,Z7593,Z3331,Z3331⟩⟩,⟨⟨Z729,(R (R Z4794 u8 8) u72 72),Z729,Z729⟩,⟨(R u29 Z1556 29),Z5645,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),Z6840,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,Z7738,Z3635,Z3635⟩⟩,⟨⟨Z1005,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1005,Z1005⟩,⟨Z1824,Z6036,Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R (R Z7155 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3860,Z7849,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4231,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z5250 u91 91) u103 103),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6452 u88 88),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z522,(R Z4643 u103 103),Z522,Z522⟩,⟨Z1450,(R Z5465 u103 103),Z1450,Z1450⟩,⟨(R u45 Z2334 45),Z6701,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R Z7637 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4814 u8 8) u72 72) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1630 u64 64),(R (R Z5728 u103 103) u120 120),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2532 49),(R Z6862 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3691,(R (R Z7769 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z4899 u8 8) u72 72) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1860,(R Z6112 u80 80),Z1860,Z1860⟩,⟨Z2754,(R Z7282 u64 64),Z2754,Z2754⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3974 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R Z4930 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1868 u108 108),Z6132,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2778,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z181,Z4254,Z181,Z181⟩,⟨Z1278,Z5263,Z1278,Z1278⟩,⟨(R u45 Z2084 45),(R Z6472 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3012 63),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z542,Z4687,Z542,Z542⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5477 u120 120),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6734,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3471,(R Z7652 u88 88),Z3471,Z3471⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5757 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2552 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3713,(R Z7775 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4002 u8 8) u72 72) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z4979 u91 91),Z1114,Z1114⟩,⟨Z1943,Z6224,Z1943,Z1943⟩,⟨Z2810,Z7373,Z2810,Z2810⟩⟩,⟨⟨(R Z244 u77 77),(R Z4342 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1343,Z5322,Z1343,Z1343⟩,⟨Z2203,Z6528,Z2203,Z2203⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7506 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z571,(R (R Z4746 u8 8) u72 72),Z571,Z571⟩,⟨(R u93 Z1488 93),(R Z5544 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),Z6793,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3540,(R Z7685 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z941,(R (R (R Z4839 u8 8) u72 72) u91 91),Z941,Z941⟩,⟨Z1732,(R Z5807 u120 120),Z1732,Z1732⟩,⟨(R u49 Z2590 49),(R Z7067 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3761,(R Z7807 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,(R Z5030 u103 103),Z1158,Z1158⟩,⟨Z1975,(R Z6328 u80 80),Z1975,Z1975⟩,⟨Z2859,(R (R Z7410 u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z343,Z4450,Z343,Z343⟩,⟨Z1376,Z5364,Z1376,Z1376⟩,⟨(R Z2239 u108 108),Z6588,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7560 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4782 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5599,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6821 u88 88),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3596,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z993,(R (R Z4859 u8 8) u72 72),Z993,Z993⟩,⟨Z1799,Z5988,Z1799,Z1799⟩,⟨(R u60 Z2645 60),(R Z7116 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3813,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R Z5215 u106 106),Z1200,Z1200⟩,⟨Z2033,Z6408,Z2033,Z2033⟩,⟨(R u60 Z2959 60),(R Z7440 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z488,(R Z4576 u120 120),Z488,Z488⟩,⟨(R u60 Z1423 60),Z5421,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,(R Z7611 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R Z4801 u8 8) u72 72) u91 91),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R Z5666 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z6845,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,Z7745,Z3649,Z3649⟩⟩,⟨⟨Z1017,(R (R (R (R Z4879 u8 8) u72 72) u103 103) u120 120),Z1017,Z1017⟩,⟨Z1834,Z6060,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3983 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4939,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z6152,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2783 u120 120),(R Z7320 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z189 u72 72),Z4277,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨(R u109 Z2121 109),(R Z6485 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z551,(R (R Z4734 u8 8) u72 72),Z551,Z551⟩,⟨(R Z1465 u124 124),Z5511,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2382,(R Z6752 u88 88),Z2382,Z2382⟩,⟨Z3495,(R (R (R Z7667 u44 44) u88 88) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z906,(R (R Z4824 u8 8) u72 72),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5766 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6935 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3721,(R (R Z7779 u44 44) u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4006 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,(R (R Z4995 u91 91) u106 106),Z1121,Z1121⟩,⟨Z1951,Z6252,Z1951,Z1951⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7378 u44 44) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z281 78),Z4362,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1348,Z5330,Z1348,Z1348⟩,⟨(R Z2213 u44 44),(R (R Z6541 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7520,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4769 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1493 93),(R Z5551 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2450,(R (R Z6799 u44 44) u108 108),Z2450,Z2450⟩,⟨Z3555,(R Z7696 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z968,(R (R (R Z4843 u8 8) u72 72) u91 91),Z968,Z968⟩,⟨(R Z1759 u106 106),(R (R Z5824 u103 103) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2604 113),(R Z7073 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3765,Z7813,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4028 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,(R Z5040 u106 106),Z1172,Z1172⟩,⟨Z1984,(R (R Z6345 u64 64) u80 80),Z1984,Z1984⟩,⟨Z2893,(R Z7415 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4474 u91 91),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1384,(R Z5374 u103 103),Z1384,Z1384⟩,⟨(R u45 Z2298 45),(R (R Z6604 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z7571 u44 44) u88 88) u108 108),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4787 u8 8) u72 72) u91 91),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1533 93),Z5606,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z6826 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,Z7730,Z3616,Z3616⟩⟩,⟨⟨Z998,(R (R Z4863 u8 8) u72 72),Z998,Z998⟩,⟨(R Z1814 u103 103),(R (R Z6004 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2664,(R (R Z7145 u44 44) u108 108),Z2664,Z2664⟩,⟨Z3826,(R (R Z7830 u44 44) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4194,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,(R Z5231 u120 120),Z1206,Z1206⟩,⟨Z2041,(R (R Z6424 u44 44) u108 108),Z2041,Z2041⟩,⟨Z2990,(R (R (R Z7446 u44 44) u80 80) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u78 Z502 78),(R Z4606 u120 120),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1427,(R Z5443 u91 91),Z1427,Z1427⟩,⟨(R u109 Z2323 109),Z6668,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1582 93),(R Z5674 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z6850,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3672,(R (R Z7750 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨Z1024,(R (R (R (R Z4885 u8 8) u72 72) u106 106) u120 120),Z1024,Z1024⟩,⟨Z1847,(R (R Z6076 u44 44) u108 108),Z1847,Z1847⟩,⟨Z2736,(R (R Z7237 u64 64) u88 88),Z2736,Z2736⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3991 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z4960,Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z6184,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R (R (R Z7336 u44 44) u88 88) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z4306,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,(R Z5292 u106 106),Z1321,Z1321⟩,⟨Z2144,Z6500,Z2144,Z2144⟩,⟨(R u60 Z3056 60),(R (R Z7485 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4738 u8 8) u72 72),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1471 29),(R (R Z5524 u91 91) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,(R (R (R Z7671 u44 44) u88 88) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z924,(R (R Z4829 u8 8) u72 72),Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5781,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R (R (R Z6975 u44 44) u88 88) u108 108),Z2575,Z2575⟩,⟨Z3737,(R Z7790 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4011 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R Z5005 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,Z6272,Z1960,Z1960⟩,⟨Z2843,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z293 78),(R Z4376 u91 91),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1355,Z5342,Z1355,Z1355⟩,⟨Z2230,Z6556,Z2230,Z2230⟩,⟨(R Z3183 u61 61),(R Z7538 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4773 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1501 29),(R (R Z5562 u103 103) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6806 u88 88),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3570,(R (R Z7705 u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z984 u91 91),(R (R Z4849 u8 8) u72 72),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R Z1763 u106 106),Z5942,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2614 113),Z7084,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3778,(R (R Z7818 u44 44) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1190,(R Z5052 u120 120),Z1190,Z1190⟩,⟨Z1996,Z6368,Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R (R Z7423 u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4494 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z5380,Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6620,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,(R (R Z7581 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R Z4791 u8 8) u72 72) u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1553,(R Z5613 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z6835,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,Z7735,Z3620,Z3620⟩⟩,⟨⟨Z1002,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1002,Z1002⟩,⟨Z1819,Z6020,Z1819,Z1819⟩,⟨(R Z2678 u124 124),(R (R Z7152 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3854,(R Z7842 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4207 u91 91),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1214,(R Z5243 u120 120),Z1214,Z1214⟩,⟨(R Z2052 u8 8),Z6440,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7454 u44 44) u80 80) u108 108),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z518,(R Z4627 u103 103),Z518,Z518⟩,⟨(R u60 Z1431 60),(R Z5457 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2330 45),Z6692,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3424,(R Z7633 u88 88),Z3424,Z3424⟩⟩,⟨⟨Z796,(R (R (R Z4809 u8 8) u72 72) u120 120),Z796,Z796⟩,⟨Z1623,(R (R Z5691 u91 91) u106 106),Z1623,Z1623⟩,⟨(R u49 Z2529 49),Z6858,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3682,Z7754,Z3682,Z3682⟩⟩,⟨⟨Z1031,(R (R Z4892 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1854,Z6092,Z1854,Z1854⟩,⟨Z2748,(R (R Z7258 u44 44) u108 108),Z2748,Z2748⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3996 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R Z4971 u103 103),Z1102,Z1102⟩,⟨Z1930,(R (R Z6208 u44 44) u108 108),Z1930,Z1930⟩,⟨Z2797,Z7351,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z227 65),(R Z4322 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R Z5308 u120 120),Z1330,Z1330⟩,⟨(R Z2159 u44 44),Z6516,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7498,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z566,(R (R Z4742 u8 8) u72 72),Z566,Z566⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5528 u91 91) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6785 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3530,(R Z7679 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z932,(R (R Z4833 u8 8) u72 72),Z932,Z932⟩,⟨Z1712,(R Z5797 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2586 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3756,(R (R Z7800 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4016 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),(R Z5021 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(R Z6312 u80 80),Z1969,Z1969⟩,⟨Z2850,(R (R Z7399 u80 80) u88 88),Z2850,Z2850⟩⟩,⟨⟨Z318,(R Z4406 u120 120),Z318,Z318⟩,⟨Z1363,(R Z5354 u91 91),Z1363,Z1363⟩,⟨Z2235,Z6572,Z2235,Z2235⟩,⟨Z3209,(R (R Z7550 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z605,(R (R (R Z4777 u8 8) u72 72) u106 106),Z605,Z605⟩,⟨(R u29 Z1507 29),(R Z5587 u91 91),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u108 108),(R (R Z6811 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3579,(R (R Z7713 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z989,(R (R Z4853 u8 8) u72 72),Z989,Z989⟩,⟨Z1787,(R Z5972 u80 80),Z1787,Z1787⟩,⟨Z2626,(R (R Z7100 u44 44) u108 108),Z2626,Z2626⟩,⟨Z3799,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4043 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),(R Z5201 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2002,Z6388,Z2002,Z2002⟩,⟨Z2942,(R (R Z7432 u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z455 u77 77),Z4556,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1419,(R (R Z5393 u103 103) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z6637 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,Z7597,Z3333,Z3333⟩⟩,⟨⟨Z747,(R (R (R Z4795 u8 8) u72 72) u120 120),Z747,Z747⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5654 u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2515 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,(R (R Z7741 u44 44) u108 108),Z3639,Z3639⟩⟩,⟨⟨Z1006,(R (R Z4874 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1825,(R Z6044 u80 80),Z1825,Z1825⟩,⟨(R Z2705 u61 61),(R Z7162 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3861,(R Z7850 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4234,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1226 u8 8),(R (R Z5251 u91 91) u106 106),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6456 u88 88),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7463 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z529,(R Z4651 u106 106),Z529,Z529⟩,⟨Z1451,(R Z5469 u120 120),Z1451,Z1451⟩,⟨(R u45 Z2335 45),Z6704,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R Z7638 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4815 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1631 u64 64),(R Z5730 u103 103),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2548,(R (R Z6863 u44 44) u108 108),Z2548,Z2548⟩,⟨Z3707,Z7770,Z3707,Z3707⟩⟩,⟨⟨(R Z1038 u88 88),Z4922,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,Z6116,Z1863,Z1863⟩,⟨Z2757,(R Z7289 u64 64),Z2757,Z2757⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3975 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,Z4931,Z1065,Z1065⟩,⟨(R Z1869 u108 108),Z6136,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2780,Z7309,Z2780,Z2780⟩⟩,⟨⟨Z182,Z4258,Z182,Z182⟩,⟨(R u93 Z1286 93),Z5268,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),(R Z6476 u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 Z3018 63),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z543,(R Z4714 u120 120),Z543,Z543⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5489 u106 106),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2363 109),Z6735,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R (R (R Z7653 u44 44) u88 88) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4820 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5759,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3716,(R (R Z7776 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4003 u8 8) u72 72) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1116,Z4980,Z1116,Z1116⟩,⟨Z1945,Z6240,Z1945,Z1945⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7375,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z247,Z4350,Z247,Z247⟩,⟨Z1344,(R Z5323 u120 120),Z1344,Z1344⟩,⟨Z2209,(R Z6532 u64 64),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7507 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z573,(R (R (R Z4747 u8 8) u72 72) u120 120),Z573,Z573⟩,⟨(R u93 Z1489 93),Z5546,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),(R Z6794 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3542,(R (R Z7686 u64 64) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z958,(R (R (R Z4840 u8 8) u72 72) u91 91),Z958,Z958⟩,⟨Z1735,Z5809,Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R (R Z7070 u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3762,Z7808,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R (R Z5032 u103 103) u120 120),Z1161,Z1161⟩,⟨Z1978,(R Z6332 u80 80),Z1978,Z1978⟩,⟨(R Z2861 u64 64),(R (R Z7411 u80 80) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4454 u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1380,Z5368,Z1380,Z1380⟩,⟨(R Z2240 u108 108),Z6592,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7565 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4784 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),(R Z5600 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z6822 u44 44) u88 88) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3613,(R Z7722 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z994,(R (R (R Z4860 u8 8) u72 72) u103 103),Z994,Z994⟩,⟨Z1800,Z5992,Z1800,Z1800⟩,⟨(R u60 Z2646 60),(R (R Z7130 u44 44) u108 108),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3816,(R (R Z7827 u44 44) u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1202,(R Z5223 u91 91),Z1202,Z1202⟩,⟨Z2035,Z6412,Z2035,Z2035⟩,⟨(R u60 Z2962 60),(R Z7441 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u78 Z491 78),Z4584,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1424,(R Z5427 u120 120),Z1424,Z1424⟩,⟨(R u109 Z2319 109),Z6656,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R (R Z7612 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4802 u8 8) u72 72),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5667 u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2521 113),(R Z6847 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3651,(R Z7747 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z1018,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1018,Z1018⟩,⟨Z1837,Z6064,Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3984 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4941,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1885 45),Z6156,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2784 u120 120),(R (R Z7325 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z190 u72 72),Z4280,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1309,Z5283,Z1309,Z1309⟩,⟨(R u109 Z2122 109),(R Z6488 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7478 u64 64) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z556,(R (R Z4735 u8 8) u72 72),Z556,Z556⟩,⟨(R u29 Z1468 29),(R Z5513 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R (R Z6757 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3498,(R (R (R Z7668 u44 44) u88 88) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z907,(R (R (R Z4826 u8 8) u72 72) u91 91),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5770 u106 106) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3722,(R (R Z7780 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4007 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R Z4996 u91 91),Z1127,Z1127⟩,⟨Z1953,Z6256,Z1953,Z1953⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7379 u44 44) u108 108),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z282 78),Z4364,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1349,(R Z5332 u103 103),Z1349,Z1349⟩,⟨(R Z2214 u44 44),(R (R Z6544 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7522,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z582,(R (R Z4770 u8 8) u72 72),Z582,Z582⟩,⟨(R u93 Z1495 93),(R Z5555 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6801,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3563,Z7697,Z3563,Z3563⟩⟩,⟨⟨Z969,(R (R (R Z4844 u8 8) u72 72) u91 91),Z969,Z969⟩,⟨(R Z1760 u106 106),(R Z5845 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2605 113),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3767,(R Z7814 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4030 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1173,(R Z5043 u120 120),Z1173,Z1173⟩,⟨Z1987,Z6352,Z1987,Z1987⟩,⟨(R u49 Z2895 49),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4476 u91 91),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1385,(R Z5375 u106 106),Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z6608,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7572 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4788 u8 8) u72 72),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5610 u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2508 113),Z6831,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3617,(R Z7731 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z999,(R (R (R Z4864 u8 8) u72 72) u120 120),Z999,Z999⟩,⟨Z1815,Z6008,Z1815,Z1815⟩,⟨Z2670,Z7146,Z2670,Z2670⟩,⟨Z3827,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4198,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1208,Z5233,Z1208,Z1208⟩,⟨Z2042,Z6428,Z2042,Z2042⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7448 u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4608 u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1428 60),(R Z5444 u91 91),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2325 109),Z6673,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,(R Z7626 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z783,(R (R (R Z4806 u8 8) u72 72) u106 106),Z783,Z783⟩,⟨(R u93 Z1593 93),(R Z5678 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6853,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3675,(R (R Z7751 u44 44) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z1025,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1025,Z1025⟩,⟨Z1848,Z6080,Z1848,Z1848⟩,⟨Z2737,Z7245,Z2737,Z2737⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3992 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,Z4964,Z1096,Z1096⟩,⟨Z1924,Z6196,Z1924,Z1924⟩,⟨(R u63 Z2789 63),(R Z7341 u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4308,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1322,(R (R Z5294 u106 106) u120 120),Z1322,Z1322⟩,⟨Z2156,Z6504,Z2156,Z2156⟩,⟨(R u60 Z3061 60),(R Z7489 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z562 u91 91),(R (R (R Z4739 u8 8) u72 72) u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1473 29),(R (R Z5525 u91 91) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),Z6775,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3524,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z926,(R (R (R Z4830 u8 8) u72 72) u103 103),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5784 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7008 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3738,(R (R Z7797 u44 44) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4012 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),Z5006,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,Z6280,Z1962,Z1962⟩,⟨Z2844,Z7393,Z2844,Z2844⟩⟩,⟨⟨(R Z296 u72 72),Z4384,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1356,Z5343,Z1356,Z1356⟩,⟨Z2231,Z6560,Z2231,Z2231⟩,⟨Z3195,(R (R Z7539 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z593,(R (R Z4774 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1502 29),(R Z5567 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6807,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3572,Z7707,Z3572,Z3572⟩⟩,⟨⟨Z985,(R (R Z4850 u8 8) u72 72),Z985,Z985⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z7085,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3793,(R (R Z7819 u44 44) u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4035 u8 8) u72 72) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1191,Z5194,Z1191,Z1191⟩,⟨Z1998,(R (R Z6376 u44 44) u108 108),Z1998,Z1998⟩,⟨(R u113 Z2933 113),(R (R Z7425 u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4498 u91 91) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1415,(R Z5383 u106 106),Z1415,Z1415⟩,⟨(R u45 Z2305 45),Z6624,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3320,(R (R Z7590 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4792 u8 8) u72 72) u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1554 29),Z5615,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z6836,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,Z7736,Z3632,Z3632⟩⟩,⟨⟨Z1003,(R (R Z4870 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1821,Z6024,Z1821,Z1821⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7153 u44 44) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3858,(R Z7845 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4216,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1216,(R Z5247 u91 91),Z1216,Z1216⟩,⟨(R Z2053 u8 8),Z6444,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7457 u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z519,(R Z4628 u103 103),Z519,Z519⟩,⟨(R u60 Z1432 60),Z5459,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2331 45),Z6693,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,(R Z7635 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z4811 u8 8) u72 72),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1628 u64 64),Z5723,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2530 49),Z6859,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3684,(R Z7758 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z1035,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1035,Z1035⟩,⟨Z1856,Z6096,Z1856,Z1856⟩,⟨Z2749,(R Z7264 u64 64),Z2749,Z2749⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3998 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,(R Z4972 u106 106),Z1107,Z1107⟩,⟨Z1936,Z6212,Z1936,Z1936⟩,⟨(R u63 Z2801 63),(R (R Z7355 u44 44) u108 108),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4332,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z5316,Z1333,Z1333⟩,⟨(R Z2160 u44 44),Z6520,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7499,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z567,(R (R (R Z4743 u8 8) u72 72) u103 103),Z567,Z567⟩,⟨(R u93 Z1484 93),(R Z5530 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3531,(R (R Z7681 u64 64) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z933,(R (R (R Z4834 u8 8) u72 72) u120 120),Z933,Z933⟩,⟨Z1723,(R (R Z5798 u106 106) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2587 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3758,(R (R Z7801 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R Z5022 u106 106),Z1148,Z1148⟩,⟨Z1971,(R Z6316 u80 80),Z1971,Z1971⟩,⟨Z2852,(R Z7400 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z320,(R Z4408 u120 120),Z320,Z320⟩,⟨Z1368,(R Z5357 u91 91),Z1368,Z1368⟩,⟨(R Z2236 u108 108),(R (R Z6576 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7551 u44 44) u64 64) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4778 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5588 u91 91),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6815,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3589,(R (R Z7714 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z990,(R (R Z4854 u8 8) u72 72),Z990,Z990⟩,⟨Z1788,Z5976,Z1788,Z1788⟩,⟨Z2628,(R Z7110 u88 88),Z2628,Z2628⟩,⟨Z3800,(R (R Z7823 u44 44) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4044 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),Z5206,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,Z6392,Z2003,Z2003⟩,⟨Z2946,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4559 u103 103),Z459,Z459⟩,⟨(R u60 Z1420 60),(R (R Z5399 u106 106) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),(R (R Z6640 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,(R (R Z7598 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z748,(R (R Z4797 u8 8) u72 72),Z748,Z748⟩,⟨(R u29 Z1564 29),(R (R Z5656 u91 91) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6842,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3641,Z7742,Z3641,Z3641⟩⟩,⟨⟨Z1007,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z1007,Z1007⟩,⟨Z1828,Z6048,Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z7163,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3864,(R Z7851 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z175,(R Z4239 u120 120),Z175,Z175⟩,⟨(R Z1227 u8 8),(R Z5256 u91 91),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6460 u88 88),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7464 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z531,(R (R Z4660 u106 106) u120 120),Z531,Z531⟩,⟨Z1453,Z5471,Z1453,Z1453⟩,⟨(R u45 Z2337 45),(R Z6708 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,(R Z7641 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4816 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1632 u64 64),(R Z5736 u106 106),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3708,Z7771,Z3708,Z3708⟩⟩,⟨⟨(R Z1040 u88 88),Z4923,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1865 u108 108),Z6120,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2759,(R Z7294 u80 80),Z2759,Z2759⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28683 ok28683)
