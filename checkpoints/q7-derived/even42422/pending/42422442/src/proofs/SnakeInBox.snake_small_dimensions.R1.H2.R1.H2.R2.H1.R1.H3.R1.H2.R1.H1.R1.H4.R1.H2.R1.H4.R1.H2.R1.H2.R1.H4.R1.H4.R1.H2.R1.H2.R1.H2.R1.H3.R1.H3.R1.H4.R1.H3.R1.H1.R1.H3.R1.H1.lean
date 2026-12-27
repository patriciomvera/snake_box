import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s38383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067201) (lf 7231871356900223533078) (lf 57349)) (node (lf 810742502000967812) (lf 810743601377476654) (lf 1062977062656868440) (lf 810742502000967812)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537232) (lf 137999850012710) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 10268778631) (lf 3424567) (lf 882795692824231972) (lf 10268778631)) (node (lf 130303739125901) (lf 963880284506996808) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 9371864819434403758126) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 138004279394384) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 3490145) (lf 1062940778773020710) (lf 14161191059)) (node (lf 64325255864357) (lf 7379481339386699038744) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513271052884082760) (lf 7822338327135587500096) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507192058031) (lf 74772159856648) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48932092846103) (lf 918817891968114712) (lf 1044943972181000248) (lf 48932092846103)) (node (lf 1564843) (lf 7527055294175667142684) (lf 1564843) (lf 1564843)) (node (lf 53332287234073) (lf 1130533257969762312) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975162455) (lf 8560027918612425900046) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1597575) (lf 3350935) (lf 7305793441184017317910) (lf 1597575)) (node (lf 8486322024707295297670) (lf 900818892459933748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 8855337969871575646252) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 10402594864) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3195205) (lf 1107975676206120996) (lf 13624254603)) (node (lf 61026184060943) (lf 963886874261880899) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 7822284277342989189172) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 1130533264412213352) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339626131) (lf 3260783) (lf 129749620293680) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 7379517368183718068248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 8265060189303468556360) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913489) (lf 8707754990291166740488) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268885128) (lf 819744752848519196) (lf 1071984262045827128) (lf 10268885128)) (node (lf 4094074909) (lf 7379517370382741323804) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 85221547114508) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 1071934784022380558) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 9463472261) (lf 3195157) (lf 7231871364596804927524) (lf 9463472261)) (node (lf 7046733833) (lf 918834384642531382) (lf 7046733833) (lf 7046733833)) (node (lf 12027736550504384708614) (lf 6715425586424339398702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 10402529336) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472325) (lf 3391821) (lf 882796790993518630) (lf 13758472325)) (node (lf 1071961176664227982) (lf 1144037459110920227) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827885064449117683724) (lf 8855401024664405458996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 8707538817509052563464) (lf 7584194637) (lf 7584194637))) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 1098987168514752560) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 8265042148516679974936) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 8855446073854818779212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 675616915825278988) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 516111) (lf 1008895937198424092) (lf 1044942872669519940) (lf 516111)) (node (lf 8523358271) (lf 7896107269240841109532) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 137998641856532) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 7231871355800711905300) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 1071946878650023972) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 954868685058244672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 7527136368864564609070) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1130531062973005892) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171591) (lf 3490135) (lf 1153012772662345766) (lf 1171591)) (node (lf 3691405331) (lf 8264843990133075312664) (lf 3691405331) (lf 3691405331)) (node (lf 16040681671) (lf 8265060179407863906358) (lf 16040681671) (lf 16040681671)) (node (lf 1080994218401956012) (lf 8560036922513145774088) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118209782145171) (lf 94568939282476) (lf 1108013059601662000) (lf 118209782145171)) (node (lf 35737953542169) (lf 9372026936926361485336) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 747682759421771784) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852679253) (lf 8560172032700990390284) (lf 7852679253) (lf 7852679253))) (node (node (lf 352291) (lf 864785690951942188) (lf 1062958370959065158) (lf 352291)) (node (lf 4362543153) (lf 8855446047466539712540) (lf 4362543153) (lf 4362543153)) (node (lf 778327) (lf 1044925283906158628) (lf 778327) (lf 778327)) (node (lf 9445881521099734106302) (lf 1044916484390387732) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 90119) (lf 17248952545) (lf 891795194289455126) (lf 90119)) (node (lf 8412526040113556504708) (lf 900815593925050414) (lf 1153055653616320600) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668572) (lf 1062940781927301158) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490004101) (lf 3359035) (lf 9076680879959936892964) (lf 13490004101)) (node (lf 130304812884109) (lf 1080973874818842696) (lf 130304812884109) (lf 130304812884109)) (node (lf 127556839325892) (lf 9371900848231422787630) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577781927) (lf 138005084799056) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801122323) (lf 3228003) (lf 8707908129171172032550) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 8264925054926368129048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 9371864829330008408128) (lf 1728595) (lf 1728595)) (node (lf 17114718443) (lf 1098953083654176776) (lf 17114718443) (lf 17114718443))) (node (node (lf 31337759285257) (lf 1008895936929988632) (lf 5906235448) (lf 31337759285257)) (node (lf 1466523) (lf 8855220867485170778140) (lf 1466523) (lf 1466523)) (node (lf 12691792317210304249880) (lf 698139315498287116) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 13798732086116386258998) (lf 78070694674446) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1335443) (lf 3514795) (lf 891795194960723990) (lf 1335443)) (node (lf 7046750245) (lf 963869282075697204) (lf 7046750245) (lf 7046750245)) (node (lf 125907840311429) (lf 8265060173910305767468) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 129752774836272) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888517) (lf 3342661) (lf 1098968476817227812) (lf 24740957888517)) (node (lf 91276186993368266130636814) (lf 1080980469741125716) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388921925) (lf 9371810779537410097204) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 1108015261108060268) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516339658901) (lf 3408241) (lf 140746078748720) (lf 99516339658901)) (node (lf 65424767508531) (lf 8855256894083166552088) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632900) (lf 8855392028460266979400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 1044909887320621064) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 878307490923020316) (lf 1153051255569743928) (lf 1269899)) (node (lf 499741) (lf 8264961085922410414108) (lf 499741) (lf 499741)) (node (lf 2056403) (lf 1062934733606715404) (lf 2056403) (lf 2056403)) (node (lf 17249001717) (lf 675621311724306452) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 8560036937906308562980) (lf 10000375941)) (node (lf 7046897673) (lf 1008906378532118582) (lf 7046897673) (lf 7046897673)) (node (lf 118210990497927) (lf 7822230230848925761582) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 129752774836280) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3211601) (lf 1044926379994775590) (lf 95118293049477)) (node (lf 62125695688749) (lf 1144046257687216240) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871749) (lf 9372026952319524274228) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 738665111048454152) (lf 7315497005) (lf 7315497005))) (node (node (lf 3691192343) (lf 3416479) (lf 127550328799280) (lf 3691192343)) (node (lf 1107989974220161190) (lf 7896125281440327368728) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232775720983) (lf 8855401042256591503444) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507124990184) (lf 8560027917512914272268) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 794653) (lf 1080953531236483100) (lf 1153029265337024580) (lf 794653)) (node (lf 516143) (lf 7822338307344378200092) (lf 516143) (lf 516143)) (node (lf 15101305045) (lf 1071941933398343700) (lf 15101305045) (lf 15101305045)) (node (lf 1711438234930348092) (lf 81369766428692) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 882795691481956388) (lf 11208302727)) (node (lf 59926403964941) (lf 963875879145463872) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933703852101) (lf 8855301942174068244526) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 108862053679174) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722761) (lf 3277145) (lf 8560172046994641551398) (lf 9597722761)) (node (lf 16308936883) (lf 6641602569237720039448) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 8855392018564662329398) (lf 16040648847) (lf 16040648847)) (node (lf 62129856929839) (lf 9445480638052814864392) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870386017198226) (lf 774708756306296856) (lf 1108015258624950320) (lf 963870386017198226)) (node (lf 499763) (lf 7084324429206577840156) (lf 499763) (lf 499763)) (node (lf 1108003719927611542) (lf 85221278416904) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852433461) (lf 1062926485121859596) (lf 7852433461) (lf 7852433461))) (node (node (lf 1400995) (lf 918828887084392492) (lf 9445831952908610863174) (lf 1400995)) (node (lf 96718788228421268288241712) (lf 6715398563727063498796) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17114603743) (lf 1071946881670430756) (lf 17114603743) (lf 17114603743)) (node (lf 2105473) (lf 9445795896623801139220) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564758318907584) (lf 1071939182068629526) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1008901980485607470) (lf 9445795942803289505896) (lf 56628540203047)) (node (lf 97926681115943860034904130) (lf 7527136367765052981292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942181) (lf 1130537658029604902) (lf 942181) (lf 942181))) (node (node (lf 1138699) (lf 3506491) (lf 8560181053094384680996) (lf 1138699)) (node (lf 1062952877763674252) (lf 963882476215304259) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 127556839325832) (lf 8855446057362144362542) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584161865) (lf 127553751547992) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801187861) (lf 3228009) (lf 9076861025044543668262) (lf 46732801187861)) (node (lf 99517816152213) (lf 7379508360984463310872) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 9371900858127027437632) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 882780299661443080) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5972893705) (lf 1080947480969371672) (lf 134148203872312) (lf 5972893705)) (node (lf 2056347) (lf 7379508363183486566428) (lf 2056347) (lf 2056347)) (node (lf 680011) (lf 1130494775330652172) (lf 680011) (lf 680011)) (node (lf 16577880279) (lf 1152999578522812430) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 872488965) (lf 3260681) (lf 1153003976569520150) (lf 872488965)) (node (lf 3825524745) (lf 1080962877555081268) (lf 3825524745) (lf 3825524745)) (node (lf 8412670170696942895236) (lf 8855392013067104190508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 134150821412912) (lf 1925315) (lf 1925315))) (node (node (lf 10537246859) (lf 3260743) (lf 8781695104366632828964) (lf 10537246859)) (node (lf 91277957943850287122137102) (lf 1008923970718318659) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 9371846808334429126708) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 5534689829625983565832) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 3309941) (lf 1044942872669356080) (lf 117110136316053)) (node (lf 65424633258023) (lf 7822284261949826400280) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400518164) (lf 8855446071655795523656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722499121) (lf 1062924286098604040) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103914386137229) (lf 918823944650850332) (lf 891820484265033796) (lf 103914386137229)) (node (lf 12685058221) (lf 7527136358968959959068) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 1130494775464869902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140753999134952) (lf 7305649324896429572116) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 9445480653445977653284) (lf 13221666949)) (node (lf 7181017131) (lf 900825483422728227) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 9371756733043346669614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 140754333728824) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3342673) (lf 1107976775717486630) (lf 7527046286980775231620)) (node (lf 4362477613) (lf 6420169582758764707864) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 7896071254737473241142) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 9002749773083725561864) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838659591) (lf 3539325) (lf 127550328864816) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 8265096191712208519192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003799) (lf 8855446079352376918102) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 891789696731316236) (lf 7986913395) (lf 7986913395))) (node (node (lf 4362313753) (lf 1144000075715338268) (lf 8781713136357328388164) (lf 4362313753)) (node (lf 12953575599) (lf 9371864809538799108124) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 137999715532836) (lf 14832803997) (lf 14832803997)) (node (lf 70927023792239) (lf 81369766494228) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 1044925280483213348) (lf 13355835527)) (node (lf 59926403915789) (lf 1008911876090257472) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 7896107279136445759534) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1130531063107223622) (lf 7449927751) (lf 7449927751))) (node (node (lf 1163404) (lf 3391835) (lf 891803991590617126) (lf 1163404)) (node (lf 8929043885775664726162) (lf 7527046284777389129752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783528078) (lf 9371954895824997842998) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826438291503) (lf 74772159791112) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910037) (lf 819744752580083736) (lf 107757508788280) (lf 1677910037)) (node (lf 417835) (lf 7895981168451274506268) (lf 417835) (lf 417835)) (node (lf 48934106603593) (lf 1130512367248523272) (lf 48934106603593) (lf 48934106603593)) (node (lf 134706483601589) (lf 6051207674188580175886) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6778363941) (lf 1008900885470511148) (lf 140746079010896) (lf 6778363941)) (node (lf 140750441922748) (lf 7822203208151649861676) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843297) (lf 91269867372582) (lf 1843297) (lf 1843297)) (node (lf 70927023743073) (lf 7231862349700968775702) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1044917583901818902) (lf 1335429)) (node (lf 819750800901554310) (lf 819754099167117364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 8855301941074556616748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 138001863180336) (lf 942187) (lf 942187))) (node (node (lf 2885804043) (lf 3408193) (lf 90165859713060) (lf 2885804043)) (node (lf 26941189349391) (lf 1080976071694614604) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167996939) (lf 8264961099116549947444) (lf 5167996939) (lf 5167996939)) (node (lf 15638257865) (lf 138005084799064) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840614172431630340) (lf 3244397) (lf 108856349229104) (lf 83418980840614172431630340)) (node (lf 846776247694688404) (lf 8264952076524132401176) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8929188018558074372242) (lf 8855446067257749012544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 9445615746041636225032) (lf 1974385) (lf 1974385))) (node (node (lf 84122707067016) (lf 783715955829489692) (lf 130849266401336) (lf 84122707067016)) (node (lf 4362575917) (lf 8264952078723155656732) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1130511268005314572) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 891790797451083790) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 9445795897723312766998) (lf 4630618117)) (node (lf 3288637449) (lf 864791194952532022) (lf 3288637449) (lf 3288637449)) (node (lf 12027736550504451858498) (lf 9371909854331165917228) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8929278100447367282850) (lf 140754333728816) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093899) (lf 3457353) (lf 9445795905419894161444) (lf 112710479093899)) (node (lf 855780147877691534) (lf 1080987063388209187) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 8265096207105371308084) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 675614714117668872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283269) (lf 3277175) (lf 108857020432432) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 9371810764144247308312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 8855392030659290234956) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111225898279995991998988336) (lf 9445777875628221857800) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 990895282651873428) (lf 954848888547205148) (lf 107758045757508) (lf 990895282651873428)) (node (lf 1564735) (lf 8855301932278463594524) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 738675560972320788) (lf 794717) (lf 794717)) (node (lf 17181884648) (lf 8707601874500905631764) (lf 17181884648) (lf 17181884648)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 90165322580004) (lf 4764803079)) (node (lf 11611234443) (lf 918839882200645667) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 7822239238048180518958) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 138001863278660) (lf 16443613413) (lf 16443613413))) (node (node (lf 1215997189164187654) (lf 3359063) (lf 91265371144230) (lf 1215997189164187654)) (node (lf 1466419) (lf 7379400274593406222360) (lf 1466419) (lf 1466419)) (node (lf 1062962225558880396) (lf 7896107283534492270646) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307497500845) (lf 7231871349203642138632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118207768879251) (lf 3441023) (lf 140746079010864) (lf 118207768879251)) (node (lf 4362543159) (lf 8855401009271242670104) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 698134917183275016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 76971183112204) (lf 16577880275) (lf 16577880275))) (node (node (lf 1297089473536032792) (lf 819749701120606252) (lf 1044943972181082182) (lf 1297089473536032792)) (node (lf 17114325167) (lf 9371900838335818137628) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 1130512369127571492) (lf 6510338135) (lf 6510338135)) (node (lf 14093884494345342271550) (lf 9445615752638705991700) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 1107975676205924388) (lf 7305658333200028598407)) (node (lf 90673421238059478307651596) (lf 1144019869408149568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 7822338317239982850094) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1153059506604736582) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3318163) (lf 1062940778772955174) (lf 1543675923)) (node (lf 64325255864371) (lf 9371720692151699734552) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843418185) (lf 7896107289032050409536) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 1098953083654111240) (lf 16175194347) (lf 16175194347))) (node (node (lf 3825410071) (lf 864774695835664408) (lf 1098986069003108408) (lf 3825410071)) (node (lf 1548459) (lf 6641611578635998052380) (lf 1548459) (lf 1548459)) (node (lf 48934106505241) (lf 137997836812296) (lf 48934106505241) (lf 48934106505241)) (node (lf 134705544077493) (lf 7231862345302922264590) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274414894044026257412) (lf 1080958476085649452) (lf 1071986461069115472) (lf 88255274414894044026257412)) (node (lf 581699) (lf 9371729710346070769708) (lf 581699) (lf 581699)) (node (lf 70925010280529) (lf 882796796832153638) (lf 70925010280529) (lf 70925010280529)) (node (lf 8657838145) (lf 8560027923010472411158) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 90117) (lf 141304358904033) (lf 747680006884605974) (lf 90117)) (node (lf 1026919682631049378) (lf 819750800632234030) (lf 1071984262045827160) (lf 1026919682631049378)) (node (lf 1663171) (lf 8264952087519248678956) (lf 1663171) (lf 1663171)) (node (lf 140752589668572) (lf 137999850078246) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490004103) (lf 3473719) (lf 8560172045895129923620) (lf 13490004103)) (node (lf 103915460010125) (lf 1008916278633300040) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 7896161322331974303790) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 129752774836304) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3514795) (lf 1071947978161979430) (lf 14161207443)) (node (lf 64325255864341) (lf 7527055291976643887128) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513271053890756684) (lf 7896125303430559924288) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 17114734831) (lf 74772696727560) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677893641) (lf 918841536568459288) (lf 1062958370958917688) (lf 1677893641)) (node (lf 1564827) (lf 7822203199355556839452) (lf 1564827) (lf 1564827)) (node (lf 12691792317210438565960) (lf 1130538755527983112) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975031351) (lf 9076536752677232869390) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1204363) (lf 3416479) (lf 882787995705966614) (lf 1204363)) (node (lf 3288653861) (lf 918833290969448500) (lf 3288653861) (lf 3288653861)) (node (lf 117111478853765) (lf 9371846803936382615596) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 16845045808) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 1153011673150914596) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 963886881576763476) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 7896071253637961613364) (lf 1925323) (lf 1925323)) (node (lf 1080992019110461640) (lf 1071984265065775208) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117108525670547) (lf 3285391) (lf 130849266139184) (lf 117108525670547)) (node (lf 1098981675319459988) (lf 7527091320773662916632) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48933972254741) (lf 8855355999663247949896) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913457) (lf 9002902895471056437256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268868744) (lf 819740898585133084) (lf 1153049056546455608) (lf 10268868744)) (node (lf 499765) (lf 7527091322972686172188) (lf 499765) (lf 499765)) (node (lf 2056415) (lf 137998105247756) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 1044913185855569934) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10000343173) (lf 3326229) (lf 7305658340891777351716) (lf 10000343173)) (node (lf 3825606665) (lf 954863187500105782) (lf 3825606665) (lf 3825606665)) (node (lf 14430052551) (lf 7084360467899201519662) (lf 14430052551) (lf 14430052551)) (node (lf 7047258149) (lf 16844980280) (lf 7047258149) (lf 7047258149))) (node (node (lf 11611119757) (lf 3457357) (lf 891803990382477350) (lf 11611119757)) (node (lf 8781505959233624260750) (lf 1144037461594194016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 9371909858729212428340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 6125057697579801018376) (lf 7584194605) (lf 7584194605))) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 1107994367903711280) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 8855337958876459368472) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 9371954907919625748556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419363561) (lf 738667307924226060) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1288081174635397134) (lf 1008892084880957468) (lf 1062957271447437380) (lf 1288081174635397134)) (node (lf 4228309039) (lf 8265042150715703230492) (lf 4228309039) (lf 4228309039)) (node (lf 761933) (lf 85222083919892) (lf 761933) (lf 761933)) (node (lf 8658002029) (lf 747678907372978196) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 1098968476816900132) (lf 4765048839)) (node (lf 1417261) (lf 954868679756505152) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 7822284274044454305838) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 1062957274601717828) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433743) (lf 3178841) (lf 7305793449980110340134) (lf 1433743)) (node (lf 7717969971) (lf 8855139800492854706200) (lf 7717969971) (lf 7717969971)) (node (lf 13624729743) (lf 8855355989767643299894) (lf 13624729743) (lf 13624729743)) (node (lf 1067481769849749676) (lf 8707610875103090622472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145159) (lf 734172511369134104) (lf 1153049056546455600) (lf 118209782145159)) (node (lf 3825639449) (lf 6420241642551826022428) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951430) (lf 1130494775062216712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852679221) (lf 8707754992490189996044) (lf 7852679221) (lf 7852679221))) (node (node (lf 417827) (lf 900814494413422636) (lf 1153030364848652358) (lf 417827)) (node (lf 70922862534705) (lf 9371954881531346681884) (lf 70922862534705) (lf 70922862534705)) (node (lf 1040479) (lf 1130531060825522212) (lf 1040479) (lf 1040479)) (node (lf 9445881521099733975230) (lf 1062930883168370708) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 155659) (lf 17248952513) (lf 82469278056470) (lf 155659)) (node (lf 1368103) (lf 954858789453594670) (lf 1153056753127964760) (lf 1368103)) (node (lf 55531042054213) (lf 8264961094718503436332) (lf 55531042054213) (lf 55531042054213)) (node (lf 17181712606) (lf 1130533259983028262) (lf 17181712606) (lf 17181712606))) (node (node (lf 110511187370117) (lf 3391803) (lf 9445615761434799013924) (lf 110511187370117)) (node (lf 846771849111306380) (lf 1144024264971190339) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514207752328) (lf 8265105211006091182126) (lf 110514207752328) (lf 110514207752328)) (node (lf 15503777959) (lf 138005219033168) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3260771) (lf 9076843010646034153510) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 8855220865286147522584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 7896161332227578953792) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 1152996279987929096) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48929945329673) (lf 1008889885857701912) (lf 127550328799288) (lf 48929945329673)) (node (lf 2056371) (lf 9371729701549977747484) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 78071231545358) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597587) (lf 3547567) (lf 82469278318614) (lf 1597587)) (node (lf 3825606695) (lf 1008905283517022260) (lf 3825606695) (lf 3825606695)) (node (lf 8412670172896167502018) (lf 8855355984270085161004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 138004547862576) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3162439) (lf 1107975676206186532) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 1080980466318344259) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162635) (lf 7822320306140008218676) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960523) (lf 1130538762238869612) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108525703317) (lf 3457393) (lf 891820483057057840) (lf 117108525703317)) (node (lf 31339772698647) (lf 9371765728147973521432) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 9371900862525073948744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 1062924286098538504) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286173) (lf 900809546141335580) (lf 1153052355081388088) (lf 1286173)) (node (lf 12953559221) (lf 8855256896282189807644) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 1130533258238197772) (lf 1728667) (lf 1728667)) (node (lf 16577896681) (lf 6125057704176870785044) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 8707610890496253411364) (lf 11074117765)) (node (lf 1400875) (lf 1008913531129298998) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 7896017207143898185774) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 138004547862584) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 3244369) (lf 1062940778772693030) (lf 112710479093893)) (node (lf 4362477615) (lf 1144046255204073539) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 7379562420672666271798) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 738665111585325064) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838675991) (lf 3441021) (lf 129749620490288) (lf 5838675991)) (node (lf 1107989974220161174) (lf 8265060162915189489688) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 65426915254343) (lf 8855446078252865290324) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753663541484) (lf 747674507178983436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 532505) (lf 1080949679992627228) (lf 8707908145663846449220) (lf 532505)) (node (lf 8523341871) (lf 7896125283639350624284) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 1130537656821645332) (lf 15101305037) (lf 15101305037)) (node (lf 1711438234393477180) (lf 1044916484390125588) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 891802890870915108) (lf 13355786375)) (node (lf 26941055082509) (lf 963877535526600768) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 9371810776238875213870) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 138001997496390) (lf 7047274567) (lf 7047274567))) (node (node (lf 9530605704) (lf 3293529) (lf 8707745999584586399782) (lf 9530605704)) (node (lf 12282388627) (lf 6715389545532692463640) (lf 12282388627) (lf 12282388627)) (node (lf 130856783528134) (lf 8265105215404137693238) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856897071) (lf 74770549178376) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 963870386017198214) (lf 774702703288090648) (lf 1153051255569743920) (lf 963870386017198214)) (node (lf 499755) (lf 7379472334386467536924) (lf 499755) (lf 499755)) (node (lf 1108007568553853078) (lf 137997836550152) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724904574675183108148) (lf 1152998479011446796) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1466531) (lf 918841537910636588) (lf 127550328864848) (lf 1466531)) (node (lf 12953567420) (lf 7084333445201925619756) (lf 12953567420) (lf 12953567420)) (node (lf 1827031) (lf 1130537657895387172) (lf 1827031) (lf 1827031)) (node (lf 8658083953) (lf 6125057705276382412822) (lf 8658083953) (lf 8658083953))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1107967979624464406) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1008913530592428078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 7822284272944942678060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876647) (lf 10402332720) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3522875) (lf 8707755005684329529380) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1008918477656555596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127556839309448) (lf 9371954891426951331886) (lf 127556839309448) (lf 127556839309448)) (node (lf 13282160193960349040712) (lf 138004279394392) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801122309) (lf 3359083) (lf 9445795906519405789222) (lf 46732801122309)) (node (lf 134702322573477) (lf 7527082313574408159256) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 8265105220901695832128) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 8560172030501967134728) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155865) (lf 1143997876692082712) (lf 140746078945336) (lf 5973155865)) (node (lf 9224227824150015983770) (lf 7527082315773431414812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1558297154291384394) (lf 85221546786828) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 16577880247) (lf 882783597659455502) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 1062931982679998486) (lf 1409359877)) (node (lf 7046897703) (lf 1080962874132160564) (lf 7046897703) (lf 7046897703)) (node (lf 8412670172895966150788) (lf 9371900847131911159852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 138005084799024) (lf 1925283) (lf 1925283))) (node (node (lf 11610988683) (lf 3293511) (lf 9076843009546522525732) (lf 11610988683)) (node (lf 131403384971431) (lf 1008923977362178134) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710733) (lf 7822338320538517733428) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 666607514862911496) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 3342709) (lf 1062957271447273520) (lf 99516339626117)) (node (lf 65424633159703) (lf 7896071238244798824472) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 9371954905720602493000) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129454063665) (lf 1098953083654438920) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506572181645) (lf 918820090991370268) (lf 8560181070686570725444) (lf 121506572181645)) (node (lf 12685058205) (lf 7822284264148849655836) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 137998239137806) (lf 1810525) (lf 1810525)) (node (lf 140753999134952) (lf 738671708118220820) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 90163711967268) (lf 13221798021)) (node (lf 7181033515) (lf 900825489529700416) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 7084369475098456277038) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 891820488761327684) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3375445) (lf 1153012772662280230) (lf 1171471)) (node (lf 7583703085) (lf 6641530511643681980440) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629901) (lf 8265006136212335362102) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823949) (lf 9445471630853560107016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5838921751) (lf 3359103) (lf 129749620555824) (lf 5838921751)) (node (lf 35737953558581) (lf 8855392002071987912728) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 9371954913417183887446) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896947) (lf 76971183046668) (lf 7986896947) (lf 7986896947))) (node (node (lf 6509797401) (lf 783720904101576748) (lf 9445795923012080205892) (lf 6509797401)) (node (lf 17114341567) (lf 7896161312436369653788) (lf 17114341567) (lf 17114341567)) (node (lf 14832738461) (lf 90170355810340) (lf 14832738461) (lf 14832738461)) (node (lf 14093889002893308969022) (lf 1062930883168108564) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 11208417415) (lf 3440943) (lf 1062939679261130788) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 1008913531800387648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 8265042160611307880494) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1130533262130511942) (lf 7449927719) (lf 7449927719))) (node (node (lf 1163400) (lf 3440987) (lf 9002902911963730853926) (lf 1163400)) (node (lf 1482805) (lf 7895981166252251250712) (lf 1482805) (lf 1482805)) (node (lf 130856783495310) (lf 9372026953419035902006) (lf 130856783495310) (lf 130856783495310)) (node (lf 13503521126143666995246) (lf 74772696662024) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759301653) (lf 819738699561877528) (lf 107758045659192) (lf 31337759301653)) (node (lf 1414164371881738282) (lf 8264916049926136627228) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 48934106603545) (lf 85221278613512) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547861) (lf 6125057700878335901710) (lf 16443547861) (lf 16443547861))) (node (node (lf 3557072901) (lf 1008900880973979692) (lf 1062977062656868432) (lf 3557072901)) (node (lf 17181450430) (lf 7895990184446622285868) (lf 17181450430) (lf 17181450430)) (node (lf 6510338137) (lf 137999849750566) (lf 6510338137) (lf 6510338137)) (node (lf 70927023743041) (lf 7305649325995941199894) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1062931982679736342) (lf 1597573)) (node (lf 1035927981531652258) (lf 819754092724666420) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747322053) (lf 9371810775139363586092) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 138001997414448) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033287691) (lf 3522881) (lf 1044925280483409956) (lf 5033287691)) (node (lf 61026184060971) (lf 1080976068271767619) (lf 61026184060971) (lf 61026184060971)) (node (lf 12175328511995280900106) (lf 8855256909476329340980) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175145189) (lf 138005219033176) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321931657363) (lf 3309933) (lf 5369167920) (lf 86321931657363)) (node (lf 1098981675319574692) (lf 8855247886883911794712) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 891787498379329544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84122707067016) (lf 783712101566103580) (lf 134148203937848) (lf 84122707067016)) (node (lf 4362575901) (lf 8855247889082935050268) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 891797947766325260) (lf 2056413) (lf 2056413)) (node (lf 16577781975) (lf 78071231807502) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 9445840933719586553878) (lf 2483200005)) (node (lf 7046832165) (lf 864791188510081078) (lf 7046832165) (lf 7046832165)) (node (lf 12027664485213765386246) (lf 8855446056262632734764) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 107762541953080) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 3244363) (lf 9076870031144286797860) (lf 112711552835723)) (node (lf 1071961176664260774) (lf 1080987066810892384) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 8855392017465150701620) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 675614714654539784) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 3309943) (lf 108857557303344) (lf 6641530511650192507012)) (node (lf 93696104703966975552176150) (lf 7527172385566955733016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 990909030104334484) (lf 9371900864724097204300) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 111225898279995991730552880) (lf 9003074032256896827400) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 990895282651873420) (lf 963859940924637212) (lf 1044942872669454404) (lf 990895282651873420)) (node (lf 4362592311) (lf 9371810766343270563868) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 1130493676355878932) (lf 6510321693) (lf 6510321693)) (node (lf 17181868264) (lf 9076536755975767752724) (lf 17181868264) (lf 17181868264)))) (node (node (node (lf 1543626759) (lf 3490079) (lf 90165859450916) (lf 1543626759)) (node (lf 15772000427) (lf 918839888039215168) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 8264961095818015064110) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 107762542116932) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3408215) (lf 1044926379994841126) (lf 11745222795)) (node (lf 3691421747) (lf 7526974227183351070744) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097464460) (lf 8265042165009354391606) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080994218402152652) (lf 7305658325498614562824) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 100615582834823) (lf 3473791) (lf 1062977062656868400) (lf 100615582834823)) (node (lf 35737953558553) (lf 9371909843336049639448) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 698136016694919176) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 1062926485121597452) (lf 16577880243) (lf 16577880243))) (node (node (lf 1335331) (lf 819749694678155308) (lf 1062958370958999622) (lf 1335331)) (node (lf 1144019871287656622) (lf 8265105201110486532124) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8523620447) (lf 90170356006948) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953199) (lf 891794095449096212) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1122313) (lf 3424565) (lf 1153011673150717988) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 1144019866924638272) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 7896125293534955274286) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 10402594896) (lf 16577798375) (lf 16577798375))) (node (node (lf 10109185075051545919507) (lf 3375457) (lf 1071947978161913894) (lf 10109185075051545919507)) (node (lf 29140480991253) (lf 6641611576436974796824) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 8265042170506912530496) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 1152996279987863560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972893719) (lf 878307490654584856) (lf 1153029265336860728) (lf 5972893719)) (node (lf 1548443) (lf 6715398554930970476572) (lf 1548443) (lf 1548443)) (node (lf 53332287332425) (lf 1044920334828765192) (lf 53332287332425) (lf 53332287332425)) (node (lf 1103514964915290292) (lf 7305649321597894688782) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99517413499013) (lf 1080971124496269356) (lf 1099008059235991632) (lf 99517413499013)) (node (lf 614467) (lf 7084360466799689891884) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 1130511269750145062) (lf 6510288977) (lf 6510288977)) (node (lf 70926084087873) (lf 9076536757075279380502) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 155653) (lf 141304358904001) (lf 747680007421476886) (lf 155653)) (node (lf 1026915284114751620) (lf 864786796906020910) (lf 1071986461069115480) (lf 1026915284114751620)) (node (lf 1728707) (lf 8855247897879028072492) (lf 1728707) (lf 1728707)) (node (lf 15101313244) (lf 1044926383417786406) (lf 15101313244) (lf 15101313244))) (node (node (lf 110511187370119) (lf 3506487) (lf 8707745998485074772004) (lf 110511187370119)) (node (lf 130304812884133) (lf 1008916274136809539) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 8265096203806836424750) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 138004547862608) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 1098969576328855590) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 7822203197156533583896) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513271053890756680) (lf 8265060184905422045248) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735727) (lf 1044909887320424456) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825410069) (lf 954846689523949592) (lf 1098987168514752568) (lf 3825410069)) (node (lf 2056383) (lf 7895990175650529263644) (lf 2056383) (lf 2056383)) (node (lf 12691760790363645214744) (lf 1153059502443986952) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 65427854778423) (lf 747675608838094862) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1335435) (lf 3449251) (lf 882787996242837526) (lf 1335435)) (node (lf 3825524773) (lf 918833285130903604) (lf 3825524773) (lf 3825524773)) (node (lf 125908377247941) (lf 7822338316140471222316) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 127553751547952) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3260741) (lf 1044925280483475492) (lf 1155085)) (node (lf 61026049810447) (lf 1008922871206674499) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663115) (lf 8265006135112823734324) (lf 1663115) (lf 1663115)) (node (lf 1925227) (lf 1130534363923857512) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 3309935) (lf 134148203675696) (lf 117110136283283)) (node (lf 1499191) (lf 7896026202248525037592) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 9371864833728054919240) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202577) (lf 9445624753240890982408) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1286299) (lf 864780749122306076) (lf 1099008059235991608) (lf 1286299)) (node (lf 4094009373) (lf 7822239228152575868956) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 1044920335097200652) (lf 1826971) (lf 1826971)) (node (lf 140204310192311) (lf 1071934784022446094) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 747687703466000420) (lf 11074084997)) (node (lf 7046897713) (lf 954863182198366262) (lf 7046897713) (lf 7046897713)) (node (lf 15503794375) (lf 7379508373079091216430) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 16845045816) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758603405) (lf 3490125) (lf 91264834207782) (lf 13758603405)) (node (lf 3288719405) (lf 1144037459110920259) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939107644646129676) (lf 8855446060660679245876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 738665108900970504) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957885309060) (lf 3375485) (lf 1153030364848504880) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 9371846792941266337816) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9372026965513663807564) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 7305649320498383061004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 237593) (lf 1008913529384468508) (lf 1098986069003272260) (lf 237593)) (node (lf 516151) (lf 8855337961075482624028) (lf 516151) (lf 516151)) (node (lf 6241755165) (lf 1130531059751780372) (lf 6241755165) (lf 6241755165)) (node (lf 1711438234930479196) (lf 81367618945044) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 1107975676205858852) (lf 9597689991)) (node (lf 26941055131685) (lf 954870336271843392) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 7896071250339426730030) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 1130533261996294212) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222795) (lf 3211609) (lf 882796791798988838) (lf 11745222795)) (node (lf 12282405043) (lf 9371648634557661675544) (lf 12282405043) (lf 12282405043)) (node (lf 16040845511) (lf 9371864823832450269238) (lf 16040845511) (lf 16040845511)) (node (lf 1080994217999302828) (lf 9002758780282980319240) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 819738705199775878) (lf 702645109250031640) (lf 1071986461069115440) (lf 819738705199775878)) (node (lf 4362543129) (lf 6641602571436743295004) (lf 4362543129) (lf 4362543129)) (node (lf 999917328870719638) (lf 85221278351368) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852564565) (lf 76971720179724) (lf 7852564565) (lf 7852564565))) (node (node (lf 1351843) (lf 900814488306475052) (lf 9003074066341757288518) (lf 1351843)) (node (lf 8657575993) (lf 9372026939125384740892) (lf 8657575993) (lf 8657575993)) (node (lf 15101321431) (lf 1062939682415673380) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099197104318) (lf 1153002877057957908) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 548875) (lf 17248821441) (lf 1044917583901753366) (lf 548875)) (node (lf 3691372583) (lf 963865988708352046) (lf 8781713156148537688168) (lf 3691372583)) (node (lf 55531042086981) (lf 8855256905078282829868) (lf 55531042086981) (lf 55531042086981)) (node (lf 17181712604) (lf 1071947981182058534) (lf 17181712604) (lf 17181712604))) (node (node (lf 13490135177) (lf 3440955) (lf 891802891542118436) (lf 13490135177)) (node (lf 1062952877763674276) (lf 954875276826345507) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 8855401021365870575662) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 140747891277904) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 3309923) (lf 9445777892120896274470) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 9371729699350954491928) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430150867) (lf 8265096213702441074752) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 7305793433487435923464) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846101) (lf 1008913529116033048) (lf 129749620490296) (lf 48932092846101)) (node (lf 1400987) (lf 6715425576528734748700) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 1130493675819008012) (lf 761931) (lf 761931)) (node (lf 13798732086115580952630) (lf 78070694739982) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 1044917583902015510) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 1008905279020490804) (lf 3288653833) (lf 3288653833)) (node (lf 7822338331541218279556) (lf 9371864818334892130348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 130852286480432) (lf 1892515) (lf 1892515))) (node (node (lf 9887652997285959254020) (lf 3211591) (lf 1153011673150980132) (lf 9887652997285959254020)) (node (lf 91277957880799342247591950) (lf 1144030862041055299) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388921869) (lf 8265042163909842763828) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535279146) (lf 1153059509154873452) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 99516071190661) (lf 3482023) (lf 107757508788272) (lf 99516071190661)) (node (lf 65424767508519) (lf 7379562404179991855128) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 8265105225299742343240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 1152996279988125704) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946329101) (lf 900805692213452828) (lf 1153055653616320568) (lf 1946329101)) (node (lf 12953559213) (lf 9371765730346996776988) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 1071941932861472780) (lf 2056395) (lf 2056395)) (node (lf 17249001705) (lf 738671705970737172) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 9002758795676143108132) (lf 13221601413)) (node (lf 3154485291) (lf 1080963977066709046) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 8264952088618760306734) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 138005084799032) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3260753) (lf 1071947978161651750) (lf 112711552835717)) (node (lf 7583703087) (lf 1144046259834699888) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 7527136373262611120182) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 8560027915313891016712) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832447000599) (lf 3473789) (lf 130849266335792) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 8855355973274968883224) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106488855) (lf 9371954912317672259668) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663541480) (lf 7231871351402665394188) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 794649) (lf 1144000075715076124) (lf 8781695121958818873412) (lf 794649)) (node (lf 1040447) (lf 8265060165114212745244) (lf 1040447) (lf 1040447)) (node (lf 15101304989) (lf 747687708499165220) (lf 15101304989) (lf 15101304989)) (node (lf 1711431637323710524) (lf 1062930883168043028) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 90165322645540) (lf 10134610055)) (node (lf 59926672416805) (lf 1008911876090232867) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 7527172397661583638574) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 108862053744710) (lf 7047274535) (lf 7047274535))) (node (node (lf 9530605704) (lf 3342681) (lf 9445615762534310641702) (lf 9530605704)) (node (lf 16308953267) (lf 7084324427007554584600) (lf 16308953267) (lf 16308953267)) (node (lf 122059348295822) (lf 8855401025763917086774) (lf 122059348295822) (lf 122059348295822)) (node (lf 69826572574767) (lf 882780298319101960) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870385950048390) (lf 810737553325326360) (lf 1153052355081388080) (lf 963870385950048390)) (node (lf 516147) (lf 7527046286976412385308) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 882790748243132424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662549) (lf 9445795892225754628108) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351717) (lf 954857684640227372) (lf 129749620555856) (lf 1351717)) (node (lf 140750441922748) (lf 7379481350381815316524) (lf 140750441922748) (lf 140750441922748)) (node (lf 17114587351) (lf 1153011674963247140) (lf 17114587351) (lf 17114587351)) (node (lf 8658083937) (lf 738672805482364950) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 1153003976569258006) (lf 1138821)) (node (lf 100617059360903) (lf 1080959579020197934) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 7896071249239915102252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 16844783664) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3350935) (lf 9002902910864219226148) (lf 2885787659)) (node (lf 1062952877763625100) (lf 1008918473160097859) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 9372026949020989390894) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 138004547862616) (lf 16175145191) (lf 16175145191))) (node (node (lf 83417800140907063963435012) (lf 3178861) (lf 9445831935316424818726) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 7822230218754297856024) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 8855401031261475225664) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 8707745983091911983112) (lf 17114718383) (lf 17114718383))) (node (node (lf 48932092846089) (lf 774708756574732316) (lf 127550328864824) (lf 48932092846089)) (node (lf 1548349) (lf 7822230220953321111580) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 137998104920076) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 882783598196326414) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 1071939182068957206) (lf 4630585349)) (node (lf 7046750217) (lf 1144013272338382900) (lf 7046750217) (lf 7046750217)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 135250333057072) (lf 1990851) (lf 1990851))) (node (node (lf 13758472331) (lf 3342663) (lf 9003074047650059616292) (lf 13758472331)) (node (lf 131404458746023) (lf 1080981569252753494) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 8265060178308352278580) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 666607515399782408) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670533) (lf 3211639) (lf 1098986069003108400) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 8265006119719660945432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 9372026963314640552008) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926083956785) (lf 1152996279988191240) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 846763051944411276) (lf 918841536836894748) (lf 8707755023276515573828) (lf 846763051944411276)) (node (lf 12684992669) (lf 7896071240443822080028) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 1130531059349127182) (lf 6510321749) (lf 6510321749)) (node (lf 17181884660) (lf 738671708655091732) (lf 17181884660) (lf 17181884660)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 882795691481890852) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 900825483422752832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 7379517380278345973806) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 1130512371275055172) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154239499) (lf 3391829) (lf 882796790993584166) (lf 3154239499)) (node (lf 62126769446957) (lf 6715317487938654404632) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097464516) (lf 8855301946572114755638) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823917) (lf 747672308155727880) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 130849266401328) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 9371900836136794882072) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 9372026971011221946454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 76971719917580) (lf 16577896691) (lf 16577896691))) (node (node (lf 6510092317) (lf 810742501865848876) (lf 9445831951809099235396) (lf 6510092317)) (node (lf 12819292335) (lf 8265096193911231774748) (lf 12819292335) (lf 12819292335)) (node (lf 1008927826794610844) (lf 137999715598372) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 14093889002893308837950) (lf 1153002877057695764) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 1071946878650089508) (lf 13355901063)) (node (lf 90673421238059478307651620) (lf 1080969474624847936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333810761) (lf 8855337970971087274030) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 1130534361642156102) (lf 7986798663) (lf 7986798663))) (node (node (lf 1147016) (lf 3473755) (lf 91265371340838) (lf 1147016)) (node (lf 31339638579237) (lf 8264916047727113371672) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 7527172407557188288576) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503584177088541540398) (lf 1044909887320358920) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 48929945346069) (lf 864774695634100248) (lf 1044942872669356088) (lf 48929945346069)) (node (lf 1564861) (lf 8855211860285916020764) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 137997836746760) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 738668407435853838) (lf 16443547829) (lf 16443547829))) (node (node (lf 29140078338053) (lf 1008913530458210348) (lf 1071984262045827152) (lf 29140078338053)) (node (lf 17181450428) (lf 8264925065921484406828) (lf 17181450428) (lf 17181450428)) (node (lf 6510338129) (lf 91269867438118) (lf 6510338129) (lf 6510338129)) (node (lf 8657969249) (lf 738672807629848598) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1071939182068695062) (lf 1204359)) (node (lf 1035923583015338118) (lf 864790095440904244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 7527172396562072010796) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 10402529328) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3547567) (lf 1071946878650286116) (lf 9597722763)) (node (lf 26941189316623) (lf 1080976073842098252) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679563) (lf 7379562419573154644020) (lf 1679563) (lf 1679563)) (node (lf 132506789388489) (lf 140747891277912) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516071190675) (lf 3342701) (lf 5906038832) (lf 99516071190675)) (node (lf 1098981675319574676) (lf 9371756720948718764056) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48933972369477) (lf 9372026958916594040896) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946257) (lf 891787498916200456) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268885140) (lf 810737553593761820) (lf 140746079010872) (lf 10268885140)) (node (lf 532541) (lf 9371756723147742019612) (lf 532541) (lf 532541)) (node (lf 1810587) (lf 1130512367516958732) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 1044913185855504398) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 747687701318516772) (lf 4630683653)) (node (lf 3825508361) (lf 900819991971561526) (lf 3825508361) (lf 3825508361)) (node (lf 12027736542807803314182) (lf 9371954890327439704108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315726437) (lf 138001863180344) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537246853) (lf 3293515) (lf 9445831934216913190948) (lf 10537246853)) (node (lf 1071952929991475342) (lf 1080987063388209219) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947140) (lf 9371900851529957670964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712141) (lf 675614716265152520) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7822122132367603810436) (lf 3342711) (lf 1044943972181000240) (lf 7822122132367603810436)) (node (lf 93696104730989123407757334) (lf 7822320290746845429784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 8855401037858544992332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111225898279994892218925104) (lf 9076861008551869251592) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 8117414155484147122316) (lf 963856087936163868) (lf 1062957271447371844) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 7527172387765978988572) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 747682760227078164) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 747678905225494548) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617368583) (lf 3211553) (lf 1044925280483147812) (lf 2617368583)) (node (lf 11745452171) (lf 918839882200670272) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 8855256906177794457646) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 138001863344196) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171595) (lf 3424599) (lf 1062940778772758566) (lf 1171595)) (node (lf 3557187603) (lf 7822122132363240767512) (lf 3557187603) (lf 3557187603)) (node (lf 8707854107422429315212) (lf 8855337975369133785142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152620) (lf 747672310303211528) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118207768879239) (lf 3506559) (lf 1071984262045827120) (lf 118207768879239)) (node (lf 3825655833) (lf 8855446045267516456984) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 738675560167014408) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 1152998479011184652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 864785690750451747) (lf 1153030364848586822) (lf 303139)) (node (lf 1581121) (lf 8855401011470265925660) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 90170356072484) (lf 794719) (lf 794719)) (node (lf 141304358887615) (lf 9445624759837960749076) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4899151881) (lf 3359031) (lf 7305793448880598712356) (lf 4899151881)) (node (lf 90673421238059478307602444) (lf 918844288233209928) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527527676485877768) (lf 8265060175009817395246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 16845045840) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3408225) (lf 1153012772662542374) (lf 10134659219)) (node (lf 64324987412517) (lf 6715398552731947221016) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 8855337980866691924032) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 882780298319167496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31337759301641) (lf 900809545872900120) (lf 108857020432440) (lf 31337759301641)) (node (lf 2056381) (lf 7084333436405832597532) (lf 2056381) (lf 2056381)) (node (lf 53332287332377) (lf 1130531058946473992) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023543) (lf 738668409583337486) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 1144008874291871788) (lf 1153051255569743952) (lf 125906229502117)) (node (lf 680003) (lf 7379508371979579588652) (lf 680003) (lf 680003)) (node (lf 8657838169) (lf 1130512369261789222) (lf 8657838169) (lf 8657838169)) (node (lf 17249067249) (lf 747680004737122326) (lf 17249067249) (lf 17249067249)))))) (node (node (node (node (node (lf 548869) (lf 141304358772929) (lf 82467130572822) (lf 548869)) (node (lf 1026919682161262724) (lf 864786790463569966) (lf 1153051255569743960) (lf 1026919682161262724)) (node (lf 1613893) (lf 9371756731943835041836) (lf 1613893) (lf 1613893)) (node (lf 140752589668572) (lf 1130531060959739942) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268778629) (lf 3277113) (lf 9002893903664964468772) (lf 10268778629)) (node (lf 130303739076749) (lf 1008916280780783688) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 8855392014166615818286) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 138004682096720) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3195235) (lf 1153012772662607910) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 7895990173451506008088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473473078755400) (lf 8855355995265201438784) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194287) (lf 1062924286098341896) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893717) (lf 963853888912908312) (lf 1153030364848504888) (lf 5972893717)) (node (lf 1466539) (lf 8264925057125391384604) (lf 1466539) (lf 1466539)) (node (lf 12691792317210438467608) (lf 1130481581190922252) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13798732086116386390102) (lf 747675609374965774) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597579) (lf 3482023) (lf 8707745990788493377558) (lf 1597579)) (node (lf 2617548809) (lf 954862087988478004) (lf 2617548809) (lf 2617548809)) (node (lf 117111747289221) (lf 7896125292435443646508) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 138004279394352) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888523) (lf 3293509) (lf 1062939679261392932) (lf 24740957888523)) (node (lf 61026049777679) (lf 1008922877850550356) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1130537662458789992) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657349) (lf 3375473) (lf 135247849521200) (lf 86321931657349)) (node (lf 31339772796967) (lf 8264961083723387158552) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 8265096218100487585864) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202545) (lf 74772696924168) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1269907) (lf 864776894858919964) (lf 1108015258624950328) (lf 1269907)) (node (lf 499757) (lf 7896026204447548293148) (lf 499757) (lf 499757)) (node (lf 1728715) (lf 1130531059214909452) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 9445795893325266255886) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 747687704002871332) (lf 13221568645)) (node (lf 7046832137) (lf 1008906383028650038) (lf 7046832137) (lf 7046832137)) (node (lf 13490512007) (lf 7527082325669036064814) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 138004279394360) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734477) (lf 3178833) (lf 91265371078694) (lf 13758734477)) (node (lf 35737416622125) (lf 1144037463741677664) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114897932) (lf 9371954894725486215220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 738665109437841416) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 3391869) (lf 5906235440) (lf 1237015)) (node (lf 855784546461073558) (lf 7822338305145354944536) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 65426915254355) (lf 8265105231896812109908) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153054011731837160) (lf 738667310608580620) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 532509) (lf 1080949679992365084) (lf 1107993268392230980) (lf 532509)) (node (lf 8523341879) (lf 9371846795140289593372) (lf 8523341879) (lf 8523341879)) (node (lf 761885) (lf 1062934734143586324) (lf 761885) (lf 761885)) (node (lf 1711438234930479164) (lf 81369229557780) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 1153011673150652452) (lf 10134560903)) (node (lf 24741897609229) (lf 963875884313002048) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 8265006131814288850990) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1071964473856475204) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222791) (lf 3227993) (lf 882796792335859750) (lf 11745222791)) (node (lf 12148170899) (lf 6420241640352802766872) (lf 12148170899) (lf 12148170899)) (node (lf 14966907023) (lf 8265096208204882935862) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 9076545756577952743432) (lf 1957999) (lf 1957999))) (node (node (lf 963853893275631750) (lf 878287699444989976) (lf 1099008059235991600) (lf 963853893275631750)) (node (lf 11511056563710617616408) (lf 6715389547731715719196) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1108007568553951382) (lf 137997836484616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 1062926485121794060) (lf 7852564533) (lf 7852564533))) (node (node (lf 1368227) (lf 918828892922937388) (lf 9445795924111591833670) (lf 1368227)) (node (lf 8657575985) (lf 6641611587432091074604) (lf 8657575985) (lf 8657575985)) (node (lf 1843423) (lf 1130533259848810532) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 9003074038853966594068) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548883) (lf 141303419248833) (lf 1062931982679670806) (lf 548883)) (node (lf 30239724199943) (lf 1008901984982138926) (lf 9076861061328427384936) (lf 30239724199943)) (node (lf 46734412128261) (lf 7379562415175108132908) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 1130534359494672422) (lf 843877) (lf 843877))) (node (node (lf 900803497552822404) (lf 3473723) (lf 891802892078989348) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 954875276826345539) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044945627757707400) (lf 9371909855430677545006) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 140754333728848) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3211625) (lf 9003074048749571244070) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 7084360455804573614104) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 8855392024062220468288) (lf 16309199059) (lf 16309199059)) (node (lf 17114718439) (lf 882780299124572168) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410057) (lf 1080953530968047640) (lf 130849266335800) (lf 3825410057)) (node (lf 2056363) (lf 7084360458003596869660) (lf 2056363) (lf 2056363)) (node (lf 778315) (lf 747682759690207244) (lf 778315) (lf 778315)) (node (lf 17114783987) (lf 78071231610894) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 3211529) (lf 1062931982679932950) (lf 1089541)) (node (lf 7046832167) (lf 1008913530995081268) (lf 7046832167) (lf 7046832167)) (node (lf 8412634141899923931268) (lf 8265096202707324796972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 138004682096688) (lf 1990891) (lf 1990891))) (node (node (lf 9887797112474035109892) (lf 3227975) (lf 8707908128071660404772) (lf 9887797112474035109892)) (node (lf 91277957943850287122169870) (lf 1008923975214694486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 8855337974269622157364) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 7231763262812585050120) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 3277173) (lf 107758045659184) (lf 117108257235077)) (node (lf 65424767508503) (lf 7527136356769936703512) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 8855401035659521736776) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084186161) (lf 1044909887320686600) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10478164998020038557708) (lf 900827138327379996) (lf 891820483728162884) (lf 10478164998020038557708)) (node (lf 12953559197) (lf 7379562406379015110684) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 1130537656284774412) (lf 1663131) (lf 1663131)) (node (lf 17248985321) (lf 738671706507608084) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 9076545771971115532324) (lf 11074183301)) (node (lf 3020251147) (lf 1144014371850010678) (lf 3020251147) (lf 3020251147)) (node (lf 127008023044231) (lf 8855247898978539700270) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 140747891277880) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 3293521) (lf 1098969576328527910) (lf 112711552966797)) (node (lf 62126769446959) (lf 6346382606463792283672) (lf 62126769446959) (lf 62126769446959)) (node (lf 121509793800333) (lf 7822284278442500816950) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 8707601867903835865096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838659603) (lf 3506557) (lf 140746078945328) (lf 5838659603)) (node (lf 1107989974220062870) (lf 9371864807339775852568) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426915254295) (lf 9372026969911710318676) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663525096) (lf 76969572433932) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 794689) (lf 1144003926019784732) (lf 9445777908613570691140) (lf 794689)) (node (lf 12953575607) (lf 8855355975473992138780) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 90170355744804) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 882786895388934164) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 90165859516452) (lf 11208351879)) (node (lf 59926672416781) (lf 1008911880586788928) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745221) (lf 7822320302841473335342) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 138001997561926) (lf 7986864231) (lf 7986864231))) (node (node (lf 9530605704) (lf 3359067) (lf 891803991053746214) (lf 9530605704)) (node (lf 16308920467) (lf 7379472332187444281368) (lf 16308920467) (lf 16308920467)) (node (lf 130855441318030) (lf 8855446061760190873654) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826438324271) (lf 891787497708060680) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 810731500307120152) (lf 891820483057057848) (lf 1253401)) (node (lf 516139) (lf 7822194192156302082076) (lf 516139) (lf 516139)) (node (lf 53332287348821) (lf 1130511267736879112) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662517) (lf 6051198666989325418510) (lf 16443662517) (lf 16443662517))) (node (node (lf 3557138469) (lf 963864884029186092) (lf 130849266401360) (lf 3557138469)) (node (lf 140750441922748) (lf 7527055302971760164908) (lf 140750441922748) (lf 140750441922748)) (node (lf 2089183) (lf 1153059504323035172) (lf 2089183) (lf 2089183)) (node (lf 8658083905) (lf 738672806019235862) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 82468741251094) (lf 1204357)) (node (lf 127005875364007) (lf 1144009973803499566) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 107762541953072) (lf 843843) (lf 843843))) (node (node (lf 5033271307) (lf 3375425) (lf 9445624768634053771300) (lf 5033271307)) (node (lf 1433647) (lf 1008918479804039244) (lf 1433647) (lf 1433647)) (node (lf 7181279307) (lf 7822239241346715402292) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404873) (lf 138004682096728) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83418980732527781374738436) (lf 3195245) (lf 107756703383600) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 7896017195049270280216) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 9371909865326282195008) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 9002893888271801679880) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84122774184073) (lf 774704902311346204) (lf 129749620555832) (lf 84122774184073)) (node (lf 4362575925) (lf 7896017197248293535772) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 882790748511567884) (lf 1810643) (lf 1810643)) (node (lf 17114783959) (lf 8560172033800502018062) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 1153003976569585686) (lf 2483134469)) (node (lf 3825606693) (lf 1144013269854871604) (lf 3825606693) (lf 3825606693)) (node (lf 56630687899719) (lf 8855401020266358947884) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990819) (lf 140747891277872) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3424585) (lf 9076861023945032040484) (lf 95118293049483)) (node (lf 131403384938639) (lf 1144031961552699459) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 8855355988668131672116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 666607517547266056) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 3252619) (lf 1153029265336860720) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 8855301930079440338968) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 8265096220299510841420) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991999184944) (lf 9076842994153359736840) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 990878240020267148) (lf 954852741669879836) (lf 9445624786226239815748) (lf 990878240020267148)) (node (lf 864795044384964764) (lf 8265006121918684200988) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510321741) (lf 1062934733740933134) (lf 6510321741) (lf 6510321741)) (node (lf 16510779624) (lf 8560027921910960783380) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1543577607) (lf 3440927) (lf 891802890870849572) (lf 1543577607)) (node (lf 11745468587) (lf 900827140743299136) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 7527091332868290822190) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 107762542051396) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154239495) (lf 3424597) (lf 91264834273318) (lf 3154239495)) (node (lf 7583834161) (lf 7084252369413516525592) (lf 7583834161) (lf 7583834161)) (node (lf 990904631520952460) (lf 9371810780636921724982) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057627309) (lf 747672308692598792) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615582834835) (lf 3408255) (lf 135247849783344) (lf 100615582834835)) (node (lf 31339772813337) (lf 8265105198911463276568) (lf 31339772813337) (lf 31339772813337)) (node (lf 103366625961301253300994070) (lf 9372026976508780085344) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 882782497342423052) (lf 16443662515) (lf 16443662515))) (node (node (lf 6510092313) (lf 810742495423397932) (lf 108857557385286) (lf 6510092313)) (node (lf 17114325175) (lf 8855392004271011168284) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911)) (node (lf 14093889002892771967038) (lf 882786896194338836) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 1098968476816965668) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 1080969471201927232) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933703852041) (lf 9371846805035894243374) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3490139) (lf 1044926379995037734) (lf 1204243)) (node (lf 31339638579221) (lf 8855211858086892765208) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 7822320312737077985344) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 1062924286098276360) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677910025) (lf 864780748853870616) (lf 1062957271447273528) (lf 1677910025)) (node (lf 1548467) (lf 9371720694350722990108) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 85221278679048) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443416757) (lf 738668407972724750) (lf 16443416757) (lf 16443416757))) (node (node (lf 55528894341157) (lf 1080958479508570156) (lf 1153049056546455632) (lf 55528894341157)) (node (lf 565315) (lf 8855220876281263800364) (lf 565315) (lf 565315)) (node (lf 6510321745) (lf 137999849816102) (lf 6510321745) (lf 6510321745)) (node (lf 8657969217) (lf 738672808166719510) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1153003976569323542) (lf 1335431)) (node (lf 1035927981061849222) (lf 864790088998453300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 8265042159511796252716) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 16844980272) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3178821) (lf 1098968476817162276) (lf 11476770955)) (node (lf 61026184060967) (lf 1144026463994478659) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 140754333728856) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235091) (lf 3244399) (lf 127550328602672) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 7084369463003828371480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 46734814781461) (lf 7822338331533634011208) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946225) (lf 8560181037701221892104) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84122707067016) (lf 810733699330375708) (lf 1062977062656868408) (lf 84122707067016)) (node (lf 4094074925) (lf 7084369465202851627036) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 85221547048972) (lf 1827027) (lf 1827027)) (node (lf 16577650871) (lf 1062927584633421838) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630814725) (lf 3391763) (lf 747687701855387684) (lf 4630814725)) (node (lf 7046897701) (lf 918834390481076278) (lf 7046897701) (lf 7046897701)) (node (lf 98531217821732469624815622) (lf 9372026947921477763116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 138001997414456) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988677) (lf 3375437) (lf 91263223595046) (lf 11610988677)) (node (lf 1071961176664260750) (lf 1080987068958376032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 8265105214304626065460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742765) (lf 675614716802023432) (lf 7315742765) (lf 7315742765))) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 1062958370958917680) (lf 7822230220957885309074)) (node (lf 93696104730988573316399126) (lf 7896107267041817853976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098995421161226388) (lf 9371909871923351961676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192107241) (lf 9445795890026731372552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 188431) (lf 1008892084880695324) (lf 1153029265336959044) (lf 188431)) (node (lf 532543) (lf 7822320292945868685340) (lf 532543) (lf 532543)) (node (lf 761941) (lf 85222083657748) (lf 761941) (lf 761941)) (node (lf 2056435) (lf 747678905762365460) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 1062939679261065252) (lf 4764852231)) (node (lf 15772016811) (lf 918841539252813888) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 7379562416274619760686) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1044942876092203076) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3473751) (lf 1107976775717552166) (lf 11745222791)) (node (lf 7717953587) (lf 7895909108658213191704) (lf 7717953587) (lf 7717953587)) (node (lf 1062970472097415308) (lf 9371846809433940754486) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 747672310840082440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782161559) (lf 3539327) (lf 1099005860212703280) (lf 118209782161559)) (node (lf 4362543157) (lf 9371954879332323426328) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 1130493675550572552) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 882782498684698636) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 864785697394393132) (lf 1044943972181147718) (lf 319523)) (node (lf 4362575929) (lf 9371909845535072895004) (lf 4362575929) (lf 4362575929)) (node (lf 8523604055) (lf 137999715860516) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 81369766690836) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205143286557491204) (lf 3408183) (lf 882795692287361060) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 954873085252239432) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485861384) (lf 8855355985369596788782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 127553751547984) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3473761) (lf 1044926379995103270) (lf 12013707411)) (node (lf 31339638464533) (lf 7084333434206809341976) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513262256791060552) (lf 9371846814931498893376) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175194343) (lf 891787497708126216) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945346057) (lf 900803493190197272) (lf 108857557303352) (lf 48929945346057)) (node (lf 1564851) (lf 7379481341585722294300) (lf 1564851) (lf 1564851)) (node (lf 48933972287513) (lf 1062934733338279944) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975260759) (lf 738668410120208398) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229436549) (lf 1144008871808360492) (lf 1153055653616320592) (lf 125906229436549)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 8657838161) (lf 91269867634726) (lf 8657838161) (lf 8657838161)) (node (lf 17249067233) (lf 747680005273993238) (lf 17249067233) (lf 17249067233)))))))
set_option maxRecDepth 524288 in
private def p38383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffc32a842f0862047c016825d016a036c939536b87fe10c29b4c43d01b220f445753678ba206da9b2c5a70b42158a9b1c37905714d862d38562a6ab0ffc0269354a6bf334c3fb8ceea6bb1274278535b9142148c4a188e50b114d6635386caa6af18ac316802ca6ab134421753538bfa161a9a8c78f0c714d3e24086a2914f079c10f481f903e229a9a6d06d2697090c82c534984be0e4a3c6c4e901e51e260d881428c2b1e3430a8788a68f00d449e4f7d837e3df29a2c3f90cea152c21f5343a4ca22b29a0c5a109a94b563178716927b0fdc3258521082d15ae200848325a915a62b4859f0ad5016e03b868b0802120c02384510bd6016c0cb85670a1a10c432a87b680b701dc34584830802114484f81e71f66016c0af88e080b717ac2a2804702de42847fa906d00b6426c32a8431108f14342b3405b8cd203e43a8832f0f1624f444a884702aa016c0718f7ca67f148c20b490587fe241299ec54d167d4cee033808e869f1a1c0358450869b0d341bf834e907b24dc41e5339802e004c0b253378026059a422c92310890c8e3cb879902d10c7e1918377063d4cd62f584430ac54cce2e493318bca1812470c07711c124d609585d10a79241e2f386088f0f186c3c38907128624d2935c5ef0e061f7a0b5c3d924d505a60b5801d02d14a5e3cc9296a65f07940258200a65b0d8c1aa835f163d4cae24e84eca65303f409d53279012182a91cc5c90c091b9601180b924711b86372861f0dc14c964a6886d925a21b2991c66304114c8629985b0a63f1abc38b531d87aa0d1a98dc0fd02cd4c6630e861f0e2d4c5e406860aa62b196c26886e4a627494401653118b4613b2918d231055d4c3e32d92569f3f03f40a04f9d9f123e7c3968f9ca61b17ac2d8530ba296453438d9148a6130b6c969c37325a6251297dc12325f508863448220a60f172c95b530587a2131a306c5950c194c0e2f386050c1b1664275460b8c1a1654305530192be224e1b9889d11254bfe19c92fd92b2220649f8880a5f7174490a52f9834a06ea3eec7dd25ef0f4438b52f58a1e1d72979c1e904b200b2978c3d107d54bbe07080f2a5db19dc21ec3f908794bae1fc8063087d24be491892ea5d30b941c952e783ce1a1431c52e58bce13b2971c68500d20872467c8f9119d4b8696388c6a5bf22ac4a0882ca5bb11e422f8d709b97393417f8dcaa5b7019427652d98a524b5e4a588d7927e235a96ac04708611d6631c87bf0eb216c2969c95511114b460ee885f03f14b3e1de83e8a59b0e743e352cb8b721f1220ac3f708294b261fc8438a58f250445552c58b3a16bc26b4fa9975e072c56c4177830605dc0c78fa8a587019403584eca58301bc95e52bf87461f1a95ec07709d94aee1fb864108d6105295cc1870a462d4295bc5e70c094ad607e813ca567173c20d84d6a5631ef42f687a50fc54abe1e987bd0f1e20043f152ad874e1b243e544c784ae0afa260c4c10b1a131a955c5b50af61802912c5c30d824892954c3d30fc94a9e9538d1b0fd63462953c7f70fde355a1facb5d0fee2cd20a2c4a30f8217bc38487e507021ae209fc13f002e05121f9c3f506ea0fca40bc05108592056008881710294a963de878f0fc6167c3ae52a3a43a23ea950c3d90fcd4a7e32a842aa53b195c351529b83ce087294cc1e70d16087294bc3d70fc14a561a5856705ca14340a1529383ce19fc10e529185da0e4a947c5cf09b54a363bb87b6a5170b941a448e980a2050240dc81b11d216123f3c7bd0fcd221e49188868433079c10c528987fe0794029802ca50f14342d852858cb6133421949318b9e16c2420c9431081207e40f8930a507198c029842ea50323e4453486181fe0e4a410c82110c149fe47681171042210a051c1a9014549f649188e88eaf127426b4313862619843ab877aa4f71a2410f527983ce088293bc0fd02c9213e2e6884ea4eb0ed40dc52738942028a938c135024600b2937c11f025e00b20dcc5d1037149b62e7853aa4c70694931526b8f7a17bc38a87e4a4d3079c3458220a4cf0ebc1f84837926e20da930c1a524c1246649b8918a4cb250c45048e18d16087a46cc95511b121ae4a4886a91bb240c4704825904a2372931c5d324c30ebc0dd485f914e23e442f525f875a493a92ec8a11286239290bc5d3242d1f863de87e0a4b722844a1890ea4b307bc82e52578d5e1b72493c9270e71254e43d893f1295251e12b82ba9047251c361882312521cf2493c95312aa249a495c139084e150a413c827125549161d29244a4ab48744a25253875a0faa928c1e903d60e4a927c257052148de1dd923690972524425524da47a0fa243cc94910f1492e20184050b6149262858558a447488c39e52478d8609e2922c5c724871b0c3e5524185ca48fe12b83b1072548f69108898a4770ecc0949214a47306ec0db83b3028148de16d8338a46b171c3e452338262068a482c65f0861218e4a088629137257c1f4882b9056226a409c813120a186a918d22d0fad48be0ad81a0a45b256c43ac92d10e921be4aa886ea45703f401652298a1a14f2913c2490e79489639c87cb244724a4910c949128d214e4aa8852a43f257442dc90310b548764aa8952a4370ddc1a4521987560faa90bc1a5019e213e1da81ba905320a442741b9834a04ac0dc5215834a06e2909c4a309d5) (ReplayFast.packedGroup 6 0x10fe1fc843e88830fe4220489d88de248a428c89d10a1223e481888e918b240c48048959206231241cc895107120ce44a8832911723e4445481d91f22072461c92d118522e649688b8916f24fc45b487b927e21ea446c949111920664a4881881f7252407d48c192922302356c9550d5922464aa889090fb255443e449b926e126a12ac93704a9232e49b88ca906b250c41a46ad92261ab230dc90d0c3523be485861a917b242430d459391e6164a45dc8f50b2522464778592911f23dc2c9488d91e2164a24dc8bb0935222e45e849a86e722441b94867911a0dca41fc88f06e52066445837284ab219c12a40fb907e03ea008c8190021207640e8010a69718bc36e533f834a4d9a1a7c401069d4c8e0f29322a5c7079c97152f58f7e4bd2935c7bd24d54bb603192ec902f0ffc40b533d87a2494a954c7bd25514a161ff9284a53f0ffc94f53218cfe4a72427c1a5109d04160d381048ebb1efc3ae426183d209823efc7bd0fbd1f8e3de87e28fcb1ef43f2421b83ce086a0dac1a5036906de0d281b6837b06940de420983ca0822103c1e5040d080e0f28202840b0794102442d87fe10b2219c3ff08651ae63e086b888a3100422842f183d60bc228cc4050a3108060f28200a46b0ea491a442f87fe10ba215c3ff085524e603989388deb17bc37a421f8d0e087a958c3d7256149a603b9268a5070ffc9414295870e0e041a4421d805a18ac10e428f851e0de414a52a18b3213c2459c1e7116549ee3838748a4e724f492e8588a4831c6c34950598b260dcc82c88f6a1471e7c2b350a185120e4a84fc7070e99248e01e8922a13b038c078509b8b2a42662cc84eca0ff196c9aa506d87aa490282cc9031121219644a886480b7016c8365045835a02ba7fac49d09b53ece35792129d9317b49504ddb80d2023a49cc1e7068a49ea02dc05b048a4162499c49d09d51b962e986e491ab252446a492387ee190499f48e187f2238229ac5352641105e1fb8416844301cc0f3834504412486072802c91c3153421f48438d5e1b6a37ac7152541185627385b0843f100403a856108a1016e836805b26e505ce2e7853c80b741b484d90450cfa10040b984531bb6079c03b84510a8a4264764821d043e0c943cf90a10c2a427c3a881bb1f660c7c0c683030dea011c02d808e8deb3ecc84f909920fe148429f8f7d162a24cc0af88951fea210c47041bb880201dc22885eb0086023c0cb81ba8c2b0a5c84d90450cfa05cc22987af0ca6428c35187190e0e427433787d10c2a1bd449c892312413b26836934b1d9142363cf88a0a08b41b48468ec9208a4162846d08d02e6119484c5045a4e601a482249179286245a939d08d213641b482c92730cfe4112939d05902e6426422b907f2136114c2328ec920da376c218904584564112279c49d0b6110c61ff8655008e10c421785cf03ce087410f808f0d4649cc279933d0f6a14f43a285a70a22136c05a802ca67b1ebc3b686390df61b343a544f3868a0672277c4ef0b4213ca7bec64b0a4e1daa4a0c08f002e059a41dc9411075247e49b891e967b09bc32384bb26b124ee2f486089167038c10e488992aa22241b94173916605ca475c3d3100a0fc2470c0f902ea148c01e8118916722cc0338ff500ca3df2459d06d1d9222cc039806f26dd22ce11890448dbf1944357873f0dbd22ae307843c88770fe421d46118252034221cc3f70c2105ce9a68ec9213610e433e8401090a11442a2906d02e615842ae9099214222ac0478047008641fc7d98523031a2cf42c293750a761ddc47587af0b922c4447c90a316820d5449d87ed0c2922ae33e8401090a11440b9906d02be4dcc450c1e711c105ce836867d0802121422885eb1fea22840478047008641fc7d9817326ea1eac84c85670a46143459e48a1880211442f58ddb033a010c9bb81bb8802079c10e88e107aa1e7c1a5856706ee0b9417585970a1a050c01680b103751e2e3cf834c8a87065c0474439a69a3b2484d908d20da4cf49a98699213210e48228193213222cc83688ab213241b43d690a30c160f942fe83f3166914fe29f85970a8510e6836819303ce087c1a290a10a9619d419283f908711846291803d0b0a2394475894311f2228449d84170c221e2a9a9d08d267a22cc836909926a6411404780431f6606349ba87ab115722ac85053798f2618e29a9d099211a079c33f821f011e0d140238043214241fc7d9854b0a46063459e8b3f0a1a14ec2ca8562916741b40b78197213222cc82288ab214202349a948ab8cee018c2a5832d11564d129a9cfb3213241b43d687ab2146182c84f831f0bfa0c0c65648b3a13205bc1fc81e70cfe087c1928345214219d42a58439887222ae45988ab11f2250449d88e30f164d4c3a8937aa67b41b499e9373a6e6411299ed379211a3fd499e90990a9a41b40c086990d42079c10f821d26da0f545ac905926ff0f841698b3324a62bca9bec3ad05154dee84f87af21454de6046933d9fea41b499e816f02e63ecc021808ea67b4cf49bbd04520da4dce1159058a67b3fd484681e70cfe087c9b9909926da4cf29bacfb320da427c18f830316214dce33f81e7043e42349b68ff521321534540867f03ce087c10e83d520da021c0ce936f01b6416401683e101fe33e41a593718f5a0fca9b7cf7d1fe94db63cf8568a4e7)) (q (ReplayFast.packedGroup 6 0x12142418f492106024c01c84b7107206b47db931b27293dce49584b727612556254889090cb2274307d25b0d25017602e8f7284272444465904280bb017402f805b257610c42298213207a183c8248487208e41042fd88650a0a231c963843b0a9a3fac033805f208e4c6c7d58b3f1155219602d90470bf610d439a90510f5a40fc82781930a9623dc5ab460f80be114c3358733087a22bc46585050bf6411a109c05b00ba4aec21884530c1e121c4aa805f0cee4bb445a8865053a084c115938ea08717ec2824ff1837e3fc24aad05b20aa17ec431805f00ce4c6c7d681871155183e218845300ba4bb445a88650cee017c95d8955053a084c3074955a0ba08cc829405da57610c4229805b00ba40f482190470bf6121403584832092410439985051192499444e8fab26364e42486d31b20fa423c02d93a11f6223dc9e592b880bb10c402e8485271101769bb937b00ba2552431c1bf1fd9183e117939480bb016c21884532576019c241931b0bf60174468829d045e420c7db81870a4600f42c488e511c6499443184170c1e084e486821291a3234482a53cf8b924ada468d05d11a23eb29e6c22f21494f2e84d93670a754ec69d885009edf4c6c7b753c98b12497420953c7a5da4b8427f48ab807a148c2c488e511c6499496388ab082d4f162e58602a7870f5c1c953c1a4fa22c29ccd3450a964e629ddc5fb00b518fe31f8692a74b18f43958692a707196c21948d18bf6061c9ad483989fe02bc41c88d0a4ff49fc2c4535ba6b6227295dc08d086134b696392ec967f2cfc7da81931f5d2cfe0c2818720dd10c621880691a5a4eea495c039257510c649593a527064e7c2188d2d1ef63dc47bb8179167e15347bf53878c96105a66cc14b029233629c1d383270d4efe82d854f20c94ef603493bb811e010407853b986ea0d429d7c0470caa10ba9d2c92b271e24ac0df93a4a75b01ac04753ab9eee09147ba4f739eee3dd41158f72a7031c1c94d4ff9875e4852696d3811a5a3dec4958f711efe153421893ae9a5b3fe49c0843112563fcc0df8d2ca7371eb48554d2d9fde3fb41f0805b1fee17ec47b8d2d19f64dc49cd4ff3837e3fca9d2cfeb04563fb27fcd381086205bc495805b1ff23dc47c093ad1efd4e6e7fb854b1ff53fe69cd892b08624e04034805b09de23dc342929b0e0e06fc7fb8ff91fda17ec3998d30a7374e04218816f1256016c9c18f711f023dcc7bf8f7b0cda018c2a693aaa73322c493e8586a7074e04218892b00b623dc9d28955837e25529bbd377214925564aa8ff8a70324ac9c15377845e416a4aac22f1fd910c602d892b2702016c21889551ef611747bf495580d623e4480938688634ddc078804100b6240c32a842f273613bc99586790b4a10c44aa539383ce1a14453802d05d604129bbc92b00b601ac47c9392926f24dc9bb5393837e4e4a9c1c06b11f224049c193879eee4e647c05383a71e4e541199390a7034e049c1939f270d4e069c081bf1fe611547f8538180d623e44809381277211ac9ca53b9a10608cc83453b78b9e14ec2d384d6a76b168430253b389fe4ec646588a2a75f016c2fd88f71a594eb67bd80610a9a19ac9d5c43f116249f49d4c5fb0b0d10c60348430a69b4d3483753a7837e3fda9d2cfeb2086411c2fd854d1a594e8e32d8ff4a74317ec84749058a6e24129cfc06b11f14e7633c84eea73741ac22e906ea73308cc7b953978942028a9cac1bf1ff14e4e7fb84751ff14e460df8feaa71f06fc7f7538d915610529c5c73f0d454e26821906b0456415a9c3cf7b08aa3de29a9d35320d54dee8489043045e415a495c92b002e019c0b3808712554dce9b9909108d641f2495c92b00ce016c9bd88f9011e05bc0cb88f720de41ac7d785fb08ba34b42a59079127240fc97688b124fa1eac2c4852520ed4e163418450a7073e042358f78a70341242359040a6f724ac02d937b12063ddc837907120d6414c02f85fb0cd61ccc21e92e10a094dee495806712024dda858c7330e5242c29bbd071207e08bc82952bb896e4aea9bac7bb0eaa1ee29b9c45f08aa420a9b7c65b085d4d9e2cf85a709d94d561ea8348a133426482d5353a0ae0914848534da14a491e122905a9247248c5a15237816200b259ec80f07e525263ff860a9207240c847845f214924ae033805b011e05bc0cb80f11292079c49c890109de23dc342929b114e0a5c3838157167a24ac91b8f7f211e416c855805f0cea10f4457883d01b2024401686230d46091485252378bf634b45438d31005a02cc60f82d320ae42662a59064967b426c1ff802d016a1294217842d09da197c2cf853c9293016c4a484ef11ee255459e85fb1a5a24dc33c9099207a410c1f0854b19f64dc4827509984563eb482b92ed115e22c4465927d0a0a1c64351865520aa148c2c4495592aa2cf6823822b20b5255622e90570456410a4a4c8f9126f24dc4a1c233048a40f249fd2b70bce4a8249bd05d04564122496c685253524ae495908f08aa4202495c46908ba41f2491cb2d1227202c1f9490d864a05a2485cb35038e2b82484c7af07e5240e23a845d21212406345845091f319f422848f7a56e179c84c41bb8d1606ea47ac3a7248d23ce38f8b3c83f3173c49541dd83ba07e2208c3f70821104e1fb841288330fdc20c48f186a648da109c1df0425) (q (ReplayFast.packedGroup 6 0xf349fe87d712b6209c39c933d059a2c029fec6e70dda4c14580488390ea220a491cb3d124540ee0a9903aa7ef253c9fac8c50c01248e38c83dd1245336691092ca967b05bc0e581c5039a4fd49fb8cd9167a2f0c061816f10160fc41c080f101ea0a2c03293b0a71b1b5c063829099b34ff490b8bc517864e342e58cd8a7fb4ff498b93fe99b31fac0b7880d27a64f7459f816919b22dfc1669014a60b038c98253ff97864ea406185950b3206d469887eb0bc60f340b783eb267a0e041e78c7305220a2c66d86ed009e19740a487d70db62574357885b0386034c075808f00d613d29fbcfa927ee173467d53fda71a34cc9fdc3d327f320041f853e780ea49da9c6d3e7178e030c9c64927924e1f5a9fbd3f527523ea29fac3ad076a3ea67d481c7038a2cb29f9c1c9038e33ea9f8d32504e94fbe43a82aaa7bf1e0c16d93dea7db254c18553eb870e0a329f4c38105194f9e1e9880707e14f9609b9214a7c7223c4ae53e191ae14a29efd3010fb14f761e883f0a7b70f4415f53d98f061f529ebc59f0a714f5616d8888a7a7179430353d1a15612f29e5c111035d4f2633f821aa763011404748dd91ba25729d5c895129d4ea606192f8a7430a2c9cfc25b0db54e6e31786daa72b013c1005391879a070c3ea81470efa0d2a9c7c65704054e362e69260a713080c100861d00264a6a9c3c5cd25f14dfe32b937b808a08129bcc485273d48ae0248143034a06cc2d842f180da48aa07fc0ff05e110e60378438a6ef149c9c3443180de10c23c4c0490f12050c9289236a6a722244348278a69f012c102530d911225143e352bb8cc2080a95cc655269d42ee33190ba8f1301243c4527f8cc6014c7f75247a53641b4453520f91b615528d3c04d085945a63318053086544461e79218a177014c9b550b780a22412859c4c32157230c45d46158caa3cf2271c4e30c2942863278414a133127c35c509185ca0d2a049c093054e036279ec481085d3aa68d38ea91e7a090c8b4508991ae164a83ec661040d41e617283d506953fce2ca85669d5345a47548ff3241d41a61d8924ea083031c26c4eab82b20412754cea91d56410485b8ff1222241a48b44ff1808a01a47f850758cae0812834c22b234d4166286930ca09f167c3025041a08245a2821c7770a7d410611b91a69ff7153422e843e9fe709148d34ff18cfe195c7f7c8a72536081c83682049fd7198c1034fbb875a0fac7dbc38105213ebe98087d290cb198c102481b8c82219202ec05d0a9a206c4584f83808a08027c0c5eb26b93dee0948f7987663dde2e9921489bf21fc19c44d989b2166426f48b38d1622ca7b8c6d70e913dbe3ab849d11c316542754439856e1a1493c4431856e24b202ec06111c1002e0058faf1ef610e47b88f7f0a9a10c402e92bb1eee06042778f7700d21a1494d8f75056a09147c086a126fe2d6221cd2bb00163ebc7bd805d08623dfc49c8f830cea01a4229854b27563e0433f8487114e3de47bb8325032610e47b74faf801610c424293ab1f013eae2a68fee9bbb0a043598fae967f0f3c1f64887807212dc39a486384f620e6436883e8e6b140446488c724ca4b1c9c645f78e661c8483045f585ca0c62282c68925350d9e12f863883830afc1c3825d005a041408bc59f0b4e13c204dc5a50b5e13b2005c8631072016c21a805d00d210c42298b3f0cfe41bc94d800b20b60f84277809b215a182c1f987350e0e346204dc05f0e861eb48558675087a22bc465850509fe1cc425390a701331944421400b80ba01a459f867f114e0c9494d83d5052e218c2188487210241bc6ef8ddd1072017c02d843508a617d42fb905b07c2023427782b31f5622b445788b1108220f444381bf01b23fdc0e681c10392000c005809b01320d0498d836707263ed41ca811705ee147c82c4fab8bfe42b402f843d0cea4e6a59fcb3f10c6429259fc863248e41ba455c5370865218e02e8069086220e421a805b10c6101c244867f2536229c0f384530bf606fc45589391fde064c04684ef11ee1c344c6869f26f122ae4558ffb00be4e640df81931fdd22ae02f8b3f20f2064c4558fbb1e93065c98d4b3f80be4e640b78193030e3eaa431c43100ba20e402d886300be114c2fd8b3f090e41a40c99399211224e47f84b3f80b617ec02f907103264e6485989392729218e41c805b086a017421884530d1e218c244490d886a13ba431c04707fe017c335843d115e232c43187332085218e335805f087a22bc46588630e42410a468c6270db5218e02f843d116249f4457883d00d2079c468929b052e0364048802d10c601a446888a71272055c98d8b3f21324ea2468c6850d1241d485d81930bf6152c2c34839886220e47a4890d11a11ade35b8faf813e0982486c24520dd22763a086e09073227402d85fb10723fcc44e805b086217ec41c92bb00ba42440348487121920e602d805d00d210c424284830d16420c450929b07aa4aec41c804120e2114c02d8193272a37846f183412636059c7db802301ee148c01e927f279206ac25384b501a242bc14090a0913b1a3c9a9805b11a21ccc02e80690862114c24192bb0bf614144649265048a41a444e8fab9f5e06fc98d8fee9e93423c24290a491a3416c02d843100ba01a42299057090a120c4688f492636218a7a4c8d1032e218a41cc06908a6) (ReplayFast.packedGroup 6 0x4f7458082c925f21b0c0628b3b09f60fbc1e98b450fe24ffa56cd31715b1527632e820295b3527456c81c9168152760e281cd1785503612682c5041a20fe1e28867107e220443a940ca937083415442fb85f606baa4cc9530611525e2e68906a92b172448354938b924f4aa48c80102d5523e261858f0c01523613a83710611522e1d79489820e06d2a43d47f0f955216373948381c60afaa40c80107e551fe1268945129a21bc436947d904e0aac13a82290e6d51ee41481aea8f303149315477849a0b2413c54758d92170c3e654738b864ab2a38c49d09a909961b88265061151be1cc835f03de1da41f4836d061151b616d946b8ed24fb2a34c7fd0e0a4a5aa33c70701c613c2a32c6e728a1518e46b852ca8c3051c2ac5457894a515a98ec2152639517e40e861aa8bb1b543678638a877021c07a543387821f52a04c35f259d4fe61af83e8977b0f3c1f54b3d87a60eb49fc492380ca023a427c3a30ed21f221efc8dd0ab10c3659e892307be2cb452b8bbd076a485c93a8cf519ee213c67d9409193a50cc9d480c30b3206d4093811b102e21e43b483a30bba16f40d0830d19f215bc285852d11a6235c448894b0f9a12bc2598f5e90f30ed406181b50236049c04092f319bd0c361d18a5714a6051c0ae815f005a4bcc66580a3078a0b6c06981c310aa21e4910830d0f9a07b435d8292909f2ef493a8cf7242e0ed452b8a530b9a213c90a8129193a517467c815d034201ac3b4936d19960d54a1d545d8ed20e8c67a85bd0bc2241c3f488090ffe1f2467e8cff128a0f3490e87d70faa1b9c376878318be332c12b80e707aa0854161545b8e061d2aa2cc7030fc92ef65d78bbd27e551562f1894919fd510e2e58604935f02fc4d7540784ae038c38a83d9057d2ef61d485c728722ef49dad32719f92ef65de87cb128a487430587ff19fe0f342f187d70dce1bb449f80e318bd2ef635d86c1276a33d21efc923038e501c7d493f307be2ef4a218b90a09f0d7c16b83e8977b4fcc99381c727e61d7c1df8bc5073a1fdc5de904f0f96514e4a2921d0c161ffc5e385e30fae1b9c3768b7f28a3038c49f504f8b6616fc5df8131209e14f25dec6bb0d822ef49dac5cb018e4ed2a20c6ed0fad0f7e0e3940728822e4449193f31f520efc1ef9327178a0b5c30587e9073a0fa444c92210f924ff62d992b6935f02cc01643df838e0f941ef89af0bc625245e349afa64e2f141d89451177e26ac4d79453256e04b408e85990b964ff44a2885328aa020401692f30166515e06e80a2a8ab26ac4d783bf0342051c0e180d328aa00b497980b3014551560ad83591741514e4d589af077e068c0ce8081010e051c1ac85bf17421f240ab815f128a00b49798bc110a602cc28581c31122034c24a80a2a8a304c41ac8ba10eee5136172831ca883071ca03892327e65134a20544f8b42136aa26c397038e501c49193f3077e0d7c9938bc50b7e0b5c3fb9424a897136c26b94498cb64daaa23c88f129d501e4918b3d2836501aa12d24d0f91501e90b83b5039e0efc0e39413280e2d0469092f9036a49d42d981070252049c08d88171a4e32b43b4944706be0e743e489511056252c43d8a8327da0c3c1f482db03da336ca1282cb18e5511e1f283e7222e3d3c25b911aa88b0fa491e87caa8871da4a20d3cf177d50fe9d584bca87b4bf43ea543b85b650cc2df93ed28731fa43055437826214f2a04c3b127e604a4a04484f8b9a213a401c8030c1550d636084bc909f213c90a8049016e046c0165433820e04445d783b528114fb61d193ed0f91215e4408856a863197c217542f8d0a086aa16c70507b20aec03782bea8370ed4a0d542ba43a1f5aa14c5e90c09509e2888104a84b095c1ea828b016600b4a10c21501be0ae2a0dc5cd27514fce9f98baf039e2f0aa09ca57039e2a1a491c3ad27f6248a66fc0c319bd503619a81bf0551337e0da94250521248ea06892319be4c5c6994cdf875a07242dc8bc70372030c69581b5020e04a40938cb107461da4a0987e90f92252c43d83eb07020f3c1458cdf03da0b6c1865413875a0fc41c082912823508c1455223a4461f12a06c923262e504c99e83ad07e60fac3f48381079e504462a8c73039216e45bf81b9242e030c6378c6d036a0a2c3608107025207b462282db07461da4a0687caa8230fcc3f485e3079a1bb43eb895712b6488443a941b03925044a1094270d76030c7dd5427a8360eb41f5838106fe0fcc3f492cb0ebe506406181b51f76509614581272847197410354218dda2ef427d86c1059a249aa08c3ad07d60f3c1f987e9242e504406385b91f761aec3e5836b041a507e16682aaa8370eb41f5837f07e61fa4a0d8d21242e031c5e18fbb0752171ca0ec6bb0f95506e2e186c10f961f141d483a30ebe2f0c656941982520c72a0bc3ad27b950562868564a8270fcc4919317075a1fa44058d3103920fac5e28381079e06e406182910516337469481b50d7607b40838129195e0b6c1d18769281a4afaa08ccdb03922e82a07c44b0c7150364a5887b0619502e1068336a813030c0da540781862f0aa02c597256d4ed69da84daa80704c418e5401820e0c729ffc6ed124d4e6e310939aa7fb1f1c3e486c10b7e347a491cb3d12462d0c1d693171682072456c9217167613ec36093fd27f62d129fec7f50bba)))) (q (q (ReplayFast.packedGroup 6 0x12843698891005a1dec28580810eaa33e4076815d00e215b27d3c6bb09b1070660783a70d9207023d8c661041115762c884a90a5514762f5844d09e9130e1ec82c18f2e17b43f141c199f616dc2ee8c0f27e6504c2ae81c119fa13ec3fa92ad276a25144a68891118612f4261851d014a3ab467b41c194a61ec4071870701e203cc27780b1017a0204016811b057a2404450815907aa070215ec2c107020af27b6c5eb02b2159a756c12b267d1ec63d88c5e94a304a40958eac8f6316dc3d892ad28ea4ff4528859906ea48540dc81291d5b33dc3b48c9c8f632534436824d058a1ec2528c7e90fda4ff467f85a128b11ec613c8275014a07bc64e87878766521a2aed3f3092a157467b812b267e02940dc837906ea174467d85b7094e303c3c38cfd0dc213ec3fa92ad129e253444a886d098251dc2038c5f0a76038c2cf94ca8f0f16dc9fe92ad129a21b4a648c5f0c87038c38382be8abb164424a8cfb0b6e177460793f32826157432193fd255a25144a5894d11ae21b43c38cf90ade4ed4294852b095a1d7c3b48107193a0ecc18f921503da165413d9467049a317a3c3d21d10a6294c2f5946718be0f243a98cff18aa1f54373877d09e213ac069807101ba070c0a385670a2a00b4093819c8ea71ff43cb926a8c87146c24b8cfb0b6e129c2ee8a5114aa303c67e86e109f61fd495693b5128a25342b7921d10da209c67c87b10f9e1e5ca668ea918be0f24164824d0e7a222413a86690ea6190c3c347b199f6177467f8811079a1f548e9877d08564a7c32f87b08abb146c24a8cfb0b6e129c2ee8c0f27e612a4258945519fa1b843fa92ad276a25144a6856f0a4648744368cf928ee17ac62f80e3299a33fc4088c551eda3fa47568fa70dce046c094922b037e13d42ae9038a99b1e5c37a54cba3fa13c438a8810a8ab12c425484950b6e4ff495693b5129a15bc4368cf90bd6519ca648c5ea7fb1fa43f68cff0bde1c0c93584eb09e21e543cb807108a14ed62db93f72559147e0dd830d27fa071c60792b70b66172c67a85c919ee1b2405585990b2a0e9430587e9276a25344a7886d118620a40d781070346021c216851f28aa532462f946719fa1b841699132a9930b14a56c24d04f15156254852323da3d9437087412959147e67a8c0f0d92131428f9455111d4ed60e39245276952f638294bca7fb0c340dd94a527f9531ea2387ca98db1e9463654c58efa1f8aa61c14701a6070aa60c12b0a7552fe3f48906a8a705740d053fd975e2dac1cc83bf264e2f1436187f728a64ff43e55453a64e514c5e254bd87b21f92a5dc5cd247552e606281b698eb034c49f487390fa21da0ddc30d10e606ec98b8c74a96b0f4415d4c75a96a0ebc63a54b587e6202ca5a4c7583720fcc1f58bbd0fd2202c40083b907a233746108d311a5234d463a85dd0b6a0e9c12682c528f2348c37092ad0d922514890921d11120ca43ea54b785b608341aa883ea96b34c40e48bc4a9631a2410d54af8a2a0412a56c0e909e1528e226932a95b3178c1e6878315b152160378218a8c7093410682aaa4b322842774cb1843e24041a44c77a8c6252a638c6ed18a931b60af834a98ab0f342f187d6983b21ec1844bed85a649620ddc873061a4c5c1f987e9100230740dd94af296252d41d383d125e20de462a895724422fb262ac5e3079a52143eb4bed8d861f2c92285b9178506ee38c83af28f21b849788c7318ee17741e681bb17d9311625280a283770ebc978947918da13ec2dc81b918de069436183a705a64ab44a2894d129e48744368827118a1f5439e86010efa15bc638918d047e311413e8c55014a057c9b681b5034206ec1a64c45847e0d5413e8c45014a521a60ec3f310021fa4a5683af037251e4a5b82c9049a307469994a31a4a16e41d392ad129a21b413c8275014a07bc0da8129196130761648c1d0b7216fc69354b7983e308c2dc82cd183952b61f98801295e52c416494aca96b31cc0e48b7ea90f04a40da4c1d8792178c3769487183e1fb460e94b38d82249e27d8926a90f1bb436183a7290d52b61d386ed079252b45e185c70d86521e3f59486a95b1bb41e494aca963307c0e48b6aa95f2f1c0e48d32a95b1fc42dc86c3290d52ae2ee87f10d8613eca3e54a987a2486296ac62925a9529e2e187caa94b173495b5353849a4d4aa51cc2328f21b14692547d85924ffa3adc75b01fd487e1d583ee95df4bf43ec4ad982a61f6490f81c290e70c344898ad910e61fa4406880115de34c40e68b4295df0ebc57781cd183e34cc16983a70d860f342f194a118e6093437687d712ae256c435887528f952861d792f096432224434827495df2bbc5a08b45074e16e436185dd079a1f2c4a2921d0fae1bb49788b0090e70c344898ad916420734a5083af10e60b1416983f107a231d2a50d497183d21ce59081cd15b2244c43994971a6121ce59081cd15b20ebc59f8913061a5284439890719b521ce1d792f90d8602941ae814910e64f744838c7290e70f14126820d10e60aac37386ed120e34cc954c5ef255121ce438887310d62204a3b8369066952860e683af167e174c2e68d210dc2336c36293dd06ba0524639820d293f406c86e8b3b80e60862590cad9075e2cfc489830d15de2d0c59083c5292e2d042ee949f0ba62cec37086c509f61fd48fe549f875e) (q (ReplayFast.packedGroup 6 0x347e22a81ba906f189c37146499c2e010c6df8d930b3a16ac291853b1c3a4b1425b84690112347a004d4130c92002470b8821808e35940298d58801319246c98e292826191c25d882104e2373c0228d651b12013c6df80451aca00bc20a88a3115220dc4198d8b00fe00248224d8b809e36fc02281831ac920862ce85af080e13743248d931c5212eca09837b071a0a44410804f1b7e101c2ce85ab1b1e38826c4c4711c4120862ce85af080e13743248d931c5212eca09837b071a0a444108d651ab3373c11e8e12904306945b68043035a36fa324c64906f60e3414894131042398c6ac8d7f008a010c6e394590b3a16bc26e8da91d0612dc6c44d598c92090c724482180a6011ca438de48c930dec1c68291282619246c580f51ab2011c6cf8821046e38ea6cfc59d0b5e011c26e8043008a09bc25d8d891b72370c3988c2b044636f434293809b1306947514d598b5e16746ac8047008a010c26e94591b3e36246cb859d0b5636846c7c53b0a4630926c5c07b01e935b63608c04923b1dbc18e491b92364a0420a4649871a0e0ca4186489043208402980471ab920866b680451bad19266d6864910423574a3b8247253619fc6f048218c9236b4a3b823904764a6c33f8d7a8c9336b43248d8b0476088c6d292931b1d19262ce85af2826011c26e837b071a0a446d68dc928b2011c38f86491bae12ec5f78c2b053e531c6e64649808e08ec11186490976397c9498df88c93088c32480430e3e1a9c01781a516da1b2c615891d1042021ca6381dd15e2042c6de4dc99bd208ec1118e0c9b5b504c1bd838d052216bc0d381a50b3a06a4944804f09ba52b47338dad1b9212ec1378ea3835a2db2706ce0d25263a8aa56c59d0b5e06a40d3928909ba504c022802f06f60e3414894ad1ab208b46c7929b0cfe091c6d254ad8e3e09bca5684bb0c8e23cc5f78c2b12360a7c9408415298e35842368dfea98f4a6c33f8748a95b35b41168df9253619fc1238e5ea90f08e46bf421d83ce0872a2cd48728b236a2a43c26b04de3792a09c37b071a0a442d7859d282638a46c994ad09b6373c138948709723872a56c37b071a0a44a37548d8b4a1004276546f834e06a4a465413a8260dec1c6829128de16bc2ce84db295a363c111822f1b1641d46d254ad834e06a413794871b3e12e49448dff0446016aa46c20503ca188c0165487834e06a44f389eb0059367e6cf84b9096a365a6cfcd9f0976395aa3bd477044608e46b054779b9a08b46ae4e059c0a08ec1178dcc9c0b37841118e04a8270dec1c6829128de069c0d48e09282600b40f29476a8270dec1c6829128de3824a09947784463792a37c5af034e16740d481e7005a0ffc31184dd28de36a4a3b82051bc951de1ff8e6304d627ac25b8e82a8df16742d783ff09ba51bc2ce85af07fe137413689eb28ee365c25a8d9ea8ef0ffc25d84b91cad51be31183ff28de09bc4f584bb040a375aa37c2051b1551661368d8aa827188c10246cd8d9a1b4c31c53f38cb6196429c50438f821ad42d841398272410a9c3c3170f61473e12e82be9f53197c85b936b06d7032c0de427d8b4e16842b3427784fa0dac13b4d27a3763ca422d91d899f3073c4c44cad88da11ac79c4c1fa37e3c6423c91ce981f038422684ee96831b8c3a44a51876602949c341c18fee531a0ddc1bb03823ea428f94a50619241616486ed22c9147e0e681cf16590c3667d81cb168107060dd830d0a3e4fcc0e083bf039e307c5288c0f19f232b448280bd0f623276168835f03de414a482cead1a4e16fc3af8399193a0d7c0f78d210ba606dc0838127120a0c3c26c887b0d76252c3e64cf98ebe0e641d981290f0e485405280c50b2a166469086c928ea2534436903928ce31ca607c75f183e0e6469882d5181e02940628d210d8a33e465683b302521fdca3a894d12a221b4415827d07d207b418c82e506b2336a67ccc1f1a6234843af86c505aa0e64a3a894d10da07bc13e4c0f983e34c416a875f07323ab469387f70d861f1c4a5895110f620ac3c3946f195929460e081cf183e4fcca098a51181e33e469887f707320b543618ead1a4e16fc3e589511056252c43d946ea8ab1e641eb93fd8bde1f8a607cc1f1a62031469086c5014a0b541cc85c30fee1f2c4a6886d04fa07b454181ef19592a0e094831e94a3073c60f839914a202940628d2115061b24a3a894d10da40e46398c0f255b16542cc9466981f073c0628d21181e073c05280c51a422a0c364839928ea2534436903918e60dd4915c3790c8540e61cc82c72959303e0dc9215181e349a541c1cf018a348405e80b115061b2481c8d27037204ac2e883b3195a14f429f8511250641fc217802d0d3602040cd807303de3b3c8578235209540e60e78a830ed232b41d98129063a0b9c01680810345294660f8a51193a348267cc787195932763648ead1a4e0e641688c0f036a0ecc656876906be07bca3a894b129a21ec436948c981f0e640838129195a1da41af81ef28ea254e4a9830e94a33ab46938c1f0ba606dc0938129040232b41af81ef0ed241da0e0d3f32826303c67d83a7038233d42e980c5036e3ab4093811b025232745288cf9040207bc02d85fb21513e9ea24875699f316e42ee89051f4e1f344a28cf909b2196436e862f0ef533e667b8a5309ae136424a85a70b42) (ReplayFast.packedGroup 6 0x3a0e2f18e829cd30f1c73452c18bce4f12712c5ef1c494afe2e58ff4a14300fc850484f8b7e213a95cc67d25714af62389346807b00f49bb4f4980ce3d2294cc3a728e94a061da93a8a4b717449f25249a49a4afa920c3af037122ae32f88aa9bd310046f4486580a62192822c487275d240603b89009f53014c9914f7da50641fc1454f3d826a06f2751c2e5026e0c72741c3cd0fa939a62ef93d89ccf1e4c3ce86cc9cc717a41eb87e29cbf10ac2e98fa89caf4e8c26b4e5381861e1a724c0c51d5939063cc834a9b43368c6d085b08fa748743e98331111138ee1d981b89c6b15bc9244e318b2a167c716c777286d38a61d893eb0635389638787950fbd38863cb87b49c3b1e5c3ef4e1780a214d4a244e0d8ba64be2702c7090c7137fe1ec87050fc113263ca9350867b132426685b086770cf41b6833a9beb14941828118915701444554df18c7a49026ebd3790bd6121432a856b275e173c28684f29ba700fc32784169b9b19542408f3d00ee4dac47c8dc78b9e127482c4db780d21a2493f4d9b838e34126c5cd8b1cda39a42348e529b17362c72d845d1cad362e22b84551cf535a606386da9acb03a42764d5d8ca236da6adc1c915ad16ae00485a58b5616bc2d28d5d0c9200bc6ad92c11aca366c6f84d65845a08c47094d61888e122a324c04b0c9135762d58d611aca357411b8d689ac335846c58dce9ac308f411c8e129a4334846ae8d61044a35a240fc81f1ef93486690823d04623732690cdf5044e374a67cc15f033916ae6eb85aa8c93197414382048b570e0c1bd83eb0b4a167401780410b56023c2298605034a26a467c45ab805e010469085ab1b8e16bc0d385a5035237fc01681e71c0a19226ffc5af0b4a10046ff84ec935326a40e381cf138926a64d481c914e538260e681cb14e5381604686a31bfe1cfc2784dff81d200ba6e3c2871b8d37e630e86da9a43069c0d48d209bcb069c0d486310c6600b26ebc5af0b4a4b0a324ce050c9238926dbc6a31b53189c36e4d7f88ae06ea004c5af0b4a375c27680091b5235fc02683ff1b6e37946f48e09044638a26f4c1a70352079c03b802c9aff36dc2ce85af09aa00246d48df91bd235fa6fcc38d06f606940d48041051a03426f4cdb71bca08e47144dd79c5236dc6f280091b5203a4a434db7801236a46db8e091c52375c0748de89baf00246d481a9009616bc0d38dd703ca52340164dd79bae16bc2d284ed1c5201946bf8db7045a38226f4c22d1afd378606984ec9baf01ac6bf8de91b6f16bc2d292c1001236a402581e50b5e069c2d281a9005a100427680091b5206a402585af034e079401684010b4a10c42754009814a37e46db8dd7001238226ebcdd71bc235fa004c06f0011375e6fc8db7014a375a6fcc5af014a37e46bf85a501a613b403580089bf3034c2d780a50b4a37a495e802e9bd338246f0c2311c91375e03280089b931a4c92d892a9b7b171c1d487ca99f3069c0d481bb0112023401681a519f226944b181d7138133e667c81c512ed33e60e88cf89b7301dc94c4d9b848637d26adc02f1b3603846ad4da58ca219e49c54d9b81a603aa6cbc6510d4535663918a889a43188c312802c805f00bc690843101e13486017838d070636e46904c5f880213aa4c1c15f1b4900be07a802f00120e341bd81a5070616746e489830516365c6cd82bb1a4238143288d5926f2121435193310e8a0fc462f82d1038e2d8a62fc5af0b3a281462f8c671b7a13dc26b8c609b3700bc4c18d9a9b2f260c0178e051b2e002401780f513060dec1c6828b1c0a356432881a5070616746909379090a0b2c16286a326621d141f88d8e9b7b069c0d483ff008e00b26cdce051b2f0024357837b071a260c14586511b79297e31986e2930737240d481a7251216bc2ce84d703ca03d4022802d14be00bc4c18d9708aa06ec04681a50b4a16746d086050bf626d64c681c51389260e0d481a703ca01140169289130637e41158e3a9307069425b8455136a29f404681c51305297e200837b034a0e0c6cd8e53096e26d40e383eb14bd37266ff802f045639026e3c04528dd370e07180ee9b7f19443578dbd8e7e1b726dcd29911660afa6d6c28b0dc136963cf834a9b3f1cfc36d4d938ca223443514d8f982e07245b44d8b8472090c6e94d89809e4e1a690c5af0b4a13aa410c05f26d117e635792e6805f00bc71285f91a42359402288209a4309247094a8d83f60a2a410cdcf047e384a2fcc02f1c4a069c0d485f9005a07940f386499b9e08a46f845f99c3a00bc7128d93001216bc0d2859d07fe188c3188e1709ae12dc4da85f90e321b6a2fcc92b1146232c25b846b0392141a017cd93001216bc0d3859d035200bc324802d07fe385c70e84d7096e388431886510bf21a963a286da8bf338742d2859d1c6e180c2fc8a968cdf071c537464983ce37c40f28dcf044a384a2d5c1a703524d5a017c8211c2e19246b28e2108e200bc00c801b001219446c98e1d258a12dc6ac85ab0e7e210a2d5cd211c42385c1fb86510b3a0e242d58e2d0d4236243d787ad1c6214e43ae8e350c96148449e87510c7219bc546889f0d4a204a6c4ce1d1c4216942ce8e370c0617e43928d409a43387471086510b4a167435187451c6e180c2fc8d209a4b1f446924d598b5e169433c867d09d5192641086491c41))) (q (ReplayFast.packedGroup 6 0xab6158836f055954163cf815f2a09580632b828eabff057c2f58846a8ef19fca3b55fd8ee61eeaa35c5c7022251aaafdc043027557e633d87a6abef014c7f555f5abea32641af8cd2abeb0d541ac8ca4abe71dcc31c55f185220a34025907cabdf168426b55ed8096012418c55eb88961a32af4c39904e94fae38593eaabcf1ac427a55e58b9e13742d38540abc70eccaef55c7ab8e011418c55e188a64282aefc129269e1e1a9d5c4c1275651caa9ed53d19a60d7459a55dd8e0e4d72aedc2331dd157663648d40a72f097405c9396abaf195c329831eabab219426c55d38fde30f292cd259057949b620d926caba3196436e41ff826607fc18f55cf80e60af2ae6ca6f0fde2b0a622c25d188956e60f481e705754c7610a931d00da0af2073c0e72b711cde4138736ab974c943e355c9a242414c1388f4eab8f0c64ad78204ab8b4c9413d47d98f061f62ae1c2e50eea1dbc9bb53498f824d22ae0c70d0e2618e2adfc5cf083614e2adec11d063956eeac78073057156e615e91cf042a00b2adbc04900960c7aac7d58f057d56d634288a6a50f173c943436b8ba60ecc1b555b38a2a16c2a07c4f109de128ca074a9395262a5c01655b18bbe1e0c73485730a1605341ef524b834a492c2e98a96a69f56bc9a78318aa4b1d7ca9255af8632198418e55ad874e09e4ad5d3250f990dce42d8372ab530c6c32e94caab4f4b0c1bf921e8b2315fc20485290b2212f2ad2c0430279568e88d91230e42447aa2fc20b06911f4e32e925684230f2c43787d2841f0844107945eab4301b40b2559387a6564aacfc24d04e5567635087ba855f0f2c37682aeab37173c26a559987a653d2acbc23f2191565676b8ec3047e3b82ac9c80529e9564628a856c92232464488558f8e26229c15c558d82b64c72aafc43322d2013414541fb876207ecaaf558b8486091c11690daab1308ac76c55878a261e443b7881eab0b5174ac1c6b90c71560622c8f1aaaff0b941a3557d9df23bec3e18ef6aaf70ec409980c9036955e602181b4aaef2514abad21d1cd155ceab78d6b048a35f2ab8c5950b3213d2ab7cd671c2a0924713556d80ce05927d7ce151be608c46b34327864e3ebaab5c4432ad317ac2755567870e0a2aa43c5eb290d381628c85b08fcb17bc7128e050fc955963e18f0886230c441c94faf87860cb41518faea0a34384774823d20a1558e1d881fb02660c62ab0c2e50f320d22aafc04105150fbe1e983eeaabb01a4282555b80d2229aaacd15522a21c6c8a955578a4245eaaaac5df1cad554e0a48338aaa31c0c3a654138ba2504aaa7c70329ed55362f583d70f4a54d2aa1d42f2a85552e2e184b90f95552606795478ba63fd2aa2d4b124d208640398568aa8749a4a4284eeaa831ff4a7a553385ca540483687bf2a6554fe3fb8abaaa7b0d941ac8b26aa770b9c07e8318aa730e743e455378f4a1f9aa9ac7030fcd54ce172906d07aa1f049bb55318bd62402a97c77702620c7aa96c6810f4d4da61d89369063154ae3508490aa531b5c1475487a90e1592a93c443091551863be9460aa4b07b418d55238efa1bd2a90d0bf2792447aa8fc381052554763be926aa9eb1c0ca7a551b828e0662a8cc5ef26b9545e0b6819eaa2b110c277551388121302a88c5970b4e1372a87c1eb2919543612b83d90e0a37fca418689128d542e1ac8a46aa13085c4a35507897645c2a27c595289d54161a68db926d9540e3e0825b072554061d881fd0eea0c6a3e9c7d3055553fe35087b6a9fb1fa43cc93fca9f71b0c12682748f47033c3d154f983fa1dd418f54f78ffa4a5aa7ac5ef0fc92486286893481cf039c490523f834e0b9c91f54f38d3e53c63ba87b6a9df07ec096831e86d704cc1b554ed8fd251caa75c1ed063153a609081330059539e3cc87b8a9cb219429f54e3841a42faa70c34929bf1a14a6ec0732535536e1068359217d53661c38379071a0d9aa6bc15316ad53561c383790635534e08e802ca9a32c9c0a58ceaa99f16fc3e6481f85d21d7201ec81f0079532e18d831d298f013c10254c193e227d431c4abb95762afc31c54ad8d8630a2952c2e90ede4a92a53c5c30b8e2f32764c7971d911ae625186b8a91b0b9c01647a38ba606f23d0c7a30f41521e2d384eaa9070aeca3b82be86cf49441b38392a8fb012c83a547780de229aa3ac6a10ffa1d32492c3ff08021222467c8cf12490c869b48320a8df0e4c928825b0c71317e2018c5ea8b307f41475441809a10caa1bc06904314ae695c9162a833106c29f52438b7e490aa09c13703794fae38886388f431e8431c53e58ffa05aa84cc25b21314f663cc86f4a75f1d7c29f53a990da40e292dc3b324b54e8e36094a6a71704c429f53878f261bea9c0c865040a011424953778c724d6c10b8348a6d30e1c149535b8f261e7431c46f98df21bfc31c5357876648529a8c443091137d62f584f08e03110c2b446fb8df61c0431c4887879651f243cce5310f1163622a8886807700ec6fa430d8a3e0c322aec58d0ab909961cf8264a68f11bc9ad46e5802a1b92751c7771d45397e32f8e5e9caf0f2ca204e35893a395a6f8c5d91c6937a63338df09b9b37a46e64c6d87ae31b27b6c5151ed94c8e28694c0a5870ecca0c4ffb80c23fea459c0771165250e11f894284ab078412a449b87f6126a445c3fb1115) (q (ReplayFast.packedGroup 6 0x5b942754eab823a3aaab6dcef1044e4312a69d6db29a55626ac490d5045a3bf2ac4c2432b115c0677690c10462445ab7fc65f08655bee48084eeadd70ec43a296fb022e55cc200867d0d361eb43d796eaadfb168c2d684f0adf71d0c27756f98bd61592b4ac59f2d295bde03a8450adeb1a2c31c56f3809a10ba6facdf508a14f0e26893c2ade324e42b14eff9dfa116477f56efa262116c89e56eda2ea116c8c056cdad9a45447798249223919963ba8664add7207cac24321864210b2332c1fd0cc9561631c825b2b095ba644c83e89ddf3bd477684591ddd5b9e30e8450adcb169c2cc853cad975b2c88d56e386fe0dd418d56e18252068ab6cc22304723b72ab9c1e52db155beab9956eada301bcb6856df8b4616b427556dd86ea532ab6dc5eb18bd5b56098819ea8270ecca094edf9dbe5b523b8c2e90ee15aa6222868caae755cc12182471c8d5a6627b96989c0b3814b545699ad3243d41168f26adb307a414656d78b6e16d463c56d5a23a3bcc11e905aada742ec26c55838d2a1a6c3d78745299607ac1c395829d57145475556d1a90a14148484f6784da09ac7b356cfa50610ac40b865f063d5b36b668243048a3cbab66cf03048e4652b65cef104624312329c6530cae0c6a770cee108595b263a284d52d8f19549b5543d878e50f419f558bab162cc42bb8d0aab1715f42b78b328643014c1904ee1876604cc02681b49c0b562c702822f048a3b5a702d58b1dc208ac78242e785ce0e2c1748e04ad8b0ecca87831d06360794a744edfad8a3b7c1118ecaad8b08e41169046ad8708842b156c1885e006431c56bfabda0342b5ec0c100595aee17283d7068d297e3128a5ead7319749bd4eab85ce3aaa41bc61d106d4bd60b48104919f233c28047718ee24bd2a37c3b128dd5ade0e489a4ad6b068c0d0811d02d95ace1ba87e6aa0f541c8c656b1810e034407854d38092534ab57d1d723d6119c79356ad839e07245d85361a6c213aa6adc1cf039a356ab55c01901a1565632d842aa787196ca2050718086534c04750498f7a0b949e14ecd9d9a41c4824822904825652838cecd049208ccaca50499d8e08d481f4ecd9d9a4124112823d2b29412686d82271e093b36838904904623b32190c3b1009a014419056a9ad5242fc86482491da95aa6b548ef504663baab54c2350462447a017c0710d0e00bcb538450ad4b0b9cb5256a78ab6138ab52c11d02095a8e036806f2afd5a8627b93b4ad3f0ecc0d2948da4a252341c9569d85420a748815155854e4552aa4c6d72a9138360628e0cad3707344bb5699a28e3bcc236912e9eab3d54138905aa8170f0ca055697818603d2b4ac5a709e906260c58ef303123f220c5d11d1dd6062c7e256938bb21552b48caed28e62cbab47c5d125015a3600e801302855a2e2f08153038557ce3b695f2abd31274063928e92bf0ef42f187f305aa0e5c1268e5712ae257c435963d105657a417a83e8ad130dd43f15687841a3ff2b40c2c52d011cde39b895aacff07bc1cf824d2cfd5a163f58e56ad070e8cb37546385a61bb4a315681849a0aaab3fc6c3164159f6432949d265e1362b3dd26f034559e61b18b5cacef07bc1699066aceb071457a5673842e1c4c15e56719cae59be92a93a2acdb49543e5566b85b658f2b34c15b042a0d32a6bd32f272a06d2a68d4d729a14c8e2e89322accf174497c566580e649e2a6bc14929ad598e2e8853aacc30324b2fc12703694f2e2748488a5fb051c0e147d9878e1e0c3ec92fd281517061d085c12795597610c943700e6066281dc7832075596e32c877aac97174c093964a9137226c7345659873a0d4c427923da47a4b3a156d22d0559595e3bb9402acab55dc922565382a64bfab28c15d00ca068242bc2db06aa178c1e5878302a6502c426c857038509ce4268273035d1e8e1da87a29e7b17441da80c91e79593e1e387d8ac47042cb1155e583de30ea986d2bb293a4cbc7d493952bc9099e1cf826706020bd4986564d809e0a2ab25c0cb036d01e62268078ac930e743e55647896a348ab22c5130b61590e3c885130ac559063c8879b28b91d663438758ac7f0f141e68cf0ac7b09341cf8818aaa70b6c1ab95528f9b0e8c3e6563b802a008c0a05639a4421f1caecc86b10320bf413a545f849a0e9c435881905ea53ea42cc85510b2206443a82d928be0aa2a56d5d90d8252b2aecd5d9187558de14586af0527197436d40bb81760a4a3d0c3d70bde1e8438487e6ac6b1e5c42356338f321f9aa7ec3d729f958c61ab8338ac5f200459f53d587864f523d0c5ef0c721e8438787e6ac5b1e94423562b86ee0a42b14c2ed06910c2616d8308a543165495056278a2e1d72577c3c715de0cfab12c7bf05de0e4a9f6c7690b7e043c9f647d98bbe1f62b11c10f17a958861d193a2ac3f1e7c3dc561386e20b64b09561d8c3a1c5ab0dc14d25fd3076175834a90cf307443355378bc2354a41cc3d72a6d0bde33e863884e70bfc17b883904e521361cf884cac3320043f156178416034c15c56158fd253d29fec3d70f3220049fe561187861bb42ef93de909b2124426888910da5842b09c34904160aaab08c37105ea09ca97fc3c70f064bfc734560f8516583632e82b0ac17085415c560986820ae2b03c28d0097012cb02c657040d580e176836f8eda4bd2158c045040d) (ReplayFast.packedGroup 6 0x1534113918526f23bf20ebc35f2e060e8c3be851b0a7e041c0eb917920ee46b40f987f90fde105c69a8d2f114a1e6493e8cdd0b120b6c0a6830b10e623c20ebc51b06be5c0cb96970d0f8641ec0f9893d114a49f4acd858303ae1612acdc53f2b3615dc5a1812b03aa2f12b86c35f23521fe4acdc6071a6142f63d687ab0cae1a6c328865526e242f4acd970d2e5a5c8cb94835506023354853879f2e5d5ca6b949702ae471eb432b86510caa1eacb9687c32e625c0c2349722ae631eb43d5869b26e20d541808cd50f3e5b52b96d7270602422c3e19084ae1b591c1aa8cd50f3e1e6468a8d1d2e5a48243f6970cae5f3454b96c5752e1b181c68c559b8f5619541af96470f5a1eac328869f0cae1a6c32a835f2e065c5cb95917b2352566cb86572b8f5a1eac32886552e061f0c8bb972988d24632b6ac6550ca2195c856908b2daa42e423893792e3d460e2b887ef241142f685e87ad0f561a6c328865526e2460c68787692e520d5466a879f0f32345468e857124121fb43018d18ae535c0c2bd9721a58234628c1c7ad0f561a6c328865526e25c8485e835f2e0611a422b84712e525c8c8d491831e0e1fbc9bc87972e255ca63d687ab0d364dc48d691851e121fe49bc879725824a9ab90d7211a1e0d7cb92d72722f142f63d687ab0cae1a6c328865526e242f4687835f2c8e5c0cb929727a2f61f0c8bb5703ae06465ab92c7ab0ca21954b2387ad0d3611a422b84712e4646a48c18f070fde4de43cb9704ae471f0c8c95647a33645e42349190a17b1da485e97210812341c1af87ef23365c142b89646ae431da479991790ae20d7c1aa8d150f3e3352af2d5e519895c166a284091a9d47fe674840919c547a61ba8377043e24041a34efd9dfa148478451d58b9214e288ad705044a441285ed209217a46b48ea8571044a102422b8d3d222a42348f450878ade1fb46974f17a3fe1f0c78b9087047a45e2b8ec57b0375591e3cb8d3cab37566c2349646a3ff47fc78c4d2f9a6a1e5c6975565ae3a5c7c11295651e155c7e76987c31da15c76b8e87c320a23c6448084571e495c7678b8ee508ae2404791571b8f323372b8cc3af2ccd5c5e2d385990a715c5661886c91a715c4e66487691a9d443e88790b4acf359e46624ee3ae263b3c78382251dc55c4eb89823d0462412ab89d073044e4372b88cb5316ba15ec5a1570f848608f482f52d18b9e14e28ffd08b047a45ea20cc05b237e47fcb86803f0a424b4420c570d80b647fc1809192a21f4694112910eae1745dc11290eaa22701a494d4f21a35242e411291129d833cfc79d8f151d9e3c1c3fa803f044a3b8c49c8ec1030249cc22b8f212e13423448052738a4249cab83d7032e0a08f47985705a1521f0c8565703a33a1f0c8cd5105a20e1f0c88256efa14e465c11b9152add708dc8ac56dda15a08f48ce5341a14e08f48cb51c5a40e14848e94f33a38a47243e191c29e633cc479a87c31e65181e2e486068c07172c9a086028c0f14e42cf8606adab425c22b908aa4930e5c16a86c32491005600a8013011659eab0dc2db2c35500e1729402ad930b541f456c586a60fa2b5fc3d90fc15ade0f7805aa60309349808e56ad6b213c3b48c76ad3b01bc949569b879a070a6facdf509dd5a2eb77847308ce44aa101c2010406004c30e88a68dcb069437254a7878a5a2a751c5b9294d31161d98ea281cb0394622562785de589ab4cc38d0b561aec1bd8290a723178c9c8547f859a51fa0e0c39d03814f7e1e393de99bf0ed466f473588aa1cd2b12c06d263532c603a8cb0965b589467b857d165958962c0857b1661560e20490e6a51308ec11190f694ff069cb12421d94fe5a5c10e4967839207344b34a7f94fe1d0c94480f29d9b079476653618bd64d82a72d4e501a1455632a848126d529fe07980dd01c203d453f8401043a0ecc05e80c52d8a543c3d7874922aa4d3a10ec80b043a356a53fc0f509de0374070880b043a29fcac1860d14be356c9ab94e9290f188c31886e294ff202ca9580f509de037407080e3043a1d2434d87ad0f5e4a4cadb82052dc60c7c9459277290e29fcac1c0c51ab529feadb820501a2496cb628a7f1dbd455652f94e92d7d3e9618d90b706313e2e8aa8f871f4a0a7c7c55155ad3a45548635517874e1f22a72c0230279534e6dc8e04a8e3073cb4d528988623812551c1310eee5394a974a818be226a2308c37506950876079821d08621d0c702421d8c2208740638f710dae136414786a12bd242ea10ec611043a1d1435086950d361eb43d78a8101c6038494d92892dba2a8a944c6950d361d1440585eb2b0e317cac1837907661ae431c8e31839e5ada551c7af0d42127447c95170c1a38c4b644a81a542045c07794711c5a03049b5421d8c2203cc07180e101ba03d40d180c1043918463088e530762202cb8187452dd61a8434a87af2ae638a407180e101ba4a6ca77928329a6541494496d5005a29fc0dd96992d5929fe5518a810ade29faa69c0dd01c20ec4ab980f50346534cb5a57038c2203cc07180e101ba03d40d180bf043b047410e8e04adab04740ab819e8c2318443a2883701e6038c070929b1c094a2609887772daa54bc29f8157251118463a487af01ea03cc0d1809d2b6e1842b6ec2e52dba4a2a551c5750af62a8aa8bc017025a545a718c1311c62))))) (q (q (q (ReplayFast.packedGroup 6 0x75e3d687ab233a07cc8d6917b0c960ce48c981d71eba12dc9d9841083af1eb48c983390f5645ec8ce804103ae46a48d6864920f600fc11190e11272407c2fd817b24e5075e3d6919306721eac8d6917b0c9646740f98731096a104445188a5123224bc20c86cb0c321dac17981d72c0a41ea0ebc7ad0f5646740f991ad22f6192c19c9193096a104445189190e6210643658613113e4b1c33d822321c224e4aad901f0f3e3fec0eb441984c609b49bf907a882f12ec01c891b11e50ce63d6917b082e467219bd17d08ae45c209cd1bf08ae477209bc139026e195432886570d3e1eac3d68603066e11f419c84711d825c7c11b957c86735c1c9a08f30866f180c09c813726e21954328869b0cae1eac33d87ad06720cdc31d955b0f32106231dd1150c0f429c112910088333ccc3fb87eb0fea4a9c9608d090812181c68843378f5a0ce43018657066d0ce630186550cae1eb419c8419211608dc89b4419826e1cbc36186c1067204e432a86570c761eac3d6846908311cbe19c81390caa194432b867b0f5a474c790845700d2229c8f3879f26f10ce609b93710caa194432b87ab0cf61fac3fb83390e5e4214b85893900d2229c813879f0f32345c9bc854d23691cbe3e1872f22690ce609b87f70fd61fd409c87ab08ae0ce436087c30e5e45049b8869b0f5a4de43cb92a72582342219cc13908ae194432b87ab10e6479419c910e90e704e422b8469026e1fdc3f587f50ca214848ed93710caa1a6c3d593790f2e156c95391d51a21180e30181390f5a1eac32897030caa105cb9246038f5a1eac32886552e0604e4b928469231a1f0c8c841dd807e07722f4d6dd1e690ce6846937886174494290911683af4de48c341d59056413a09cc69f037504de34f81bb026e07543d687ab0d3e195c34d86510caa4dc41858f3303ae04e41b285e90c0615d419c8b530c0e2d7219cc7ad0f56194432a869f0cae1a6c9b8830b1e6607540eb813702720d941ac85e90c0615d4a978ce91a960ce43cc82e51a9e54043f7971523a5180e6a4952f16b117a62b88b591506071c5ee4139827215c468a41d78f5a1eac32b869b0caa4dc434f865103aa04dc1858f330f3e075c09c857b0c1634620ebc35903ae2a0c0e38baa88fb3c5c842823d1e290c2e09b86570f560754a6a831f0f5a1a7c34d86510caa1894311830b081211f422b84710af614842f48f231e763b44ab282250f3e228477245e98bd201a403590f3044a42522f4d07128ae02d43058d4088fb0c2c09b81d50f5a1eac34f86570d36194432a93710cf617a4439860326e21eb433d87ab0d3e195c34d86510caa075409b830b0bd221cc2048d07063e1884347887708fa1e5c68e87ed1a32172c9e9447d820e1df468a87a708fa161468c447d8a1616fcb4988db11be235445c852d0bfe1f0c9a0847c90ef07543d58657063e4dc43d6867b0d3e1a6c3288655026e0c2c2f4887319aa0d7459b84091a0e116c7988197067234643f68d1d0f2e34540b58c69296208340a9900490e71024683879f0f320b9468e831b23d221cc3f697208bd3146c2f4879f0f320b9418d91e910e61fe43f792a725825c12439d1e3109311548f845e986b2146c8ff85e90c0748248e290ad2e0e0894aad91048bd31fe43f7935f19e616162e594288a93478c10f88a1206e0cac88343398caa19443d6860286170c2c23484570f5a1eac34f86570d36194432a937103aa04dc09c8359067233a4a9781d686731eb43d5869f0cae1a6c328865526e2075409b813906ca1e7c3cc82e5063647a48ee87ef1a9e54bc5b0430b8f5a1eac34f86570d36194432a937103aa04dc09c839d063e041c3be830b150654bc5eb85c706b233a43cf879905ca35246a795010fde177c61896d5240e50cc1388957109606ba185c7ad0f561a7c32b869b0ca219549b881d5026e04e41ac81d70f320b94a80836516c22bdc3f782d122b1075e1b28b2882735b8c687952f02722cdc03e835d19aa1e7c68a85791e62023c03380692afd04de0eb87ad0f56194432a869f0cae1a6c9b897252e0607543be8cfd026e34a40f990870fde34c46978d352e365c0c2b98b4315062f141dd81f30fde34d42f4850b0b7e0e7418f81070a42469418593c51a450c2e36484af097630840d7950110920b6443e88910a920ce20f9d5572359075e3d587ad0caa1944b8181d72e56591a0ebc41722f504de32a81d502721eac32b831f026e54bc3d686510d3e1a6cb8181d722f207cc22b8471230a4eb478441d78caa075409c87ab0cae0c7c09b952f0f5a194434f869b2e065c9c0eb972b03e5075e0eb81f3968607445e241d788ae11c48c393ad1e1507563d687ab0d3619549b881d7194e0c2c0ea858503e5075629f8365163604ac5cd81d50c0e33122c2c7ab0caa1a6c34f81d7195e1eb432897032e4e5cac20bc46923250c2e34d81d726e2329c3d687ab0d3e195c328865519760c2c20b97030a425c9a20bccbb195e0d6464d879f0f323304b8985710fde0cdeb7590ac86171a6c34f81d7195e4dc465387ad0f5607cc1ac8c9b0f3e1e646609183199107ce34d869f03ae32bc32a87ab2c8d075e3d687ab0d3e195c34d86510caa4dc431d877d074642f467e835f2e06075c694876922f241dc8d685230fde34d469787990f2e33741dd82db061621dc43e88f1066e) (ReplayFast.packedGroup 6 0x380a2d7cd711bfa08c471f455f8b5a166c26b864909a9156e1be838b0eee0c7229ac5350a4e07cc6be8e7108c23a0229ac1f30a4e4b746ba84671cd5149e29380650b4607cc2d684ec8a4f114c022808f03e6166c2d4847d2bee38b485d447d88fa149c73784551cf9149e23484571cd511f672a8e5908ba39720f9c45308fa14d429381ad03e61042265ce3d046637ea0f9c45308fa14d429381ad008a110420087c10b5a0e442d1859b03ca198c0d8856b250610643ac868303e611d42654549846608bc70a41ad808a01ac0478441071e0df41c281e51cc2219433195f7036215ac9418e5308321a0c09880c7271a381c7528dc51b4e389c15d829f1d021ca40d68b888a6b11f422085351cc2150e22081e50cc6106470382311c8d14d623e8479046a39640f2866308323802299c6a70e361b2a293c1e508fa35bc33184e58832358c22084e51af9141e6b184e5845e359a265ce23045e380a23ec47d080e104223ec4411d0211a4749444183ca195c17b44198f821efc20096f485ef1f043df840105ed10462088e5d08d639f220ace4508c638fa208c46f08ea396219ecd5b1216072c0e28bb683e70e3c1c282bb07160d247458e1f1c02390c743832d0e460a7c62e8f71251a08220ebc79b0ac506c63e087bf03ca0ffc331863882ab191429084b5082104e61368f4682330ebc0da406180c2154c220400188aa12d4323843d0002105207cc6790e861a8a050c3872c11024e1e9961880671274498403180ce010c2a1402f88a61eb40178033008e024cb84803081271eb4002802f0066011c029805c8063024c050803123c50286232847723b9024e79a8f2d08ba3c9202ed051046203e2019c02f08a600143d587ad0142010c022803326f25c243cf831f0a7e0174049811908a611a49048fe5215a15241808527192d024e8a7823700b500ce02e8032805f1eb4017809301410466876822b226d02860508f191e6a11a479640a1814211dc23891be8143472423691f081271eb4002802f0126028479a8e9f23c63734118910681431eb40178093014211dc00287ad23ba3a3c6e6823121f902863d680a11e4903e61128ed281431eb46c28dcd1dd200141158efa8127024c22e84651e59024e79a803188c247c2017c7ad006200bc02ec05d1092472202ec43508ba04e2017c031026e19ec22986a3000a1eac3d6802f006610040359379043e023c3c8879f0f2e157caad9327033a0fcc050873f0df207940498e31150603140d9928102560172050c3f32ab603a4b7e874b26ba37d415e940f0b5e02841ed925103620a24b58402f80621eb40178033a36e478c2348138805f04dc33d84530d4600143d693790f221e7c01780f1080213a499383f32b0a07940f4828b07620ed471895f4805f04dc33d84530d4601ac04793790f3e1e4410f8401006200143d6803301e213a406e9327033a0fcc3a580f90d9a18e401687c10236175401740f994be1d5c2e98e310127542c537405dabea3c8402e8a3f0d92276202ec4530a920d542bd8a26806704dc33d86a300d6023c9bc855f0ab61e5c3cf84010f561eb429f9717124214e4551811f28ce166c2ce80f107e603741db83db262500c609b867b08a61a8c00287ad26d610bc018809326fe00cc11b805c81271b5caf4405da28a38dc71c8dd68077089486940339bde37b46eb909680631eb4002803122b23a7474f822b046e441c7f890ac806311743d68e8d1d1e0014018805b1b6e43f4115914e806308dc8a740058f5a46747288e4f03ae00140188f0b1bae461c22e9192806311dc8c9400583ae1eac3d691ad233a04dc33d80051e16121c23e8031203e019c82284a7090e011c351808f0e3205bc8c985fb0b12141c46588e680631eb472881d71c9e00147858dd7230e04dc8ce87ab235a121c23e9045094e011c1ff867b0a9a1a8c38c803100d243840f988af119614048c94031811e05bc02e86770ce243848d581e72ab64e1c28240058f5a467420c901f0062461c2a6805702fe00ec7c8843b115e22c445a883d108a20cc03f8003000a03640aa8033052e0c94a5890e080771eb40eb8e4f1ca219ec01990e100de49fc894823920f500ce116912880631eb472881d70f5601ec20c919d203e05fc24086031b9a43848c987ad0cf61eac09b81d70832120403d919d203e05fc30186150066129c9b58e4f1ca200c426884cb235214d42af845100e213947c891ab0ce61c7435382a7119e1bca018c1d7026e12043d687ab00f610648ce901f02fe180c9b5867b0c2a00cc29985cf00ae393c7288f5d1fea00c419e807f0abe20b4228883b00e213947c88093235500ce03d919d203e05fc301936b0b9e46b423e805707fe393c0cf8fd502e65b94914897d006603e42cf845100fe1d64038882f022e21043578119007657a41798fa920f5180e8d6805100a60c7c0cf8fd520f60c14588447d8a3614949b580511fa910660eb87ad0832461c240821e8833075c3d587ad235a467409b893921c2106428d85251faa014421984a7232646742fd93c688331eb449c90e1083234b447144198f5a46740c885890bf6464a19cc03100fd075e3d6912922f646743d591ad03ae3c2c95e88a9106600d419c822d21c211f402b841888fb01fc0bf84199272407a0ebc7ad22521eb48ce91930bf6075a0f9c67725d5)) (q (ReplayFast.packedGroup 6 0x10041ff858d1e223c7422a8f268b1b10041ff858d08c211b48d8458d88020ffc8dc845b23ad157e2f38c5e8a67179c2d841e383c610041ff85328ab711ccac045338a663c3422e8f0e8a6711a422b8f1a83c711c429941e183c2078c40c45538b8e50fc6de4549811a122a2a1d5892e0114ce20083ff08ee11948d745278eaa08841a287a70f5205aa283d1570aa6402a280c1cd03922b8a272c92b08d6183a265c66908de206a220cbcf038e341a20bc3af27b90fb6b458eee87c70e9c36185b90f95091e11d8246852713dcb564247842608fc88d4213a31608dc8a441b1846e46520d6c6af2c3a1b6a06cc2cd27fd01eeafb87772175000e06380f0800300040d880030d0e0362001c00300f61a3c000928d2bed000e00180010cc60ffc3e087bf0ad6180c0d641f38c0a20420d6c07b02ab055470a82331be5055611782451bed01ee001800102aa121c713807b0cc60ffc3e087bf1c8e08ac3018e0682ab000c03d80012bee014c85d85ad0b46156c09892db011d01ee0008407090606b2001c0030002198c0f2807b09ca35c2001c4350f8200041ff87bf0cc6180c7d780010362000c0aa822d048637da0aac4350c3235f2001c68f0006141a06cc6812dbd01ee00081b100f6150c30c956e80f701ec1f6400380f655ba000c2470abe00040f981e50006195c2208e5502aa036473984b52dbe1f043df86790c7220b454e40d98002110472a8657048e157c0f987c10f7e1ef40f28649052603646ce87451cea12dc73c882d0c7219ec34b8d251ced055600080030882386c123855f0e321cc41498e728007000c0008e711c360f8c31d96de800705540018213082e38ac1228e4a882f10043e087bf03ca197420c86390d061402109c1e50426399432e84190995084e33382470e4207cc3208693121e499449582130b5a168c2cd85a90c29084e0f98667048e1c8432082130d25000e0aa81e51d42197420c80031c4d055620082470abe1f043df859b0b52079420b81551cc23a9425a86830c7219847538e930a72148474985a30b36181432341558c9607940aa84190cc2149c71981e5083219841228e4c8a4f07940aa84190cc216a42cd8539048e12d439586bb0abe149c3a4858d1d2d149e29985210a4d14ce6dc87071a71149e71182451c89055612384b50e5618f435d84010abe07cc3e087bf0b3616a40f285010d0618e433085491be63844701853902aa148429388a31a72184c48c874f10161b2c1688d008a4f1cbc0aa45019c1e08bc7174417aade091c38e86e70d76157c0f985270c7a16bc3a48735096a105c3ac80e90a66368c33085011b5d1d66373838f070a0afc6dc8c7f054220f239ac71d0dce0e3c1c2873501d20afc6dc822f1bf51cd635d838f06fa0a446cc84b904de30aa2d7c2470abe1cd433085ae8a0314040aa472fa4ca1cba2d7c71d0dce1aec2cd85a91c321d2471984b50b5e388a39ac2470e3a1b9c35d84010abe07cc3e087bf03ca18e470c8749096a11146914533808a0814131863d048e07cc39a8d99097237a448885328e6b011410282630cce18f412381f3096a14cc48b872f921e4e92293c2470e3a1aec73084b50a4e389a323c5fb1a6d149e73086e70abe166c2d487491d26149c3308ea70b5f14e42c6c5211a71149e0f9855f1a461b9c1c281e508324e047038947053e31fa280d2650a4d0fb6347956e87c708bc6fe4247800239ac22083e28003000412383e39d02387c1228e42848f10d4b6f80010cae10d40f987c10f7e0df41c281e50cf218e412387431c3e3a3c72183ed07c61a8452b42478f8219e42d685a30f7a1402000c5af0abe10d40f987c10b5a1efc2d187bd03ca20bc00086570cf218e400d907501b2091c280c71701c613b2123c38f06fa0a4412384b51059091e71587590862382c11680e91b0103663e08d9e800316bc00084b5096e036475086491b4d036641785af000212dc4394001905e10d4000872f1c4e10c4001c8491c0d00062af8001052620bc2d7843503e61cbc21882471256227c45192c711964bb4280872b1c150006417858d000219246d38845048e361a000c58d0e3220bc2d781f310ee3a847138da7000236d42188e07045a03a46be40018c8e017c28087351192231c001891724ca4b1c41d800101b2184c16286ca90ef20bc2c68873886a16b42d184ed048f10c443988771be6091c0748d6290ef08d411780e91acd21ce6ca822f1b21211621a85ad0b4637822c6c5af0e32163441781f3108a389c4248db50862381a424c22b1c8d211633586411b91163602f858c907b36d46d9822f1b6118ee2d685a30c7520b63508a7c85271f0414945af8abe10d43e0864b1cc2195c41685af1cc920b6416882f886a5b7a416c7590d76192c73086570f820e3c3df837d03ca19e431c801b040a0a442188dfb1c3208b40748d6e8eb310d4397c5ad2621192e70c82451c7918ee21884ec8c3319e4b6f46159d2a19246d04603a5ce5b7a2d7c6db0e7e5b7a29ac6a11249149e4878de883e7114c2938535250607cc2d7846108b639622d7cd7508aa35ba0f9c52708a614d494181f31ae239542368e6a8a6b14d42af81b10cf619fcafb84532176149c0f985a3070a0e2c2d4855b02620d242b185af0c06360c2328e9a8c07180c6bc8d6b1ac6152c0c9832d1649180e2328e450462) (q (ReplayFast.packedGroup 6 0x13f43498e5689cb19042724467848e157c233801a87ff166c2d18608848f091c2af801b12ce244c1ff86310c46030ca3c86db1f760ffa492c6db051d246e2f784f492330f3c84849118bb6395a485c0c3051523863f69472914b229482f907304863b3a452c8a51e0e08e489048a5ae1e08dc77b477b926e14d629a82370476088c86d45358a6a0894acb472f87964c0233dc6c3110d18ae07182bc88074fdc1f144018d421d321ffc913080218c4311840307fe23844524405875e2ef2200c6310c461b8c2af801b121610043158405123118ae3bd872e8803242c202862b0c461004a4389190d45100631886230dc619ec485840508020ffc8ed91f9237a47cc22c89111ab2452a33dc6bb080a19ec48cc80b0e95245e138826b2295244620286310c462d02485c3ff0802122c20284ef01d21014200860d07fe122c2af801b011a49844b348f38002016c1368e1e913f0e3c44f48e1880a100c20088e091e3117c23c8f0c91d7016cb6c96da91cf16fc285810f2d69192e81f9053045a3b1a29ad0bf0452447a202c4050a6a192a46fc3ab167d233e3f483f291970e9c458d66d18a9229636e84d4913f00041464877811a03ca3bdc4fd09ee2a7231dccad183d1016318862b080a1c5c31d864b0abe006c20083ff09160234a5084668c77192c1ff8401091602342af863a8c6b0ebc1f544058abe006c123840508cf07340e7897a880b091c40083d324ce259a123c1e30a9206ea109c3d3005508262338f0e80572004933402787b222c2010c2470425006e31a8a73041227141d7801b128a48743bd87e9101620049788abf158e31c4509401b803600ac01380210c6a29cc10489c5075e3834549840524822a9c43b89f528e64a643f4875f0ed2569c51748778c6a29cc10489c5080a49045538e5307e628bc3f4884e880b21dc517898d0c6a29cc10489c5075e0ffc2028bbd14960b6c1ab889f114a1fa49f68aa70ba214e2452c63514e608244e283af177a292c43b898d0c5600ac01083f102ca0f444538149142608347fe88a5058a27d244fc63514e60fcc4c68877145e18d45398209138a0ebc5de8a4b06ae100401580210fd220043d48ac72c362acc0b2856890ef263431a8a73041227141d786310c5600ac01083f3177a0faca54880b1002292c3ee8a13157e2b1c0b286ed029240d40c9901c8ef718d41f98a728eab1ddc9c546358c6a28bc1ee889f0c62188c01580210036009c4d483b31c1238344c68a930f0e48ec0948e530eaa1b8c7e983e10ef520b606180f08ef7006c015802700422a4c44f86310c4606cc06186e30eaa3f3231ac635138a0744416898c8c6b0bcc44f86310c4600ac010801b0c6a009c43b8aa70ef61da44168141114a21cc3718a930eaa3f9a45ac0c3051d21de0e5898d025621da457d4692a1920f641e96ed1e092296015801b076a030cb4781410369180e0629412841322bc50988a50c06244c311801b041227d451786310c5618d455d86dd05921b0c428c1ef20bd180e2e388a5145e0e8444f86310c56188c31a83ad116a02940d7885112a2244c55d80c7152e4e8c3f483ef0c0522d648986310c56188c31a8abb07e622bc50987e910022b1c3768fbb0d7636f492a8c5491631c1415f48af87e6188c00d88a5040e28bc318862b0c6a202c55d933d13ea1b74454c1ef05a61b0c82f48a587e6200456386350c4618ac318880b15760eac01092f114264a6c38b82cd0dda4444866820d1495227e416863b020e20b44c688a5154e043c51793570b36165492585d3076606d40c281830c62188c06186e30eaa3c1c083882d131a227c452c107105a26342e89215075e382244fcaa7021e28bc1d9840108064d5c0da85951ac921de1ff84052cc521ce2e994b890934e8c360894d11861302422c2e507ae390241eceff08ce11cc8b7483ba0c641341168ed0905f0e74a12482d83c61524543481b874649344274759811a068a3aac6c913e91cd6350874e8e5f29f427d8a888d970f5cab04697841a439a349d2a30c01152620083ff0a91157e99385e70c6218ac200840309da157c07189490e2d1a1e3bd87ba8cf719ec54e86c913f519ee36086c313d5192e0f181ba8c2b08ec11190fe8a0f141c89d45afa27e415c1388f50866f0e041f541e38c2a10040f1864b08ae11bc23491d883c70cdc30a81e308a618ac31180210036023c351816f264e244c2d743378c2a1a1c22e867b07fe100419b83e122591a1e1ff867b080244ac1f0916e8cf7185422b8469080219ec1f091388cf718542348457080245f2334d13d08de44aa325c40107fe192c8d98475235d192e231845d237518ee4b389b48c2b18ac31184010042006c30a80010c76192c736917f1fde08ac878464b8036008430a863b0c4618ac3258455000210041ff8d8b23123fbc333c22b21e9192e311801b0c56000401083ff1cb645cc7f7822b21cd18ee20083ff0c7644ea30ac4010c2a44ec2008615211e100411b917e8c8f46c423591d68c7b116489746158c2a0ffc31dd14708aa44ba30cc3ad11d518561ff861908aa185230cc05b046e462230ad081046e45ca309c26b1ed1163611d908080c319d403041e383c61632301c6310c56188c31a860315761fac563460fadc64a2a301c7f50fda2b322d7c3ff14e625ec2ba857b14d629949918a808b1b) (ReplayFast.packedGroup 6 0x26c64d88d91a64e18b431280191b220234351931714ea294c34885e7260e48e452d842f14c213e420491ba9b23068c95b8019005217242e681429b1f18b431281e703ca1dec82990bf0d46089c0468eea9b1b0d6450c49b19362071ca52835f133926c649d81c7077e0e749938d8d07d222649108d8f27464c1c95b85cd1361363e1ce83e91132488451889c91036506c5548e491531363699382d713920b44a0d89f69277071c993893a953327dca398a9892771fa43fb8d8b127627226c5c7ef0fee2b226c3c35506be28e26c2c15f0f15360e0e589a49b03079c7664d7d8bda58d26bcc1c712c535d63618a30931f1b0c4c74d7185b658c26b1c06d00ea426a679c5eb08864caa674c755250654ba671c5bf11193036a528cef181a073c66a4cdd8f2a1c44b5f45918b7a164264dc2c7259d30361f98d79290233cc1e6947919c6358c6ba924119d235c45268c0d09ee3374046875903425b8408d81471936213c4a28853243a070c62a80d30dce13bc07680750d2530366ba948119e64904674947919c616f46b18d71181a1e1c9308c9b0b2e213c4a2894f243a2314741860125561df42b78cdd266a33b2606cd7528f2338c6b1924119d235c405280c3181a51cc36493b5129a15bc2bd88c319da3374260808d080e549a6bcc80d19dd35d65949317039a33ba6b8c7e91ae2525c6774d718fda084c6794d6fabb21f326b6c4432df117e612b82b9249e17e41454d6b881212f26b3c5ed0fbd35962e693d29ac7177467785e3129233ca49dc5cd12750a1638787090a0909fe13f828507250cae197832b21a1357e809832d1ff9022e2f792ae810b022c042802c9ab34d9c99a4d2f8f3e057c2b44d2d813a012400d4a6b8c4e0b94314861d14d5349643296b909b1348e3cc8e62995f13647d4805a8197107c06584d6995b4674905832d220d32ae28585d90aad325e0ab815b12550bc62f784a30e1213c200dc01b05e1005600d801498bf006cb604c5d803651ba5fec01b2b092d0e00d950e9683006cb3d4b2580365232588c01b2d3d2b3600d9070958f006ca744abf803657ca559c01b2c811e8600d87a081cf006c0734aa78036570a54ec01b2b812a5e00d93ea9527006ca0746f980361be23f2c01b0fc90d9e00d83669513006ca6c4a87803654ca264c01b09912a0600d8e6694fb006ca2e4a6b80364dda37dc01b0df5297e00d935a935f006c93746cd80361b324d4c01b24e11e2600d878891e7006c4d74879803621e231cc01b2725168e00d92f28a0b006c31c402d803600b220cc5ed1c391056023806b090611442b58dc7085d104628585bf2d690e2e023842c83e714141a5821882ab06ec0f9841103e60554535800114be29ac0008463150211d420a875f00020e2c1be831b03ce1a3c20c89010cb629f44d488f300b6387c74385a313f61cb43db8c050f3e1c1c9344a7d83ce106432d89a908ea1c6c37381e70832196c20a875f00020e2c1be831b0d1e27ec479805b0e92168c6024a6b9c8a11d4721441583ce29ac72284151c9a11bc20c865f1c7929ae5358463000229f4540c23f1bb129f6535847503ce1064744865f082129ae0008a5f847e377a0aac15503e516a692a8e828b4716a423a85a293533a5423a8e848b5339141808e9885ef0bdc6b68bfe85ef1b243618cb683e7297c0f982f68b47390c1808e8885ef26a42d187af0b3616a417b86550a7227147118e33150e359c70c852108e232aa4e2c00114fa35ac11b8d5e85ef000417b81e7138a29ac53e8d5e938b079c7d742f785ee271253ec0010472090c6ea49c581f25b7a2d1c00106fa0e2c23e41f394be26a4000837d071607cc23ec7af063507ce4d48a5f03e61ebc1be859b0b5211f432a8047208a4dac29e81971c1a4ca223ec01b070a0df41f587bf14fa00043e0838f0b5a166c3de85a310221d1434d8695051a135423e80310c72271490a80252d55168e2cd92b683e726a41c2837d07d6168c2cd87bd0f5a07ca53ec2f30f5e29f4021837d0b3616a43d68a81032e03f499481411c1a411429c4a81870a0df41f585a30b361ef40f9ca8103e52a1e0008e151ba20c047194a818b52168c2b393790b5a1d0c2754a7d800229f46ea8deb060636ea23ecbfd13aa0bdc23e4a7d9b960c041828dc0938b00044e28dd11b2a09c47154a738cfe556a535c237044637da532c7450db9297e0008de31c8e08dc7134a5780b211949cc4a4b848e59d45b94a3fac7a2262517c4750375284e034861d253523ce4798e84938b000450989c51bcd284e136826b1b5527ee000838f06fa0a2c83f889e93eb00041c785ad06fa166c26b8dac93d711ac0dd49c584de36324dac45f037526a672880011bde08dc71c498d88da06ea4bec50d0a7125ee26d8e170ead259e00d83d504ae0b94836923f03525a64af6802d2d46582a4a3c38706f20c62029c05310ca41a47f5493d826e1a8a49bc4671b1e071c5b94931a6e6016a13bc1ef04ed24ae00d80b52d791a4e00d80bd246d05c60bb8eb502e23aea320c2d105ae30aa2afd58b0abd17e600d865d0bf118c600b93368c47188c3188f65096a3d7a318c4b9097646e2311d1ed1ed212dc8e1455f9a1a344c2b98b348a935ab46cd8bcc88cf07240e78b68848f07240e68ace83c70e5c827401b8abe006c0e784670a92091c0f18a568c13)))) (q (q (ReplayFast.packedGroup 6 0xc9a0efc1df041d0db61b6961295330b24a2f40e7ab72039a549c3d5154d2a262f58a92949f177c9ef4321ab2a0c82526c6f917f90b9e1c482e694870f0ca314a35874e53ea518d25b1dc128661e29552942f0e3c5444a159b8e026c0d481a7089a24ac01684272589283e176875c941714346b64a038bd65772500c3d310020b024fec1eb03ce0d224f3c9e705fe27f44e783b103ca07a448581830cdd27f64f381e505fe07a448593270cdd27de063952885ff0eb4ab989f107e61d1417f49f1875a273a485c3b51215279e0e989df05ae27dc99381cf13e126de1ec89b693b30f4c97b49d59b16366a4e7c6330c4a07a40f2828b1ad255ca4e4c45109dd270616d96529377079c0f282398c96088c11c8ed68b4b16940e949b78e2a0aea482c1e703d224124d8c5a709c2158a4d5ca610af6294a4d0cd871b1a28724cec1e703ca3d0c7a582251e9d26662218d588e6f1cdc62a490587b224124cac7ed1cd1258e0f581e507620c62296c4f903750cbe0e3832f0396258a197c32f0ff21fdc4ea89c0865f0cbc29689a1133227244ca8359000926564ca89b70b7e0eec31280191b0202344d5936b0d220d6416b9175105e14848ca499987ba4c9c6c1432f865e26560f2952f07ba26c44ec432f865e279c4cc89cf0fde14b44d089b7065e1ee44ca899d13561a8416b89c8933b079c656857b0c1627024cac7ef0a5a26844db85bf0ebe0eec1ac882e865f1ed44cc89b70a5a26841ee832f136226744e0881106a61da4a7f89ab0af6466a197c999139e1fbc4db85bf0a5a26841dd839d0c6618940f581e506360ec44ca81cf138220244e486dd1b2a5924754894512a2214c90e882b18aa0fa42f186e7065e28024cac2d1132926661ee89990ebe1ed43ff8d82933326dc2df89990fd21fdc93589c8933314b44d083bb073a079c0f287c912a220ac4cc89bb105e41ec11190e0937714b41ac89a093330eec3fe89c905ae0d641f4452d873a0f740f381e513fa36144dd83bf039e27044d8852d2a5e26644db452d83ce36144dd81eb0bc207944d883b10d9654bc18c831b139e26dc083875f0b7e142c3e489451296214c90e88d71d06315429686e70a9e280663a81c293fb1fa43fc87ef1382348c4e749998bc216fc4cc89d9839e27024ccc1e707ba26c436589cf13b2251490e8e830efa36644cc8e5713a92766b248d9513ab4c9c4e449d3a47217249eb490985b64fb229bc6330c5a189431b853710e6317a482c70505751f7615382a121890cae2ed87d685370a6c1958d5f200d0cae199832b217d0a6e893832b2025074e0e9829b06ea079c0f581e5063624243bd438583ce0794833803b807644a214dc38503a60f441e983b9030627643ee89fd13aa274c4f883a305b6178c2dc87ed041a1f245018945243a222414d87d68fbb27640e983d107a6241451a87dd142d24161d389d903060e140e983d11416280450782db03de0d54a4c8904941727640c1820d0fba28ac3f682c514070e140f390d3219e279e0f381e5131d27660c1838503a60f441e783d303ce07944ec8a4f1432280c52382c503de1fb48339063131f1ebc3bd49058b721fb4a8b47dd83ce0794162820d03de40f2397c1ef058a419a1c2c3f303a6202c3f4898f0b720f441e985dd070a27f44ea89d313ee0e8c72b895724421f2c9d189e728f207246ca43858c66189440586dd0c5a074c3ee898f07a20f4c1c28a35140235d44828a30870b0e9c2ee880b0fd21d7c0e983d1079e0f4c1dc8769142a0e145058a4315520b6c3974a15874e293c5648a1705b60f8c506c24d25a50e16319862510161b7431681d30fba0f441e78385149a36c44828a02870b17740e9880b0fd20f441dc862d0c4a0e1450a83e3128a48743ea8e690efa283428693350d461eda1c2c2db074e0ee41c28383049a58f4397888912ae25147348a991b8e2ad24c7c18303a60f441e783d30c6618b4312863713e22b0c5238a0f1456178c16d83a307e61fa4405872f157525a6106833483a7074c1be83ea83a736bc1f583af03a60bfc48983f30c5a18944068969011a1a8a17fc1e703ca1dea0e9cdaf07d60ebc17f83f310160fcc0f281e70ef618cc31686250c6e1a8c406808d131e1b0c4e481d3157536c63618a4c9b5f36bc1f94da39b463b126d7c2ff03ce07a40f581e51b5e34841c94daf875e0eac0f381eb03ca1dec0c1880b0f5a0d246d78995039227c26d7c1e703ca1b0c5188a4d03de0d543254d7983ce079476f42ff85fe0fcc532c6330c4a079c0f2877b14ca3b8a41dc83b1af2433c1138ef885ff16ac92883af07560bfa4b4c99513e2074c4b44dada79a411a6d5c7ad06910bfe17f83f31b4f18cc31281e703ca1dec532896da0e64374111912085ff079c0f2877b07e618cc316862514ca1ebc17f808d12261a8a17fc019005204ec6d381e5030a25b417f83032169369e0f28fe31b3a064c4b64da3846240f26d0c64b1b3f3bac11390be9b3b3f4c7f383011f7116960f481eb075a55cc2d283928cdf38c433789c09b0738c44e04d798472088c7724183a62e26c20bbc177030e06440c98eb482ef05dc78181851d6d05de0c781831fa105c66bc817702e205e475f4d79830e06440bd8eb0936352944d881c51b0526c64d88977294a35e26cdca750fd629e26ccc1e703d64d526cac6c31329) (q (ReplayFast.packedGroup 6 0xbfc00c897703a6202c4f8401f83ce07943bd80250f5e076cb718183131200941ba81d31016273a00cc1e703ca1dec01287af065e076c00c801f0c96447482990bf224e023c24384850616114c88b899d1ba6018c9a19344865f079c0f2877b0f5a009217fc9e705fe098c0e941db876e076c20a838507660cba20ac1db06fa0dec1ba8025076e04f40f381e50ef618b431281e903d6192c6c790bf011a1d0c88d82bb0f5a44741a4847d08d2117488b8415223111f6504820d14790e160ed8375076e0f740f381e50ef600940f5838483b700940f381e50ef607ac23e81e503d2079c3bd80250a6e1d1414687430e320edc09e86330c5a18940ed86370f5a36ec3d786a10b4a0d7c6d3911b224a414c89190bf224e19140f786730d4e1d444b089e32982204c27b891526b1169629b81e703ca1dec35083b71b7604f45158a21065e06e47068a27144615ec27b91468a6f00941db813d03ce07943bd81eb1b1e36ec3d7835f0636073c51543b783ce07943bd80250c6618941db853703a63724ab980c70d4914de29b83b703ce07943bd80250c5a18940f4801f143a36443d78a6f0b4a023407c86a314a61d1414689df03de016c27b8a5b093a37d40748db08b4b079c0f28d210c96271441d925113420c041ea82ff1b4514de1db81e703ca1dec01281eb08f90ede1ba837d0b4a0edc1d889df03ce07943bd80250c4a00640f587ad0f5e54bc1a4831f14c228e429b8d7914ca20ec361852114ea150c350936a8a6f0dd41be85a503ce07943bd80250c4a07a4046819701f20a6c15d82fe876f0dd41be85a503ce07943bd80250c4a07a40f585370f5a0d244d08a390c960edc046826301f2279c15d90bf041a281229bc37506fa169450e81e903ca242c4ef81ef03ce1dec01281eb0f5a36441a48a6f1342369c325906f1b8a023472489aa870b36ac4d042ff827a281416289e6804b0094113c2ff03a500a611582371d8500963058025005204f616889e68053079401283850052089c50282c513be07a409e4029947229bc0f381e50ef6279c16982c514ea28144828a790d42294c01780290a6e40ec533453783ce07943bd86a114a600bc65680a1135500a60f381e50ef6294c017801f00ba00640478a3914de00a40b68d5f195a19bc4d5853726450e16012838513ce0b145028d991b6a079c0f2805d0ef602343d58d5f14a50e164fe89ba844f372c4dd413d921619ba012c1e703ca0e143bd89a5070a00943a98dae804b04f40b78029003e27540b6896303ce07ac0f283850ef625c4113864b134204a418d96e3076200944dd94f5183d00966dd92c10049089e09e8029003e27540b681e703ca1dec1c2896326f2267449d89a10252089a49dd007223a15342fe8a6712762aba09ec9d512c6079c00c801f03ca0e143bd89770c96023c350813d183d25de6cf8977147104f600c8029120e52542e6813c93ab27f40f381e5070a1dec4d2c9bb13aa1a843168625264e1a8a4cec1e703ca415c8618225223125de1ae897692c70e145238963183e26ec4fe801f00521d4c0b649638306291c0f3801f005207ac0f2877b06320c7c4b1837507661eac1a4832f004a4f142f2816c804b006401280d1134a2672523c1e503ce1dec0f381e5148e416c6ead0c71ba3089488e4a4783ce07945238fad1f7a08947e24a47870a37440f28fed02ea414c4b8831f20c60c0c5234dd1870a37444b88175031a401a6e8c1e5063e37541828a47830637424b8c1e70f560d3414d8971147236ec3fc8a469bab079c86782252249374650e87f9145537361e592309b97241460f49fd87ae27f26e4c1e903ca4df40e94dc58d92296a4c4cdb528e2072c4c44dc1876638326ddc18329760cba157c24d055d27f63cc89fc9b5f182c60fc6330c5a189431b8daf2a7e29ba31dcc1f0c7647dc2398f2c9b6f0314aa34db5a8e229ba113c60b0cdd017602e90e120f6089c78549a593be26940558a5a9b670e9ca3986c927e136c695f8ff50ba619ba6d7c7f90fea29d26cfc35906ca25c24ddc9bb2b99365638195189b1716e49fb884e93771fe43f68a788c97079c0f2864b1376367a55fcabf1b1536362868847211a15921c7c865009e14fa1c6c9af24ed02863838d9b0bd63634071850d057a028445087df282902863cf83d5108e0afc0508379071a0e3c6ca4d9b8a1a17ac22581d69b2b097c1b78367157e1a6c3db4d8d8e0e079c3154d8b8ba226a491447df91425bc21a1d42f29621f7a1a0c34306820e4a6c3c043006200b408085669b070ac49bf865703ca4de433e84850d46561c5264d8181c65a726bac79305da0d2a287c50f006504de09b95fc9ad31b249d54d5f8f6a00bc3dd4d59808a376a691c1a711e65a6266fd5f709b10086010805a995702340d04ac98bda2b2263ac79f2bfd317e3fe94f70f321bdc37e8abf0f69245e48b8f5281cf0f5407349b19ca6337a2d0c5a113612ff62b78caa84ff000413f40cb8ba6032a293c6890a4d156e235855a81430dfc0504bab86ae586a564c15f2c5927164e28fae946b0b2451a49118fe224424bec3cf2515193e2e4897c83bb193c0ee4ac38bc65a6a50bc381142d2aee6068baa956b1ffc69142b18cae0ac244fc37d113d2aa63689098954f00046e843e38fea0f8a193c39f2bb1099e138826684e70e94139420f854e) (ReplayFast.packedGroup 6 0x269c1e6888f112225744a788fb0fae180450a899b2952267c1d187cb12261c744e54a158aa6270c2ed96851226272a407c7db137a27445308a01134d1f6e3ed8a67134e291c2a989c30bb228544e8880f1472051c0a9877d13460f3c1a58377177928563ed8a67134e0f4c52385531386176450a814702a6268c51c877d06960ddcb174a158fb6291c2a989c30bb22852533c7db14c3154c0e789c2948f1f6c2a985b9138528261fb83fb141259224b7c3b503691f6e523896f0fb6490493a8ead14c2273e2a985b9139d2986052855307ee0ff41fd8a61152a27cc2f08a658d92224445f84c494c302941fe83fb0bb2073c44888bf140d29160ab815b0c89276e2a989db154a16f454a4a418aa60fdc1fe8787036a28b41da876913e6286e29492d725311f6e4b78a470fb5276e2da85b7151d1f6e2f0855307ee0ff41fd87db24761e1c72985b3014a224451c8a15117e25143be814702a6276c50381cf13e628ec54a4a0787ee0fec4f08a3b14b9276e48c83f3148253b44ed47db8bc20fdc1fe83fb14c216e45038891142a0ebc4698153148a14ac4d78107143628940da8b3f1226029406187e90fb529162028a4494c3154c5304a4792de154c2e98e4928f248ec52385e114c32a944d78a2c948f1764503c1cf14c626bc50f49c58b7e291a4d7c3f707fa0fec2df8769135d25be2a989c5131625942dc8553131617641fe83f907f625bc3be8a072d2525be2a9898b07f20ff44b7969311b617641fd888c92df154c4c5896f0fd21fb43fa899324d626424b7c96f12e6154c4c585d907fa0fe453081530aad25be4b789930aa6262c0e78979075e58ba530c3fd07f6281e44688da92df154c4c583f707fa0fe43c18973140e2614523896f076629840a38bfd11b623542958529020e1d7ca264a618aa6262c48c8a5e940f154c4c58a0714bf073c4bc4a078aa6262c622896f074617641fe83fb075e0f344478a5f12ba253c47d8b3f0fae1f2c300880b0e3a26424e2c14b140e271251dc6c90989281e2ec85b9142927162a989c3039617840a58a71075e154c70689c51529273e2e18a948ad701acb73856a92ef083419d45d78ae206ea2a9d3170c16273c5308a7b0aa629a42ef89770bae29542b883fd07f61fa44048a770b7e338c523880f1472288c4ab8a1f028e1df451d8e5720f2281a530c9770b7e154c4e78a690bae29542b885e1142a054c55a8a3a94bf0ff41fd85df1121296e2df852a94730ff41fc8a38938b170c50a4977a62e273c9e78a62901f177c50a4807951e49044c04553a94a154a401c3f707f6170ca1f94728aa74c1c4e785d712ee200c2a98a5b134d154e98389771006201c54f89d10bae154c5454807900e182a401c8030c16203c4038aca9007273c53b880314f525de98389c512ed296e52a8a5d0aa713e430587e90aa525de2f1897712ae21541e685e30bca4adc30585970fd21f5462a877d0dce159ca61893e942b0ff41fc8a1494a7127482c850d0352069c526815d089a5052526c1e5005a109c29d4a4787ee0ff44278a3d8ed24b6251cc977241d28ae2f18890944f42242954a2187ee0fec5104a2387fa0fec2ef93e31cd1154e1fb83fb0aa528861ce85c30d821fdca1f93a2943b0b946364a1592ee236c2ab4a09929a230c2624a0588864d94ab549fd80d600b24fcc5cd0c0927563cb93348baf4c9c4e793070bce175a3edc3f707fa0fec2e18891117e251426294730d8227e22ebd4390bae0ff41fd86050b66173444889fd128a4c5c53b89bb134d175e30585d70bc218142cb85990fb6178c4ea47db900e1f6c53449fda62e29724f8c9b32b7e26e23edd56b0fb64cd24f3c6c11555273e0e389ce93c71e942b449cf87fa0fec95b93070c1616cc2e689b3264e1ffc4e589d10d82273a4efc08d01d9275698b8a7a939f178c0e0419f811a067a4e2c5c70b8626ca4ddc6c11b79154e3608552935f4f842c949ab87564ba24d4c5ef2a69185630a8dac934b468c79c8231221926863e585c30b7e34ea4c4cd9b0ba206942218988933b366c2f585d1034a14342b19335131311340aa90590946129400c497787f60ff444649718d42124a4b3c07111f1258eb71957e922f3d9c48b496182361912149c293037524ee1128237218924ae1cc96c8922b3bec11890d2920b0b5c3f9912891e70974051483b805a04ec0a080b72ccd204e02796048fcb0ed497c47a18b7e1d461aa946c8e8b1abcaf3401980322afa1c6c01907191bee00c8d868df3006469146cd8032317a353c01914291a9600c8d2c810b006404246938032325a142c019050919be00c8a6a8c9700644b3464580321a4a31bc0191255006e00c801a802b006400a463380322932316c0191681189600c8acc8b4b0064563453780322aca282c0190f41132600c8a9288fb006454e441580322a5a1dbc01915110e1600c86f8865f00643f2430b80322a1a17fc0190991089e00c8a8083d7006453e41e980321bea0f3c01914bd079600c89ae83b7006436641d3803226a20c1c01911e504f600c8504805b0064016402587b20f5c10d401f963e2bac1638afc8033076c01281e703ca1dec00f8743044e060c4bb801913ce04f41698a74830700940f381e50ef6007c3a1832f0c6618b40f5834907aa0f5c38b401f865e076c01281e703d207ac00f82bb0692))) (q (ReplayFast.packedGroup 6 0x154c00389c30ba202e49308a708173154c00389c3025629ba003c5b90172001c51c40b9800e02e44e885ef001e073c4d383d31402200404992af137a0cbc2b78137137102e605c8007001e12fc4de8575135a02342b789b90bb617cc4e583fd07f60f34511888d1346255c0d087d71cae00540ab86e701ce266a25fc5db000e17cc4e583f707fa0fec1e6888d1122255c45f87d71cae266c50a89b309f612fc25e81cf014a1aec36289a724be265a2f9c0071226073c4d341158a1a33cc24e926d0d4a4aca05cc007001e25942c0857d0aee26b44dc89bd0a1a02e44ea89d08173001c4b280070fda176c007857d137215dc4de850d0b0226b41fe83fb0bd6110c99a94150efa1e7c0a389a3078e13144ab8959110235c44cf877713e216dc446400d88365c5c26b4007801e001c00685fd01720ebc2fd81cd132628044008987167e25cc0b48153206102e60e68a5e801b001c2dc800f07fa0fec2f99447001a17f42dc80b9248206e409583950f921d7c49081cf14ba29a4a0c857514a902e600681cf017100362fd85fd0be616e41fb83fd07f6129c006863f0d761b04420880f112222fc25f80a51d5a1e1c8b48807022a18642b7884f1452275c16083b52a3d203e2f985fb0b720fdc1fe83fb116a029485584be822b0454427880e916b17cc2fe85fb108216e431f86c1001a0fdc7568787100e1864427880f237d186675689ed1556186445a48418b720ff41fd9446901f1ff45194807955a28dc4ff83b529120fdc1fe8769109e200e96b852e822b1ff455540b9822a02e42ee85ed0b720fdc1fe83fb1402298c52e85d3242e3dec4f08a1f11221e5c1d3876911a6251429787c9020e1fa4b4492148173045454f8a7b155a174cb2592630af63fe405c8a8b0236185e04294530059045630b8213156e15bc5564007801e001c08a8803101e15bc2bb87ed0bb616e42fd8807039e210242ec08d01e9201e92088071226279c31f484194c6297493a800d13c1203e2b785770fda26144c085fb001a2172401c1150ade15dca3c80c5039e298c7568978822b200c08a8a909007176c2dc83fd07f6511c3f685fb001a27bc1da85b907ee0fec40184bf014a1f940da85d1154215f44278987025228a2401c5b90bb60ff41fd90aa8c7f0fdc1fe83fb27a1185e534856f14c5001e00387ed0bb616e41fe83fb0c2e06e449083950ebe511c3e44617800e003c31f86168fb704a475587870c8a0574040819a8c7f15ec3f685db0b7217ec0dd808d0c7e1f6c0948eab0f0e066c0ae86448fb71fb42ed85b907fa0fec4488945109e073c50f463f87fa0feca3c96e111220fdc1fd88bf128a213c51284bd0d82244c5194617801e176c2fd88b50b720fdc1fe83fb112222fca3c8913151e50d45554007839a001a262c7d50fae1df43738a04883b590c244841d070902b61268dcc800f1fb400784c5130217ec003896b001b1b244014007801e17ec26289810bb616e41fb800d000e0ff430b83f907f6098c1da968f018606d44c281070af625fc3ed88bf11a612fc25e852f015a1aec36088351322243c350863f01e21d2427491d88fb70ff41fd8890898b51e452f400f8fb6203c45d800f098a073442088730b721fb42ed83fd07f6073c4488945135e0e541da83af0f9627843648a5c935f1fb42dc83fb07fa176c446895718aa1b9c44888fb0c02251445f81cf10e648540da8599014a030c50389af13d20f8c4898a9a935f238427b956b13c921062ed8107108226bc52388b4935f04ac52f48b5839e298a420c1070b721fb42ed83fd07f651e44488a4711f62514403860111c213ec42088b512262aaa45ad32310b92106a3c88ab00a22104490885dad1e25aa420d479086645a44f6865b116913163f684c51452271455081cf039a29a49208986898b176c08a8a910b720ff41fd81cd1122261c4a28e5311c227ba08ac1cf28f229a2007c8bb101e154c262898b001e29c42a987ef14d62a544e7811503b229047568aa483b3154c05280c31442282208ac553025204ac533400f8aa6203c45d84c51316003c00383dd24822a942f181d928f221744ed8841135e0452262c553039629c451389f30aa60fdc1fe83fb0bc651e454a89cf0d92224445f84c5014a498408c85d1020e276a513c553039629c490b85e32d1e030ca4589db8aa60fdc1fe83fb154a276c5134a3b912227cc45f8a3a948f0ff41fd85bf21120fdc1fe8a5a94431b244f9480587a6201493348bb901e1f6c2a988bb1442291c5588a0114e1291e523821314d1291e5008a470ea629da523ca010b720ff41fd87f50bba224447d89450c020f8c27d89e1242e2972510c55307ee0fe40e78ab1148e2a543a98abd14421b0427c8a8513aa110c2d385132ad246c48f0865b0509291e2a98a75157a1ff452382c094eb154c3fb8a6b14df072c4c54a6b8aa639247bd8a67954a27145164a4786ea383245dc80f148e2a7c2a98ac50b720fdc1fe83fb14ce29ec2ee88bb0b26230c46b8a6b24c204642e881070a562ab2535c553158a16e41fb83fb014a030c26286c913fd299e2a981cf15892986a3982c72479291e2a98ac5101e51e40e78a7a8dfb1bf420c480f901e28e63f4855313861fe43f687f5134e2744acc89ca901f154c4e185b9101d285637380e31f01203e2a989c3101e176c1fe83fb14c2) (q (ReplayFast.packedGroup 6 0x123a49ec79b127925e64d289791e1608d48704a679b7a1f2c0c5c3a3173506260c4818b032a063475948d18c3a2342532cef303023ae207cd31901f1298e9858a5f23e61c8c8fc4a5f8e3e1cb48fa4861834e218252ed3a1051d296e2f586a108861d343a796430dfe07aa343d3750d0d2956582857b1601294e8218716889f113c0338568949308ac7744a478b2e27fc9f3856294830a4432e828a819314340644a1fa5aa1c5c36c8a1e947708540b1878a8b5b16b4ab58154947336e433f94dd26d928de93487ad0cfe59942b447cda9321f32519c7ed1a1128b63f68ca8945711ec2378f0e94531fe43f687f51a39289e6678ccd0812332a3bcc5ed2979197e3a6874b0d2a07aa215c385089624ca190c42b0cbe0c823aec7790eb910a6286856300ea211a20ec459237105762f584430d42107400740bb82b205741cd85a30175033636c80cd09d213645548429027928960d395b29447165c7fa4a218922122c32a8432943f096c1484137888655aca9381370921033e06787a2942301b493b40cf834a174c067849d12f528261eb87a5076a0694abd904921220964503c16302c200b2502c243048a11fa4f9c9f3264527fe2cb8ff293e750c449046d98db21b4409e44dda84613724f8c4a103a525e64bc89a493df1ea418e49edaa023172188c00106210826693855b041246ba34cc6990d3e04f24f4c44b0f3615a24f3c5810afa34aa3aec42525a1144e289875c89c7138c2b649e5ad2a5be24e5c15f20f1262628993348fcb14344c496f8873705744e540b7816e0e6a332c1eb0c661a6c33240c9876a165c28a87e5242a03240a049e19a02213c64f49db837613f495549d78a1a173c71649d189ee4aaa4e7c7051d91272e0ac802c938b112424549c382b2046c0ce49bd8b460e4a4dcc5db109e362c4d9c9450af626be90e89ad898a06ea4d3c28b051e19449cf49a3874659bc488499f8fda1fd45b0490986ae24224cdc945165a265e90e84c493270d7c48242ad859a1bb4156891093230074009814081cb0394016439b819200b20fbc39b072e2e5a0fac1f503ee20724c5c62126950846376824d042225124c3c2db28d52616455849293030ed4b30497fa64a23d2445c91124aa213a30dc88b0c35207640e861a89bb57dc26e49798492576a497cb85041a2e9a477c6c10d86309a474c12701920462080c10111d11dae3b5892f11dd077e3df9290800f001c0ef4011800e004245ec0071179186e003861a91df001c477481d800e207240ac007102925ce2df87690f9925ae3b78775070925961d39242921f47b4aca91b891f3106c4b848bfa4420c9c96648bb8fea22d63fc8d14911b0b6ca054841879659aa407c7ed0fea35522a9c7fd0aa51f8e3f687f91a2d17e6927828b0bf20bb413f47918bb61fd4a594663841a0d6416590be865f17bc3f1878f065d18fe40692c08be71a8447c4553a4d61c0c3c78e2503d618cc34d874687fb1ffc0b5438f84024aec1c743fb86f22cfa0eac6452cbd04de32a8284800f001c0e481d4811717bc045832f026e1f8a1fbc7552a5e1ddc33187b52b3a0bfc67486f7155221920ecc79b0f2204f20eac553000e07540e38a7083ab001c2e3855307ee2b142f1800707fa0fec0ec888f128a25744898abd0fd6395c92281d4897f057c3c58d2f2a6236320ecc55307ee076456243f9893a4aca1fbc553290229c40e3800683ab27cc99e8a108173173c529400f88861274ab440078aa6001c4e1800f07fa0fec05c8aa50b7e075455885710ae61784542898b112225141fb8ac5101e1fa4511884f149228b417283b302521e1c0ce81a3269e055c05b808487ef0fec1fe8553000e02e455281d5156217846718855001e15cc4c58571150a270c1098a710be60fdc3fb8abd0d42539c52494a701a6023425f80ec87ef17cc2a98007138602e4552800f03aa2ac42b9898b042629c41fd83fd0b7e178444889450ae22a141fb83f9109e54e4516875f0a4a04a43dd8fd909023f722f9c553000e270c05c8aa5001e075455885731316084c53883fb07fa16fc2f08891128a1fa43fe884f2c922af451686c10d8604a454a87a313e507562a9800703aa262c31f85f31589032e2e980ca8c7f001c2a9800f01722a940ea898b0afe2a1431f87e907fa0fec2f183cd19c6255c26241d58c7e1fa42a9800701722a942df89c303aa2b140ec8945109e21020eac63f0fd2154c00380b9154a28043fe8a71157a0efc1ce888d145a213c0ea8950911b154c00387db138518fe2a9800701722a944e1863f1316203c5628a0105824ac43a98a7107b2292455e8a110fee0b3cb2c88418fb628b2407c553000e02e455285bf07fa0fec2f181d919c625144ab83f314e20e743f787c91d06201e3af877d0f6918fe003855303960fcc53845f39402072c53840cb834a12742f58cf3019616c406e80e10a2a00b20ebc5eb0896075c2b494c32d2907661fe83fb145502e605c80070aa6270c2e885f30396076230cc3b5018606f20ecc553000e262c2a98007138606e41ba8ead248229c472484bf152a273c2f085e303b22ac456287e9058117ce7fc8a70897f02942a9800713860fdc1fe83fb018a030c54a89cf147502e605c80a50aa6001c4e1812b131617441fb83fd07f6072c53894812502031456289f3152a273c2f18a648173) (ReplayFast.packedGroup 6 0x7a606183b503d2348492786270d5e038c4e7c2bd2ab603aa3bcc4e307a2128c0e686350ef1214616988508ef30f440e485f1183e2b8c99e8a4b07c6251490e8c550dce038c15fc2bf06f24bc2251c1cf039a138c25187e90ef21fa44e784170fda2ce24e7c7ed183d128e27189cf0945266e04180f2894729540e785dd039a138c2518b3915da0f344708945243a3154373899b09ee32a428f499b8142266a52ac4e314aa356c95692809a5b1fe459c4d2b8d36285a251c4e3101629542514d278ff232b2691c7ed0ff2306a251c5eb0e0e519c3a6874b09461a6c3714d21876a030c92786db1a3b0ed412b80c3148133fe12b890a907720448fe41e987aa06941da825701860c2c48584c7036a000402780df10c220ea0efc3d5034a0ed412b80c3249e29040ef81eb03d25422665c0db01be00b22fcc0e3098f0f540d283b504ae030c2fc84c6995b1fb45dd492387aa248a654c0e32a293176071870724b12a7e169916a94fb13ec9da4a7581e203cc02080d094ab0f44491c2570c85138e4918a0109c5279e0e681c915b516b61e189e689c7138c52a85ad039a2c0a52ac4e314f9279e10696808b5b1fb40e684e303922b6c4918c5d169a24444ab922107c62bc4b478b47109e147458944e389c616b40e68b0c8b5b138c0e681c915a20f3462e85ad0fe213ec2ed89e715ce0f8c9da8945243a3a0c3be899d098a29524f3c1cd09c6248c0e48ad118ba16b43f884fb0bb65a3c5828a750a3a29546c58afa8b5b073458544e3839a31744cf8c5d039a138c5b084fb0bba32b449185ad15f209341648aa107c64ed4373894d10da23d4052971924c22a7c4f345ad839a138c62e8b6109f617744918cad2d1e2d5453a851d13ce362c58e44e38fda176c65483cb0bb6073465681a518ba248c66584f7037629d4575894510a648743eb87d50dce1df42d684e294eb110c1d79281018603d453a860d0232020c02180dd263216941038a5c999731740e683cb0bb632b42f88ccb15d62bdc4a293b5243a1f543be899d098a5c42665cc5d039a176c4918cad075e17c494080c32d1e165c08c8b53177a147458d89911b1649dc6b697108a3b030c08c92810b3255ec7dd81210c6a06b41c094570a3a00b244ac5b7118a2254a474cad98ba07344cf8c1f0bb607245718ca989f6326e36080d8992f0ea45554c6f87462aaa636c1c915a5317e2bd8d8a98bb244c49144e38bd6110cab595150c1a138a613c2c503de36ca60fc1c915c9138e2d380d325fa138a5d3c4f70c012d163f687f519292d063fa8d448ccb296cac383210cbe1bfc3324b2d875a2ef23eec0a52e31062e1d4818a853f1b54a2c429d853a1f747c4829f1f092c0687b822b23152baea398af694ab29542c0857d18dd279e4f38b450af62d52566c4f709f634d2110c2210ac50a768a690fb053a3e82555c7eb2ce103e63a180f8947328e451b444f8f36113a006c5cf0019075600b81d494bf1fdc55543158e62297a188c31506210abe16482ae87ef1ff41fb49ab879e26aa287c7bf0a1d239e2b988e6959728a4953456b890615aa37ec7fd0df92b1e1d593fa8cdf0f5433740d987960362562c7f72491192e1d8864a9247073c4914abf8dfe1e6c2259360952702fc07a492392460734597492392462a4c27b81ba9527073449184430bf62acc35084212a56122404191691526187494d8614957b03740164ab78cb61d3a559cb2f09f62cda558c7ed19fd108628685eb08861a8499a9643091210840ec838524252abe3f68d10955b1fb466b4aab8d825922554d4570b49103e0619412881b103c206881c954b51cc6044a9f8b3255aa4c4c989011d2a761638af6952f1fb46354923839e248a547c399193529861ce8a60924707344914a09876a030c0da80f11373037407085a49247356c5978aff0792177454f8a0916722a3c4918a9d166d248e5988d5b153e17744cd892313722bb458783b5018608740da80f100ca03742d24a8f952e26743cf8b1e9247356c54f85dd166226e4587899b15da030c52d957b01e2248c07a499ba76a266c4704a098bba2a7c2f587970ea6267459b8b31151e2bb41da92810186165c0da8aa51b162c3c5048a46954b27545964a8fa76a2a8459686e713aa110c5474aa1874e0b249124a9f8fda1fd459c8753166d2a7636080d895371b9c4ccc49509e1026e04d879b13311476070851c82670ecc09981b4952f0f0cb47925b15da2c3c1269473074e4c22529c6c1187d2926b718947ab0e1dd409e4915a4d2294cb7c41fb808a010c4a381fa845b245489490e1045a3c2a48ac9150486292254ad5052a8908a6114805a9527011c2194a53a4d25b0a04dc4430136294a346c79b0d192a469418f7d0519294e22185eb2a2a29d49b38a52884b173c212853a951f169cab44a8b873635b2544c6af0cf21cfc38b4229a5124314114914893c736e4aa2815f13c52a1e0be902a950b1944b004a81870e04142d14667a28e199c8c442338466431241cc5ed107129f60e68b4e94f7446c8c5822f21ad29e6a8892d094ef011c021853a9313019c0359414817317ac05c47a58bd620e43d2898905090886110856494eb110c84d46158c2a416c863822922a129c6b03829094df3bcc88e8231218d29ae88e91510466431a534d147229211bc89649a58fda353a247c1a31156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0c3fb85e707fa038c91c9331169e2d1c5a485e30b7e142c4588a9b03810fd636185e7247250a45a38b4f0b7e0cee37688b0864704cc191833b166e2bdc0d98b0b0b9a52fc2e686c9073a170ca3989450bce0ff4071923926622d845a98b590bc622c428586e71332224219dc13306461b0419d8aed15fe0e9c2e183fd01c62ce46da83a591621b9c49f433b82660c8c19d85c30d82071c56883278fee0e742f383fd01c648e45728add0bc622c437392a109e24cc424a832715bd0ceea528132864f142c0e04323853e0c8c1e58db1064e2cdc57b81b315d60e74364824d1b6629844a2894d11120bd44368b1b14a240e2193c5c30d821bb419388cb15d90c9e37686c10b860fd2191c32312922ce2191d4a5038e2524572430d864e226214fc29f153a2cda14fc2cf05922bb20d9cb37038e2b8a0a2c2db10ae0a843ec41338266244c0a241ad8e0a37fc3ca9482826704cc5a585c3166a0cf41da80c32d1e4a040da8b51020e06b41f383e1053e2c9ca368b1905962c240d980df10590a7e59a81ad02660cf40a281df05962c220d6c133067a2cd41df80c3076a0e745a585c3028a06b492781df115e1aec5af87ef0f9654f492641ad82660cf4b478b5101860ed40da8b35077e4a041ce8b09035a2d7c2f187ef053e2c9ca9e965907d22c6444b832328550a7e0d68b5f166a1fbc5848b4b0b8604cc19e83bf01860ed40da9281073a0514186835f1632178c06183b5053e0c8c45887d70d76255c4ad829110ea092c1c0825b1032079c1b643238dce26e4950430d9696170c099833d166a0efcb478b51018605141ce83e91036226458c92212af60a7cb248f4f086612ec88b41ad8266154c0a24133966a051409987ef16be4f945a5814515ea2cd409987e907ce1fbc5af9455164e0f9419e839d16120934106883f05b20b6c58c870307662c24a2a8b27049a1b241ce841929a206b4434894504ea549494c41ad841a21f4a8e833a82672cd457a82d1035a2d2c57a86c90b862cd41ce87cb12a220ac1df833d028a0fa41918b5f11621b9c0998b2706a6100458c830d1462496c2639136826704cc59a432396962bd436485c3166a0e743e5895110560efc1f481ad28aa54f20ffc169202906b65a58af5166a0cf40d68b5f02660b440ff41b38b3206cc2d280db11e507fe36485c3166a0e743e5895110560efca9e83e882670b4436485c3073a1f2c4a2921d1d061df445886e712a220ac1df81a507d204cc58483d506be2c641d982e503fe41e49a4931d2636132418e41338d92170c1ce87cb12a220ac1f4894d10da251412690391b66222405282f516320ecc09981b525f2048495080e1157906b63fe8145828a0c8c99e8b09028a0c8c5ae8b4b074a2d7c37685e315560e8c1d48b1915c244440618fbb035a14740b494d1059a40421d2c145167a0c8e57a8b4b0f522b841d285c50d5e2d7c191814507a22d7436280e30fd622c437382be8f530514a5083228d5f0c8ca4881448a0b200420b44c788122d42191caf516ba2c245a586c5028a52045af86ed0b860e9c3f588b0828b0cf41918145076a030c9278d210c4e1abc07184c7139d0c8e59a8b5d161205145a5832316be0cf437687f3250216cc36083f5873a22c2191cb09067a2cd41ce8b5d059e0fd45a58daf12a220ac967894510de05140d283b525021654a9e839d077a0b3c1eb87990fce1b9c1b68893049641241af8b18828b2cd45ae8b4b15ea1b1416a814516be1fcc370881122d505160a28af516ba2d2c36294cd0dea0c8c3cc86e129a254f480d414596122cd457a839916ba2d2c19e81451bc22d7a0a2caf51612093459a83bd07322d7416a8b4b0d8a0fd46d786e11b6629844a2888903da0bd416c8b1907660c6c3ba876f0a0a2c9c1948ea90f52051417f45058f3214126f0c5e31555377e56a878315bd248e4918c5c9bb3172429e46d58d361b543a7465f870a197a6e9d595253e1d3a6e5c3b326ae04846e4c64525f137168dd91eb08e23ca26ddc4930cfa122a6dacdb116721fdc5b04db18fd61fbc59b4daf96ba2cd452fc5c314bd36b634d813c9b1b1fe43fa8d069107220c2d642778d860f8c992827687bf1ff46c6414d9cd205341ef4dab84ba00b26d3c04929c9368e3fa8bb89b3f4a5c36594df108936663f68be49b230b6c4b44d8fa4d61c0c2f7921305fe1a6c3a64d8d85ca0f5c3cc8dff0c95361e162959e81cf1c1c0734d79886a426a6b8c2cf16e922be3fe88ae9adb548c6f84d3591fa4884b104969878625a2013c7bd07b248fc12b83b1004e50b406d86f903062a345924861875a58ba0dec5d101860ed40de414190c205024b4c35d12d10f7e3c183de81f703ec2064cf585a6489a60fd57511f509de16982769567038c00580f2837b3cf40de81231476074c2d194569477038404180ee933703844cd49e7a8e62da2325c7b906960d2434a94dc89c707a427181cd039e2cba185c30b0722192a0ffc79f07aa06941d9866f05ca561c83c8a3b269204f40b084c92b5e07fc016831b04ba0c423bcc4fd19e9138e3bc94a109c51de60f489e687f7202c1e8864307f63172251c10728f507a60e684e3039e128c0f487e90ef22cdc3f884c316711de627183d10fd20b044cf41e989c6533425181cf039a138c2f887791ab62acc59b88110d8207a452ac6e123f9) (ReplayFast.packedGroup 6 0xdfcb2b8b832a020e044898b890cce2e04aaf84fb121a06ec2bd840923712436755808d0eb20684096839b1bc60962333c4031ca607245f583ab24320dfcb2b8b8312262e240638a9510ba06ec27e857b0ccd100e5f58ac712262d140e485dd0b722a8c2018b6317122e2c5c183a70d860f8c1e68c53116225140dd86e710a6487446c808d0342051c26281c3170a034c4868bfc88072a8c5f58ac712262d142ee85b91ef604a43ed87a90eb206ec635857508062b345fb96a118fd2b362ba85b909fa39dc3008c1f17d1100e5a28c9519022b342014c6b97e632346418c538af639da5f5ce8d039e07246358b7d1ca63dec3ed87a917d6318463288e118a53a362ee81cf03922df41d98e3b1ca63dec3ed8c6317d63184632856f14fa31a4aa0837f2bbd29f63fa8a7c9d171e5c2b487b704fa27fc26d84d52b6e455220fc41f005904de04681368dfb1bf471084190dee251a73bc5b907c613f49fb4b0ba4320dfc1d595de957b02343ac8cf3025a037455e4afbab8e48ca2bec57d039a2bea065c0cb0f4515f6745857d039a1fb4747457d9d16244c0e68b0b0bba3a342718b03160e16dc27d81c9158e2b44586925b0afa180447d8405243a39da747cac716193a360e681c928f22b42745c1cd039e2bfa744c6bb2bd13a1e6e0833c97f32d8c16a8b88880717645fc8403191132de6029473196d3a163bd8f831c09100e2b784029d031dd4142473b859a1a4439d42e78baa0b9a493c2c9124d2a9647d88fd243a48847348aa5199933de2b7857519ed39f657683e3166d282e6e38155022b045450545778aee15bc5aa49278bb61bb436289269cf3031c36b96d313ed39de7348afc9ceb0234a954e6795460ec4733457d9cea15dc2be8c829ceb2c142b78b069ae30b1c6b84e7392222aec7348bdc9ce355c46e54e6f8f0639a446ec8dd1be123864709255132939b65bb8e6916cd39ae3c996029ccf1ddcb2b94030f761ed417495f88d5b1e643564cdf818e1b5c66f89f69ccb2c9c5af878316ad398e1cf83c904cd3986131916b293a59da725d64b10e6383408d83772b1a392a72cc5e302a61e0ca1e42fb8b8e0e7c0558e5928e625144a7888910520bea26fc2db078658f426f4e5d818a03c272dca17057536260d18d890f7529362e78a4c9cb31b2405595c528e5395e1d794d69bf737ec829868f1f064e247024275ab5609d24a9c84f0ed204444a94e558742093492281ef0d864fc2657c05b293a32ba728c1070eb1143eaf4850f0db1393e1d196389c8312742e7928f261e1d5a71fc3d70f3230760ab8c1c98ef0e8c3b485bf1c82142c2b88c769adf0e8c9108d6e801b106c00692b29bfb515c17acde701d9003624f84d92ba20032133c24d0d8638fc17a82671bf9393620387569c9700b406d9396865f38d41974e478f4639162e980ca9c87071c5cc4e418ed2533a71fcb2105f238fa51fca3f151d38feae58274917f22fc44c4e3d87463782037c06f09dd38ce1bb93b89c63005c009816c9c5f05bc19e4e2d81860cf2178c7fd05e20bfc9354dc585b62c82515ce2d14563712716c46908ea11dc7894e2b9e525abc2318f1a9c4f0224041802c9207240c02d434784b200b20f9c1f3068d387e70f8e2385ae0b2c6484e1f98ce0b3468c4e1d802604ea70dc0e308fa0af24e2c081138915b62f5839b0ad9386616782aa95df0b341068aee80f33aac03c8081030501e60598eab0736551403c81829c2f01cc0d0401189360042708d5c70331383e383862a9c1748b42d64e09816a0792703c0db239d380e175811f284d207606b80d51039289651286369c034cbc7c180ea9487290c9168c7094333a0c4ac8881143113262648ac29bfb0b249a94dfba23e4e3c8294df9884e135a6fbc3d710de2364155820b2d7651849454df38bc654da4bdc5ef01c637ca03fc45300fd032e2f580c5034a1274065897a9be71c549ae4d6b89f235aa2c8c4f90b2137be07080ee9bdb095c4d84deb873a0d4c45f96e89bd30d7ca224de781c200b26f1c0b303060e6c6dac08103412bbe2f183cb02a61e0cb278aef12b60dc49f749e589f2034c43b8cfa8fbf2284b4a85eb0fbe279244dc3c1113536c652281a09b5f0b6c1a996529697057c0d04abd803606823a2d4851b72086c3a28df8956b03d454ec1a10d4a068a54dc25907352946756812b148a06721b6c36d1111273e0e38be29373071c5f0499987ae58ca479c3e711e5232e465916a91e70f9489048cb87c246a2457c08100591ea617295e28f2b0234b7046bd99d21abe046923280f3038403c46ad87ae4a2c84894df0fcd171627c95128a3b0d0ca7144c9aa36131e08e812d0059096612c945684a7125c37486bd04a61ab225dcc1701562eda256c5f30e9906ce1d488b0826706cc98b8132889b0e8c1d48ad2864f552c2569446836704cc99381b283831b240e09472864755dca3941c1a75225320d9c1330382506c0d9941b06462cbc56b85c30d820ea44a48b391b6a178c4588aab0dce514457f4323a83612ec3fb839d2836170c36093a3128a4874191832687eb113404743278fee071c572832718e20fd2191c39d0fee4e8c4a8882b28362ad4191940707ea0b3c1ac92ce8977071c56d43fd838e2b921fac1c715a10c8e0e38ad4838304cc1918b4d165e2bc41ce86c30fee071c56d85cd07ea)) (q (ReplayFast.packedGroup 6 0x2cc41d982ad166e13ec53e860115da23f406188d5036a041c090852b04b210242d2851f01c2389c07647918c4218743d344f38bb22d3c2bb8a7d15f113c62e7849d01c2037431b8df90059123e3de85ef09e50ab63fc87f5166d07f60e681c915bd07a60ae8913001e05742be85dd079207340e481e9222207f4729921917ba0f4c5ef86ed125e0b34156879101a6000c5e541fd96b22b7ca3c8b4909f61b043fa8ac701b22d6a0f4c1c9039a0f241d5848f03fa07a461b8bdd1ef604a43c38d3d014a2fda0f4c1cd0392123c0fe8b0b16e216e456381e8891f0f245798b5915be51e45a487f5124e2b1c5ad41fd8fd2487c1e9880e83d32a6c5ef40cd9c8213c2007c15d0afa003c48984a703d20eac0e487db140203345de83eb06fe0e04a809657152a557c2478abb17ae07f410681bb159a560a247c4a703d22a543ed81c915ba17742db84fb19362f645d686c1041a0b3486090bf218e148c2908fbd219e488c18b8942819b129c0f487db0392280456e83c90bba0eac0668b7517ca51cc1d3824d128a253c444921d118a0b6457d8bd713a226b2066c4a703d21f6c0e48a0115ba17742db8aa3091e2ddc5b786c11222255c4ae9221118a1f144e8875f019a06ea247c4fb094e07a43ed81c915ba0f242ee892705922fa40dd8823011a110c066868f091d2fde1268abda8e60e9c364854893af27a4351400f82ba15f4007891313ad276e07080dd1155275e0e489d70fd2487c1e98b411ef62b724ebc1c9075628044eb87db179e2f445de8ba324320dfc166820d2cae2a5415690c71792034c2bd809b0375275e755897f1ef6275c0e485dd17ee2dd45bb8b6f18e225744628abd13b5307e65581ba97ef3dec4eb81c90bba2af40dd9505152a2fa45fb8acd15760b1410690c697ef177427e867a97d32f946298bd896831fb45a04add8fea366250fc0f301e2020431b42af81ba006a08ad4570735003e0ae857d001e244c0e68a01133d003e48981cd09c651e40e48a0115ca14043768c7112b6209c0078add022a06ec27e873a801f0734271947903922804572850118e22574462885b12b621d42ee83ab13b6138c2f594790a0207340e48ae519e6003c22180d301ba0abc5618247028e031c50f80f50d0256447134bc5870a19924d2c7f513492e865d28b671576314c5d04afb82622bea4d9c6911047208c1f1497f818e03d412c88af810e22ba431c63728ad1d363ac808d10ba03cc35281a08ccb1d2c3a6869503b5158612682c912fe0f8a0aec57d02ba01e40e78d03121a0f240e48bb5076604a47298787182a029412683a70d92152494c875f15064b0c0f682d910c515264a2894d111221b416c94eb04f50ce60e68b4880f3057405d857d039e138c45a80790fb60724656407989c622d45e285490ac20ce427185612a0a3aac03c4339879217740e4846717662eec4f389b306710d1e43694c880f3199410e8087010201e41a345618eee33a409886a1011a067ca7f856109212f1627187db2d590ce6b5693b50526138c0b78453011a110c10e91e3178a3cd402c843b25be0ce25e2c443011a12447b595270d3a51020aec15d178913ae3fe849d1b2a1c0c2f7926b1c4a0384275878f0be62fa20aec0bb02ba1fa40e481cf1b821bf46564beb849a0b14a4d4be983b61d1a37fc5d31b6e03147d3415d817617c4ac38e871d56275c5a2815d03762fa44b586ff070a357c0ed869b152a0874040877b0c6e57525f4c5eb1d564d746078be781ba131c45581a2968b031c42e8e78916b1ff437e40bb81761fd445a87e92b0e28a4424c4191d02388205dc0bb1092073c68a4849817615f45f38849039e2d12424c5dd039e340c48685b909f6394c3c38e3b0d8230540528d0b049a0b241d393b510921484ad64be781762f160e78dc1168b07245da4acd97ae15ec5e248ab810e00b205dc0bb039e2b3427187db11552b366e088ab83922ee205dc1cf017515263ed84e2817715f42f885dd0176138c0e487db0a9213ec36088ab01b22eea455c5f109c61f6c2a495870f2e287409b8b9f037633a4b678bb3081215ec8b991c7065a2a54873475d8a4635a20fec5eb1d56561c221809b011a033424880e12a4e22ac34c818322d23ecc9b441f98ca61eda066c4430136023424580e101ba45a4263831e817717742f881c91d0e370475589d71766107c0dd84fd18a615ec49b91f11022561c75581f9076203343878709050a251c36c81fd29de02ec74540cd818e096424e8f81181e55a4016844b019907e63cb87bd0bd6561c3bb850d1b36371c0fc84290eba379409e4a9b8d860e9c19d413793aa169c09b49af818e0a3a486c1cd1665107e221808d19e6122c07080dd083d1de627d877891bb17aca51457d8806073c621857d1226313a2bec403039e310c2be81c916f2490462488dd189615bca3c8c472dae0ebc2ee84fb042631443f8860111f648747348bbd1881237620181cf1886244c20181c916f2073c6218c4f11ba1fc41098c5091bb100c0e78c4303922de42be88dd018621e44748a9b03412376201857d03922de40e78c43042631441e68c4f28f2311c9208c490bba2f9ca398c53135e2512333c0c710b9100e2be8beb07562b1c0e484031ca62cb45c58b7b24320dfcb2b8b830cce2e144ca878302a62372333c4031ca607245f583ab2432) (q (ReplayFast.packedGroup 6 0x100e73b81ba82bb028c54640fb8c1a187431386dd09b5017617985dd039207340e7815d0be6017400f8aed15ae0f646e0925b09c62cbcac58a7d2a822cda02ec5f3039e17742018dc124b601746098d0128e61f6c3ca894f1a1606ec4628575174d017620187872476165409485f31b820ecc0ae81cf0bba03ec3d480bd01621f6c3ca81bb0af6314c02e85dd0aba341c28585dd28e629f44a28c0d10a62364a53815301a635e42ab455d9a2a29f468140fb88061e1c052923b0b2a04a492d85f31b820ecc0ae81cf05e6277460887a9017a02c43ed8c09182a251c01e8c1900bb1ff456f965d00ba577a01ec1530a16177427d86c10c02225485988fb11fa253c24c849710a6236446093a32596529c6f885570b8a13041b48761007a1e1402f80fa80bb2d0c040805c880717cc0ae81cf039217742f8893715462ecc20187fd0dfa2ed42b7855d09d619d22aec08d0d4236242f44403839e07242f98aa3176617c449b815d0bba2ee41f18c53128a06ec46c808d0342051c20189ad1ada2ed2201c1cf039217cc5518bb30be224dc2ee8bb918a606ec04681a3020e0574179840303d20f24164855d043a2e7a33ad6ad05264ed22f9cac702b91576126850b0ade314c1f1856114fa25144a5894d112237dc46b886d012e1ba42958a350936228c850421d8bba314c5a4415d839e07342ee82f315c608741d98dc124b6057400f8aed165e2ce459884e32d222434ac589451296142c57793b51122235c58f855d05ca038c083934f2b8e03b20aec21d24b62b8c6e081cf0be61ea43ed815d1826340466788e11a15057610e8ae30be61f6c3d483cd0f0e029491d85990b2a04a46e083b3039e0bcc33a875d02ba2bbc6668bf728ce100a0aec2f328ce05723aec6750bba17c440886e10eba2a942b78aef0c02335427d8ccc8ebb340c68a86c914fa13ec3ae8fe88ceb30245778c148be71e1c052812924b637041d981cf0bba306c6848d110f521f6ca398cd71a2e25144a783c502a615bc285885311b223145fb8abd03862ff42ac89d1049e19d4410421d95c6073c0e482f30be20cf449b8bbb074e2a8c5d98afb08062a6c5dc898516ce17cc08e821d0c6e18ee04092ee843b17c419e812d023a08740408d250c4a0374a2b94d5093a25ac85b92a109ad087610e80ed1bfa017406e801b07025b422f9c5f1067a073c0e48aa317660bcc0f48aef173e2d9c2a284030be61a4c0ce45f38be20cf40dd85f306f20dd41728937049a1774a2b82c50c7602040438b0b005918ee1e6819901da051c65880d31b9a2b0c37388591266089ca2745f385ca2a8c18e83191c2225ac85d869302b63dbc69285f3043a18ea5b3c5f1067a023435094d32a552bee0e781c915c617c419e8aa317662eec57d898501be04747558bb515de2e7c585c1570339037e0518a1f01be18dca1d802c930b17c419e81cf03921774b5689e7128a253c90e88c51d0627443be81bb011a1a84a7f898503452bee0e781c915c617c419e8aa3176624dc1d38bbb0bba20445dc83e30d86314c4a288b103764874373808d1d06068c3be8ca9025a53cc1028bb50ade17a2571c2f307562bec58583ab05e62b8c57dd2f1003d2b8e48981c905e652a4551840315c62f5c5b78a9b17b12b8e17994a9080607a455191110a8a072457d8b6715c62eb44a2921d1ce52d9e0e485dd15de2fa45f28b4983760f8c2b08945014a214c595c9df01a6529a57dcb7715de2d9a579c1a70a22123a577c1531cdd13d648084f495c70f8c55d4adf8ffa52f2529ca5318592b76619856f1871251e609856f18291c46a9894668e171c143fe874a882b561c3cb8ec90e221c2c20a8947159b575c3db4aaf8d422aba558c6a1011a2abe221849084bb051c12e4aa99a0615bc68049cb8f3e272a4d6d5870f2e3b24a79841484bb22844d688a680db01b4ae74235a19e3be411a915e81b71fe455740a384ba036c25080b501452a3671380f301ea037c31b49ad8d1215a24bcc0e319e5250e3fc8ab0925f1fb46964927883612223f8c46123bd1d1632994ca8e5b36acac7405d92f241d402e471faab21cb438f872324011cb6902872d240515de12b83b11519007e0f4857d003e244c00f81c9158e07342bb8ae515c61fc4376955512ae48841f18acf165a2bbc56a4577803e2b1c0e685d924b651e44cf87450bf615bc2bb8b4719362d4a3a2c01f039a16e4563899f24b60f242ec89270e8a180427d8b530bb216e430084fb0756142c4e881bb125e18d4061899b07022aa40da492f95d62bdc4a2894b049a0e9c364889111ae0c9c2ae81070a911d16563899f11f623f490e92210e8a55547348aeb165a2ca23a2d479158e496c2a28b6109e62cb494080c302d22cac2ca8fbb02a61d141669686924f51e42dc899f075617645a78b4d2aaa255c4ae9221118a0f8c3008af109fa030c0dd82591336203e2d281b487bf031c35d8fba803f07342ec85450be2356c743925b0b72073c597855f1662142c407801f0bfe1fb459c83df02d22c7c0a9902a803f17640e68d5b0be23a1c2dc81cf165e151492d855f1662142c40783b3124e2ce45048aed049a0e9ca3993b50d9225144a5894d064e487444888d710da09e413d8e690aba007c0f681070be9249e6ad925b039e15142f8855f0ffa0f7c0b48b1f02a640da407c1cf24b6) (ReplayFast.packedGroup 6 0x93a149c0e327b508762ed86090375025e00889130526087404b84a70dc2004402e86c91cae07bc853429380ba025c2ee821d002252842be829314fa32ea149c5dd00ba129c17b85b714fa32dc66083a7276a25342858327068d087602e8097043a17740e4829314fa2f5a149c1c90bba29f42db93b50526142c5ee4293a8e625144aa858e843b17740e48a7d173504ae55d8aef17c9025e00889130022025ca3c85b9025634f40ccc3af28f2084c69f92f1153631ea095c01128f216e41d7812b1a72084c69d92f1153631e2095c011042600442028011075e51e4978812b181a315c54d8ce482572bbc6a2821d1901025e0088913002201740958293290216e40e485dd012e2f245eb81990805025e427894510a6025c3ac808d020e0684208814702ae2f2c5ef8ac30286034c2e240978bba213c4a6886d1296235c4a2921d0ed20e7c20181bb17ca271c5ee83cd06561f54285877f0f02224429486ab081622f448f849b03de1bcc04b8d86852701740b681c90bba2e840848bd71cee2efa084c109109d04ae00894810255093e0e48b951736314c5c8412b80ba04ac0e485dd17262e545cd8c5317220666046893310b904ae02e81c9025505b63ac808d2d1a068407e816c82572e745ca8b9715de2e32008c1cf0022177402e8bfb13ce3044149812b033e304c427894f118a27440dd808d155e073c00885dd0526279c095819f1826304402e8bfb109e253c46289d1037617c460c86e10d8213ec51e412b8022073c14981991832093c128894702561d62127c011039e066460c8c150bba279c60885b700ba2fec14981bb09ee15d462f8601182623ec0958a5103724cfc46c8c0909b60dd429d81530ffa14242cf94c50ab1066600881cf182a17744f38c110b6e01745fd829309f658844a788c50c02251c2ba812b15ad039627b824e80bf02344b8401181ca017c55880110526279c02f819f039e06642ee805d037613dc9da84f7194207bc02d8fa91f064e3c515419980be039400894730d9225344a788c3118a12f455881ba80bf03941498011039e0174a3986c9129a230c0cc805f011a1a8424984071f5209442fd805b0982029475681ef1941094604689ac80bf1774a39894b10f606ec27b8251276a15d4685812b14a24cfc66880a51ad2017c20393ae84a313dc65185dd049f15d49da4199802251cc4a788c5129a230c36480e5039e017425e81bb011a1a8424984071f52066412785fb2d6d093e2db8e510a6106660468ca30ade26b2089c24d1129039614989e701ca067c0e780110d9201740898ca71a1e1da4a39894b129a253c43d88c3118a12f40dd808d1696017c66a41138526279c072819f039e004436486e100ba17c427d9473129a253c46188c5033212f40894199994251cc4a6886d074e13ec36485f103de0b4c51a922518c61b9c764883a822728f40dd40e593ce1b841498011039e0174072812b14a24cfc052932f03321b240898ca719aa06b61aa81ef20e5044e2ec8adf14f903960e7805d022603940cccca304ee3452072c1cf00ba039465082771a1d03962ec81cf002216dc02e856f0a160394653858f28e64ed44aa89448227073c05281131a1634542ee8c530331044e05281cf002217640898d0f14fa15d40ccc85d0375044e2ec81cf002216dc02e856f0a160394653839f064e4ed2072ca7d002301740e789e7052600440898ccd1b0a2d2c4e18069152a021c32280e48227067c64f8d0113c204263b4894b10f6017e1cf81ef061100460e789e70b720a4c2ee805d193e340c0088ccd14a234044f08aa908221da428589451296362c08388d911ae14a42038759037611545fe8555028e1df40cc834d120207bc7c1800b1b0224c2008c1cf13ce340c149805d193e0e7c19282db002204ac0dc933f06ea0de405283552ca6342413b8d07035a503463040119a06054c64f82db078a16e41cf85dd14b234044f084110a1625144a781130212223c42988d91112070c5fe824f04a2017c0084a3d907604de2f684432c8604da4f9c0811ac1163e51e9472897b13dc2db840913a2163c25e419f82564c8c99f804d016227cc1cd819e95bf15d456b41ad8ffa06b256bc75903752af61dd96c4954b0b449fc4a8d8d4249ea184c3550611279e4ee82928a631da442792d70a612776706837910e6046cb2580c51c92515c6fe80850dfd0a4e0e48292912b0b14a5b4293839e2da414980e316fa093444a8bb100ba309c5c74895839e01745c78b690526038c5be82c5112a17ec0f7967d20b526b635096cc930b055c70144eb8ea613aa49ac7fd0e0a37fc3c7866492671a4c0d048e18e064a8408b87fd05e21a6c9f987468fb31b9c70341a983521f62149c29300ba21642f88937112a59f40f785fb1efe03cc50f800b02b24e9a149c05d10b217c449b8877052607bc700805a91470b4440d489590b217c449b967d2d6d21660e781c9171d2086b3483d5183a00b23ecc5cf0b621284526477385b60d4c97f453b8256174449a853b0ee65bca3c2c6c1182104be09784270a7d1d863b089e728e658844898b748ec32db45d883e312262f3a17dc24d05f51d761aa87d886670ccc15446fd858e0d4c44d44118ade104233ac2db141917ce2b78d8a8bd335c45fc405d8b7201722e2c0c1011203b22aece6d16e1136e60d8aa51829)))) (q (q (ReplayFast.packedGroup 6 0x13062de8d6a897f0e844a944bd877a386224dc7fd1b1d05362ef814c889316fca36440b872e2af20cfce49033d0ce6271833888070f0c5f543f999be59f21a3c5cf15e50bf672987a8855f02fc2bb400f8a8a003a149c0e111b909de2ee8df284b316e409941e98afa313200fc2f3003d075e17981e8833702cc12c41438f36075a093c595148d022e1ed89bc80932e0c2bd8b7e8023004448980110092022c0938011009249040cd827700ba07242ee8b6516da2ddc5ba86c1074622c4555814284ef16ec2db8b6c8337072409380110092490413b815516d602e40cd8b7084ef106c3ac83f913e638220cdc545024e0044024924101162ddc4898b750b72177427e85750c1218045b188fb243a037c4c2855c824f072400880490336490402e808d12261d640d0811f05261b8413b8801071e0abc0938b9a855f1b0c79f91a9047a42e213bc2af00220124920819b011a244c0d08759023e0a4c2dc814707ba017413b8b9b0ec225144298ac3057f034c0794277874e1b0c1f18a9b1162251437388531586034c4ef82bf014a09dc2be42bf87a20afa157c0490022244c0cd808d03421d6408f82930dc2177492083dd00ba2e745f283470ec21b0c2fd894d104e463467a8f2a8527106c006848b00ea18da133c91700b5066e0088913033506b63488bec833707240dd804900ba0e3c02e8011009249040d681ef0336099c01793bb03de42b483787af06aa42a455d8303079e3ed45de83770696416c0cb82431d95099e0088049248201740d6819b03de3a149a6857517ba12fc4508902835b2e6c5c8819b85a613f44d94085810a48bc016419989e2287a093c0111002049a066c49d0b9e2bcc27880cc824f01740b681ef277642b204dc2c91ca9022e1e988010115012600889130092026c2ee805d1802004461883a3024e51e461283af04264bc46198aab17e1049e024809b03922dba04dc1990092066c0d6801104261774a3c809b185630fc42783cd128a253c90e88c513a230843ac8107098a104461b409b809217740cd8011075e4bc4a3c81ad0136049c27d8d8b0af606ec2ee81ad00220ebc9789479024e13ec6c5856f079a0e8c4278aab128a265c5f9412791162fba04dc0490bba066c00883af25e251e40d68213185a13ec6c58c5f15ba308c3ac809b1956049c15741ad80ba00441098c07180a0ebc2ee947925e20bdc5ff857d09f603620cdc1c90022099c5008049035a177402e8b7503362dc46c5841109fa041c3ac8b6a84cf004402481ad0bba07245ba8b77109e251490e968518aa050e0a18b6282130424978424f86f24f6a0d6c05d03922d920ccc913002104e60cc8f5504de04e20ccd0a70c26454a0b6d3951f06068a024c0111226012204bc7690d9207bc3e64049802201241d7947900ba084c97881ad011a06840a3809702da32ec6a78d39190e0e9c1e69473049a2514444885305b62b0c17e8c0c82db00440248213012e17740d6808d0342051c3ac811b28f216e41d792f102da0e7c0cc86c307c622c44a286e710a62b0c06989df09de111c3224199873e1b8469d8c890d86099a04bc049002206b43ac8107012e02340d094790b720ebc9788213035601742b78199049e0a4c2058b4b0805102e1cf83cd028e3234427824d128a222442982db158633b417ec0d3148a277a149c3cd0bb601746608cb7132e2512127cd55199232545a5839f109e09341e493091575066604b856f009200440d68759024e046ca3c85b9075e4bc4109824f073e0bf40cc8617016249842cc86c3052622c20ccc09700920044a3c85b9035a15bc10983af25e21d6408d8127049e0234370819911de1da427d91fb23fa1ebcb7f849285fb00443ac812702360234a3c86e1075e4bc402e86c305fa185c5a580b124c2165c2ca89151cae3b8a17ec6c3073e00441d792f104260664647826789f60b241e4826723190a4e373956a849f017417b857d0bba093c2fd8886849f330c30b80dd013506b604b804900220ebc978821328f20174b8e81ad1976353c6948d39190e0e9c1e6857528e609346a4895111260b6ca828c0c835b0044024821300ba025ca3c83af25e25c742ee86e10b7205b40dd824f05261b0c54d83af25e2395ca8281ad18b10a4e2ba8a9b1905093e27e839f1a76322436183e3049a0b241e489511126208c1338db305fa11bc8d28e5f22ed05b602e82f7196632f42be84fb110d0126024816d049e0e7c0088a010b7207245ec8bd715361b0c5c188b102874bc4373810986f20a4a024c0970b6a05b4127801100ba2804184971d0eb232ac083814702b2050c02481c90212100e3a88aba821316d420183e3128a214c08444038ea22eb20b6c24f012e004402e81c903362f4c5eb857507c62efc4a2808d02da1d6442981a1028e055c0a1804902124ff45ec419b8af615bc4278bc1128a02340b6875910a606840a38157028601249fe8bdf02132b0c06989de812f00444898096813b023443b80f5013a02f41cd819b12c2271422484330d3a124204bc09700220424a3c86e1294206ac02e8e572a0a2a5420181ef214e41bc36183551575100e37082f70c0e465a1a3cbe514fa2f42084c011012e0424184cb4b02be1e7c6c28d2f079e33e40468087183a54c494a4109849e1d342ee81c9037639dc5eb81091575093e02e85dd0e9a) (q (ReplayFast.packedGroup 6 0x13140e6968f0bf2035a0fac0d5001e07340e78b2f0b6e2ce426285f1067a138c0fa805d15da2c3c1cf80e50d92147c45886a10dce1d24a4e81ef156507d600784c5039a077cb4780d7963e2bbc59840d5801e07340e78b390be20cf400781cd003e2c3c57f83cd165e16dc26289750bba0e8c2178aed2d2209343648945129a22c4429921d111221b437886ef1d060b7c16e80d50386153c0a88551276a2244193849903ea09ea06ac24d01aa035c15081f51b6510be00780c3076a5a3c0da8b31020e104220fc69b0e9d101e1d181cd080e15bc5a98aab1609101e0e685f3168d0ee6370914a871b356c007c1c9001d0e262e783ad07d60dfc17a8381018e0a2c4bf849d002e13721c1c19d034202040f2436f8ef2341c27b8cfc810b021420f432b8bde031c2e795e9068e38d436884f105fe4d7438782850a1e0e241b74321873602fca1d42f58762595a042c0170109003e008800f05cf21e4b4b407b8dae57a473c403d8dae57a45a2402f872e0b2ca04400f8022003c2a9800f12260044491802f011a25c443b885d002a1a84248844509d21d241448281278607ac53f898507b500be008800f122600f42dc807b0bb6073c5d88baf09ee00bc94180210d364114549842e825733a4190402f801e244c008803d17622ebc27b8923033604ac5c78c5f17660b9c34a869b005e18cc1b7876d05da14fcaa1881303ca020447542e780420abc040808703ca41f429f42af94565b32095c00f12262ec45d784f70022248c0eb8ce90aaa2ecc300840911fe44b48b888b9140901ee0e78bba807b1b5c4fb83f9168a031c820928f00f604c4b72400f8022003c1d682af0022003c596803d15760eb4a4092f107d60dfc0958b9b05b62e245f28355041a594c5ee8a9521b217ec86b412b83ae595c0958bd6807b003c00883ad007a0abe43c80c3036a23a4075811b8236012206cd267070226c2024c19b1bcd00f606c803d0022003c5969481009217741578c6f17590abe01e800f290201242ee84fb055e0e8c3609621155625144a6882701762f7c54a82cd06aa538a024c011001e0eb41f583b9290213ec2db803d055e2cb45bd8b8b2c42176c4a2894f243a23144ca87d50c02066c5c2877d0bd63db400a8049085222ac31640d9807a00440078b2d290203641738bad17461bb406385b907463eec35d88b085cf0044007803d01b20abc59682cd06aa0834aa190be843b1bb416d96111cb20a8c56c40d98022003c1d683eb0706520401e82af165a2dec5c58b810b720e8c2ed80c710ba3eec5bf86bb09fa1f2c5c18945243a282c4ca8b84807b087427d82af0afa003ca40803d0d821774173403d8022003ca40821d09f60abc2be8b2d03ae176401e8c9b175900f6008800f075a0fac1bf9657055e075ca40821d0afa1b042ec84fb01b21b042ec84fb0b6e27345ec82cd0ade180401e88ff014a209c42e873d0d222f1a10ec2af0afa00440078b2d075a52041f5837f05ea2e345d68ba303ae595c06385b9174a21742b7821c85eb0abc0078011075a52041f5837f05ea2f445c981d72cae2bbc5e442f58022003c1d683eb07020dfc0cd80c712fe0a4414580f501e2007435d960d01a6131c0eb94a7063a21543af8cd885cf03645ce42af80224cf400740858a2a2a2a007c011001e21e44c080c3076a06d408d801100f3066c17a401590ba266c0c1400f839e0abc5be800f0bba101cb568bb909f601e42db801107461b04b108945129a253c41388c50c02066c2f78015176a1e5c09b81bb13a22ecc6be8ac908520e6c1c68087034500562ba856f175e2ecc05d8b9f1c7e005404240bb90a60f2416d94a711120a641528738801f00440e78b8f080e2ee403c94070176003c2f7855505ce1ab45cf42e7ad5a1b0400883b10bba13ec2db85f10c0223ec47e88531182235491094a72596034c3af8877037633a45d9850b0982102424a852b05ce5002157c53100f3073c20396ad177201e45dd85dd0a762ed415789a316f90abe0718877079a34d40dd89d1176631d4b41832a80f3073c20396ad1772177429d8bb50022066c5c78079055e3aac1cd8db5005914ee5dd84fb0b6e14ec5be891112ae257491088c50c0215d42b78baf17661abcb1088588a7713ec2db8bbb01c614ec42c8d350c0215d443b8bae8a7700441858b9f15de1af45d9452983c622649108a5e8657038c19586e70fbe0af2264c2db0eb9101e00892170992073c5dc853b0022485c2bb8bb30bba13f45d78407026e2ed227ec4fd18bd101e00892170aee2ecc427894b11ae251442987690bba16e4063850b0ade163c2948d8b080e13f45d7808d13be13a4245453b8022485c0e78bb9099214ec2dc8b8f017600440cd9217018e166427e855d175d166600892170aee2ecc2b785dd16fa17bc063860111f623fc42988270b1e1b9c356873b173e2cac5d7458f8bde4d744cc80d3294e2e7a2bbc347033115764ef875901c2131a2aac56f0aea2ecc3578bae835306a4526453b899214c6a0380108993004490b85b9018e17c4408909d039e2df45dc8bbb12221bb44ab922109920e8c42788b11d122eca264c011242e2eec5dc80c7213a2df45c780bb001e13247338bb2899324444ae885b0022066c2b7821d011a277c06980e1099114262df853081cb176407244db8fd62a6a262c4e31219) (ReplayFast.packedGroup 6 0xdd470682dc81b3027417982dd013a025c45d80d90be22b2c3f482c106ea130c0dc82c107021e5c94080c3130204544ff41b99b1a1b84a6b82de813b027419c80970fc606e404b83390fc602743f48c5d2c3e36140af8d2f0f3e1a8413e87108373138c09ac0e31405036e6e991b8813b0ce415087f907de541404b81d706722a5c556813519be28cc0dc809703ae337c1f795050672067c9408981013a036c2cb8595085a250c204857b122a1a5a09ac339012e075c691833f04b217fc09a433f867206e419c8a331a462a5c04b81d704b20fbca82819f01b60f2412683390fda0cfa089c39f02250cfe1cf8cd705b61b2419f43ef812e1f8c19cc7e902d60ce21b7ce0d06790ce619c809703ae1d4c3fc8ca286731fe43a980970fd25154668855306710cfe444894512e50ce66328c1507460bc2188c7f9194d0bc616281ef049a0f0c16d835516421f0c43340978fd20fcc04b42a786ee184208dc2a7067d025e08d809705bb073c0e48da2855b076c156411b919e046a156c74b0e9e1bdc6d642598ff228b2128c7071c1e038cb7d411b8236025c0dcc1c91a4d04d61fc96b68237046c04b8d5a823713ac3f4816b0aa6073c08d809707ee1b3423381c910b22df45cf82db079258f442a94a701a6238208dc5530ff2025c2fe846704a2025c0e48bb32d5a1b242ff85fd03761024487407180e203aa04bc0970372046c0e6899e823706e404b80d9075e1fa41f740d9839a0ab204bc1b90fd2046c5149479075e499c9208b3f01b22d041bf85b9134a578c3fa87ed181a332461f82db06aa0e7c04b411b93ba084c0dc811b24b6394c3ca96cf0ff21b846c6825905ba0dbc17886c9081246f208dc1b91b1a04d408d92750dc20e3c3fc82df84f60b7436481ef10a2417c1628c6882371fe40dc82df04b215bc18880c3076a260408d89de8623363437082dd0d9217fc8f642df8ff206e46c685b7026a1fa413d825919ee142ca7e85ef05e2102416f82dd01860ed44c081b5085a041c29588d30686102428585b70bb21fd463b889118d23034259820d1e990bc63fa8cfc85bf363412c850b19ee16dc204829e8237046c0da42dd8fea3062150c1cd125d06e60dc81cd05421fa41f9892e85431fe44ee82a10bfa0942150c913037228cc09a894309ee0a843c3923b24b60bf472996cf016202f406d83db1a4610242cd87ed0d92335c8de81531bba408c6b18b108543244c0dc8a33128613dc51682a124ea348c1c796b685430b9c48981b91466250c06d84090a1628b42ba85b91a460a7e3b48a1a837313ac0dc41d58d42031447c841b2566249c03589f1276d06e63fc81b9100a073409a801f0fd22bfc58794fd0aa649ac58f8aed0efa054c99684de83731fe440287e929fa1c0ca7a849b06ea06e40ea87e91c4a49ac2ff829e83ab06e404684470d4225c40ea93830e8d0a7e2a281bb043e0d3c228801301c210b4178869b053e3af4816847320450a7e0df8153144e3e4a09ac7e902d604d213dc7f5194d09663fa8d0e843b1b2460c41f59c1e038c38384ef10ee240209ac7e9082e15145148e0f01c61c1c62e8215095a13ba06ac1cd01a90396489833c81ab009c00780d501ca51e409194a918d9048e00f8c6c81cb009c00785f11d0e073c58740d59226009c1c68e0d06f221cc08382f30a8a003c20880d7026a048c06a83f9001e009c90b802b1c1a0de406281ef01c2002c6fe40d7839e2cc206ac0c528ae074a015c1cf15d9009e00784e301ae009c06a83d3005607f206bc0d5004e035c28281f501ae003c0e481cd15b61404360802701aa2004a0b86e1153e091a06bc1c9004e03541e9800f039a007c06b802b15a5035e013800f01aa07d410981c9039a14045688adb09f61b04b1083a3128a253440088270176039206ac0270bba003c27181cd01aa0ce40fe8b5b12262d64a50801f160e31bc58b40d5804e09eca50827b03ea003c0e682590bba007c06a8b13163a2c6c2be83cd09f631c4a55895d15d22314b4786010ade2c5206ac1f5001e073412c802701aa2c0c5a78b4d0746136c10e8af1165a2c8a06ac27b03ea009c0e6800f01aa035c5b08b0d15f213cc3ee856081af17740e6800f079a0e8c06b829f15562ca457b867515d50a7e573832315f9035e202802681ab09ec0fa8027039a003c596968f0186035408c810701ae10445aa40d7839a09642ee80d72aaa13ec4ae840727e909ee0fa81c9001e073412c80270bba14045728adb04f60a7ca548ad2853f1b04b1083a3128a22c490e86e71cd22b54071824f849e2ef213dc01f15a2113455541f59226009a072d45515a9035e5948aef16a503565868afd15de2c12013c0d5001e138c0e685f1039e0cf459784c5004e2cdc27d80d707b2039457686c50dc24f640b48b1f02a640ba072c1a5001e095c06183b519fe10bc0da8311161d035e00781cd039e2cbc0138b3709f616dc26285f1067a035400f8aff161e0f24217829f15da0e7c12686c50bde4e8c5508d6f128a1b9c494899901762c7a013c00f039a073c59784c50be20cf406a80d70e0a009c57680e528ea147a013c00f004e10bc58740d7801e073c26281cd0be20cf406a801f15fe2c3c1e4842f15da0e7c1269691128a222416d954f163d03560e6800f0be2073c19e8b2f167203540fa8b3709f620443608a55001e))) (q (ReplayFast.packedGroup 6 0x55c464881502a23fb2017c00d029e390c123814f03ae00bc0fb83d9038e00341df87f717b62ea41a982db03fa24dc12b80cb112e078a065c153019507f60a982db06a61fdc16a86c31bd624ac12588970197214c43e80ca83ef00340a78247077e075c01781f7038e2ea45c38353059e07f2123c00d029e390c00681d7005e053c9ec83bf03ee071c5c382cf06be07f600687f7073a0fa440d889917aa48841958a5f179907de00683bf0fee1c640e38b8716e617a43618e63049a24ac1868ac483af00340a78e43029e00bc00687191022071c4c98be2805f00340a789b9001a053c721800d005e053c0e38bdb001a1ff42a9945502d649ac5b98ba9170e1df41a981fc805f00340a78e43001a053c4dc800d029e273c0a783bf005e1fbc0e3800d17aa0d7c40d82d105962dcc4918b86805f0034017814f137207d40eb81990b9e0fe400e89850a22047c10c853d084a1db41c2898f0cc9075e00681c7179900be0e3800d029e2f84006814f17c60f042e187ef17b6177c5cc839703ea2e1c1af82cb005e511488e911b112e12ac0eb414f929207dc0e38247029e2e5c9938bdd0d861fcc1cc895f170a4adc07185b30749091e1cc9327173a2f943fb86c30bce4c1c91c89a112a220ac1df81e2829f4adc2d9860b0fd2179c91c93070bbe0e649938247029e0b5495b85b30c161fa41e083990d8637a20a7d3070bbe271c5e78bd70d9251cc28588b1128a253c44786e710a6487424b8499127e3a0c06987810efe2b0c0a8814f0a9e103414f41f7838e093c0fb8259260e2f2a12ccbdf0bc64c9c5ee87f3256e16cc3608aab116251945c2424fa60e17841df9327048e093c1308bcf17a21fcc1af82d710360962130d32704c21fdc3f78be484c30efc294932717ca2dd46d78abb0336427407192b7017e03cc43b909b069e2082127d3270bc2091c1278bcf17a22e043f9968512ae48844278259a79e2f22127d3270bc2091c1df9327049e2e2c5c487ef0a51093e2e18397077e182c3f4824f0d820b3c6f4424f8c161fa499385e724722f5c4278951105600ba123cb9d17362e4c3f7839d1556170c3608b7928ca22c20fec15309bd0756016808703a9075e90e88910a8e3a0a013c1110a16213c4a2894f112220a401385c083ab060c07a41d3838e2f5a0e7c00d1806213c61741cd801a574a0e4c00d194a34342248cd283730034601881b185d048e0068c1703de3292037d26900de49e205bc3b50b4602dc1454115a8223eea080c00d223e3f1488b9347223903b64ab922113c2213cb108d0e81af1e4c50740d5801a0e8c6058c2f187a1da42df80928197529c04bd6170669024eabb87c880bb0e8c16d8373294d003e006800e804f16fc3b484b10966009a015c5bf0ed200ac2c9889111ae251429784b512e500ae2df8769095612a4013c80312e5007e2df876911aa4884671852f095e25ca008c6c30f09003e0f78c0a801b073c0e4800f001a00ac00f8011022a025c99e805c8023073400f801107f61402008c01115ca0e8c04b8027003e16e404981fd01962b3c3618a151161032e99e801e8127004457283cd0bb60e8c00f85b9012e151499e8acf0d860f8c45889450dce48743ea80e3049e377a00fc1cd003e2b440918097004e1134049850119be2b3c40583f90e5d024e04b802700222b942dc86ed09b622c41ef82468057032c006c093039a025c0138e0d06f20dd40068643012e003c0139217005637045878873020e38341be8379072a0dd42e980c504b200342dc8b370d8622c437380e31c8a12743ab80ed0586035c95984271bb50036049800f003e040404b800f004e485c0dc80d510e6041c2e980c5034a00342fd81d3039a075a0e9c097004e3934284400d801e025c0138873020e485c06285dd034a00340dc826104f607540dd81d30b02075a0e9c097004e38341ca85b90c02074c47e427b839a2cc2130c00f012e009c706837d10e617742f8851b1b1639142af41b9801e09642dc81cd15fe2bb426d8b36801b003c12c8097004e177406a841104c200340dd8575037109866098d0f0cf6318a12cc011039a2ce2007c097001d075e5998a0b1661074e910941d1b6d06de50581a7072213c435340198ffa367a008c0190022025c2f8800f1d0e009a00cc1cf012e003c00c80110203073458740cf8ba61e8c0d280c70f7a17bc24e81012566033a00cc0190022032e04b838c8033073c04b8027036e032c3cb85ed034a1ef428692870ac6127c25084290032074c34196b31eed032e04b802709d606dc3cb85ed012e009c00782f30196174c06281a51b6e04043ab8f77261e5aca065c1b7012e009c2e987bd019506de04b8027018a03340db41b98b72025c30088fd2442073473e40cd8bde0cac27580cc836f025c013800f002221cc08381cd01af025c06b8411166504063ab8101091d04560e68c6c802352440e68b3d10020042049c097036d004604b801100ba0f4c3de85ef2552515404986e70e121df408a81a5075e06e41c9875b1eee009a08ac0970022017463681c9022906e61d786b704c25c64b1d81b4836f51e40134115959e2b54568888306aa223206cd32f272a06da04bc8cf012d02761cf81ef06c60c3a04bc09d012e1fa42f88acb1176130c06c81d706221fec13d40d98ff2036404e87e90be22b2c04b88bb0582) (q (ReplayFast.packedGroup 6 0x66c4578515010e0e6c04086f910f200cc0f6800100965834afb828300f652bc08f85d52df216c427081d501b6056c8989151036711a40dd415b90f2158459683f30fd2056c0d9827304c209640a881d986aa12fa0d9c71f0e621ca423491d082b7056c16681d681b7036c39981b303ad075614e8a63053d06ce39984751f160a7a06dc1bb14d211ac23a912e80f70dfc17583eb0a8e158488b911f13d6446a01ec19b115e1454043839b01021be443c803301e200f403d80012c1a01e4a578a812c5501e628a807880f7066c4578515010e0e6c04086f910f200cc14780930cb652bc4fa8079823e1bec2ea96a72df100f610389248067066c063866701b6020404388af007a188431782ef00f200cc1cd94af03b21bea019c49d0336036c457803d0a2e1efc06396990cce01ec01980790b620204317862913ba1144995860d01c600541d689d907d501e645785170c42021c2ca875726d6047c3b6853c807b199c06380790db2513c01e407981b6021c3338033018e277430e80790eae27ec9b580b9213a0e2400a409386ee559a03cc0db010e00cc30e82070cce031c4ee849d0336165c03c81b31202386c04941b38336127406d80870b2e01e42ca80c70066187410389dd2656038c049c015075a0cdc1454079889615b43409568807b031cb4c850f0db2031c2c484d88067031c07a819b018e03c407080e300f20ec4b4c89dd093a023404388af007a163c5a18eab0d7600cc17a944909ae3dbc2cb85b30dce3694b5281572a760c7413f875f091e0fcc1e987e90676024c2b784e70366107432341b3865606cc0ea441d88be1072273d1eb23be347c8e0448f8b0e0f6a17ac19b018e03c4070808716860bd2019c19b115e023406380f12d32139c24785cf0a221d5c4fd8032891f066c06380f101c202344578eab069e4de407180791b7210d42c786bb010e2d0c01e83b113ba12742b584d70b2e16ccb52814702ae0c743af87b90fd204b422694810676024c2b7850b091e25143e2448f91b217842ab409385be12bc04984a88677127c24782a1092e0ea419d456f8ae20cac0ea84c501270ea4049444d8ac212b422684990ae229aa096c56f038e0b04a6d84e280f3066c096811d115e01e22ccc39d2889164e0468081115e3aac9c2458f818e1364af4885d0b1342ec4d74587876253e4142858385d224722c0c081253515f619f87ef067115ee3c7876f254a0ba43d983750e8914ae243804726d510460c6852a82a305445cd81c7194e4c5c20845778702583c05d400d801a39922bac00d2c4515be0068e228ac3003470f4133801a04ca2afc00d14ad157600696788aab0034af24551801a53422a3c00d2be914ee006963e8a630034a56452f801a54f2295c00d268d14a60068cea8a3f003457a451d801a2fd2284c00d161113fe00684fe8a0b00345604503801a2ae2280c00d0b0d13f6006858289f700342c444f7801a351a279c00d18b5138e0068ba889bf003464c44dd801a3382262c00d19b513060068cd28977003467844b3801a34da258c00d16a112be0068ce6895b003468644ab801a3212254c00d1a9912860068c34893f00345ed4499801a344a24bc00d1aa1123e0068d5288e7003459a4467801a3412226c00d19f5111e0068d18888b0034601442f801a32d2213c00d163110960068cb88837003465f4417801a3292208c00d198910360068cc6880f00345ab43f9801a2c9a1f7c00d16bd0f8e0068b5c87bf003457043a5801a302a1cbc00d18510e4e0068c168723003461d438d801a30ba1b9c00d16e50cfe0068bb6867300345f1432b801a2f0a188c00d137d0c3e0068bcc861b00345cc42df801a2f5216ec00d0a050b0e0068c7c858300345c342a1801a322a14fc00d192109f60068c6684f700346a04273801a2f82130c00d1a9509660068cee849f003468d4247801a355a0fec00d1a8507de0068c9283c7003461e41d7801a34c20eac00d1a65056e0068c7282a30034a528cc4829f41bc7d5906a828b072c5dc411b84ae58dc92740f78f7e1f0409e40bb86ea3eda00ac00d005e32945db8c670056005460b80bb0226334a05dc00d182e09341e483a10f320f5c2f794fd1352266468c86e705921b0c9228e4f128a21c41b64015801a319c6898ca50aa6346400a8cd305b603dc3f480bb1a0a0cac68695f528d502ee00683a113761b044a2894d10a6209ca5389e5017503de0068ca5002a154c02ec5ef001a334c63395f51c3e147200ac00d0aa634640cd85ef074238fca7e8999115e1b9c00a8cfb1c3e017468280db818e03d202ec4f9244900ae006802f18ce344c2f08bb70b8e32941d08d1b00561bb43f596851556136c45889571a0a305c35d9221109e57a4686402b801a00bc5db8ca51a26319c68d83a11a3201740158cd305b657d442b820d09920514152883e8057003465285e1033600f408d87e90daa03dc0068d05194a3434088850b00561a1c3508cfb081215c406d411b801a00f4682819b0bc2009c68680f7930a0e0c0ad81d4804f171c013405d801a00bc68d8c67079232945db83a11a26305c12680f719a60b6c0a9878310820174527887f023503de006802f1a2600346338c17049a0f245db85c7194a29b409182c51bf609cc05284bb0152029c07880f51a0a038406e80871f0632bc016850301ee) (ReplayFast.packedGroup 6 0x12742994571901a4bc41d6889d101614c488883d506ee0d2415b8e01069615c42b7c56f0b06417c12290ae8b0708fc11b915a8ae3200445287e90dce18d43d78571224241cc8d2855505a6292c2228197060a36722b8c68f0ae2429c0c981331306002a2b8c555046e459c1808737081915be890919f047641ca2b6c3d528410ace15982948ad707a41af827c8ab7454431e913a86b70d6c1b084de8aaf105c256890909810f2e2ab827d0796093a2abc3c1077a07da2a4c6950d3603da29ec90909c514de284815b095510ae369842b03b5149e086842484231b0c3f582110f9507360e683928a2f0dd4af845158daa197a287c3bd049a22fc54744f986be109a27ac5e32d0913c680b8f0102fe462222fc47508be3cba23ac4c509ce11d422e8f1e89cf11e423b87f089c32044265c5ef0d590dae1b586fe898b38acb57847b08ca476220ec41d032605e481a441da33205ec80e420983761074104855b11e112fe504833c894753f4565448f837613e40a2c1c5028911b68bb918d096e3d6a22ac1cb038a2ec2226c133027e05da224c1692b4214544ea44419b725a74248441d8412107423684551e3d10767898461236510461df83c904f90fb64ff92b68773172caf7944287130ea413d85c30a620e446de824d0156253c2518548866323cc465414d838a0cc40e5814d07e62ee42238d651a290cc60a681cb066234540e58447038a2ee42e69331088d0cc60a681c5101a1fa424b827324b609841d5816f04f64bc414f8331165a18d40618abb06fe0e0405d811902925404aaf88d104360d7410690d51ffe102493b8a3b03ad0cc650082470bc60f341d592f1053e09ec2e182730a620e4437083a728e60934458894512a2224c3738853243a0b643ea8389157605241988329293d0e261e685e30faa1df41d592f1079e0d2c4be939102c636e40698e70829b072c0e283890fd20ee41f6827324b609842b98ac7048e0534888825887db20341dccbb9294a111a1c4c1cb038a0fcc5dc9497088d0dce0e5813284f70dcc1ee827b294a11021b9c27b262e341a1a3d4bb1b8204ca19dc2d705a60e4a19bc18315090b3e19b8393059e147219bc2c905aa09f2190c7af2dc50536285814c863703a454e431586e60c543ff8b770bc620245ba880d16d20e743f492b7260e16cc5b686c1155622c4a328b62862b182c1b942f5aab6385c453429d820e1122146c15112ca1092145c65906350a0e30e8da8840f294c36186c91a8907563618b6c83932dd43648bce82b713cc48481e8825b13142bf84ae82430d1c2788d94820351cc23340db82423de203ac531077100ce32a8ab680030004013cab501e5000606d819b115e21e4040808d000201d401981011c7e055c4c28acb025a00bc19f8499082e119c2568277004d04b6312819c823f09cc082c1c7088d040606d808710f20204046800100ea00cc0cd8101208a4de46c98105002a15843128b430762540418e86a30f5e38945659159228a35fc89b410594e6095c071958f057a0dd4389929d0519040606d8879033622bc040808d000201d40808257280e038cac7881115960dfc08f81050f761ee49ba85272a5a0af2082d6a5020a00bc2a3810703ca072208fc0e30b3e169c28b811f0c3a04ae2289366823f038c70d847d09e9045614d84c1038e138a080c03310f2023403a8001002a04ac3aa943701b604b422640db833622bc0d3808710f20204046800100ea07d400a83b10c4a2d0c18c95af063a154c2c1896b0c661a543a4819d04fe055c1ed4079a2ea43a411591308003066c2f580791956036c04388af1d561454000844b0f3615b206dc1a100f3066c190407580ea17ac1d683eb0702066c3a68079033a06844f480810c4a000203cc39b010e02fcb2681a280eb244c1d683eb07a60b9c9788b2d006609dc03a825909ba12ec2718c9709e501d601983ad07d60e043a68a9112260f4c1bf82e707e64bc4596819b023e01e403a81f70f060a8203ac19b00662cb41d692f107e60b9c1f5837f07a6244c3a683811522047c03c87e900ea36e4a1b821b0cfe06ec10683ed107a0b3419480da80eb083401983ad07d60e043a68a9112260f4c1f992f103360404702854301f2364c0d181a114e23eec35284c71f1601d40dd847108ae3b6a080c74d12260eb41f5838106fe0fcc019819b115e04043d78d932b7a29c2080c19b115e021c0408033165a0eb497883f305ce0fac1bf83d312261d341c08a91023e01e43bd8101022a081c074861d26322722080c20d0fd205bc08e815b0202436c86a90d91f7e0b34265415b841a0ca406d82cd14d63ef486484112181036e24b8e59048d01e63f4807901b5047ea5887910f5a38143bd8081010e081c26389ee80f306ec03c8db9286e086c33f883d07da090c1228f3681b70b0414f82c303ee16a44dd4079841a437c8688355048609141668ee72216054404086250f5e0c72025c27d041a130201ec31514c61ca4399920c8003066c043839b033a066c4578087073600cc43c83830baa000428a80810df21becb7c8537113e16c4270874b0f5a1d22000c19b010e0e6c45785152df2159cb8480330336021c1cd8383115e1454b7c819d10f2175403d80810df21dec00082070b6201e430f84e1057a16040cd88af00f600f4025877a80f724f47b6404b81d2))))) (q (q (q (ReplayFast.packedGroup 6 0x11ca134c3f906a6109a132c79129e1095624882550375098620b8499056e093a12ec30d067e0ce42718773093d09662368f57096a3d62104c48d0411091e20481ba821f1b0c287409d9296043c43d809c83e33aac50f41d789d604ca0d7c753000d062e1b28363082d04460c583df084e0444258418b8aea149c1864165838a2ed2098c1310cd2156a081c5ed00e624540818164829b01ccada89392d7e2cea098c4350ab6115c2319130823f072c28481c70582294425582f3077e0f742b5881b05a2000428e41098b8e0b042df85c3095639241614105859a59fa07dd411017502f620f8bc4815b07c43b286c704e902ae3fe80068153138c10682c0814f0e741d38392801f003c26f4095852e0b2c10c94da800f02a41f980a7015a0e441cf809504b202a400383e306ae0b6c17987e9121209840e2827328f20ebc2e8921504f6041ca39894b10f602aa056c00707c6042405e87e9012a096400383e3014e0d5c05640bd87e602a2055c555060d02a6223800705f1029e00383e30656054407d8007814e047c0038151014e111c729925b1b821e1c130827b0a621b8405e879503ae10b4204913307c245da003c0a7088e0e7404a82590776001c16d8353020a09cc05487e9015a0e440a689451296254443d882b08162a3c14f83d91112092c13280cb0ebe1da424b892104c102a60538447012a09641a9810504e602a40568391225202ac00340ad812a0964061968f076a06d414e82608157025412c835305b60e741dd82c7029a0a7c4a283d90986222424b824b019502a6053844707ce025412c8007014e111c08282730152130c24b81531bda0e441a982f3200e38c405583310f8614c489280c50f625722055c0a7020a09cc223809504b20d4c17986e113163924130965b0ed24492054c0a7088e0414139809504b20d4c14f800113ba0e4429886e1058e4482053d481000f0ccc05680ab092e025412c8247078e39a44ab884b2442001c14f94a929424cf40a8818b04e60e4416d85c71b7a48d440c8269035e0c0c4e0400785fa025412c82470156125c734895b10ea255c910884b015a177c1e38503049a0e9c191827b28f209cc2e38dbd246a206442086c70d7e1d7c16c82e305c205441d5831d020e04c40d78261014e09bc054850b000e338c15586f10c3502b612380ab092e025412c844715960e74056829f00020e4437e832302a209ec7bd811e815b2b2c12380ab092e111c05681c704e502b62ef809504b21e0ca198957244237b41c8814d064605446e0827a8157025412c8247078e02ac14f85e3015a111c4088acb073a047c3ed8ded02a20e4416d8353225205344a2894b243a222443d9433100e09920a6d473109e09ec7248260815b091c055829f0bc6025412c83c729520f44a5092f1267a0ccc1bc80ad128a214c90e87d70dce4f6c15d80d32ca2097456140ad84e6171c0a88a67246a213c298875f04c2028c097839b070502ae05680d3048e053417d88cf00020e441d3824d012a09641a286e71f0209ec2989473129a251443693d504f2054405587db04e50d160008391012a09647058c5486671fa41f98aca815b02b40a6c001058a0e42056c14d05f6233c12385e3015a0bf60008390829b053417dc447012a096412383c7159600041c8824d023e1f6c4ee81510a6237aa0a6c3f3048e1b9c04a8259078e1fa40008391049a05340a8884112ae21544388e8306662b0a0a6c7db1d560eac139838905262f9c7c04095812a0f8c195809507c60f3c31a810881f70f8c0e2814d28f209ca04ac09505fa444408f409582a200041d18391068a09cc08f83f329020c2404a874d177a1fa4123829f03ae0f3417d827b01f61eb48f482552aba3a1207dc49d177a0ddc1e78c1d06960d2450f94dd0d2632c421880fa868b0e444ee840504f614c43708447094651cc19883bf128a204443783d727b217bc3cc8999053e1b9c163824d06d90cae0e5844685f3072c1f142b79756130212ac4c508ea139c22f8f1c83cb17dc82e41ada62e02520d0c0f706cd02564898094829f1114a39842e812b101499e88cf012904260e28272812b04248888095000a3a141a2879f03ca1df41e883eb029e292c12a81c504e6127c169814b200d053e74283450efa0df40b681a1011a47a40dd81ad0aaa053c24b41ad835a1a442509019230215348ca42558a260f8a0f2c7990211078615b844482bb261406f40958a660f441f583790ada0e541f987e9267a18d4084877d22221e743cc879f12261eb40b6837d012a05b40f182471d0a06b41a28c1e812b0f3474189572442213c04a831505be09cca398985035a0c3c0ae832a812b488442781e110960a5c2e392351b7a0be418183010ec61d9c2988819035e028c3548095014a09a412a885d09420e3445e81bb08a2079421b8fb086fb0544186844506fa1032299c3f30fd24cf41e8863502121df488887991016157428983630b11144e1ef851f07de0df62d492448567456c38e915c84030804997804501e9042608482b307e5059e289962702cd0dee213851f11520f8a15bc6c302a10ace159856d07aa18d488892f106ee0dec1be83ad06920d2c15b8571014614cc2c185868b13071418645879c0203cc0788041140e002c52581ef061a071421345838d26307445780ea8a6703c431b81030b96) (q (ReplayFast.packedGroup 6 0x19c0cb80b70275094ea1b8e17043102b68ed8d7f237900de1d3824d079216f420184db28e636cc47a8505097602b44a2947f006e21bc12988890dd60b82201c86d129a51ca170c40305c20b8c40e44298d86292a20fc3a9074e0c5220cc38d09520e9c6f084db096651e406744158096071c05444138396147a208c86f10fa16b43e88976881712a43f784ac88131fbc0e583ee87eb4524193913c84cf099c09c832704d50f8e1d8829081f70e041ba80fa82e714fc2868173208908a630a8229145e06cc87491310446420a1eed0c7218635fc86043cda0b6373c553805b145e0c9c0d9905d20ae375c82a43c788a613fa1cfc4530a010e4622984128713114c27e437d88a613ea1b6c453087d0dae229843c86cf114c964436588a610ea0ddc47f03750d8e23881ba86b71a440dd434988de06ea1a2c47703750d0e2bc81ba866711940dd433188c606ea194c46103750c9e22e81ba8633116c0dd42f188b206ea156c47b03750a3623c81ba84f31ff4156419584f20652142c2e51f49079685881e484df1ff42bd42698bd610aa12fc46b1ee507e61d9880e835f180c1b5402f87ba00ba04cc73f0131067e32a852a83130bcc73041598b860c9a00ec01d1c3904de00b95fa815725240554131882e13042568987067d040e1ad82688193155c23940aba99a02ac00080c8819f16fc2e382de81930324055810314020dcc067833c819302ac08185ed14021e5c20b8753000e0c0c0008473026220e409b84ad0ed2213c4a5894d11ae230c0e2833f019e119c36085910376032499a4137908e143421481610ac6060c27480f08263280423981030f2e155c4ce833c8213001c1818e628157040c50081312a0a151c20880ab022a0e7409b81090a3a0564a2286c3035d04de09b81598ea60c0a09bc10301560e7408a8a0102625414208854713c617b43cb87bd07d222649108189026e137c0a7820d02b2434c3fe828c826f2804a8281030a8e04da0c4c1b9033e097a09bc10f035d02ae50081312a0a10444f18103098209f41c984170096029c16282db05e2434c08280aa82632804098954d0ac2040c09b84730246062c6fd4137820604dc0e58426826f040c098954d0606280408f83bf0ac2001c3cb835f021e0cf44ce81b8823f047c0f44131820628042a387970ea6001c1818561067a37ec0f6800f024604c44ce85368263536c106942f043650dca90912305061c6c452411585a20b2c28e4103929222d450094cd0ac21e5c1378d670bda1f9c1ba811506fe0c743d787772b5e0c641c08839299a252445a81372b0e28040fc81bb21760cf47bc8133020604f435c86e12ac604c41fa8188820720e422589e902061a32137c1152b0e1e5c1428775159904de08a89491402105445a85611402252409b8a1d022a105445a879709821f6c19f827d0606001c2089545041a42fc868832904de00041c9426f875228349224137929222d45008115082a287400081c7000e0b3c3ed82c109c65514a6d4115822a04dc08a879729e6561c3d2828503f31e5ca8a84490e010456a66811482531dd40fc412784de13c208ac1270252561c1428331022a25243fe8a0106661384a17877a8667001c32e84e10ac214bc88d91210e56447a094c127022a252419887fd000e280441c85610a5e568a093c11506621ff4ac385ed0f2e049c3f3883906fe0dd432983b71422275a093c7af12921ff4ac38a010f2e168414286550ca2195c27085611c52049c29784d50a62448208ac94906621ff400381bb2b0e28043cb8a1d025200041678343146e0d141428655066600c408a43458bda1f9c607837f06ea131c32980dd076d0d0e75595870f2e1edc3ba90b7050a0edc4ed82ae866729bc2a184692d950cc6ac38848865715fc0dd41a98ffe03e20acc50d0852211c0ac81a8860f0a54945834906ee29c2181c05d000d0bfe32b94c685fb141c2a6854b20250bee80485070a9e450a159c63f026500f601e8a630566298c390872b22c905de352817685f3019c4a042d9834605dc0994017802e00740474195a342462c394911e82fb29940ca817d201509be1378195150d0abe157849303750ade805902b0e5240d213cc2b704f2446a15bc7330e46463a155c51113fa4d9a14fc4b92a0d0a7639884b504f509e6390912284df3c9c0c08ebc84bf0f7449b416b93965412086c719021a20420a6c04b1ff904362b082d705a6501c1c9406d82d21544807405d919e1c643f48acb28aa01b446787f700ba0e4c38c82d30d860434025942f219636fc3e9877a80db233c38c87e90fee2b2c20c8499252e13040a983c500ba0e4c16986c3014e0534036804b0bde0d0c8668725218901b694b84c107260f6466e94831c0e5afc125838706f2097c17f806d082e048c6e2406dab5e1dd426395a900da403a0a6c8cf0e321fa43fb8acb0832126494b84c102a614bc0a6405d8e321fa44678acb0fee01740b5827c80bb1c6446787f700ba09ba0a6c7e9083205a480387272039017614b814d0fd22b2ca2a829700b905363f48acb28aa394c2608473029214bc2b090070096053485f426f919e09b6000833c821b1c643f488cf02d62b2a085c10b021a3002019c033086503de36981db01ee5912135c5af04d63d141368f6284d709ac137909284eb21947d2407d80fa06ea139c18b09f2) (ReplayFast.packedGroup 6 0x175a054c097067e0d64054410584c62a8a054c6c3012e0cfc16a805d07760e64188892b0b32225c44c858b1d46033c2df886f10d648843e380a9020a0b04087824d146a222425e864d05c61ba4375876a820b017404b833f077624ac44b921d020a025c19f82d50732098c0898ec9012e0cfc0e583df012e0cfc551802e8227017404b833f0672226c0a0410580ba0412054c097067e017410682c10d860eec4958897243a0b542cc858b0152041637387d70e2a0ce2054c20d0582082c31540978152564c0548007012e2cf418a409782260c3419084e305b6025c16083c30209044e56380a981520fcc3f48339012e0b0419084e31016001c27a8957243a044c1869219028600041ae83de82270c84271809705820f0c1ab8a9907be000418a40a986720c84271809705820f0c08983711226001c27a86ed12b621d4054941e822704bc18680970582044c0008364822704bc18683390bc60c84271809705820f0c1ef82b30746044c18a81d72d0a001c40580a91b2221fc442881910b62b0c06982a505321324aa180f301e2127c7fe804114b64cea0ebc3c312ae25644ae88191102216c19a82a3158504be09783390642138c04b82c11226001c18184f512b24874440814300020f7c159896882870dd41bf8315083e0d1a097c12f24320c32097c12f07be0ce404b82c10642138c17983a302260c541d683f11016001c088825f1bc20c3a089c32109c6025c08982c0825f025c160800124320c54197830c812f0c8427183d103ae04bc4a2895110a621f4a54830d05b60f14449824b29020ce40a183df06ae0acc04b8ac28287075c19084e329520c3416d812f12a20f14449824b128a487442983d10bc6244c1818e690fae127c37382bb02860bd20ebc3a329520c32097c32109c604bc18a8001282e0f7c3f494a9101620041868111000e0ce4b1081d7061d04be1fd800706061b0c9d187c70f960c3c3af80cf29520c3405181e50642138c18181d707be04bc1c1839b093e0d544e040bd84d202f2190c321035a0b02190c321165a0d9618a832f9226093400382c90d860f2419743478d8621a44a28a352a4a1f1a197c3031c9e255c63881e48643444418642e983de0b146fd40fd861a098c10080fc85c30f64a7a41038206015c239421185920842159c14909c5097e19e81c503ae0796a40833883af0c0c5d58141836e127a088c303022216240a081c505bd050618181c50a79044608883f909621e8421340ff8c5e03fca81400da26e451418c8efa80070acc0a0800d0566101c099810903ae0fe4734895d10b6529c069800283af2cb4006c2b30266147ca3c83df0b8e042400681ad0a12136c4898006801b075c15981090f9e04cca3c851f0aa205a40068513000e0fec4058509058a40520ebc2b30283244c18140af84ae0f54836814080b30164057810980b2079428f82312902142423982c704be109c0eb800706060424087425f8266071c6e083de846304cca408473038e0f7c6e0851f026624d400382d5077e0c0c213807f06be4c3440d84b083cb016409981e506ea0f4c1b741e5826607944008473038e0f7c1da836e83cb04cc06383f308e6071c1ef85d3065d02be2c2813280b302bc59c83ef00b22be4a0d83fc80b302bc59c83fd015e2ce4168826302660fbc2e5834701b2016458e40fd858a0162057c2b307dd02461ba936280ff0b4c02cc1ef0015015e08184c106ae105a02ac2e90ede1d1201cc3f30642486201ac035068a06cc77640359de20d8c896400b80163b1482980350492417201ac00b1d8a00e47f6805720b605fc02a9065277e157c82b8091073e12044769055106600d403f4055a0a6002c762905b046240f402a83332e12415a02ad05b00163b1401c8fed02fe1a843d587ad20c6419c218830320aa120482b8059086900e682d800b1d8a064400580f520b6002c762803920aa0d8c01a80af01fa0df447292650722129c0058ec5006a416c1b1807f00aa3dd40d5c6a505b103f60058ec5006a416c1b185231f5a1a947ba805500fd02be82d800b1d8a00e482a8363106249f41be85231f5a1a94079409180163b14048905a8073002c762905b007202461a2805a8073002c762843701224174240905700163b1482d8039127210b2048c42b0017002c01cc09120b5002e1e6800b0906415c243905d0cd610ec82d839f06ce238a00dc43d0711002e1e6905b00363d0c04680e9001600e4048c19320a500e667981328037416c1e690550072016c25b843f1f5a029421d80f103ca415c24482e100363fb47fd817b06c9006e1e682e1011a010c02d84b7007210ec07e801b19960244b4e903d00c60db44569265106a0e44057851b035656920f2c0a501e20f3482a805b090a417412f93cb03c910ee02d83cd20b61514005808d01d23d0c21d9055007212dc21f8fad2c4a3fb42a69057090a22cc274905d207a079433684e4887f148c0c3837d087b49741c8443b879a416c243848320ba415c2a5854d20ca3fb449c903d0d1e082c3bd4435a58204ca02cd05b0666416c21a80590a9a3fb449c8437a07a08c48294365a7820e7a02cc05902de416c1cf88e3258e0d9221ac16f085a416a218c521257a49741be442d8abe41921b3d2c706cd10ae762824920a50f1e97083c685c319c433b9061086240f205bc04301fa))) (q (ReplayFast.packedGroup 6 0x2a40f88f830667002c0e38122865f446c88e8a2f223d0c962f5932b2c86037405e82690e86095404380e90736288c2b2406f810a2ac455f85eb00023174192806f24d210e49b38914864b02a4089831926fe2194190c2b314d50c66005877b208a0c6419081b31ba90c8649d911a8633445c11290c0822700d4941829f11d60d1476f40858002204402e8303000e000418c82cf22b2453c0428113064e4512042ccf301ba021218cc3030bd60004071897926560974089d159229e28bc95c8112862b02346d8885c86231e4c3b787b4861f0234005877b05fa4de4186c1f3044a0f7217ed6c7009b011c02642fb8fd21d3a175d4232c0a1d3a107c0d307420b6c97f87831cd250f44ab820b041e488415c92450a39046608c97191f3d0b8e1e3836a82bf45a4147865b1085044e8a781b3226d02d605a815f02264ada170c2e1145e27ac8b942e180f206cc8ca42dfa2a644cc0d9914a816b2d2c16f80b52a0a0f544c140b5800202ac2f5838705d622bc25280dd28ae02d4276805d28ce36e46c2405d8606204412e805c85bf0f3c1f5837713050ab61a2832703663c320eac1d505be39fc1568d7285bf0d145178d7a83ab07546bb404d809a03d2165c097015614a20f7c1cd05a2002c0f782ba858f39ac69542c1858209e423342c584b6079c14a42c1881605ac1238279009643520a3c1472b760cd4069884c857710343f78416856b0b0c12384aa85670acc0d9834922910ace8968a2f22610aa625688e7082d04be07782092786097a084c32b068613da081c1030aa61ff493594f52aa2516c1bf83750f5656a2081c10301561ff4097849b0c7638942284103aa9e0aa4402810302110aa6154959306790aa605587fd12260b8400a4109815605a42a887cf0ffa0424381849b24d610041a7807d1d7508866dc8220854b079c1a842a3884e07bc28f429f9daa002c1128eea852f446414b900685330bf417d42978a9a4472146c38f00fd063e0c7911d03223baa0c7c18f03263bca08ac1151bf506e61af81ef037107a62e892fb1b91050e0f7842f028607a211ac1e303de103206cc39304fa0b1420b812300164e3c06c92bb1f064e242e882350ed212b213cc7ef012a07da0b5c4c10fde12ea056c0c90a6e0b2c04a882f09be1da42574009815a360c13c829709d203c4020806b26f219e40048299053e1fa43a18155051a29cc94d82b5011e24f467c816b18ea30743c4429f84f202b46c1829709d203c4020806b26f2182c1f9829f060623cc34d808f070a0004ac38122853f47f40d991d2853346340d99176852f42140d9805a851b089487c81b321d509e60568d832ddd02b613c80ad03660c9c8da4279a3da470c68f91e084df08ac11b904a84cb133c512425f8e9200f4003425d8676001a12ccf8d044a3e12125c37527d107ce88b91191afe44720f2c1e523723c3c19991ae83cb07941b1831923ad079678d8d7f1e4d075e1d38de082cb072c0b241d59cf60a3474841c98b9a372a0bbc2d9102e0aba0aecf8326fe09949bd4157838e04aa0a1c7ef14c10506236829f04b104ae0e483150d8a0752090c01118321b0c364827a8217042c18a41138b2a165c851410f838a072c5d94105a34e0e2c07a40fd81d205da073cfe3030a465a01ac035225e451c4c68ef281bf1e7c94540a18606028400340a9822a09f41628392814314c437082cf22d5025e04b93d90995025e3cc809701561bd400a40978f9e016400c81d100eb0714239401980320c5400080a880bb1b84298916a803302a400c80e310ee0284271967300ba0c34172958d04c603c4079804100ea29d445786931d5604acb524075812e0cfc05084e305a2098c01180a301ce0c3c003852d00e9006602e830d0142138c054826305820064187863b01be008c06e8a1e81bf131c06f81570d2622bc07a40df85ca38441ba81f28033025c00c857d06720cfc163824d078251cc53081c11b662514052886f01e2034c11282a88153025c19e40198142138c00c93d90581006600c829700ba0c3405084e3012e1384a2a4019852e0284271805d00320c3202ec05d000e028427180a907ae5854054805d000e028427180df28d20b0206fc0a900ba001c04b833f077a0b1c06f83df06c2298440d830f02420b7a06fc0a905e6025c19f80ab005d02a617980a901fa0b02054c0970afa0cfc19c83c1073202a44a8882b154902a604b833d0afa0284271884f28e60b7c0ae830e80bb025c19f82d500ba1c6436180a9015620440c440a985e6025c19f802f0225028604b833f07760c9408780ab0afa072c1ef80a11d5602a4067810502820c3c06f82c12a8a198a0a0c097067e1b241688598820b025c1ac833e8153028404b833f039604141ef40a1812e0cfc08780ab0afa02a400383bb061a0b6c1a9814105be028451f82c08283025c19f8353021e02ac2be83bb1145043e04b833f021e00bc19e410f812e0cfc087811383960f7a087c0a9000e043c13183f704de0b7c06780a9000e043c3fe849f02a6178404b833f025e175c08988db244205041f383e5223905063fe8097067e0e64a3987cb061e1aec13c86950e9d04be200887709d239d2089c50b0bae54742ac410f893e054c2f08325012e0cfc131857d0672072c12e87831cd20f7c4ac895d1546209442d82df294e142c069855910ee) (q (ReplayFast.packedGroup 6 0xb94a8083b104be1b3c0f3834d2d524c6c48e813c80bf00d4041808d122602746dc892d0c1a017a01ac033004207ec17295010002008417c808f00d20d343ce87930c6500ceac3802105ca540455f86328043244c04e80a90192040c01580212b0e00cc01a8db900c20954889868504be09a441b40618d2a5a7488980f2806b0b943c5877b01be1a841ba85f504ea00c401a40338f3e0b9403080cf01be38141ba812926f50086489809d020602a4010886500c2033c70296b904be1d3c37387e90642023405c8032819f2194350937f006901864328db900c2082483a801325250186509937a8043244c04e80a90e32002c067823f047a03dc6dc80d91dea008489e91132aba1a148b0825f106e129c16e88c7119a4b1c93e8061201a3d247e59151031a0fd42a5839e81b3027407b80d92d3a03ca07bc913013a02a400580cf044a08f43bd8ed501b3244c04e80a900160324081802b05ca1a8434a93792226036407b87ab0c9604041ba82848203244c04e80a9061903de18f8f4912c503663d687af0c1d033e489809d0152002c06780d91dd603dc3509379033e07ca07bc913013a02a419780c912260274081802b0152002c06c8eeb019e0234041833d0ef60ecc889892d0bea1874313825f0b4a1b9437140d99226027405480d90482447a06cc913013a02a488d86a1068a4472067c0c91226040c0158aa3188a0cf2064c10312260274054802b0796029c0649505002a294406c820103de002c08f82350372178c20d8445084a142c4ee8315029e050c21785d7129608fc11e81c1048e22dc0ac81ba8193244c04e80a904e60324067800b03960a8a067c91304e6032404e81ed02290326489809d04fa0e4c1748416815b0ddca7082a6813b032404e870b122600ac067869b0e0e038c08b80ad01ae0eda067c09d24f5032604e8a8d04a102b63a587af04bd027662e809d016a07d404ece0f042e02740568e6b03b60dca056c1ad013a0e741df81090d760324067964901ee02b2067c5bf019e077c1c640c9813a0e741df81091c1e085410b83d50d76098c0569649259a51cc2df875f0966089c0ed82ed02ce35d2056c1ad12a220ac0648273035a02b204ec1091c1e08540d6946907aa1aec1278113095a16fc08080a7072622c43ec8263013a0b9419e81f90b4a0ecc9a74113835a383c10a83d5067a48ac0f441099c1e085c1ea87e902120c4484f869b142e190a084d469035a1fa408081cd1c1e085c35d82bb293a327404e909f07aa0b1c3214101835a03de0ef833c81930fa41688412813b11cc1c98417095a25cc3b4809c817b1e4cb1440b9867a072c6db8132815b0cf41d9809583960dbc0994033849e11cc24c8c55029600cc19e407d88e60aa424c406f930a066202fcdcb0679011e5a195e28067255c4ae922110b62b0c069882d1cba04041c9402b80560cf40378c5d2a86011c02f802b0a5e012c04a802b0a5e01bc023805f0066012c3f4807d0fca3174aa1832f223a001414d812d07f101f6297805f00961fa499c80ad267602e4099807d1dd502e60db86fe815b3174aa180958d42110c24488650ef5012e2a88169200d00ce0378c5d2a86011c02f802b012a00cc2a8816908120532019c1a500de00cc6db85d3017a18a406440338bd602540378c5d2a86011c02f802b006610842e8850d022629dc4c44033805604cc02381cd02d601bc62e954300be029c29781cb049e012c13e846702923ff486284110d924ce443494c9096e00cc860409580de011c02f802b0a5e44a2037c047005614bc181881104ba44a2023c02b008e001c181881100de11cc09982d71c7202e4723833c80df011c4088303000e00ac29780952252158416b80e31a3a13040378149203e05a4ac3847d076d0256015833c808f00ac19e809502d600acaa48133015a01f40618c5d2a8614bc0238def1dae09e40254047805602b400b8047009220b2023c09502d600acaa480ad18ba550c2978013008e3cf4160409580560254aa48133015a01f407b80172ada145408481cb00dd042620795870aa2042481b40f78a5e3c2a056c0c301ea025462e83db0336389c0d28c5d2a861454350873505de09fc3bd40958056552409980c318ba14bc29d87e901ee06f451d8a0900de02b429b85c3012a137207bc0c301ea0ed4061802b002e20b4abc8048819312742f580f6817315440ff406f849e130401584170192098450c81c50efa267400c405f98ba02a2015c00100de00ac00383031022017c046825d06b644a48b1854726fe29cc551830e80bf00ac4088303000e000402f805d04ba22844ee8efb229e4514aa189370652370c361848b09a245aa02fc02b10220c0c116402b8056000462e80a92a86017c042c00b053e08f46d0405f98ba0004054802b10ca017c01a402b800201bc0158c5d2a8602a4046815d063100ae62e8081011a021c037800113ba00ac551808512d6057418f94d5023a218c263408598ba550c042861d0d2a4dec3bd4085893a11446fa860d01d2512a037c001010a01bc09a89dd003202a40f88f8101ba02e407488af1a4a3aac19940b9826a000455f80a9093a2ac42f5803503aa152405c82fc83ab075412f84cd01ed07c6042806f026a000414980a913ba006424e8ab10bd60c9427481f1006a03bc13284d10a920bec0aa41f189d2) (ReplayFast.packedGroup 6 0xec007867f000a00cc1e781ad2536537431a800d003a0fcc33f94dd222628e40b88002801b237c3d68918800b00b401d800d04e6003c33f80210606001401f912904ba0cf41da80c300aa485c08d80250fc10156006802d004200ec13983032252097419e85f9005500fe0108303007600341398005005a1bd4408402d80760034139800f0cfe008418191131b7253742b08eeb200e44a451c8297007e4472006c00f0cfe008401693c922264a6c6dc94dd108a20444cd800c805b00ec0078021008e097402a87af102202ac118806114e600b2030c2e500360ecc3a240558042011c12e803b001e19fc181833d1c6e44a41d9852f00aa0b941ea86530341011e1859407005500fe0bf8406801b003c33f8021060615843518655001900ee01d80e300765a74007403b801e19fc01d858101e500ee019800f035a19fc0108303000e00049ec887704ba204402e8d9722d61b0c725893680730e940a984a08067003c539947701e500a60e38018801f00a401c82b100762b1c01d802900720ac4010921907a244440078001008a0fcc019803f011e4a7499d80f9089e000c2a88046807f00a401c82b1007648641bf800f07620fcc3d7831d0f5a44440008d83010649dc2b48003007e017a023c021000e107415b87290326405a019c02900720ac401d921906fe003c1d883f30f5e0c743d691110002360c023808324ee15a40194047807600a401c82b107e61eb40109111001e00046c18045011e4a7499d844f006500fe014803905622824007403b801e00a401c82b1097e00040074039807200fc007803b075a00a4010933d24a615dc12580e9018e2a246c9848509dd00e601c803a807f003c59e803b801e09b401083b50186485c4d340358042001c250807f083500ce14d82990a51006e01080971021003e014937f00420c0c019803b0036001401a800b007e1ebc4009127223a44940238039046a012c00787830536065c7e283050a4a106c0b9842480970f3c90d8bbc808f3854709802926fe002c00c8047052a26ac0e282a2808f00640148047053607141fc40478042019c0b49277063e05cc088403f806a0084181801b225100d60108007059a006c019802926fe00d402390730ca236fc36e82d30d6652d428e40358042001c01a87310446435a01ac021000e0b3416982230a3a43741e886510069006e01d801b046e00a49bf8021007e02340258d5d04dd012e014937f008f0084003873100b500fe010800705a6292a00dc02926fe0084181800b008e194437082831b7e129c35184850036434c8b6914f228a19cc03182e2803700a424384850f5e1eb411290c32182431c86790d10a9600fc290801a808f00a49bf800b006600841818047044a434c3d790cf060207841d596e307d5011e014937f00160894865403b806600a49bf802128f20ebc29886e1177a00ec1f986350f5e1eb4b718ea904de002c865832d001d00ee010803328f21b84298802926fe25b2019c0290042097401d802b015600cc023804b00420c0c014803b0066011c01580ab26f209749bf808d22521ebc0f98a8300c24112023c52f0a8e021c04087870162011a019c029007600ac055937926fe008412e800b006614bc2a3808d1546067c18640338042001c014803b005602ac9bc825d26fe0c0c002893700fe01943d7833d224e446488e808d0066152c018831f083501960108303225100ee014937f00420974005830300ca025c408803a80cb00a403280691b6d0186014806926fe008412e800b00c2048a034c5d3018a008432882830dba1a8c358848709ad0186014937f00160efc010830300c207840dc8e4903960dea032c02926fe008412e800b0a621b84030d0cb044a448201ac2831b7e262c72d4033a24e401c14d854f059500b60b4855102fa401a014c0210606001c0148657005a08b416c94c7006600d408680011f7604cc061805f838a006201ac18f000204ca019c033005100b60168029810a08e412180288067192407a402d81ea031ca3e40219226008401680331c5a03d2019c001004100b601080350a2a00b401980610032071c02f891300e90186016803300be008448987e900c25a3c03e4061804200b466f803306e6017e0108913013a017a019c033004202743cf80610e824b8c1a6829502c605840c18291017602b2030c02d013a00cc3cf802100c201a4949825f2c1a01941da80c30aee024c1a580b70369019604e80332a0a0392030c0330f3e00d4010834d02c605840c1806103d6097c05d830680c300cc3cf86952bd5017e1738014806b00d4016960d122600cc04e86292226188401082c5121609b201ac035013a18a488980330f2600b4010825f060e0ac41254035922600cc04e86292226008401680350e82017c06b8597250209b202fc621017a0b1428b4035804202740008629222600d402f8a5b011e02fc022828f0e7e1dea02fc02100020274314911300661e4c176862f0c4200b402f80bf0c6238cc2bb82a480bf008404e8629222600cc176862f0c4200b4175805f018603ec15280b712dd017e010891304d900d60108001122600cc735802d00ca01ac4c8909b0c3209b2019c0211226154c015402d922600b4081802a805b00840fd8033006a0234041805f00420b94a80819b005a01841c2896b0f26589a030c6a10042)))) (q (q (ReplayFast.packedGroup 6 0x501c055800102de001402b81690aa200842b09006800b00040b78021001a006c2b08005001e14bc01280ab0aa2401a007c005001e211403986ca800b003c001801d0186006c010800d0ac2001418180071022458c51d835a801f000c00e80c3001e07e2012c01b000205bc01580ab02d1007600d8e2f0001006ea40802124320dfc8888029003a003c00183b100020014a80801b004a02ec46886db0c5e071400c81f9036a4a0418b85970b2a00b42b287a70f6d00b603580708053000c0109219003602ec00e83810762290436d86b110864444000816f005203ac50882d8805300040b7933902d255ac99d401b8006030c00d4025803a000c1d88021051e024c1458a5c803b007400180c7001e00040b7833d1ef206bc51d85a4803b51e400dc019002b0714000400f8336000a006d4a9008e000e000816f0042001c00186bb0a6236dc21440038006038c078800d002a000c062800f003652a4015401b800205bc0d6833c801f008400e82830006038c0008005000e003c15e819509de01dc0c581ad114d003e0068021018a006c060801d262a134c00180a301c600040b79257001e196415595bf026e150200ec00d000236dc02f401b800600040b78021067a06b4088400f81c603ca006c003000a008400386e1007a1c4c00a800d01c6003c00192f10019003e00181ad0122556c079400d80421b8400780050606001c2338811049e029c2e1916b001a484200ac003000a008438a897b0dc2097a001c015001e00040b78021000e006c167827d0d8616ac0018025003a0cf2012c00f0042001c00080ab0bde0f2436180a702de0c0c370846700da4e8c4cc86e728fd00762f7800f015612643de800100420c0c2e980c51b6e127406685b113160aa406d85188007008400382cf000205bc40880028037000402f8015004251e41d785310dc22ef400d801d042607da00ec02106060b0ca398945243a214c00084f30292170c1d3816f000a001c458832315863a0c37382a101a61df4a8a899d056a14dc51891330e46472a00dc3af177a0084a3c86e10a6200541818007059245ac400801b09ba290c0fe401b804251e429883030dc2001c00a82c922d620041d78bbd0036075c25d401b804251e429883030dc2001c00a82c922d620041d78bbd000205bc2018149201e4ce400d925b006e106200dc021000e0b24126800102de046405288f4802b00040b7851d149600040078393075e2ef41d2814928f20e5c01080072902078c009cde109ea0da44ac888112d1000e19e80030141003e0e58000800703142e9800500420c0c8b180071b6e1d5c8a7930f0e4245b2000c00500420c0c003800f000211cc00980030a3e0b5402c87cf102245b48b18721229d000e0008133242e000a009c0010266000c90b86e70002003c239839d000604cc06280210606001c28f86c300b222c42df8e410961000600189dd0002003c0028021000e14c4370825d22b60d6c0468ef704924482007c00328f204cc1d792f1004251e40008531177a004a001c019000a000c00780150036025cb0f801d00020094014800500420c0c003825d120a458c1ad8249011a3bea014c2e50b8e0ea40108303000e0e4c36184db116209f4373866f2b1a0174071849d10ee37d2012c01b00420c0c003802f082e0e4c12e86c30311007604b8019038e093a00ac01900420c0c00381ad061252040009111002a10340fb809b03c500562e38bbd072a0ddc8888001035a0f3c0108303000e005428e92450d8625144588853243a1b9c74193910e9a1df406996fb009500560108303000e136c27a8de112ae0e5c910806f039d003e00180190042001c02c85c7067a0f3c0d6850909b6494c28f400d8e4622c2001c00d001e016400187cf0055003e00c8015001e520400083d129524bc41bc8029003a00140108007074a137c742820300fd00760108007003a0e3c012823503c60b4c005402580420c0c0038e690bbe255c4ae922110b6491401c8445041e529a00ec01d004900a6002803504063a1200ec0210606001cb2a801c804b00841818235081a0764254401d80420c0c06a8444801f005400c80210606001c01585c7003a011c5518029095a130424c83930a160f140a985e1248a1b0c4a2800f10a6224445081c3092a034c38a891a803b005401583d9003200841818007005e151c20b84c1093204c416d801d051a24da00ec3c500420c0c0038257019625144dd8dbd246a119c35d875f018e26bc0298a78802b00040028021003a158400a8aa3082a00944509437290a50bc0974025800a00840038e05219202341ad401d800a5204129877b02ba3812009c0050042003c10d82190c3a0a0c00982050add003e0028021004a001a006c0050042001c0068001001e0074aa280258ef6381404696b906b644248ad822b233d00760078021015600ac0008005295205b4742856f05060bd2007c021015600ac000874d000a001c36183a503c614ec2f1800f07a252a497881e106f20b6c0b683550ef6082c45082f50d12051c2b4400f80020e9428e9545000a008400382cd041a0d6c864400d803201641fc800f001a147a007c5c7075204cc0108303000e1b0c10888b1142a1422006c5c70752016401080ab00560c0c003800d0d7622c437386ed260a1422006c133018e02ac7dd802a800b) (q (ReplayFast.packedGroup 6 0x10402183372bae04e40858fde80f3006c6ac805b228e08ec8f5407181a601c44f580f3003601e487f80531ab206c485240798022034c079867d008e360c03c90c7208e08dc86c407980b2003c00d80131bb6365c02084d900f501c600880d321ce03cc03b912f003601c48e08d590b1901c600d8ddb2526010484e4011801e00740258011003601c487393210cfe376c3518d97008e010454284d90c46099c03c407180e2012c00d8011003a003c68f90f1264219fc6ed86a31b2e011c0208a8509b2188c135807880e3012c00d8011003a003c8dc90f5264219fc6ed80710d46365c0238041122e2a1426c862300f3190460840679f2a3e6468f8f9a80a7020c4f5912e809301240294001803605e40c2900b1f92019c0218f9f00024ad2028c051007e1154360814480eb01640b2402da2621ca48e64007805a1b8401f802b00ea00cc0068007006601e403f8177003601f203fc05d0f5a159c03740078056234403a8033001a01e4370803f2dee001c03ec13300e71154087807300f7123c22a407580f201d400e4079809a4dba03ac09900d101ce123832b2371007600e80728023004403a40198032064c009404b83ca0ab40f2804b1e22347c78e406fa6f2259c0794063805e000a028c1cb0241012e0f28329131a46c2024c7af0095007e39987312401007600f8a2f0039007e00f8327036646ca00fc01f2375008e0119170806f06cc51791cb09723d82011d18b0692462200fcd7f23b100760398331069246ba003c003006e007c00e80350046001c157402584664522011c0290f5a018c00f8197005a000c0108037003a549c6c9401f834600d4003401d80a24a1200dc033000d006603f8019064e007200cd1711afe45f2008c011064e06cc8954011a27235fc896400780320154046800d020a004407884e90036003c037801f007a09ec00382b30c45007e04680870102234437084511eda0122003c055001e09ec00d806f0f6e015c046801900ba004401180f1004a16740068105000e011c043808104520c4c330937b20fa01ec22888d102820f84122801f00f101ee1d88087010202d47558ccb011501be007808d003201740088023003603c42748055001a04140238081043e0d3c0ce80b501ba131c114960d007a09ec0a8814106be0d5466a402392024274110401b802203c400c808d26f20374457800f00f5004602e802900320234043808100fa4e14008839b0ace006c3a1893c8037003c043808d0102006403e938500220e6c2c980b511420c6c02a800d020a00a43f48061008e08a429a8649010a0c8400d80230e620d6c7ce81bf2059008e0a88bb91a1e076466a401b811a015400681050032020403e9385016a2284190806105ae0f8413d81d305c2091c00d4011801e015403e80290166227404f8023003202340409385016a228418d86830dce003408287e900c2011c043806f136e1c343968011149208a4004820702ae0bdc0768c548023011c00c808d010201f49c280b5114201540068061020a0094014889d0dce16cc3f4937f002209ec04281570439021616f8085048a08bc86e4085a402472c0d991f280230d6c04182d705a6306c20f8011116101be014806f04524dec02b931881070acc8a8407d863600ea00fc07d1a1d006600f8055011a0034082801900e501fe8bf91891a3e45ca03ec24704f501d689d91471a3e44ba039c073237246c44da91c080e701cc8eb82f123d501ce68f89eb23bd01c602d8d1f211d007e02a808d003e0c9c1988d7f001a041400c91ba80030724000406f83520002036cdd9000101a6981800080cb4b94000406387da0002030c9f90001017e1dc800080bb50140004059a94a000202bc94900010156a21800080a7524c000404f93a60002025c64f0001011e98b8000807f506c000403b927e000201cc8f7000100de9998000806b179400040338bce0002017c5c9000100b640480008057203400040298c160002012c605000100862e58000803f0004a21808d2472007c0d983490032476200fc105235e28bc00c91b2803b06cc8b7401b8002023491c810522e10066000860b11ee4c0c07181a8802b4c1c000401380024c1c099400fa64e0002006d2390001001e00081550fd20ffa002c9070001000e95b80018036000499e80028003001400d8007000600040b780210606071459680192d1e14da003c00300360014000816f0042001ca3c800d165a0442006c00f00420c0c0db400780360034001800100420c0c003801500321014b478013074600746f084bb121212a200ec00100420c0c26e89090965004e00d80150032003401084050002001400384df085e10340a48012803700040e5801b000600040b78021000e0cf490b800d000a093c20b84671c7a09f200dc003000205bc19e83b5018606d4940859b034a5a3c006802b19fe013c057400f8002072c0028003000205bc0108303038a00640d283b501865a3c70681b500fa041c202801d001e006c0ad83d101fe348200ec00500020084181841b0a52242427b401b801a09dc002800100420c0c003800f0a16006c63895b112ae137c00f84dc80370034002800100420c0c473840c801f0034002800100420c0c2548425175612ba006c005000600040b7802106060034430809701560ed4b47809500f900360018b3d0006) (ReplayFast.packedGroup 5 0x4200cc1850326039c7e483e10241005e3a68008800b00243508005002e1e3400d4017813200243508057090a022400b80e90071005e33c828f00320ac400b8716800b0024017805d003e121c002401f801219e404c805d0042122c211869f00521eb43d7806d0e9a008c3b88125027a1ad412d801f03060384032402380da00bc01f813b034e589c09e80332085008601780090902001629c87af0009007e077828f07c613a4afb848a8037122c51080bf02bd004631190331fee40947a082710021006614790692c09005e12d83e2802700f40a24011abc2217c0ee40078066001a005d153003e47b2003c007001a015408240098012001c00a90448013001c07a8003005e00848d34007800e00a402e8009009603cc07a806f000600d401087ad0356159a004c00b00360044003800900ce03c46c180411efe376c7c382251f1d004600380110cfa0062008c00f0022001c0048013253a016c005801704b1006600e801880270074009801101e603d407e8126803b006c01340118012003c0d9834500923abc0238059002a01ec55a8012801700a4074805f001e006c009806300b200ac03940078012003c157801d001600440d98a2f1f2e03a4274802900be00b4003803704f5004600582af0036004c0c98022801700741578009001e002c8a38f9b23d603a4274802900be47bc003872300ed002e1578009001e014c00580e90052017c008400b9f4627ac7ca40098012002a008c007003e01da004c2bf00120074035801b2761002e008820b045200260188011001e011494e80091ba2002a004c00f057e010c06980710076005404c829d001101c60078045253a00c40088071210101de311827a80e308948b9404581a619f49ce404381a600e415f8031008a010c7ef40458036004c0c291888063034c079801b00260124018807100f201f46bf8077008a016a03ec01b0026061c7eb40798036004c7e3818d223501160228d8326763f6c0ba902880ef088c00840718062012400d8013030e01c2018c049008601dc01890231afe40a2024c1b3064e012402180770062408203bc01b02f6004a021c04300364eb2024c01b0026064c0d9801b0026061c7e7401181a6004400b80770036004c03c81b3145e0c9c87490e326f2012402c807d030e3f0203ec043256a43540c0900080f301dc00d801321ca0d246bf90f721de4de4024805900f23f0c02192b521ae06048014079830e004a03bc07721ca0d8c76e407783660d1476c4017802e03ca038cfd706923f8200bc01b27790046069801100e243d407980590d1601dc480800f0036356400980791bb601243518d97002e))) (q (ReplayFast.packedGroup 4 0x2600a803300161b840cd8007000a0abc713808926a22344001859d0b36018402e8057001a266c00e80e905120a0401d931f001204fc00982b92b1e0d0431c401386fe0f5497a4009802a002c00288d10dc20a1c0039351000616742cd899b248e0022002c0150066002c370819b2736001c001859d0b360184014800d133600743d780050d321834359848501ea11341438289017e5b8c592400b800e000c2ce859b0066018402e802900ae011c00e8015026600344cd8019001603cc07a8dbb0926037407184410f5a1ebc00b844d2b6e0d345a1881f01a20f6c4f6400b801600cc03080070006011c00e80150266183424280128017001c00c803300c2011c00a800d000a4d4400e8133028a01d4028810f0ae6002a004c03300c2011c00e80150266003400486148033015c00a80070066003402684330032120c01c806901c64c6200cc04d002a001c019800d086619540798a2109d200f400e8015026600cc03080470289005e07980fd01e9004653d8025048a2c02004c0750ae6043a002c0050dbe016401487af002e04cc00480470d42004400c817b0322006c80d8f07090e02240278187256a3f4a00dc12103a204aa00cc13300a2465a008c0170266002402386a102f2064c00c82ff00c6002409f8da705e603d42438089256a) (q (ReplayFast.packedGroup 1 0xc0058001009a4a12000c005002a00cc0038061008e0074099800d26a21224157800901e24f2c459814500ea043c0ca80110ae6000411587292205) (ReplayFast.packedGroup 0 0x78033001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38383 : (runProg 6 (evenMask 217) (s38383,get4 s38383 0) p38383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h62 h72 h79 h80 h84 h88 h92 h103 h104 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3297 124),Z7322,(R u1 Z3 1)⟩,⟨(R Z930 u84 84),Z4370,(R Z7818 u108 108),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2456,(R Z6420 u104 104),Z2456,Z2456⟩⟩,⟨⟨(R u72 Z172 72),Z3575,(R Z7524 u108 108),(R u72 Z172 72)⟩,⟨Z1131,Z4568,Z1131,Z1131⟩,⟨Z1847,Z5558,Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R Z6608 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R Z7613 u108 108),(R u65 Z441 65)⟩,⟨Z1322,Z4969,Z1322,Z1322⟩,⟨(R (R Z2053 u8 8) u39 39),Z5718,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2820,(R (R Z6831 u92 92) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z575,Z4087,(R Z7699 u92 92),Z575⟩,⟨(R u93 Z1490 93),Z5106,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2260,Z6012,Z2260,Z2260⟩,⟨Z3016,Z7089,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3328,Z7353,(R u65 Z27 65)⟩,⟨Z988,Z4430,Z988,Z988⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨(R u113 Z2508 113),(R (R Z6466 u88 88) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R Z7544 u104 104),(R u65 Z227 65)⟩,⟨Z1158,Z4651,Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z5601,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2671 124),Z6656,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z491,Z3822,(R (R Z7638 u88 88) u92 92),Z491⟩,⟨Z1358,Z4992,Z1358,Z1358⟩,⟨Z2150,Z5756,Z2150,Z2150⟩,⟨Z2846,Z6851,Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4142,(R Z7719 u92 92),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1506 29),Z5128,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),(R Z6074 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,(R Z7148 u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,Z7491,(R u65 Z62 65)⟩,⟨(R u20 Z1005 20),Z4479,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1791 u39 39),Z5509,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2525 49),(R (R Z6502 u92 92) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3672,(R Z7568 u88 88),(R u72 Z286 72)⟩,⟨(R Z1199 u88 88),Z4705,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1947,Z5639,Z1947,Z1947⟩,⟨(R u62 Z2748 62),Z6774,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z509,Z3866,(R Z7657 u88 88),Z509⟩,⟨Z1400,Z5016,Z1400,Z1400⟩,⟨Z2187,Z5807,Z2187,Z2187⟩,⟨Z2868,(R Z6925 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u15 Z732 15) 16),Z4170,(R Z7748 u108 108),(R u16 (R u15 Z732 15) 16)⟩,⟨(R u29 Z1557 29),Z5151,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),(R Z6192 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7217,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,(R Z7508 u88 88),(R u1 Z103 1)⟩,⟨Z1091,Z4526,Z1091,Z1091⟩,⟨Z1825,Z5533,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6548,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3722,(R Z7587 u92 92),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1266 29),Z4916,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2015 103),Z5675,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2784 u126 126),Z6812,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z554,Z3915,(R Z7676 u88 88),Z554⟩,⟨Z1425,Z5053,Z1425,Z1425⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨(R u62 Z2952 62),Z6995,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4327,(R Z7777 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1623 16),Z5183,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6378,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3259,(R Z7266 u104 104),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3307 124),(R Z7334 u88 88),(R u1 Z8 1)⟩,⟨Z934,Z4382,(R Z7831 u108 108),Z934⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R (R Z2485 u80 80) u104 104),Z6430,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u72 Z180 72),Z3589,Z7529,(R u72 Z180 72)⟩,⟨Z1141,Z4576,Z1141,Z1141⟩,⟨(R (R Z1865 u104 104) u108 108),Z5571,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2616 113),(R Z6620 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z469,Z3769,Z7618,Z469⟩,⟨Z1329,Z4974,Z1329,Z1329⟩,⟨Z2083,Z5724,Z2083,Z2083⟩,⟨(R u103 Z2827 103),(R Z6836 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z579,Z4102,(R (R (R Z7705 u92 92) u104 104) u108 108),Z579⟩,⟨(R u93 Z1494 93),Z5111,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2268 u60 60),Z6034,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3022 u60 60),(R (R Z7110 u88 88) u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R Z7362 u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z993 20),Z4447,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1757,Z5476,Z1757,Z1757⟩,⟨(R u113 Z2512 113),(R Z6474 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z264,Z3641,(R Z7549 u108 108),Z264⟩,⟨Z1169,Z4658,Z1169,Z1169⟩,⟨Z1925,Z5607,Z1925,Z1925⟩,⟨(R u49 Z2688 49),Z6682,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z497,Z3827,(R (R Z7642 u88 88) u92 92),Z497⟩,⟨Z1364,Z4998,Z1364,Z1364⟩,⟨Z2157,Z5770,Z2157,Z2157⟩,⟨Z2850,(R Z6857 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4148,(R Z7726 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5133,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3079 124),(R Z7177 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,Z7495,(R u65 Z66 65)⟩,⟨(R u20 Z1009 20),Z4495,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1800,Z5514,Z1800,Z1800⟩,⟨(R u49 Z2529 49),(R Z6514 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3690,(R Z7572 u88 88),Z290⟩,⟨Z1205,Z4718,Z1205,Z1205⟩,⟨Z1956,Z5649,Z1956,Z1956⟩,⟨(R u62 Z2754 62),(R Z6798 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u15 Z518 15),Z3875,(R (R Z7661 u88 88) u104 104),(R u15 Z518 15)⟩,⟨(R Z1408 u92 92),Z5023,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2196,Z5839,Z2196,Z2196⟩,⟨(R (R Z2889 u88 88) u104 104),Z6953,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4174,(R Z7753 u108 108),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5158,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2356 109),Z6218,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7231 u88 88) u108 108),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R Z7512 u92 92),(R u65 Z117 65)⟩,⟨Z1105,Z4531,Z1105,Z1105⟩,⟨Z1829,Z5538,Z1829,Z1829⟩,⟨(R u49 Z2577 49),(R Z6570 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3729,Z7591,(R u72 Z380 72)⟩,⟨(R u93 Z1287 93),Z4953,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),Z5689,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2791,Z6817,Z2791,Z2791⟩⟩,⟨⟨(R Z561 u79 79),Z4062,(R Z7680 u88 88),(R Z561 u79 79)⟩,⟨(R u29 Z1469 29),Z5091,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2239 u108 108),(R Z5986 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 Z2965 62),(R Z7017 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4335,Z7795,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1628,Z5419,Z1628,Z1628⟩,⟨(R u109 Z2411 109),Z6386,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3264,Z7286,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3314 u126 126),(R Z7339 u88 88),(R u1 Z18 1)⟩,⟨Z954,Z4403,Z7836,Z954⟩,⟨Z1733,Z5455,Z1733,Z1733⟩,⟨(R u49 Z2492 49),Z6440,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z194,Z3595,Z7533,Z194⟩,⟨(R Z1145 u88 88),Z4599,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5577,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u20 Z2647 20),(R Z6630 u108 108),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z478,Z3795,Z7625,Z478⟩,⟨Z1341,Z4981,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z5737,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,(R Z6841 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z583 16),Z4107,(R (R Z7709 u92 92) u104 104),(R u16 Z583 16)⟩,⟨(R u93 Z1498 93),Z5117,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),Z6052,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3028 124),(R Z7127 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R Z7376 u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z997 20),Z4454,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1762,Z5490,Z1762,Z1762⟩,⟨(R u113 Z2516 113),(R Z6482 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3647,Z7553,(R u72 Z275 72)⟩,⟨Z1173,Z4675,Z1173,Z1173⟩,⟨Z1931,Z5616,Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z6748,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,Z3848,(R Z7646 u88 88),Z501⟩,⟨Z1375,Z5005,Z1375,Z1375⟩,⟨Z2162,Z5779,Z2162,Z2162⟩,⟨Z2856,(R Z6864 u108 108),Z2856,Z2856⟩⟩,⟨⟨Z714,Z4154,(R Z7734 u108 108),Z714⟩,⟨(R u93 Z1531 93),Z5139,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7206,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7500,(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),Z4513,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,Z5520,Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R Z6532 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3696,(R Z7576 u88 88),Z298⟩,⟨(R u20 Z1212 20),Z4907,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1969,Z5657,Z1969,Z1969⟩,⟨Z2770,Z6803,Z2770,Z2770⟩⟩,⟨⟨(R u15 Z530 15),Z3879,(R (R Z7667 u88 88) u108 108),(R u15 Z530 15)⟩,⟨Z1412,Z5037,Z1412,Z1412⟩,⟨Z2205,Z5853,Z2205,Z2205⟩,⟨(R u49 Z2895 49),(R Z6973 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z789 16),Z4187,Z7759,(R u16 Z789 16)⟩,⟨(R u93 Z1581 93),Z5164,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),(R Z6356 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3216,(R (R Z7241 u92 92) u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,(R Z7516 u92 92),(R u65 Z127 65)⟩,⟨Z1114,Z4535,Z1114,Z1114⟩,⟨Z1833,Z5545,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6580,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3735,(R Z7598 u108 108),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1304,Z4957,Z1304,Z1304⟩,⟨(R (R u103 Z2027 103) u104 104),Z5701,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2805,(R (R Z6821 u88 88) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u16 Z566 16),Z4074,(R (R Z7689 u92 92) u104 104),(R u16 Z566 16)⟩,⟨(R u29 Z1477 29),Z5096,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2244,Z5996,Z2244,Z2244⟩,⟨Z2982,Z7054,Z2982,Z2982⟩⟩,⟨⟨(R u20 Z896 20),Z4350,(R (R Z7802 u104 104) u108 108),(R u20 Z896 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5424,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2435,(R Z6402 u88 88),Z2435,Z2435⟩,⟨Z3272,Z7310,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z7347 u92 92),(R u65 Z22 65)⟩,⟨(R Z983 u84 84),Z4422,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1737,Z5460,Z1737,Z1737⟩,⟨(R u49 Z2499 49),(R Z6456 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3615,(R (R Z7539 u104 104) u108 108),(R u1 Z206 1)⟩,⟨Z1151,Z4606,Z1151,Z1151⟩,⟨(R u45 Z1880 45),Z5593,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2662 124),(R Z6644 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z483,Z3813,(R (R Z7634 u88 88) u92 92),Z483⟩,⟨(R Z1354 u92 92),Z4986,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2133,Z5743,Z2133,Z2133⟩,⟨Z2840,Z6847,Z2840,Z2840⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4134,(R (R Z7714 u92 92) u108 108),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1502 29),Z5122,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6064,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3032 124),(R Z7138 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,Z7391,(R u1 Z42 1)⟩,⟨(R u20 Z1001 20),Z4470,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1786 u39 39),Z5498,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2521 113),(R Z6492 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z282,Z3656,Z7560,Z282⟩,⟨(R Z1195 u88 88),Z4693,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1940,Z5633,Z1940,Z1940⟩,⟨Z2731,(R Z6767 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z505,Z3855,(R (R Z7652 u88 88) u104 104),Z505⟩,⟨Z1383,Z5011,Z1383,Z1383⟩,⟨(R Z2183 u108 108),Z5798,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2864,Z6873,Z2864,Z2864⟩⟩,⟨⟨(R Z720 u80 80),Z4163,(R (R Z7741 u104 104) u108 108),(R Z720 u80 80)⟩,⟨Z1553,Z5144,Z1553,Z1553⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6178,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7210,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R (R Z7504 u88 88) u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4517,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5525,Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R Z6540 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3716,(R (R Z7581 u92 92) u108 108),(R (R Z323 u8 8) u39 39)⟩,⟨Z1254,Z4911,Z1254,Z1254⟩,⟨(R Z1973 u104 104),Z5666,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2779,Z6808,Z2779,Z2779⟩⟩,⟨⟨Z542,Z3883,(R (R Z7672 u88 88) u108 108),Z542⟩,⟨(R u20 Z1418 20),Z5043,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R (R Z6984 u92 92) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4322,(R Z7770 u104 104),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1594 93),Z5177,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2383 45),Z6368,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3237 u61 61),Z7256,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨Z139,Z3564,(R Z7520 u92 92),Z139⟩,⟨Z1119,Z4550,Z1119,Z1119⟩,⟨Z1837,Z5552,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6600,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R Z7607 u104 104),(R u1 Z408 1)⟩,⟨Z1311,Z4965,Z1311,Z1311⟩,⟨Z2042,Z5711,Z2042,Z2042⟩,⟨(R u103 Z2816 103),(R Z6826 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4079,(R Z7694 u92 92),(R u16 Z571 16)⟩,⟨(R u93 Z1486 93),Z5102,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2251,(R Z6004 u108 108),Z2251,Z2251⟩,⟨Z2992,Z7085,Z2992,Z2992⟩⟩,⟨⟨Z908,Z4355,(R Z7808 u104 104),Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5430,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2452,Z6410,Z2452,Z2452⟩,⟨(R u62 Z3280 62),Z7314,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3298,(R Z7324 u104 104),(R u1 Z4 1)⟩,⟨(R Z931 u84 84),Z4374,(R Z7819 u108 108),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5438,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6424 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u72 Z174 72),Z3577,Z7525,(R u72 Z174 72)⟩,⟨Z1138,Z4570,Z1138,Z1138⟩,⟨Z1848,Z5566,Z1848,Z1848⟩,⟨(R u113 Z2613 113),(R Z6610 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R Z7614 u108 108),(R u65 Z447 65)⟩,⟨Z1323,Z4970,Z1323,Z1323⟩,⟨(R (R Z2054 u8 8) u39 39),Z5719,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2821 103),(R (R Z6832 u92 92) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4088,(R Z7700 u92 92),(R u16 Z576 16)⟩,⟨(R u93 Z1491 93),Z5108,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2263 u60 60),Z6024,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3018,Z7093,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3331,(R Z7354 u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z990 20),Z4434,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1753,Z5472,Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R (R Z6468 u88 88) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3635,(R Z7545 u104 104),Z244⟩,⟨Z1160,Z4652,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5602,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2677 u84 84),Z6658,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z492,Z3823,(R (R Z7639 u88 88) u92 92),Z492⟩,⟨(R Z1359 u92 92),Z4993,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2151,Z5757,Z2151,Z2151⟩,⟨Z2847,Z6853,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4143,(R Z7722 u92 92),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5129,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2320 109),(R Z6076 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,(R Z7152 u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3420,Z7492,(R u65 Z63 65)⟩,⟨(R u20 Z1006 20),Z4486,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z1796 103),Z5510,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2526 49),(R (R Z6504 u92 92) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3675,(R Z7569 u88 88),(R u72 Z287 72)⟩,⟨Z1200,Z4706,Z1200,Z1200⟩,⟨Z1948,Z5642,Z1948,Z1948⟩,⟨(R u62 Z2749 62),Z6793,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z510,Z3868,(R Z7658 u88 88),Z510⟩,⟨Z1403,Z5017,Z1403,Z1403⟩,⟨(R Z2188 u108 108),Z5810,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2871,(R Z6947 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4171,(R Z7749 u108 108),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1564 29),Z5152,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6202 u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u62 Z3169 62),(R Z7219 u104 104),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R Z7509 u88 88),(R u1 Z104 1)⟩,⟨Z1095,Z4527,Z1095,Z1095⟩,⟨Z1826,Z5535,Z1826,Z1826⟩,⟨(R u113 Z2558 113),Z6550,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3725,Z7588,(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1267 29),Z4917,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2016 103),Z5676,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2785 u126 126),Z6813,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z558,Z4050,(R Z7677 u88 88),Z558⟩,⟨(R u20 Z1427 20),Z5088,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2236 u108 108),Z5980,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 Z2953 62),Z7004,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4330,(R Z7781 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1624,Z5186,Z1624,Z1624⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6380,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3260,(R Z7273 u108 108),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3308 124),(R (R Z7336 u88 88) u108 108),(R u1 Z12 1)⟩,⟨Z936,Z4394,(R Z7832 u108 108),Z936⟩,⟨Z1726,Z5449,Z1726,Z1726⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6432,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z182,Z3591,Z7530,Z182⟩,⟨(R Z1142 u88 88),Z4587,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5572,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2617 113),(R Z6624 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3771,Z7621,Z471⟩,⟨Z1330,Z4975,Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5732,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R Z6838 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z580,Z4103,(R (R Z7706 u92 92) u104 104),Z580⟩,⟨(R u93 Z1495 93),Z5114,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),(R (R Z7111 u88 88) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,(R (R Z7370 u104 104) u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z994 20),Z4450,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1759,Z5477,Z1759,Z1759⟩,⟨(R u113 Z2513 113),(R Z6476 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3642,(R Z7550 u108 108),Z267⟩,⟨Z1170,Z4659,Z1170,Z1170⟩,⟨Z1927,Z5610,Z1927,Z1927⟩,⟨(R u49 Z2693 49),Z6684,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z498,Z3829,(R Z7643 u88 88),Z498⟩,⟨Z1368,Z5001,Z1368,Z1368⟩,⟨Z2158,Z5773,Z2158,Z2158⟩,⟨Z2852,(R Z6858 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z671,Z4150,(R Z7729 u92 92),Z671⟩,⟨(R u93 Z1527 93),Z5134,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3080 124),Z7202,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,Z7496,(R u65 Z67 65)⟩,⟨Z1042,Z4496,Z1042,Z1042⟩,⟨(R u103 Z1808 103),Z5515,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),(R Z6516 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z3691,(R Z7573 u88 88),Z291⟩,⟨(R u20 Z1206 20),Z4719,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1957,Z5653,Z1957,Z1957⟩,⟨Z2757,(R Z6799 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z519 15),Z3876,(R (R Z7662 u88 88) u104 104),(R u15 Z519 15)⟩,⟨(R Z1409 u92 92),Z5024,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2197,Z5843,Z2197,Z2197⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6959 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4175,Z7754,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1568 29),Z5159,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z6224,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R Z7232 u88 88),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R Z7513 u92 92),(R u65 Z118 65)⟩,⟨Z1107,Z4532,Z1107,Z1107⟩,⟨Z1830,Z5541,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z6572 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3730,Z7592,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z4954,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5693,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2794,(R (R Z6818 u88 88) u92 92),Z2794,Z2794⟩⟩,⟨⟨(R Z563 u79 79),Z4063,(R Z7681 u88 88),(R Z563 u79 79)⟩,⟨(R u29 Z1470 29),Z5092,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2240 u108 108),(R Z5988 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2970 u60 60),(R Z7021 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4336,(R (R Z7797 u104 104) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z5420,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6392,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u62 Z3266 62),Z7307,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R Z7341 u88 88),(R u65 Z19 65)⟩,⟨Z962,Z4404,Z962,Z962⟩,⟨Z1734,Z5457,Z1734,Z1734⟩,⟨(R u49 Z2495 49),(R (R Z6450 u88 88) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,Z7534,(R u1 Z195 1)⟩,⟨Z1146,Z4602,Z1146,Z1146⟩,⟨(R (R Z1870 u104 104) u108 108),Z5580,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2649 u60 60),(R Z6632 u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z479,Z3801,Z7626,Z479⟩,⟨Z1342,Z4982,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z5738,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),Z6842,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z584 16),Z4119,(R (R Z7711 u92 92) u104 104),(R u16 Z584 16)⟩,⟨(R u93 Z1499 93),Z5118,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6054 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u124 Z3029 124),(R Z7129 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R Z7378 u108 108),(R u1 Z37 1)⟩,⟨(R u20 Z998 20),Z4455,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1763,Z5493,Z1763,Z1763⟩,⟨(R u113 Z2517 113),(R Z6484 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3649,Z7555,(R u72 Z276 72)⟩,⟨Z1187,Z4676,Z1187,Z1187⟩,⟨Z1934,Z5618,Z1934,Z1934⟩,⟨(R u113 Z2714 113),(R Z6752 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z3849,(R Z7647 u88 88),Z502⟩,⟨Z1380,Z5006,Z1380,Z1380⟩,⟨Z2171,Z5782,Z2171,Z2171⟩,⟨Z2859,(R Z6866 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z715,Z4155,Z7735,Z715⟩,⟨(R u93 Z1532 93),Z5141,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,(R Z6124 u88 88),Z2329,Z2329⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7207 u104 104),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R (R Z7501 u88 88) u92 92),(R u65 Z71 65)⟩,⟨(R u29 Z1057 29),Z4514,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,Z5521,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6534,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3707,(R Z7577 u88 88),Z300⟩,⟨(R u20 Z1214 20),Z4908,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1970,Z5658,Z1970,Z1970⟩,⟨Z2772,Z6805,Z2772,Z2772⟩⟩,⟨⟨(R u15 Z531 15),Z3880,(R (R Z7668 u88 88) u108 108),(R u15 Z531 15)⟩,⟨Z1414,Z5038,Z1414,Z1414⟩,⟨Z2209,Z5856,Z2209,Z2209⟩,⟨(R u49 Z2908 49),(R (R Z6974 u88 88) u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z790 16),Z4314,Z7762,(R u16 Z790 16)⟩,⟨(R u93 Z1583 93),Z5172,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2364 109),(R Z6358 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3233 u61 61),(R Z7243 u92 92),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,(R Z7517 u92 92),(R u65 Z128 65)⟩,⟨Z1116,Z4536,Z1116,Z1116⟩,⟨Z1834,Z5546,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6584,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3737,Z7602,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1307,Z4960,Z1307,Z1307⟩,⟨(R (R u103 Z2028 103) u104 104),Z5704,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z6822 u88 88) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z568,Z4075,(R (R Z7690 u92 92) u108 108),Z568⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5097,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2246,(R Z5998 u104 104),Z2246,Z2246⟩,⟨(R u124 Z2986 124),Z7082,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u20 Z897 20),Z4351,(R Z7803 u104 104),(R u20 Z897 20)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5425,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u16 Z2442 16),(R Z6404 u88 88),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3273,Z7311,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R Z7348 u92 92),(R u65 Z23 65)⟩,⟨(R Z984 u84 84),Z4423,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1749,Z5463,Z1749,Z1749⟩,⟨(R u49 Z2505 49),(R Z6460 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3619,(R Z7540 u104 104),(R u1 Z207 1)⟩,⟨Z1152,Z4607,Z1152,Z1152⟩,⟨(R Z1894 u39 39),Z5594,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2665 124),(R Z6648 u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z486,Z3816,(R (R (R Z7635 u88 88) u92 92) u104 104),Z486⟩,⟨(R Z1355 u92 92),Z4987,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2136,Z5746,Z2136,Z2136⟩,⟨Z2841,(R Z6848 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4135,(R (R Z7715 u92 92) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5123,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),Z6066,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3033 124),(R (R Z7145 u104 104) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,Z7397,(R u1 Z43 1)⟩,⟨(R u20 Z1002 20),Z4471,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1787 u39 39),Z5499,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2522,(R Z6494 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z283,Z3665,Z7562,Z283⟩,⟨(R Z1196 u88 88),Z4694,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,Z5634,Z1943,Z1943⟩,⟨Z2734,(R Z6768 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z506,Z3856,(R (R Z7653 u88 88) u108 108),Z506⟩,⟨Z1384,Z5012,Z1384,Z1384⟩,⟨(R Z2184 u108 108),Z5801,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2865,Z6875,Z2865,Z2865⟩⟩,⟨⟨(R Z721 u80 80),Z4166,(R Z7742 u104 104),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),Z5147,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z6180,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7213,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R (R Z7505 u88 88) u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4518,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5527,Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z6542 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3718,(R Z7582 u92 92),(R u72 Z329 72)⟩,⟨(R u29 Z1255 29),Z4912,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1974 u104 104),Z5667,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2781 u126 126),Z6809,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z546,Z3884,(R Z7673 u88 88),Z546⟩,⟨Z1419,Z5046,Z1419,Z1419⟩,⟨Z2229,Z5958,Z2229,Z2229⟩,⟨(R u113 Z2934 113),(R Z6987 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z830,Z4323,(R Z7771 u104 104),Z830⟩,⟨(R Z1604 u79 79),Z5178,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 Z2385 45),(R Z6370 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3242,(R Z7257 u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R Z7521 u92 92),Z141⟩,⟨Z1120,Z4551,Z1120,Z1120⟩,⟨Z1838,Z5553,Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R (R Z6602 u104 104) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3758,(R Z7608 u104 104),(R Z429 u13 13)⟩,⟨Z1315,Z4966,Z1315,Z1315⟩,⟨Z2044,Z5712,Z2044,Z2044⟩,⟨Z2817,(R Z6828 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z572 16),Z4080,(R Z7696 u92 92),(R u16 Z572 16)⟩,⟨(R u93 Z1487 93),Z5103,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨(R Z2997 u126 126),Z7086,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z926,Z4356,(R Z7809 u104 104),Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2453 16),Z6412,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3284,Z7318,Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3299,(R Z7325 u108 108),(R u1 Z5 1)⟩,⟨(R Z932 u84 84),Z4378,(R Z7823 u108 108),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5439,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6426,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z176,Z3578,Z7526,Z176⟩,⟨Z1139,Z4571,Z1139,Z1139⟩,⟨Z1854,Z5567,Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R Z6612 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3765,(R Z7615 u108 108),Z455⟩,⟨Z1327,Z4972,Z1327,Z1327⟩,⟨(R (R Z2055 u8 8) u39 39),Z5720,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2822,(R Z6833 u92 92),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z577 16),Z4095,(R Z7702 u92 92),(R u16 Z577 16)⟩,⟨(R u93 Z1492 93),Z5109,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2266 u60 60),Z6028,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3019,(R Z7099 u104 104),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3333,(R Z7355 u108 108),(R u65 Z29 65)⟩,⟨(R u20 Z991 20),Z4435,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z6470 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3637,(R Z7546 u108 108),Z247⟩,⟨Z1164,Z4655,Z1164,Z1164⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5603,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2681,Z6660,Z2681,Z2681⟩⟩,⟨⟨Z495,Z3824,(R (R Z7640 u88 88) u92 92),Z495⟩,⟨Z1360,Z4996,Z1360,Z1360⟩,⟨Z2152,Z5760,Z2152,Z2152⟩,⟨Z2848,Z6855,Z2848,Z2848⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4146,(R Z7724 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5131,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),Z6078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3044,(R Z7154 u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R Z7493 u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z1007 20),Z4487,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z1797 103),Z5511,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2527 49),(R (R Z6508 u92 92) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3677,(R (R Z7570 u88 88) u104 104),(R u72 Z288 72)⟩,⟨(R u20 Z1202 20),Z4707,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1949,Z5643,Z1949,Z1949⟩,⟨Z2750,(R Z6794 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z511,Z3873,(R Z7659 u88 88),Z511⟩,⟨Z1406,Z5020,Z1406,Z1406⟩,⟨Z2189,Z5813,Z2189,Z2189⟩,⟨Z2877,Z6950,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4172,(R Z7751 u108 108),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5153,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2338 45),Z6212,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z7227 u88 88) u92 92),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R Z7510 u88 88),(R u65 Z115 65)⟩,⟨Z1096,Z4528,Z1096,Z1096⟩,⟨Z1827,Z5536,Z1827,Z1827⟩,⟨Z2574,Z6552,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z342 103),Z3726,(R Z7589 u104 104),(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),Z4920,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2020 103),Z5679,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2786 u126 126),Z6815,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z559 u79 79),Z4051,(R Z7678 u88 88),(R Z559 u79 79)⟩,⟨(R u20 Z1430 20),Z5089,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2237 u108 108),(R Z5982 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z2963 62),(R (R Z7009 u104 104) u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4331,Z7788,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1625 16),Z5189,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2409 109),Z6382,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3261,(R Z7277 u108 108),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3309 124),(R Z7337 u88 88),(R u1 Z14 1)⟩,⟨(R u20 Z941 20),Z4398,Z7833,(R u20 Z941 20)⟩,⟨Z1729,Z5450,Z1729,Z1729⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6434,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩⟩,⟨⟨(R u72 Z185 72),Z3593,(R Z7531 u104 104),(R u72 Z185 72)⟩,⟨(R Z1143 u88 88),Z4593,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1867 u104 104),Z5573,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2626,(R Z6626 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z472,Z3773,Z7622,Z472⟩,⟨Z1332,Z4978,Z1332,Z1332⟩,⟨(R u109 Z2110 109),Z5733,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2829 103),Z6839,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z581,Z4104,(R (R Z7707 u92 92) u104 104),Z581⟩,⟨(R u93 Z1496 93),Z5115,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6048,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3024 u60 60),(R (R Z7120 u92 92) u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R Z7371 u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z995 20),Z4451,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1760,Z5480,Z1760,Z1760⟩,⟨(R u113 Z2514 113),(R Z6478 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3644,(R Z7551 u108 108),(R Z268 u8 8)⟩,⟨Z1171,Z4671,Z1171,Z1171⟩,⟨Z1928,Z5612,Z1928,Z1928⟩,⟨(R Z2705 u61 61),Z6688,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z499,Z3830,(R (R Z7644 u88 88) u104 104),Z499⟩,⟨Z1369,Z5002,Z1369,Z1369⟩,⟨Z2159,Z5774,Z2159,Z2159⟩,⟨Z2853,(R Z6862 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z682 16),Z4151,(R Z7731 u92 92),(R u16 Z682 16)⟩,⟨(R u93 Z1528 93),Z5137,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z6086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3083 124),(R Z7203 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7498,(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4498,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z5516,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),(R Z6524 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3692,(R Z7574 u88 88),Z292⟩,⟨(R u20 Z1208 20),Z4720,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1967,Z5654,Z1967,Z1967⟩,⟨Z2763,Z6800,Z2763,Z2763⟩⟩,⟨⟨Z522,Z3877,(R (R Z7663 u88 88) u104 104),Z522⟩,⟨(R Z1410 u92 92),Z5025,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2198,Z5846,Z2198,Z2198⟩,⟨(R (R Z2891 u88 88) u104 104),Z6961,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4185,Z7755,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5160,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2359 109),Z6350,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7233 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R (R Z7514 u92 92) u104 104),(R u65 Z125 65)⟩,⟨Z1108,Z4533,Z1108,Z1108⟩,⟨Z1831,Z5542,Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R Z6574 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3732,Z7596,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u93 Z1293 93),Z4955,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5694,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2796,(R Z6819 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R Z564 u79 79),Z4070,(R Z7684 u88 88),(R Z564 u79 79)⟩,⟨(R u29 Z1473 29),Z5093,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨(R u124 Z2975 124),Z7030,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z883,Z4343,(R (R Z7798 u104 104) u108 108),Z883⟩,⟨(R (R Z1654 u88 88) u92 92),Z5421,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u109 Z2420 109),Z6398,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u62 Z3267 62),(R Z7308 u88 88),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z7342 u88 88),(R u65 Z20 65)⟩,⟨Z979,Z4406,Z979,Z979⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u49 Z2496 49),(R (R Z6452 u88 88) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,Z7536,(R u1 Z200 1)⟩,⟨(R Z1147 u88 88),Z4603,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,Z5583,Z1871,Z1871⟩,⟨(R u124 Z2659 124),(R Z6636 u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z480,Z3810,Z7631,Z480⟩,⟨Z1350,Z4984,Z1350,Z1350⟩,⟨(R u109 Z2122 109),Z5739,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),Z6843,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z585,Z4130,(R (R Z7712 u92 92) u108 108),Z585⟩,⟨Z1500,Z5120,Z1500,Z1500⟩,⟨(R u109 Z2313 109),(R Z6056 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3030 124),(R Z7130 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R Z7379 u108 108),(R u1 Z39 1)⟩,⟨(R u20 Z999 20),Z4466,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6486 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3651,Z7558,(R u72 Z277 72)⟩,⟨Z1192,Z4678,Z1192,Z1192⟩,⟨Z1936,Z5620,Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R Z6753 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z503,Z3852,(R Z7649 u88 88),Z503⟩,⟨Z1381,Z5007,Z1381,Z1381⟩,⟨Z2180,Z5785,Z2180,Z2180⟩,⟨Z2860,(R Z6868 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z718 u80 80),Z4156,Z7736,(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z5142,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z6148,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7208 u108 108),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R Z7502 u88 88),(R u1 Z89 1)⟩,⟨Z1065,Z4515,Z1065,Z1065⟩,⟨Z1819,Z5522,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6536,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3708,(R Z7578 u92 92),(R u15 Z314 15)⟩,⟨Z1216,Z4909,Z1216,Z1216⟩,⟨(R Z1971 u104 104),Z5659,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2773,(R Z6806 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z536,Z3881,(R (R Z7669 u88 88) u108 108),Z536⟩,⟨(R u20 Z1415 20),Z5041,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2210,Z5859,Z2210,Z2210⟩,⟨(R u113 Z2921 113),(R (R Z6975 u88 88) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z793 16),Z4318,Z7767,(R u16 Z793 16)⟩,⟨(R u93 Z1590 93),Z5173,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2381 u126 126),(R Z6360 u92 92),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R Z3234 u61 61),(R Z7247 u92 92),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R Z7518 u92 92),(R u65 Z129 65)⟩,⟨Z1117,Z4538,Z1117,Z1117⟩,⟨Z1835,Z5547,Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6588,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3738,(R (R Z7605 u104 104) u108 108),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1309,Z4961,Z1309,Z1309⟩,⟨(R u103 Z2029 103),Z5708,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2812 u39 39),(R Z6823 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z569,Z4077,(R Z7691 u92 92),Z569⟩,⟨(R u93 Z1484 93),Z5098,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,(R Z6000 u104 104),Z2247,Z2247⟩,⟨(R u124 Z2987 124),(R Z7083 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z900,Z4352,(R Z7804 u104 104),Z900⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),Z5426,(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u16 Z2444 16),(R Z6406 u92 92),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R u62 Z3278 62),(R Z7312 u104 104),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R Z7349 u92 92),(R u65 Z25 65)⟩,⟨(R Z985 u84 84),Z4426,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1750,Z5464,Z1750,Z1750⟩,⟨(R u113 Z2506 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R Z7542 u104 104),(R u65 Z221 65)⟩,⟨Z1154,Z4608,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5598,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2666,(R Z6650 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z488,Z3817,(R (R (R Z7636 u88 88) u92 92) u108 108),Z488⟩,⟨(R Z1356 u92 92),Z4990,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2138,Z5749,Z2138,Z2138⟩,⟨Z2843,(R Z6849 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4138,(R (R Z7717 u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5126,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2317 109),Z6068,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3034 124),(R Z7146 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R Z7489 u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z1003 20),Z4474,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1788 u39 39),Z5502,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2523 49),(R Z6496 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3668,Z7565,(R u72 Z284 72)⟩,⟨(R Z1197 u88 88),Z4695,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1945,Z5637,Z1945,Z1945⟩,⟨Z2737,(R Z6771 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z507,Z3857,(R Z7654 u88 88),Z507⟩,⟨Z1385,Z5014,Z1385,Z1385⟩,⟨(R Z2185 u108 108),Z5803,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2866,Z6876,Z2866,Z2866⟩⟩,⟨⟨Z722,Z4167,(R Z7743 u104 104),Z722⟩,⟨(R u29 Z1555 29),Z5148,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z6182,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7215 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3470,(R Z7506 u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4519,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,Z5528,Z1823,Z1823⟩,⟨(R u113 Z2555 113),(R Z6544 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3719,(R Z7583 u92 92),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1260 29),Z4914,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1975,Z5668,Z1975,Z1975⟩,⟨(R Z2782 u126 126),(R Z6810 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z547,Z3885,(R Z7674 u88 88),Z547⟩,⟨(R u20 Z1421 20),Z5047,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨Z2942,(R Z6991 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4325,(R Z7775 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5179,Z1606,Z1606⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6374 u108 108),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3246,Z7264,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3572,Z7522,(R u20 Z161 20)⟩,⟨Z1121,Z4556,Z1121,Z1121⟩,⟨Z1843,Z5554,Z1843,Z1843⟩,⟨(R u113 Z2604 113),(R (R Z6604 u104 104) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R Z7611 u104 104),(R u65 Z434 65)⟩,⟨Z1316,Z4967,Z1316,Z1316⟩,⟨Z2047,Z5713,Z2047,Z2047⟩,⟨Z2818,(R Z6829 u92 92),Z2818,Z2818⟩⟩,⟨⟨Z573,Z4082,(R (R Z7697 u92 92) u104 104),Z573⟩,⟨(R u93 Z1488 93),Z5104,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2255,Z6008,Z2255,Z2255⟩,⟨Z2999,(R Z7087 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z927,Z4366,(R Z7811 u104 104),Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5433,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2454 16),Z6416,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u124 Z3295 124),(R Z7320 u88 88),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3300,(R (R Z7332 u88 88) u92 92),(R u1 Z7 1)⟩,⟨(R Z933 u84 84),Z4379,(R Z7826 u108 108),(R Z933 u84 84)⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨(R (R Z2484 u80 80) u108 108),Z6428,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z178 72),Z3585,Z7528,(R u72 Z178 72)⟩,⟨Z1140,Z4572,Z1140,Z1140⟩,⟨Z1860,Z5568,Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R Z6616 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3767,(R Z7617 u108 108),Z459⟩,⟨Z1328,Z4973,Z1328,Z1328⟩,⟨(R Z2056 u8 8),Z5721,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u103 Z2823 103),(R Z6834 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z578 16),Z4099,(R Z7704 u92 92),(R u16 Z578 16)⟩,⟨(R u93 Z1493 93),Z5110,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2267 u60 60),Z6032,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3020 u60 60),(R Z7100 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3335,Z7357,(R u65 Z30 65)⟩,⟨(R u20 Z992 20),Z4442,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1756,Z5475,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6472 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z255,Z3639,(R Z7547 u108 108),Z255⟩,⟨Z1167,Z4656,Z1167,Z1167⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6664,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z496,Z3826,(R (R Z7641 u88 88) u92 92),Z496⟩,⟨Z1362,Z4997,Z1362,Z1362⟩,⟨Z2156,Z5769,Z2156,Z2156⟩,⟨Z2849,(R (R Z6856 u104 104) u108 108),Z2849,Z2849⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4147,(R Z7725 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5132,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2322 109),Z6080,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,Z7166,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R Z7494 u108 108),(R u65 Z65 65)⟩,⟨(R u20 Z1008 20),Z4494,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z1798 103),Z5512,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2528 49),(R Z6512 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3689,(R (R Z7571 u88 88) u108 108),(R u72 Z289 72)⟩,⟨Z1203,Z4708,Z1203,Z1203⟩,⟨Z1950,Z5646,Z1950,Z1950⟩,⟨(R u62 Z2752 62),(R Z6795 u92 92),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z512,Z3874,(R (R (R Z7660 u88 88) u104 104) u108 108),Z512⟩,⟨(R Z1407 u92 92),Z5022,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2192,Z5838,Z2192,Z2192⟩,⟨(R Z2887 u104 104),(R Z6952 u108 108),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4173,(R Z7752 u108 108),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1566 29),Z5156,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6214,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7230 u88 88) u104 104),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R Z7511 u88 88),(R u65 Z116 65)⟩,⟨Z1101,Z4530,Z1101,Z1101⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6554,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3727,(R Z7590 u108 108),(R u103 Z345 103)⟩,⟨(R u93 Z1286 93),Z4952,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2021 103),Z5688,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,Z6816,Z2787,Z2787⟩⟩,⟨⟨(R Z560 u79 79),Z4052,(R Z7679 u88 88),(R Z560 u79 79)⟩,⟨(R Z1436 u60 60),Z5090,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2238 u108 108),(R Z5984 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 Z2964 62),(R Z7011 u104 104),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,Z7790,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1626 16),Z5418,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6384,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3263,Z7284,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3310,(R Z7338 u88 88),(R u1 Z16 1)⟩,⟨Z953,Z4402,Z7835,Z953⟩,⟨Z1730,Z5454,Z1730,Z1730⟩,⟨(R u49 Z2490 49),Z6436,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3594,(R Z7532 u108 108),(R Z191 u84 84)⟩,⟨(R Z1144 u88 88),Z4595,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1868 u108 108),Z5576,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2628,(R Z6628 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z475,Z3794,Z7624,Z475⟩,⟨Z1333,Z4980,Z1333,Z1333⟩,⟨(R u109 Z2115 109),Z5734,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2830 103),(R Z6840 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4106,(R (R Z7708 u92 92) u104 104),(R u16 Z582 16)⟩,⟨(R u93 Z1497 93),Z5116,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2303 45),Z6050,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3026 124),(R (R Z7121 u92 92) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨Z35,Z3352,(R Z7372 u104 104),Z35⟩,⟨(R u20 Z996 20),Z4452,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1761,Z5489,Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R Z6480 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3645,Z7552,(R Z269 u8 8)⟩,⟨Z1172,Z4674,Z1172,Z1172⟩,⟨Z1930,Z5613,Z1930,Z1930⟩,⟨(R u113 Z2708 113),Z6738,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,Z3847,(R (R Z7645 u88 88) u108 108),Z500⟩,⟨Z1370,Z5003,Z1370,Z1370⟩,⟨Z2161,Z5775,Z2161,Z2161⟩,⟨Z2855,(R Z6863 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z696 u13 13),Z4152,(R Z7733 u104 104),(R Z696 u13 13)⟩,⟨(R u93 Z1529 93),Z5138,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),Z6092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3089 124),(R Z7204 u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,Z7499,(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),Z4510,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1811,Z5517,Z1811,Z1811⟩,⟨(R u49 Z2532 49),(R Z6530 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,Z3694,(R Z7575 u88 88),Z293⟩,⟨Z1210,Z4906,Z1210,Z1210⟩,⟨Z1968,Z5656,Z1968,Z1968⟩,⟨Z2764,Z6801,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z525 15),Z3878,(R (R Z7666 u88 88) u104 104),(R u15 Z525 15)⟩,⟨(R Z1411 u92 92),Z5028,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2199,Z5849,Z2199,Z2199⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6971 u88 88) u92 92),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4186,Z7758,(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1580 93),Z5161,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),(R Z6354 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,(R Z7238 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R (R Z7515 u92 92) u108 108),(R u65 Z126 65)⟩,⟨Z1111,Z4534,Z1111,Z1111⟩,⟨Z1832,Z5544,Z1832,Z1832⟩,⟨(R u49 Z2586 49),(R Z6576 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3733,(R Z7597 u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),Z4956,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5698,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2802,(R Z6820 u88 88),Z2802,Z2802⟩⟩,⟨⟨Z565,Z4071,(R Z7688 u92 92),Z565⟩,⟨(R u29 Z1474 29),Z5095,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2243,Z5992,Z2243,Z2243⟩,⟨(R u124 Z2976 124),Z7039,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4347,(R (R Z7799 u104 104) u108 108),(R u20 Z894 20)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5422,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6400,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u62 Z3268 62),(R Z7309 u92 92),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R (R Z7345 u92 92) u104 104),(R u65 Z21 65)⟩,⟨Z980,Z4418,Z980,Z980⟩,⟨Z1736,Z5459,Z1736,Z1736⟩,⟨(R u49 Z2497 49),(R Z6454 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3614,Z7538,(R u1 Z201 1)⟩,⟨Z1148,Z4604,Z1148,Z1148⟩,⟨(R u45 Z1879 45),Z5591,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2660,(R Z6640 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z481,Z3811,(R (R Z7633 u88 88) u92 92),Z481⟩,⟨Z1353,Z4985,Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z5742,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,Z6845,Z2835,Z2835⟩⟩,⟨⟨Z593,Z4131,(R (R Z7713 u92 92) u108 108),Z593⟩,⟨(R u29 Z1501 29),Z5121,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6062,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3031 124),Z7131,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R Z7382 u108 108),(R u1 Z41 1)⟩,⟨(R u20 Z1000 20),Z4467,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1773,Z5495,Z1773,Z1773⟩,⟨(R u113 Z2519 113),(R Z6490 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3654,Z7559,Z281⟩,⟨Z1193,Z4691,Z1193,Z1193⟩,⟨Z1937,Z5621,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R Z6757 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,Z3854,(R Z7651 u88 88),Z504⟩,⟨Z1382,Z5008,Z1382,Z1382⟩,⟨Z2182,Z5797,Z2182,Z2182⟩,⟨Z2862,Z6872,Z2862,Z2862⟩⟩,⟨⟨(R Z719 u80 80),Z4162,Z7740,(R Z719 u80 80)⟩,⟨(R Z1552 u126 126),Z5143,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2331 45),Z6150,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7209,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3463,(R Z7503 u88 88),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z5523,Z1820,Z1820⟩,⟨(R u113 Z2552 113),(R Z6538 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3710,(R (R Z7580 u92 92) u104 104),(R u15 Z317 15)⟩,⟨(R u20 Z1219 20),Z4910,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z1972 u104 104),Z5662,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2776,(R Z6807 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z541,Z3882,(R (R Z7671 u88 88) u108 108),Z541⟩,⟨Z1416,Z5042,Z1416,Z1416⟩,⟨Z2211,Z5865,Z2211,Z2211⟩,⟨(R u113 Z2928 113),(R Z6982 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4319,(R (R Z7769 u104 104) u108 108),(R u16 Z796 16)⟩,⟨(R u93 Z1592 93),Z5174,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨(R Z3235 u61 61),(R Z7249 u104 104),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R Z7519 u92 92),(R u65 Z130 65)⟩,⟨Z1118,Z4539,Z1118,Z1118⟩,⟨Z1836,Z5550,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3739,(R Z7606 u104 104),Z406⟩,⟨Z1310,Z4962,Z1310,Z1310⟩,⟨Z2041,Z5710,Z2041,Z2041⟩,⟨Z2815,(R Z6824 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z570 16),Z4078,(R Z7692 u92 92),(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),Z5101,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2249,(R Z6002 u108 108),Z2249,Z2249⟩,⟨(R u124 Z2988 124),(R Z7084 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z901,Z4354,(R Z7807 u104 104),Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5427,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2450 16),(R Z6408 u92 92),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u62 Z3279 62),(R Z7313 u108 108),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R Z7352 u92 92),(R u65 Z26 65)⟩,⟨(R Z986 u84 84),Z4427,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1751,Z5468,Z1751,Z1751⟩,⟨(R u113 Z2507 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,(R Z7543 u104 104),(R u65 Z226 65)⟩,⟨Z1155,Z4619,Z1155,Z1155⟩,⟨(R u109 Z1905 109),Z5599,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2668 124),(R Z6652 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z489,Z3821,(R (R Z7637 u88 88) u92 92),Z489⟩,⟨(R Z1357 u92 92),Z4991,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2145,Z5754,Z2145,Z2145⟩,⟨Z2844,Z6850,Z2844,Z2844⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4139,(R Z7718 u92 92),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1505 29),Z5127,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R Z6070 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3035 124),(R Z7147 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3403,(R Z7490 u92 92),(R u1 Z45 1)⟩,⟨(R u20 Z1004 20),Z4478,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1789,Z5505,Z1789,Z1789⟩,⟨(R u49 Z2524 49),(R Z6500 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3671,(R (R Z7567 u88 88) u92 92),(R u72 Z285 72)⟩,⟨(R Z1198 u88 88),Z4696,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1946,Z5638,Z1946,Z1946⟩,⟨(R u62 Z2743 62),(R Z6772 u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z508,Z3861,(R Z7655 u88 88),Z508⟩,⟨Z1386,Z5015,Z1386,Z1386⟩,⟨(R Z2186 u108 108),Z5806,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2867,Z6877,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4169,(R Z7747 u104 104),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5150,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6186 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7216 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R Z7507 u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z4520,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z5532,Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6546,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3721,(R Z7586 u92 92),(R u72 Z332 72)⟩,⟨(R u29 Z1261 29),Z4915,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1976 u104 104),Z5671,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2783,(R Z6811 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z548,Z3886,(R Z7675 u88 88),Z548⟩,⟨(R u20 Z1424 20),Z5050,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2232,Z5976,Z2232,Z2232⟩,⟨Z2946,(R Z6994 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4326,(R Z7776 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1618 16),Z5182,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u45 Z2394 45),(R Z6376 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3258,(R (R Z7265 u104 104) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3574,(R Z7523 u104 104),(R Z163 u8 8)⟩,⟨Z1128,Z4564,Z1128,Z1128⟩,⟨Z1844,Z5555,Z1844,Z1844⟩,⟨(R u113 Z2605 113),(R Z6606 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R Z7612 u108 108),(R u65 Z440 65)⟩,⟨Z1321,Z4968,Z1321,Z1321⟩,⟨(R (R Z2052 u8 8) u39 39),Z5716,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),(R Z6830 u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z574,Z4083,(R (R Z7698 u92 92) u108 108),Z574⟩,⟨(R u93 Z1489 93),Z5105,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2257,Z6010,Z2257,Z2257⟩,⟨Z3011,(R Z7088 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z929,Z4367,(R Z7816 u104 104),Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2455 16),(R Z6418 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u124 Z3296 124),(R Z7321 u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38383 ok38383)
