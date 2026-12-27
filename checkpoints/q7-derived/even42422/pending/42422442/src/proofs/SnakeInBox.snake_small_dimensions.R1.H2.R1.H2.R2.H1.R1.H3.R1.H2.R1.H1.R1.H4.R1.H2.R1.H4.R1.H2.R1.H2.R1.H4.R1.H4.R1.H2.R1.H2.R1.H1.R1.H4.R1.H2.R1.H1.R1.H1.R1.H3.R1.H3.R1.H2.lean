import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 15839395948) (lf 57349)) (node (lf 11879620745) (lf 95667980976156) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231119024) (lf 1130533258909286422) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577847527) (lf 1107999867072856078) (lf 16577847527) (lf 16577847527))) (node (node (lf 4899020807) (lf 3441023) (lf 4899020807) (lf 4899020807)) (node (lf 97318524477583) (lf 100067638165556) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772246155) (lf 16845766704) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 8781541974282720559126) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 8265006131814288850990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 1130537662727225452) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072827) (lf 2097184) (lf 2072827) (lf 2072827))) (node (node (lf 1286173) (lf 1144019866924638272) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 1130484879725854732) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348640) (lf 9395503116) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408145) (lf 1062963873080770608) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1204363) (lf 3424599) (lf 17181818990) (lf 1204363)) (node (lf 7181017131) (lf 7084333436405832597532) (lf 7181017131) (lf 7181017131)) (node (lf 14295834821) (lf 108862053597216) (lf 14295834821) (lf 14295834821)) (node (lf 16040960235) (lf 792714901499150356) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020005381) (lf 864774695835664408) (lf 3020005381) (lf 3020005381)) (node (lf 401455) (lf 116561118134336) (lf 401455) (lf 401455)) (node (lf 1062963874826322060) (lf 1130538758749208632) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16980549845) (lf 1098968476816801824) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822122132367603810436) (lf 819749701120606252) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 9298113875234985246772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 1152999579059339272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 108862657576996) (lf 2089087) (lf 2089087))) (node (node (lf 6509830173) (lf 85772107743256) (lf 6509830173) (lf 6509830173)) (node (lf 4094074925) (lf 1062934733606715404) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 8707745985290935238668) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 8781532985775163473976) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 7896071240443822080028) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023044231) (lf 17181925408) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484269) (lf 127553281785876) (lf 16980484269) (lf 16980484269))) (node (node (lf 95667109314694) (lf 819744752848519196) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308953267) (lf 139652339056726) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 13288128539) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086115580952630) (lf 11811553312) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118209782145159) (lf 1008901984982138926) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639157) (lf 8265096213702441074752) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 1153012773199069192) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 107763280150566) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12148121765) (lf 123155503644696) (lf 12148121765) (lf 12148121765)) (node (lf 9298023808193998979228) (lf 882790748645785614) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047258181) (lf 747675606019473422) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 1153051259327840312) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3277175) (lf 4764852231) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035271) (lf 138002669289510) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144045712696983726) (lf 7231871356900223533078) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1225005489071423496) (lf 12080021539) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 93091568025198314593337364) (lf 9297978762848117375020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 15570526312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896633) (lf 13288128544) (lf 16577896633) (lf 16577896633))) (node (node (lf 31337759285257) (lf 954863182198366262) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515673) (lf 1130493675550572552) (lf 1515673) (lf 1515673)) (node (lf 16980353181) (lf 17180983304) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 17181229094) (lf 3293443) (lf 3293443))) (node (node (lf 15503581351) (lf 9371756720948718764056) (lf 15503581351) (lf 15503581351)) (node (lf 35738222010401) (lf 1130494775867523092) (lf 35738222010401) (lf 35738222010401)) (node (lf 15369543845) (lf 936845489046159374) (lf 15369543845) (lf 15369543845)) (node (lf 3473723) (lf 9076843027138708570180) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3359055) (lf 2097360) (lf 548871)) (node (lf 15637717129) (lf 109961632350236) (lf 15637717129) (lf 15637717129)) (node (lf 581699) (lf 140754333909014) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 130851414065166) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490004103) (lf 116561319460899) (lf 13490004103) (lf 13490004103)) (node (lf 7010555477762724118670) (lf 117659824472116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13624713357) (lf 1130533260654116912) (lf 13624713357) (lf 13624713357)) (node (lf 68727329300533) (lf 129752439291926) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117108525670547) (lf 15033983072) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 9371909855430677545006) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 140754334629998) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 140753326932000) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 963886874261880899) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1466539) (lf 747682759690207244) (lf 1466539) (lf 1466539)) (node (lf 141302345474257) (lf 90169349013516) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277077) (lf 129754184122416) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1153052362329145452) (lf 1597587)) (node (lf 11745452171) (lf 7084360458003596869660) (lf 11745452171) (lf 11745452171)) (node (lf 14295801989) (lf 262171) (lf 14295801989) (lf 14295801989)) (node (lf 9224444023324234301610) (lf 1062930883167911956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 963853888912908312) (lf 10537246859) (lf 10537246859)) (node (lf 532529) (lf 139650862661696) (lf 532529) (lf 532529)) (node (lf 7449665551) (lf 16845930564) (lf 7449665551) (lf 7449665551)) (node (lf 16443416757) (lf 882796790993436704) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 900827139401121836) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 9371954894725486215220) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 6789077433839769534472) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 130852890460196) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53330676293657) (lf 7822122132363240767512) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389107757) (lf 1130538755796418572) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1062963870664851468) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 8707755016679445807160) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 9371846795140289593372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 16845668388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909415) (lf 1153051256911921172) (lf 909415) (lf 909415))) (node (node (lf 1006739465) (lf 954852741669879836) (lf 1006739465) (lf 1006739465)) (node (lf 31339638579237) (lf 6641611587432091074604) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1062958374113345606) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 1098975073886666784) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026202252887867526) (lf 864790095440904244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9371909865326282195008) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 8707655911099364409352) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002305) (lf 1153029267886997542) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15369412773) (lf 6715389545532692463640) (lf 15369412773) (lf 15369412773)) (node (lf 8523358271) (lf 1130512367651176462) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 891790796242812942) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 8781541999571487998020) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 1130533259983028262) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315726385) (lf 96767089967126) (lf 7315726385) (lf 7315726385))) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 8265006130714777223212) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 16846274670) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985321) (lf 1098987168514752544) (lf 17248985321) (lf 17248985321))) (node (node (lf 10330428900450345582600) (lf 1135007169977540662) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1007677) (lf 1130504670667014152) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 1153055654153191432) (lf 8523620447) (lf 8523620447)) (node (lf 3416479) (lf 9076626843361478115376) (lf 3416479) (lf 3416479))) (node (node (lf 127005875364007) (lf 9371765728147973521432) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568160) (lf 1130531059751780372) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986815079) (lf 936849887092736014) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 13960265798) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 134155988795496) (lf 1138821)) (node (lf 828759099600830600) (lf 138548935098396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630403) (lf 96760244731931) (lf 1630403) (lf 1630403)) (node (lf 7047274569) (lf 1153049057485979662) (lf 7047274569) (lf 7047274569))) (node (node (lf 900803497552822404) (lf 10201096216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715618958) (lf 105565330604086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027366541) (lf 1130538758212337712) (lf 14027366541) (lf 14027366541)) (node (lf 13724936101522781667380) (lf 17181098006) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 117108525703317) (lf 17046683683) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 7379517383576880857140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 936825697433911304) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 91270471270436) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990878240020267148) (lf 1144030864524427348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 1130511268005314572) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942032) (lf 7305703363693911605260) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424537) (lf 17181311024) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 9297969746852769595420) (lf 1417261) (lf 1417261)) (node (lf 6912811079) (lf 129749620097051) (lf 6912811079) (lf 6912811079)) (node (lf 7315693613) (lf 6789194534027151147028) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988677) (lf 1144003925751349272) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 138551887888456) (lf 12953460909) (lf 12953460909)) (node (lf 1504262754990080014) (lf 1130533261996294212) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 2023543) (lf 1044926379994693664) (lf 2023543) (lf 2023543))) (node (node (lf 10256632912558071889926) (lf 1008900885470511148) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35737953542169) (lf 9298023804341949300790) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 792708304429383688) (lf 2056415) (lf 2056415)) (node (lf 141304358953151) (lf 6789194543922755797030) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 85221680873486) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 17181016076) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 1062963873617641528) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 9371900838335818137628) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 1071946881670430756) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735087) (lf 792716001010778134) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288457225) (lf 1134992876326379548) (lf 3288457225) (lf 3288457225)) (node (lf 64324987412501) (lf 7084360466799689891884) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308434414017740820) (lf 140754334302278) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781943) (lf 114361557778464) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 954870335466537012) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288703129) (lf 9372081013107238862932) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843421) (lf 107761266884616) (lf 1843421) (lf 1843421)) (node (lf 17249050849) (lf 8781541983078813581350) (lf 17249050849) (lf 17249050849))) (node (node (lf 8412526040113556504708) (lf 9297933715856727310360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 1130531059349127182) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 1062927584633028622) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 13960249412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 936859236700815496) (lf 1130538757541249062) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317522337840) (lf 7305793441184017317910) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 8265105209906579554348) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617996332616565440534) (lf 2097403) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140753999134952) (lf 129756331606048) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 101165338640532) (lf 954868679756505152) (lf 101165338640532) (lf 101165338640532)) (node (lf 1007679) (lf 1130531058946473992) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 8781289767206029213708) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 1153029268558086192) (lf 3547567) (lf 3547567))) (node (node (lf 15637733541) (lf 9298023787849274884120) (lf 15637733541) (lf 15637733541)) (node (lf 141300197744817) (lf 1130494776001740822) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927719) (lf 1153029266276384782) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 134153707094086) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 134156257230956) (lf 1138823)) (node (lf 1044936280432230536) (lf 7379472334386467536924) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 46734143692805) (lf 101158828113947) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908967) (lf 6789077440436839301140) (lf 1908967) (lf 1908967))) (node (node (lf 7453250302387237781643) (lf 783715955561054232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 123157516910646) (lf 3288719405) (lf 3288719405)) (node (lf 14832672909) (lf 16845832248) (lf 14832672909) (lf 14832672909)) (node (lf 16443662549) (lf 891802890870751264) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626117) (lf 783720904101576748) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 7896071253637961613364) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 639585916024897544) (lf 778315) (lf 778315)) (node (lf 9445872513900345131196) (lf 1153018272636338212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214830105) (lf 1144037461594194016) (lf 2214830105) (lf 2214830105)) (node (lf 4362575925) (lf 10403020812) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 1153018271025725452) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 1153056756349190192) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 8264961085922410414108) (lf 26941055082509) (lf 26941055082509)) (node (lf 6912794631) (lf 138005084799008) (lf 6912794631) (lf 6912794631)) (node (lf 15906726061) (lf 107762072190996) (lf 15906726061) (lf 15906726061))) (node (node (lf 122887) (lf 774708756574732316) (lf 122887) (lf 122887)) (node (lf 12282405043) (lf 138552693194836) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1130538759554515012) (lf 5839167571) (lf 5839167571)) (node (lf 65427854778423) (lf 828759092217905184) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 100615582834823) (lf 1144008874291871788) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937314840) (lf 9371954895824997842998) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728667) (lf 1062924286098145288) (lf 1728667) (lf 1728667)) (node (lf 140204310388927) (lf 1153018272770555942) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 1130494775464869902) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 8781316789903305113614) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 130854232637496) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543577607) (lf 3277173) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 9372080982320913285148) (lf 130304812884133) (lf 130304812884133)) (node (lf 1477237857281671176) (lf 1130511269750145062) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1144045712696983726) (lf 140747554947094) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3288604685) (lf 11543273516) (lf 3288604685) (lf 3288604685)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 130855843618926) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310192311) (lf 140749836845088) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31338296188951) (lf 1144013269854748707) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416622745) (lf 698134917183275016) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 140751448113160) (lf 16980353237) (lf 16980353237)) (node (lf 1157564759124213952) (lf 129753513033766) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10847144907794593103878) (lf 9371729699350954491928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325175) (lf 1130534357884059662) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 140747018076174) (lf 15906676933) (lf 15906676933)) (node (lf 3277113) (lf 134153572876356) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 91277957880799342247591950) (lf 117659421818926) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1663051) (lf 1130512369932877872) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 9076680872263355498518) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 14228414548) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 7379517380278345973806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1130537662458789992) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999036600) (lf 15838576672) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 237595) (lf 1008911876090257472) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 1130537656016338952) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 792710503452639244) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 8781541988576371720240) (lf 3260681) (lf 3260681))) (node (node (lf 12416508041) (lf 8265105198911463276568) (lf 12416508041) (lf 12416508041)) (node (lf 869299194305118384) (lf 114359612391446) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 13959806990) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 8781695123058330501190) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 15973613678) (lf 155653)) (node (lf 15637815461) (lf 98966515908636) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620096901296) (lf 1130534358420930582) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911047) (lf 140751448162318) (lf 16040911047) (lf 16040911047))) (node (node (lf 4899151881) (lf 3473791) (lf 4899151881) (lf 4899151881)) (node (lf 131403519221927) (lf 105565196386356) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415749) (lf 1130531061630828592) (lf 14027415749) (lf 14027415749)) (node (lf 68727329415253) (lf 13959872534) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516071190675) (lf 15033172003) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 9371846805035894243374) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 140754334613612) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 140753058463776) (lf 2089211) (lf 2089211))) (node (node (lf 18143888187405) (lf 963880284506996808) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564843) (lf 85221546655756) (lf 1564843) (lf 1564843)) (node (lf 193520556818464) (lf 1062926485121400844) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440913) (lf 1071971072335527984) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3473751) (lf 135256305746036) (lf 1335435)) (node (lf 11745468587) (lf 7822203199355556839452) (lf 11745468587) (lf 11745468587)) (node (lf 15369576645) (lf 138001997414432) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 828743699054985236) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020136461) (lf 900809545872900120) (lf 3020136461) (lf 3020136461)) (node (lf 4362477613) (lf 117660629778496) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472298791052) (lf 114362363895876) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980549813) (lf 140748494503968) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957885309074) (lf 864785697394393132) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 9371900851529957670964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 6789068426640514777096) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 13959987236) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 53330676293661) (lf 6346382606463792283672) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094074909) (lf 1130533258238197772) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 108861046964236) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 9076680890955053170744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 8265006121918684200988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575462789314) (lf 792723704772952100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1135037413930598572) (lf 129752305074196) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11678113930) (lf 819740898585133084) (lf 11678113930) (lf 11678113930)) (node (lf 16308920467) (lf 138553498501216) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 13288824902) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 1044931877552914464) (lf 17114783987) (lf 17114783987))) (node (node (lf 819738705199775878) (lf 1008913530592428078) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526455) (lf 9298113881832055013440) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 7305703361494888349704) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 8560172046994641551398) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611185285) (lf 138548666662936) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 1130511268139532302) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 792711602964267022) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 1153052358839484472) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617434119) (lf 3309943) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 109962706092076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 16845684774) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976937) (lf 7305658333195195957270) (lf 7449976937) (lf 7449976937))) (node (node (lf 1543675923) (lf 12080930868) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 9371765739143089799212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653364884) (lf 16846225512) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001705) (lf 1044943972181000224) (lf 17249001705) (lf 17249001705))) (node (node (lf 31338296188937) (lf 1008906383028650038) (lf 31338296188937) (lf 31338296188937)) (node (lf 516157) (lf 1130494775062216712) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 8781713103371979554824) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 101166881374256) (lf 3318163) (lf 3318163))) (node (node (lf 12282290311) (lf 7084369463003828371480) (lf 12282290311) (lf 12282290311)) (node (lf 35737953509409) (lf 792714901499109396) (lf 35737953509409) (lf 35737953509409)) (node (lf 9003074085041038983332) (lf 96766553096206) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506491) (lf 9003074065242245660740) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 140753461969006) (lf 155659)) (node (lf 12416589961) (lf 116558702215196) (lf 12416589961) (lf 12416589961)) (node (lf 614467) (lf 137999715434528) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 135249460641806) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778629) (lf 734172511369134104) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906463885) (lf 1071953478740197424) (lf 15906463885) (lf 15906463885)) (node (lf 68727329169461) (lf 130851950936086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283283) (lf 16912769148) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 9298167915131978907694) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1130538762775740532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347548) (lf 140753461166112) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 85837127663780156267462668) (lf 1008922875703066708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 792718755963994124) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942032) (lf 8707601870102859120652) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162391) (lf 130853695766576) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 7379508363183486566428) (lf 15772016811) (lf 15772016811)) (node (lf 8412670170696942895236) (lf 1269792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 1098959680723746836) (lf 1941613) (lf 1941613))) (node (node (lf 11610988683) (lf 1008895936929988632) (lf 11610988683) (lf 11610988683)) (node (lf 11879702701) (lf 116561655005256) (lf 11879702701) (lf 11879702701)) (node (lf 1504262754990112838) (lf 1044942876092203076) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 139104664461493) (lf 891803990382395424) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 954857689941966892) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 9372080995515052818484) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 7305586267904576503816) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 134151425392676) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6510092321) (lf 8264843990133075312664) (lf 6510092321) (lf 6510092321)) (node (lf 8389107741) (lf 140747891376140) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 8781541992974418231352) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 7896161312436369653788) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 1044925283906158628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1040495) (lf 1153055654958497812) (lf 1040495) (lf 1040495))) (node (node (lf 2214715405) (lf 1008895937198424092) (lf 2214715405) (lf 2214715405)) (node (lf 31339638579221) (lf 7895990184446622285868) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509879364) (lf 1130533262130511942) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783959) (lf 1107982273275625504) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870386017198214) (lf 900818892459933748) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515703) (lf 9298167925027583557696) (lf 1515703) (lf 1515703)) (node (lf 6241820701) (lf 8781442887394336833544) (lf 6241820701) (lf 6241820701)) (node (lf 17249067233) (lf 108862791794726) (lf 17249067233) (lf 17249067233))) (node (node (lf 99517413499013) (lf 7084324427007554584600) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 114359612325902) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 114358739009550) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 9002902928456405270596) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 138550008840236) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 1071947981182058534) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317522370664) (lf 9076590800270807924758) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14161207443) (lf 12885426211) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 9298023798844391161900) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 16846323828) (lf 1761367) (lf 1761367)) (node (lf 17248985273) (lf 140750776483872) (lf 17248985273) (lf 17248985273))) (node (node (lf 84122774184073) (lf 900825489529700416) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 1130511267736879112) (lf 516147) (lf 516147)) (node (lf 778327) (lf 639588115048153100) (lf 778327) (lf 778327)) (node (lf 3449251) (lf 1153022671488221232) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707295297670) (lf 7822284261949826400280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779502624) (lf 1071941933398343700) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7047274567) (lf 8781478919489890746382) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 127556637229126) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 135255500439656) (lf 1204357)) (node (lf 1044936280432230564) (lf 139648446742556) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663171) (lf 96767425511456) (lf 1663171) (lf 1663171)) (node (lf 7047258185) (lf 1153051256509267982) (lf 7047258185) (lf 7047258185))) (node (node (lf 9597722763) (lf 13087473688) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 109963377180726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906611409) (lf 140749299908635) (lf 15906611409) (lf 15906611409)) (node (lf 13724904574675183108148) (lf 747687700647411744) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190661) (lf 17046986878) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 7822239241346715402292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 8707493781512778776584) (lf 1007709) (lf 1007709)) (node (lf 114852565098911132447113276) (lf 6789194542823244169252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282651873428) (lf 1144030862041055299) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 891797947766325260) (lf 2056347) (lf 2056347)) (node (lf 140752589668560) (lf 936845488911941644) (lf 140752589668560) (lf 140752589668560)) (node (lf 3490073) (lf 8781713125362212110384) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 9371756723147742019612) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630687899719) (lf 138004547862560) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389500973) (lf 96766955749396) (lf 8389500973) (lf 8389500973))) (node (node (lf 11611119757) (lf 10940022812) (lf 11611119757) (lf 11611119757)) (node (lf 105564995961004) (lf 139651399532616) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101206729) (lf 1071964473856475204) (lf 15101206729) (lf 15101206729)) (node (lf 69826975260759) (lf 1062940778772611104) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84023517546404981246148614) (lf 1008913530458210348) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937331252) (lf 9371846809433940754486) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1826971) (lf 828737101985218568) (lf 1826971) (lf 1826971)) (node (lf 141304358887647) (lf 96768163708966) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368227) (lf 95667712540696) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 137998239006734) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1153051256375050252) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 140751448506424) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 9371909845535072895004) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 140748494503963) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 828744798566613014) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288604687) (lf 1135014318951071772) (lf 3288604687) (lf 3288604687)) (node (lf 33538930286613) (lf 7379508371979579588652) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726246480931749908) (lf 1703963) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 12348489760) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 1008905283517022260) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 9371954913417183887446) (lf 12953526453) (lf 12953526453)) (node (lf 16980386013) (lf 1153029265873731592) (lf 16980386013) (lf 16980386013)) (node (lf 17249050817) (lf 13960003622) (lf 17249050817) (lf 17249050817))) (node (node (lf 1368103) (lf 9371720692151699734552) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 1062934733740933134) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 1071934784021987342) (lf 15638241477) (lf 15638241477)) (node (lf 3506487) (lf 127556503011396) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 105564793733166) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 140748628738075) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317388120112) (lf 107762206408726) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 46731190509587) (lf 13423108168) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460757) (lf 9371909854331165917228) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672278) (lf 1062977065811017832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153056760913526968) (lf 130855843250208) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 828746454143238280) (lf 963875884313002048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 1062934733338279944) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 666609712812425228) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 108863462883376) (lf 3383707) (lf 3383707))) (node (node (lf 12416589991) (lf 9371810764144247308312) (lf 12416589991) (lf 12416589991)) (node (lf 106115557171377) (lf 1130500273559961622) (lf 106115557171377) (lf 106115557171377)) (node (lf 7986798663) (lf 108861181181966) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 135253218738246) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 135255768875116) (lf 1204359)) (node (lf 1044936280432214152) (lf 7895981168451274506268) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 11953940559313576148996) (lf 101165472088096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 82473304375316) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 810737553325326360) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 138550679928886) (lf 3288719405) (lf 3288719405)) (node (lf 15906414733) (lf 1130531062167699512) (lf 15906414733) (lf 15906414733)) (node (lf 16443662517) (lf 114360215437344) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525670533) (lf 878297596391964716) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 8265006135112823734324) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 78074452492296) (lf 778267) (lf 778267)) (node (lf 9445872513900345000124) (lf 101166076067876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 35736342732825) (lf 1144037459110920259) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575917) (lf 16845471756) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 7305739392490930634764) (lf 843843) (lf 843843)) (node (lf 3473693) (lf 7305793459875714990136) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 9297978754052024352796) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821732469624815622) (lf 135250333057056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 108861583835156) (lf 16980484325) (lf 16980484325))) (node (node (lf 385039) (lf 878296495806578716) (lf 385039) (lf 385039)) (node (lf 12148170899) (lf 139652204838996) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 140754334285892) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390070) (lf 882802288551657504) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118207768879239) (lf 1144021519279570988) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 9372080996614564446262) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 140746615422984) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 7231952430489609371686) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10773348927599370608674) (lf 109961363914776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12684992669) (lf 792718756098211854) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 675618011578810382) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 135252279214136) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 891803996086911014) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407344877742) (lf 7231862349700968775702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288604681) (lf 13087637548) (lf 3288604681) (lf 3288604681)) (node (lf 64324987297813) (lf 9371756731943835041836) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 138004682899566) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372058511608756486326) (lf 891820483057057824) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31337759301641) (lf 1144013272338382900) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 1130485978969063432) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 127552476479496) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 130853024677926) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192639614982) (lf 6715425574329711493144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325167) (lf 1130538755930636302) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 135253084520516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 123156980039726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 876619) (lf 114361021718576) (lf 876619) (lf 876619)) (node (lf 16443662547) (lf 108861718052886) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 14227767363) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 8264961095818015064110) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 1130538761970434152) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753864818872) (lf 15972810784) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1286299) (lf 1008913531800387648) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 1130538755527983112) (lf 1548459) (lf 1548459)) (node (lf 193520556818524) (lf 828739301008474124) (lf 193520556818524) (lf 193520556818524)) (node (lf 3293449) (lf 1153030368069730352) (lf 3293449) (lf 3293449))) (node (node (lf 15637880999) (lf 9371954879332323426328) (lf 15637880999) (lf 15637880999)) (node (lf 9445602264933595545776) (lf 10066550806) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577798375) (lf 1044949472289554446) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 8781713137456840015942) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3424585) (lf 16376266868) (lf 155655)) (node (lf 12416491657) (lf 100066027552796) (lf 12416491657) (lf 12416491657)) (node (lf 1597507) (lf 1130537656955863062) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205143286557491204) (lf 3506559) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221903) (lf 109963242962996) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906513099) (lf 1062946276330831899) (lf 15906513099) (lf 15906513099)) (node (lf 68727329415221) (lf 140751448227862) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117108257235091) (lf 15033720928) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 8265096203806836424750) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 1130537662861443182) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056435) (lf 1071986461069115424) (lf 2056435) (lf 2056435))) (node (node (lf 85835946946058649289785356) (lf 1135017070347386952) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564827) (lf 738675560435449868) (lf 1564827) (lf 1564827)) (node (lf 193520556802080) (lf 1098955282677235724) (lf 193520556802080) (lf 193520556802080)) (node (lf 3457297) (lf 140751448440880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3490135) (lf 17181868148) (lf 1597579)) (node (lf 11611234443) (lf 8264925057125391384604) (lf 11611234443) (lf 11611234443)) (node (lf 13490495621) (lf 13959913504) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 9932374036) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997285959254020) (lf 954852741401444376) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362477613) (lf 123158187999296) (lf 4362477613) (lf 4362477613)) (node (lf 1062970471896088716) (lf 13153894427) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443547861) (lf 792724797103849504) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 864785690951942188) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 8265105214304626065460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 81372987424776) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 127554355527716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4362346521) (lf 6715317487938654404632) (lf 4362346521) (lf 4362346521)) (node (lf 8389107765) (lf 1130534357749841932) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1153030365653811212) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 108863999754296) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 9298023790048298139676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 963880284776317062) (lf 1130500274499485732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 130851816718356) (lf 1957999) (lf 1957999))) (node (node (lf 11678113926) (lf 864780749122306076) (lf 11678113926) (lf 11678113926)) (node (lf 8929043885775664726162) (lf 139653010145376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 16845946950) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 1062946276330831904) (lf 16577880279) (lf 16577880279))) (node (node (lf 963853893275631750) (lf 1135002774548742190) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115288719513) (lf 9371900858127027437632) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 936845488643506184) (lf 8389402717) (lf 8389402717)) (node (lf 17249067261) (lf 8707745999584586399782) (lf 17249067261) (lf 17249067261))) (node (node (lf 15369347237) (lf 139648178307096) (lf 15369347237) (lf 15369347237)) (node (lf 4362592311) (lf 891797947900542990) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 828740400520101902) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 108864805060676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3342711) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1130531060959739942) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976881) (lf 91269531746326) (lf 7449976881) (lf 7449976881))) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 7822284272944942678060) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 15838961772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001657) (lf 1062958370958917664) (lf 17249001657) (lf 17249001657))) (node (node (lf 10330428900450345598996) (lf 1008913531129298998) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 499755) (lf 792718755695558664) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1153051256106614792) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 8707691961886615994416) (lf 3326211) (lf 3326211))) (node (node (lf 15503515783) (lf 7822239225953552613400) (lf 15503515783) (lf 15503515783)) (node (lf 96716463925156082222497824) (lf 1130500273425743892) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892455) (lf 8781442890692871716878) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 1153051260133146692) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 129757942218856) (lf 77978150488493595035746308)) (node (lf 15637815433) (lf 117658213859356) (lf 15637815433) (lf 15637815433)) (node (lf 680003) (lf 91269867290656) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 17181032462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490004101) (lf 878287699444989976) (lf 13490004101) (lf 13490004101)) (node (lf 8781442908838841073806) (lf 138550545711156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832771269) (lf 1098975073886666779) (lf 14832771269) (lf 14832771269)) (node (lf 13724936101522781798484) (lf 134150485868566) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321931657349) (lf 16912449603) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258023) (lf 9371954891426951331886) (lf 65424633258023) (lf 65424633258023)) (node (lf 778333) (lf 630578716770140168) (lf 778333) (lf 778333)) (node (lf 14020088513050675347516) (lf 140753863868448) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103914386137229) (lf 1008922877850550356) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 1130500272888872972) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 1153011673955860492) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277079) (lf 134152230699056) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 7896017197248293535772) (lf 15771984011) (lf 15771984011)) (node (lf 1630279) (lf 2056224) (lf 1630279) (lf 1630279)) (node (lf 8389501035) (lf 1107966880112705556) (lf 8389501035) (lf 8389501035))) (node (node (lf 95118293049477) (lf 1134996726496591896) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 117661166649416) (lf 106114751783085) (lf 106114751783085)) (node (lf 1504262753647902734) (lf 1130531062973005892) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 139104664330421) (lf 114360349671456) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 954870334929666092) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 7822284278442500816950) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 82472499068936) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 135250937036836) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 303139) (lf 9297861658262689251352) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 698139315632504846) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 1153030368606601272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 8265096193911231774748) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 1062939682415673380) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1153056754470141972) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288457229) (lf 1008913529384468508) (lf 3288457229) (lf 3288457229)) (node (lf 64325255864371) (lf 8264925065921484406828) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544200348022960848916) (lf 1130534361642156102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783927) (lf 140749299908640) (lf 17114783927) (lf 17114783927))) (node (node (lf 963870385950048390) (lf 954862087988478004) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639129) (lf 9371954901322555981888) (lf 12416639129) (lf 12416639129)) (node (lf 8389369885) (lf 1153018270757289992) (lf 8389369885) (lf 8389369885)) (node (lf 17249067201) (lf 8560181054193896308774) (lf 17249067201) (lf 17249067201))) (node (node (lf 125906229502117) (lf 7822194189957278826520) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 10403037198) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 9529720846) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 9076689904751377694788) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 139649520484396) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 1130534359494672422) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657385143260479536) (lf 7231952421693516349462) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 9371810775139363586092) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 16846340214) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 1703968) (lf 16443580601) (lf 16443580601))) (node (node (lf 101715094462601) (lf 900825483422752832) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 10402988040) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 78074720927756) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 7305793455477668479024) (lf 3482023) (lf 3482023))) (node (node (lf 11879637157) (lf 7896071238244798824472) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238511067168) (lf 1130534358286712852) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7047274535) (lf 1153022669206519822) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 129755660517446) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 17181769832) (lf 1335429)) (node (lf 1044931881714614408) (lf 6641602571436743295004) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728707) (lf 96765278027808) (lf 1728707) (lf 1728707)) (node (lf 1621353597059760200) (lf 9076870019049658892302) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476770955) (lf 774708756306296856) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (node (lf 14832771213) (lf 1130512370469748792) (lf 14832771213) (lf 14832771213)) (node (lf 13724936101521842143284) (lf 792723697592205344) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117108257235077) (lf 17046683715) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 9371765743541136310324) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 8781280757807751200776) (lf 761883) (lf 761883)) (node (lf 141304224719085) (lf 96768029491236) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990895282651873420) (lf 1135024762163740739) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 1130512367516958732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589652176) (lf 96766418878476) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375389) (lf 9003074054247129382960) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 7084369465202851627036) (lf 24741897609229) (lf 24741897609229)) (node (lf 6912925767) (lf 138004682096672) (lf 6912925767) (lf 6912925767)) (node (lf 16980484331) (lf 101165002326036) (lf 16980484331) (lf 16980484331))) (node (node (lf 774704907278172292) (lf 10469531676) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 15034097864) (lf 1130534361507938372) (lf 15034097864) (lf 15034097864)) (node (lf 69826975162455) (lf 1071947978161569824) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100615582834835) (lf 1135001675037114412) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405154423445291032) (lf 8265096208204882935862) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728715) (lf 114358336356360) (lf 1728715) (lf 1728715)) (node (lf 141304358887615) (lf 8707655927592038826022) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1400995) (lf 98966247473176) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 738675560569667598) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1153055654421626892) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 127555697705016) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 9298167905236374257692) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 140754334023716) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452463) (lf 10066591766) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214699017) (lf 1144003926019784732) (lf 2214699017) (lf 2214699017)) (node (lf 31339638464533) (lf 7822230229749414133804) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509764628) (lf 1704091) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140204310421687) (lf 1062950674377408544) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31337759301653) (lf 1008913530995081268) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 9372081019704308629600) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 108860778528776) (lf 15101304989) (lf 15101304989)) (node (lf 141304224555201) (lf 140751448358950) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10846928735012479320070) (lf 7084333434206809341976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114341567) (lf 1071934784021946382) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 1098956382188863502) (lf 15638241445) (lf 15638241445)) (node (lf 3178809) (lf 129755526299716) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 109962840309806) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 140754334040102) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986913395) (lf 8560172038198548529174) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 13422362691) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 9371954890327439704108) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 1130533264412213352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999134904) (lf 17181573152) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 101165338640520) (lf 963875879145463872) (lf 101165338640520) (lf 101165338640520)) (node (lf 94905178124558540946620442) (lf 1130533257969762312) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 82472767504396) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 8560181059691454447664) (lf 3178761) (lf 3178761))) (node (node (lf 11879637129) (lf 9298113859841822457880) (lf 11879637129) (lf 11879637129)) (node (lf 141300197728433) (lf 1130511268676403222) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986798631) (lf 8781541969884674048014) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 17181491270) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 17181802604) (lf 1335431)) (node (lf 1400875) (lf 9371720694350722990108) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 107762541953056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908965) (lf 738671705165398036) (lf 1908965) (lf 1908965))) (node (node (lf 1946263563) (lf 819744752580083736) (lf 1946263563) (lf 1946263563)) (node (lf 4362477615) (lf 139650191573046) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472298791108) (lf 1071957876786708536) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 139104664576181) (lf 11006148640) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136348821) (lf 810742501865848876) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 9298023803242437673012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 8707502788712033533960) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 7305793448880598712356) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53328528777241) (lf 1144037463741677664) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362575901) (lf 1044920335097200652) (lf 4362575901) (lf 4362575901)) (node (lf 942147) (lf 1153022669072302092) (lf 942147) (lf 942147)) (node (lf 3490077) (lf 107764488110136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 9371765730346996776988) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 17180131355) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 8781541973183208931348) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667109314694) (lf 783715955829489692) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 123159664394326) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 114362498113606) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086116386258998) (lf 891809487940616224) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782161559) (lf 864786796906020910) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 9371846814931498893376) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 1153011673687425032) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 101166210285606) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10773348923200854310916) (lf 116558433779736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980091053) (lf 828747553117241358) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 82472901722126) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 17181376568) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3162487) (lf 4764803079) (lf 4764803079)) (node (lf 6936768500368374268044) (lf 98967589650476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 1130512369261789222) (lf 128106595147973) (lf 128106595147973)) (node (lf 139654017663150) (lf 90170020102166) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1225005489071439884) (lf 11678277678) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 93089501971846011145191444) (lf 7084369473998944649260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 134154378502260) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 13153894432) (lf 17249001717) (lf 17249001717))) (node (node (lf 18143619751945) (lf 900827140072210486) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581241) (lf 85221278220296) (lf 1581241) (lf 1581241)) (node (lf 2072797) (lf 129751499767816) (lf 2072797) (lf 2072797)) (node (lf 3219847) (lf 134151559610406) (lf 3219847) (lf 3219847))) (node (node (lf 12282355879) (lf 7084360455804573614104) (lf 12282355879) (lf 12282355879)) (node (lf 1144019871287656622) (lf 140747891392526) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16443547845) (lf 936839991487938574) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 17181474884) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 138550143057966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925323) (lf 138002669371440) (lf 1925323) (lf 1925323)) (node (lf 16577880275) (lf 8560181045397803286550) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 9371765740242601426990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 1130534364192292972) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 16375513120) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 1135012670153392192) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 140747891343368) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348640) (lf 891789696731185164) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3244301) (lf 13960085552) (lf 3244301) (lf 3244301))) (node (node (lf 15637733513) (lf 9372080980121890029592) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231151800) (lf 16845553686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 1062963870799069198) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 1153052359779008582) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286727) (lf 3457353) (lf 16510484598) (lf 286727)) (node (lf 15637880997) (lf 105563585773596) (lf 15637880997) (lf 15637880997)) (node (lf 565315) (lf 1130538756467507222) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 129751902421006) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268778631) (lf 3539327) (lf 10268778631) (lf 10268778631)) (node (lf 131403384938639) (lf 116560312827956) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415693) (lf 1062946279485440048) (lf 14027415693) (lf 14027415693)) (node (lf 68727329300565) (lf 127553416003606) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 9298113871936450363438) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 1130538762373087342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056427) (lf 1099008059235991584) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663781805736280084) (lf 1144024269602144328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2056383) (lf 1130493675819008012) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 140746883858444) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522833) (lf 127555160834096) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3359067) (lf 17181884534) (lf 1335443)) (node (lf 15772000427) (lf 6715425576528734748700) (lf 15772000427) (lf 15772000427)) (node (lf 15369674949) (lf 16846028832) (lf 15369674949) (lf 15369674949)) (node (lf 16040943787) (lf 1044916484389994516) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 963859940656201752) (lf 95118293049483) (lf 95118293049483)) (node (lf 401453) (lf 138551351017536) (lf 401453) (lf 401453)) (node (lf 1062970472298741900) (lf 13154607172) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16443547829) (lf 828753594659684384) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 900814494413422636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 9298167918430513791028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 6124994647185017716744) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 129753378816036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6509830169) (lf 7084252369413516525592) (lf 6509830169) (lf 6509830169)) (node (lf 4094009373) (lf 1130537656284774412) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 13959790604) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 8560181064089500958776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3260777) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 9371810766343270563868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 1130512369127571492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909419) (lf 17181081620) (lf 909419) (lf 909419))) (node (node (lf 95667109314694) (lf 864776894858919964) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1130531063107223622) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 1071953475719790624) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870386017198226) (lf 819754099167117364) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526455) (lf 8265105220901695832128) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 96766150443016) (lf 6510321693) (lf 6510321693)) (node (lf 141304359002337) (lf 9076680881059448520742) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12148056197) (lf 6641602569237720039448) (lf 12148056197) (lf 12148056197)) (node (lf 4362592303) (lf 891790799799894030) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 882783596853854222) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 8560181070686570725444) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 117659287601196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 1062940781927301158) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944113) (lf 6789194535126662774806) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 7896071249239915102252) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 16846258284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 1071965570347876384) (lf 16577798329) (lf 16577798329))) (node (node (lf 10330428900450345598984) (lf 1135007172595253302) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 499739) (lf 1130500272620437512) (lf 499739) (lf 499739)) (node (lf 794719) (lf 1153052355618258952) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 9002839867066505691184) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 9297978751853001097240) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 16845537300) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449944167) (lf 1153018271159943182) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 9076870048736472842308) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 130857453863016) (lf 1106053)) (node (lf 15637880969) (lf 123155772080156) (lf 15637880969) (lf 15637880969)) (node (lf 1614019) (lf 137999849668640) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 8781695092272004923406) (lf 1908841) (lf 1908841))) (node (node (lf 13490135177) (lf 10939990040) (lf 13490135177) (lf 13490135177)) (node (lf 8781505959783715651726) (lf 139650057355316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906513093) (lf 1130537658700693552) (lf 15906513093) (lf 15906513093)) (node (lf 13724936101522781798452) (lf 135249997512726) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516339658901) (lf 16913031292) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 7084369478396991160372) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 7305541231908302716936) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 7231871364596804927524) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 846763051944411276) (lf 1135023665269669972) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 882790748511567884) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 1153012773467504652) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293463) (lf 135251742343216) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 8264952078723155656732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839069255) (lf 138004279394336) (lf 5839069255) (lf 5839069255)) (node (lf 8389501029) (lf 140747420729364) (lf 8389501029) (lf 8389501029))) (node (node (lf 10537246853) (lf 1135014318682636312) (lf 10537246853) (lf 10537246853)) (node (lf 12953460911) (lf 123158724870216) (lf 12953460911) (lf 12953460911)) (node (lf 1504262754990112782) (lf 1062957274601717828) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 9298262528114529304756) (lf 11140382752) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832446984199) (lf 963864889196724268) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953558553) (lf 8265006136212335362102) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 738665108095631368) (lf 1827019) (lf 1827019)) (node (lf 141304358953183) (lf 17181212708) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 319523) (lf 9371648634557661675544) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 698140415144149006) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 130851279847436) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 13960151096) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 9298113862040845713436) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 1130533259848810532) (lf 57729259987013) (lf 57729259987013)) (node (lf 909359) (lf 747680004065984534) (lf 909359) (lf 909359))) (node (node (lf 2214715401) (lf 1134996726765027356) (lf 2214715401) (lf 2214715401)) (node (lf 64324987412517) (lf 6715425585324827770924) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 1130538759688732742) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 891813885987192864) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 954862082686738484) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 9372081002112122585152) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 101164197019656) (lf 15101305045) (lf 15101305045)) (node (lf 141304358772929) (lf 8707755006783841157158) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125906229436549) (lf 8264916047727113371672) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341871) (lf 16845488142) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 1044913185855111182) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 1153030369411907652) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 98967723868206) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249747652) (lf 1130537658029604902) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202317522370608) (lf 101165136543766) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 8265096202707324796972) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672326) (lf 2097307) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248886969) (lf 127557308317728) (lf 17248886969) (lf 17248886969))) (node (node (lf 84122707067016) (lf 954868685058244672) (lf 84122707067016) (lf 84122707067016)) (node (lf 516123) (lf 16845438984) (lf 516123) (lf 516123)) (node (lf 1040479) (lf 8707502790911056789516) (lf 1040479) (lf 1040479)) (node (lf 3514795) (lf 107763951239216) (lf 3514795) (lf 3514795))) (node (node (lf 11208532105) (lf 8265006119719660945432) (lf 11208532105) (lf 11208532105)) (node (lf 11806208974138999439392) (lf 1130538756333289492) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7986864231) (lf 107761669537806) (lf 7986864231) (lf 7986864231)) (node (lf 3473729) (lf 130855172161606) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 130857722298476) (lf 1597573)) (node (lf 1044936279761125512) (lf 6715389547731715719196) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1613893) (lf 138000520839200) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 1153052356020912142) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 878296495538143256) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 117659958689846) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513037) (lf 114361558589496) (lf 15906513037) (lf 15906513037)) (node (lf 16980549875) (lf 828752495148040224) (lf 16980549875) (lf 16980549875))) (node (node (lf 117110136316053) (lf 17047249022) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 7822284277342989189172) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 1152998479547695112) (lf 778323) (lf 778323)) (node (lf 9445872513900345131228) (lf 8707655926492527198244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 1135030262339436640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 114359612309516) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 8707655913298387664908) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 1153052358302613552) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 7822239228152575868956) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839052807) (lf 134150821412896) (lf 5839052807) (lf 5839052807)) (node (lf 139104127639725) (lf 1153022669609173012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130537660042870852) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 1098969576328445984) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118207768879251) (lf 1135014320024813612) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405158271937331224) (lf 9298113876334496874550) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056403) (lf 9127067656) (lf 2056403) (lf 2056403)) (node (lf 140204310388959) (lf 9076590809066900946982) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 747682759824424974) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 7305577264003856629774) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 129754720993336) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006706695) (lf 3195253) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577741) (lf 9371954881531346681884) (lf 130304007577741) (lf 130304007577741)) (node (lf 1477220814650114056) (lf 792724804284579878) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 139654017663206) (lf 1071939182068498454) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3288440841) (lf 11544059948) (lf 3288440841) (lf 3288440841)) (node (lf 64325255864357) (lf 8264952087519248678956) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 2056400) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310323383) (lf 1098979471933243424) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 18143619768329) (lf 1135006073083625524) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515701) (lf 138004682096667) (lf 1515701) (lf 1515701)) (node (lf 1810645) (lf 13959757832) (lf 1810645) (lf 1810645)) (node (lf 17248821441) (lf 127554489745446) (lf 17248821441) (lf 17248821441))) (node (node (lf 10847144912193109418018) (lf 8264925054926368129048) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292335) (lf 1071941932995690510) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1107963581577822222) (lf 16443613413) (lf 16443613413)) (node (lf 3211577) (lf 130855037943876) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 116559910174766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249731208) (lf 1130511270421233712) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7852679219) (lf 8707745990788493377558) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 8264952088618760306734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 1130534363923857512) (lf 135804116164807) (lf 135804116164807)) (node (lf 135256306679992) (lf 15570108448) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 101165338624136) (lf 1008911880586788928) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564861) (lf 1130534357481406472) (lf 1564861) (lf 1564861)) (node (lf 139653010940118) (lf 738667307118886924) (lf 139653010940118) (lf 139653010940118)) (node (lf 3211529) (lf 8707755012281399296048) (lf 3211529) (lf 3211529))) (node (node (lf 15637815463) (lf 9371900836136794882072) (lf 15637815463) (lf 15637815463)) (node (lf 141300197695665) (lf 1130512368188047382) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 1153030365788028942) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 8707908146763358076998) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 135255903092846) (lf 1597575)) (node (lf 3154485291) (lf 6641611578635998052380) (lf 3154485291) (lf 3154485291)) (node (lf 11953940565910645915652) (lf 138001863180320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908937) (lf 747678904554356756) (lf 1908937) (lf 1908937))) (node (node (lf 1946263557) (lf 864780748853870616) (lf 1946263557) (lf 1946263557)) (node (lf 4362477615) (lf 109964048269376) (lf 4362477615) (lf 4362477615)) (node (lf 990906280788394124) (lf 1130534360702631992) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16980549861) (lf 1062939679260966944) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641530511650192507012) (lf 878300894926897196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 9371810779537410097204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 8781289765007005958152) (lf 614427) (lf 614427)) (node (lf 9335178535360133824700) (lf 107763145932836) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362346525) (lf 1144052854756982908) (lf 4362346525) (lf 4362346525)) (node (lf 8389140541) (lf 1130531059214909452) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 8560172056890246201400) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 7822284264148849655836) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 17181138976) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676909) (lf 13959856148) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597698182) (lf 810737553593761820) (lf 9597698182) (lf 9597698182)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 138002669551686) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 114361020842016) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 900827139535339566) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 7896161332227578953792) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956932425629850) (lf 7305658325498614562824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 7305793449980110340134) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773348927598900822020) (lf 117657945423896) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091037) (lf 1130504671069667342) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 738668406630514702) (lf 7852597349) (lf 7852597349)) (node (lf 3506477) (lf 8781713129760258621496) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 100067101294636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 114360350629926) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654017630382) (lf 6494001593950499291158) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1225005489071439880) (lf 13087653934) (lf 1225005489071439880) (lf 1225005489071439880)) (node (lf 93091568025198314593337380) (lf 8264961094718503436332) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 135253890130038) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896681) (lf 114362497417248) (lf 16577896681) (lf 16577896681))) (node (node (lf 31338296188949) (lf 954863187500105782) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526425) (lf 137997836353544) (lf 12953526425) (lf 12953526425)) (node (lf 1810589) (lf 130851011411976) (lf 1810589) (lf 1810589)) (node (lf 3285391) (lf 135251071254566) (lf 3285391) (lf 3285391))) (node (node (lf 11745419399) (lf 9297969744653746339864) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 140754333843470) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 91268994875406) (lf 16443547813) (lf 16443547813)) (node (lf 3440955) (lf 8707908145663846449220) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1677795335) (lf 3408255) (lf 1677795335) (lf 1677795335)) (node (lf 97318524510375) (lf 139649654702126) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663115) (lf 11812429872) (lf 1663115) (lf 1663115)) (node (lf 9224480056519836713138) (lf 8707754997987748134934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83417800140907063963435012) (lf 14362632278) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 7896071250339426730030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1099008061853302892) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 16509747232) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 1144019869408149568) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 698136016963354636) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348640) (lf 114358604791820) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375377) (lf 1044949474571255856) (lf 3375377) (lf 3375377))) (node (node (lf 12416589989) (lf 94568469331996) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231151792) (lf 1130531059885998102) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257831) (lf 1071971070053826574) (lf 15638257831) (lf 15638257831)) (node (lf 3162439) (lf 15570960488) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p32832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x58c70c51198512196a385c6fd0e15442e16a85c3007606fa884c1af00c60c1c0ec90d7866a426e3d688690fa935fe6bf80cd1b953b46356871a9d6b03940904eb18aae108424f4ead8e0615d436c873e9d530f1c8854e9b873e15142b281ab1c9f16041f58dd7906a20dc3f8471d8e060f542b9874f0e7e18041d985530e3a18840944dc78ae6371a6e7c5430af5372638085590d421c7a6e3c7030e9e37061ea87409b77069c0d089a093df36ec4d5819f13dd36ee0cc81a51485100e2ae871c82531c0438d871d0cf2175c2dc41238246004c094440188060ddc20047d98042006c05f408180f202023d1c7030d861cfc296867e8f231604394875fa08a20b23aec2ad2135112e418831590ce1e42040c41109fe181c225405587b61d0a003c05b00ba015c06a80d7000e372475e8eab00aa0202062c5c30379001e06b80d500b2016c02b8055000e36ec7278e5101030a04062400781ae035402d805700aa001c0408ebf1b961d740624081800e035c06a808100b6015c02a83150eba3abc02a860b03ee436c062831b1b9e375c2f490f908b643046e3475d8eba37041428eb48ebb0a0c1408dd2862b370c7528ec7050e0312003cea901ae035403f808100b6015c02a800700023ac475f8dcb1d5a0a040fb90db1dde0c540f685e71da23a6c2e18615108a211c3ae875f0f461f640de833704620f7c1594eb181aa016c02b80552212435c758911903ee03146e74eb1a1fe3ac288cc28103ee373a86bc0d50102016c02b80552232435c0628dc0a1af015430580c521ad446688480d50102016c02b8eaf0502182c02a90d7a1f2116c86b8dc6a22f0d3437c511587b21cf2889c5570945444635486f6a21f0ae418f510d80a20492885c39f07d53b9e88087d69dcb21a44214ee384620aca76fc39b20711d0e38187429db7212c3ec4ea99d520c0c06b80d50102016c02e805700aa001c0008edf1b923af47558281036607ac2f286050bfe07b47738ee31d32170c86b86151db621143ae87a3037a08fc2478ee49d533aa402d80d51d5d3aa618180d701aa015c02a90db1d523afc1408dca9d53015418190db0c16035c06a805b00ae442c754845b21f1442e181805521b60354040805722120a0c14081f71ba6435c6e7510981ae03547605107881e06c4029802a90b712ec29f47638ec6216a5ebcbd917ae14fa882d1011089440e41587faa20321ac3d150ff88c21eae2fe90f88ecf1d9c3d5409982fe026287ec097017d43ee2088444a1f3104422350f78c160a2a879c41121e5415e0e1802a901b415c40650f58c42195a754cdc71d760a0475450f38c16111a76dcedb21b63aa2878c1b303d543be0728142a1db12cc2c650318aaa40c2875c3bb032543a608d81090055439e08281150055064e2ad8192a1cb155c27050e38c0e4386208844aa1bf20942c050dd86b60ebc15883f8a19b05ec86650db8366182c0f550d9875e0ff242fc74b0e9a1d145a5477d90be1df286bc5e72181432e0bd90ca901321f4404478990961e2286ac7010e391fe643587f8a1a720b440ec87d103943463cb882e8edb1db440650cf90e21ee2412d049105d208641b88248ed71dac41047d3904a20dc3e950bb82f642ea866c55f21970ec40ca50c98ff620ac3d450c78aba1292849c3af212540ce2af9032a177158485d50c586ba430e30f86f88e7b1c0c39e50c1801200042e0841b0c2a42fe3fc886b108942f60bf80bea1770efc0ca50b98c42190a84cc2af213121ee43d866ea16f1f344338872a16b180432b50b384460a2a858c2230c7e071412f50af8b5616c432b50ad8b42168c32b50ab8ede21da854c09b0c56424a853c64b213a4296338887b90f621f442650a3a0de18cc850c8750cde21463b68850a0df0e9c837509fa08a21b284ec6ff0ade192c391509b875e0fe284cc35b07f1425e0578194a12b06d40db8394a127088c13150398dfe192c81c50918f5a21a43fb508f88fe14fa846c701077a190438f505d8dfa4172845c071017d417e1e2905ea1131dcc1f450878fd61e5e4388796a10b1dcc1f35083876a088c15581c12102125c12f5081838241fe1da825c8f9721c43e5507d8826105429f507b856e0b8283cc4b9099d41de25c84f2a097412c339507585520faa839c0ef0d02138a838c633048d41be2a686330e2141b615c906b84460ed41ca486f82f215340c34773a0921faa3b4c6fd075218cc337884d109e1dcc3b4880910de1c44834c50d2081419e50489bb150a41961db810f07dd418e1da81c104c941860ca8191076e049282fc2b7062541762a6870ea0b7045c0bb50598bba10aa41dc7a10cbf21a43d6465d8cba16a432f40c38186006406247f3910e0f9c3b8c7710fe51f263b887c88eb71d6c41d859ea0a34144394505790a6220a82ac34920a7021c09c8174a0a3220c3e2c8530f891f0643e87c0a09f12ec271504d8cde1c44825c84f209321c4437504780d202fa822c87d10f5410e04d8262a0831444257503f869e40f61d683f8a0770ed412f5039879215bc394903787d640d643d887d0fd140ce0bd80b320630eec0ca476f8ede1e723c0c1790146062406e879710e21e02817c5670b01064e0bd811103250fbe0bd819287db0fbc1b183eca05b05e42a3839d0346061a815c08f02ed161614f864f0ce1160e2c2850d0b05) (ReplayFast.packedGroup 6 0x1054262471f8e021c7a82ec3ab20b9473e30391ce9d5b0f6475650db80f6436a846c55d211947ce1c48383063d47c625d8500a3df1a843ac51dd8cf21b6a174c5c103b717b40d791dd03b5099e174839484c309841bd8266a3db01bc87051eb8c0e43e2222c41109d611128f4c11f004202d2836c06f1dcb180c87c47ad8bd61eb4772916e8fc70f5c836479d8f3a0dd441b87e2a3cf181432b51e5858e04923dac7e70f691ffe29285008f5b06bc20487ad0ffe076c21d830309d605228f1c57500a947861ef83388f2315a43c851dfa27647768978614a3b700440604f838abe3e0a8ecc82f102b21c440a51d78366085a8ead08707c9136e074853e89af136c26b441d880e10728d5c1af03b50c6e0d785ed235507ae03b81b3063607aa284c1af0a11474e2f6919aa3a3133440a8871105e15ea8a0c621228113de27e84f6a39f104403c84ff089145f6031917ca39b155c2714447882201bc22351b780b617d48db51cb8b92132434951c98612435c89d51c78042031a3edc87d0fb60dd28e2c61d0b71466e0d7919aa38702cc09051c1876e0e528dfc5b10cb546f6183919ca377010c04851b98c3e0242232c4110bfa119422351b7a27619d43fdc6bf0ff61ed2274c6d306451396272852509d146d61d7825ca3671b4c283442b881e10aa8d8c55b032146be2d1865aa35b14d4297850090d30dec144478b90d21e2a8d5c30703b544ee0d7913aa353038c09951a78b5a16bc01544898932122429f44f789ee14fa8d2c6c30b711fee3f388648ec71d8c3fd485d90d221728d1c1af00b644ee2fa913aa343101c01a841c8d83188432d46bd84560e522ccc6c10b321af28cfc1af0bea0c3c0ed519d835e17dc0ed519b84da07628ccc269018d465e14280c2a2ff435c8bf51958a5e12728c9c5bd0c29464630086db0b6219828c7d1211085142613781d88a0f141c2968508a1e701ec879518d8976141282cc40f20b1462e02c8133000602128c4c30f22fd461e2f984ed087546168b7805d10921dee042832590561dea191c32307020c92885c1ad221545fe0d7917ea307004c0078142a303003c0a24775835e07643ba8084a2ff17b403181da88871044221517d835e038c0aa830703b604cc3d8878d90961e32180c075088d0bf6180837905f945ee2a791798ae216328bbc1110ab6138a8a8c4b322a12b661cf839907362b628baced30297058471241478296006c0a351158d9a44528b9c84310d2217435d51719c4a3b4c0aa8e54a2c3039408f51518a9e16327c1c021015241826fdc8750f7b214c3de41958322039483040e781120234047846908d64584073837906ee0dec1be8195041607d48a8859307ea451c1df83b7228e15542c685710ae614b414a82b31f060a4c8a18dfa9f0742bc8568f8308421aba7c1d0af0dee180432b86db0c423d5474284e31f0606945538a610c6640028b7c5eb0c2945b610f827a832b039c047819522a345448a9515d8bc2074226bc4d70a7d45461d885949f63192c3b4c2a70ed137f604980b4832b11a42c9875701ce11ac2348089011a023c1be8195228e15546c98dfb817e0084210906081cf11ac2348089011e37f407385930eae45748a88195a286126c6fd40e788d237f42c99161011202340478295041607d48b1914702f615540ca83ef0b1a15cc2b88e8505661d4405491450936103c015842101ce041c7aa8f83034a2a445538a8314c218cc1968fb09f0726d44e289b1137a270c1d08f82a28b223c0d288eca09b0b5c8844f838dfe1524319864b20993d561eb831c9d0b03940a24dfda2c211ac2348089011a023c6fe820b03ea16547c19153055e45141f8915307a20e1c24d849908060fbc8778e85034e29a4561863320393a167aa8e851f660c1c4db514589320fbc0bd840f093602a48a2916ba0063ffc3319000a28b45148b3c7030cb9451684a91450055414613d86ff20a1451607383950c4e08ba7c1c5951bff05ec6ff47b9a2ce1ee26ffc55f032906f60d68037047e06f26fec08f1bfa37fa7bfc0e5024937fe8a990cd0b2937f623584690112023c7c1915307a60f548b4849b0cba37fa6fdd1451bc237f43348dfa9bff37fc7bf80d30cca37f28b4c09301793e0e047914d22a53dfe7c08f830cc63dfa8b3c87110fd45560849154a2c3023c8b09165a0661652304c1b303d718240f55161a2c211a48b1c7570b2537fe7c180d31bfd4586047915fa066451a8aec555228d456e158915786ba10022cacdbb22ad164e2ca85230b25456644387e586ea1fd43f247d18626220443387d0a2af27040cc8a0ea2ab156c1f75153a2a645540d589b8a2ab27048a9c1a7034a2a928a8d147229f05ec0ca514d86ba0fe28a5c73522930f4c32c5147a28e06940cf89a0a28f26e40cc8a069b2737e406980cb1b2527be6dd89eea28b034c7be486b897a19fa42bc86b10ad450e04980bea2831cb432b513f836a0894015513da07e0d6c08f513b8612076a89cc3d307f144de00e85b8a26b1024033843a90b3212c42c513385720e52898c1b30c0a16e23bac65f0ee944be32f8842a25b132c439881790ce205a895c6fd209944a62dc87050cfa14fa893c3c707cd4496417857ea2470e7c386441b880e106a890c8690ffd447e0d681bc8e1b1bf4386511d80d6024288dc0d501b6364a70cc15d02ae)) (q (ReplayFast.packedGroup 6 0x18ac3198ab10ea24c0e1df90d4a60315cc3a5858ea5ff0efc0c94373a19e1f2c1b952fd8dca141a97dc5df0ded4be607784cca5ef087c53a52f58ae6163a1b9c24706e60b82979c75125014bc61e492ef8c9615bc43d52ed8e224b9443652eb902e133a974c3e725cf1fa4972d04525654b8e0f38f54a5c30f2439352df8ae61d2c96ec5510b1d4b5e96b903314114b5e0cf92d6a56715bc95952d7a066282496b81a1155d093e1e8824ea5af40cc5048a9f033226ec96b92db86be428a96bd2d715662a7c1568a750c9a1d5c061865d25b302ec70b52d7a066282454f83af07aa4b5c557874f07fa06641af89baa5af40cc0d08a08a5ab0e94345870e9043208427952d3875e4abc94e52d18ea61002967c1c105ed4b3682292b2a5970ae417d52c98a5e128a963c7730e1d17662ec842aa58b421438752c387ce4b063b98710a57f192c43d52bd822e138a95cc55525714aee2b987470b1d4ae681883ef0092029c080802aa16f0e9485b870ea56f15cc2c652b5897e03b240dc79f10354ace3258728a5630f542b983fd0dc21cfa825c35b010e05d2385d04b0e154abe85d856104ae4352956c3ab0a9a18ac38852ab83820be293ec3af055a49f2954c4bb0a054a9e34082faa54b154c93a52a381de0bf2950c11705f54a7e326887aa53b0d7c200529b90ee203c2bd529987aa4a5e3a683fe90f721ec39452078c02481a94ac3d1068e0fe28acc6ff0d6e0adc8ac529387a20d1c1fe5291879e29d2947c60708854a363158262a5171944394528981ea061a85bd0b705c14a1e394880d095d4a1625d84dea50704741f752818d461c6a93fc6a10e3545668ac872aa4fb0f4c1ff527b87a60a3a93cc6b70e4d49de3ab9270a4eb15c42c7527381fa062a938c54f0b1d455e3ab91568f931f24408482190422212937c607088d40f61e8833b207949b61a390a2a4d7077414452698aaa432a731c555229d34fe03c90fa9a570f441a283fc9a4f398c695806700ca349a695ce631a7e018c6954e6380b2016c02e8e62a4cf05ac7424ee7a4860b5c773526589d6471a931c5f703b1474e03991d2a38f01c48e3814ca4c30a1c0634007800e021292fc27b0f8a1f7292ec5730e7d47e626491f8a4b700d443e5259907a0c1c86b5257864a212492ac5ed0c29494e2758442a4a31f6c3db8246a37f16ac8df52498bc24922253c5cd094d493e40f84eea49b170c91b524b806a0212924c0530855461e0289186a48f172c91b45098be21422921c2d72485491603c87aaa47317f491c52438b9606fa920c5cd083548fe23e8628a47b0ae4190523b837e3b9e7738334a473118418051dba3b6024291bc0370472447a91ac03d05aa06fa919c063060e46aa914c03f089e48a40df523185720f5c190522f8a461412916c117209d48ae09b80eca07f0f4c81f5229a20221148b752278a5a1632912c2d522163b9c19c5223808a0982910c3af07f20e0c131521fa2b21c92232c06f08c90ba618382e8a43b043c90dc3b72433157c1f7521780d2450a8f2c28522d1129e01f841d037e131c8f244a18942149c25351ff8cbe485c8ce802123fd485e2fb80670cbe46640ec51d3850e18148784131a3a63972071c0e302aa04c290ac6970b71093e1a283f8812b093c3118094a4270f441fd52118afe1f7c417520f85720bda906c22b0b7108be3138095812a08ba905c6a909bd482626f8124a40f42bc36d431b80c60c6a902c3d307f9480e30190e0a403170430a51ff860605228fec10b01d947ee2df8614a3f3172420e51f7955a04b454951df87620fba8e9c4ed1e5946f62af8190a36f0a9481c518789ba41628c2c06f21f5026623f8098a163017c8e942cb8bda0762119c23305961d8233cc6fb0cf21be2851c7570801425e2aa8190a0e315cc3a585510b2141be29684e2a0c31ed40ec505f8dd21002768c5470afd1dd602d877490fb114c8c2419582f60652438c17b20c1219e37e90a28f030e9c3c048618bda477a429c05b2391212e1d4907090830c248db483f8812461a41ec067237903160d680c48297058c0a548378e023b4238ec71d1b8d061e0bc8186906b157c84b47138dfa1c4a0ddc1ad037506fe0d681be831305e40c4418b82f2062a0c2c1790309107e203841e83ab0cac82f41af835e075221dc409087507660d781d883af06bc0eb47258dfe1c92395c6ff0e551c9e37f87268e471bfc391482b855642c23fac6fd20dd1c3e37e870e8e231bf438847298dfe1ca23cfc7f50f3d1e1e3fa8786901f20dc41a47e7906e203a3c9c8370f251d963f38764801b20ac006478f90561e3a403c853100d1e164298784900b219c40247cd90ce1f323efc8710fbd1d8643887608a4321f429047cf90fa1f3a414c84b10c1167e420859e904f20fc2cf47e1907a167a290c8270a411f7e414852086eb1f7c1ba47dd8fc20dd23b0c7dd06e900363b0800c8ecb1d9400651b182f646c28fac60308854676033919c86031044180515d83624572435c70510d506f62e381bc88071c04201475d87a61d726e0c7031b8140c60bd903081db05f4076467f8e0a19fa117c1b5045d1cee381873a8e7f1c0c39f47418e061d020c7c17b031d06460bd8190832f05ec0cb41d183620742314c7070c511c6e380871a8e331c0438c47178e021c5a224c41108910b160db82c4898b) (ReplayFast.packedGroup 6 0x113c6614bb598a212a45da5393869a04f43698320a72305f40bf840f008e00aa88cc7450e3530961c7838522312e5e5cb8c7f01b230929c2c44f06e5498634b871aa3531a5c33f4bb789522eda8d3cdd7205d44661458b88a20f00bc01a8b8ea20b0d0417d5103809e4e1287bcb6d19ff329c2288cc299e7115465340c7871e0e140bf80c721ee0c025e0c4a9178133265cc8b6d01ae31fa657c6012281322e0289160990f44146214c678c4244c262bc1b10366084a626c40f082211ca621c5e90c292f4e16b8309128d2e860be817f234d246e36193950cfd119e63f8467174214ac023891a97432db406b8b98970b2f149308c5a925f05fc930492780b2054c8d44467970a119a48dc53d0949119e497846706fa0e3c131853d02fa0e14295817f094a103c01581b305162e245e9891b1886249c5d04c43847208f46264bd397a609c41368c6a97a714f4299852b0a722edc1378bd6971305fc063492f88ce0df41c782630a7a05f41c2852b02fe321c5c58c8b188608fc252840f005606cc1458c57123609d40638bba88cf0df41c782630a7a05f4295817f08ce321c5c58b85188608fc49784a4970b14f40be852b02fe441c252492797122dfc5c2826d0476246a233c467272205f40bf8927047608f45c281b1005642f42d985ad16e70e3c1c29118924f0df41c7826302fa05fc46d8926925f103c493c8d70055119e1be838f04c64e440be8533070a05fc5d08c6716e600ac0d885af0b6a313411c9103195e4e4c6648467124e10bc5e9892f0f5e4404926923719e6172c67f86570d964e56374873e88cf06c429e852b0946119c2348214a72743e48ccc45f08ba0852881c53d0a56105c2524bd382fe17dc0338bd296e74e446338ba102fe103c2088caf199200e42fb806716e6313411c85cd223e46643d04b73a20633cc10480d716e5466632f8bd3a3362f4a881cc67082233242078caf0072113c2e091992206106a8ccc0670bee05fc3d990b117a707648cc8bd2a72314f40be852b02fe06cc015840f0949246e0be817f1236246401548378ab20ee441b536f83564dba9c7c4150822140a844c54521121c429c6c1b503660a229c5c54725114e2685d804926894e1e2b486ff02f2151c3ef538585ea4d82355c40f0826127234ec69d0d5616e29bec21f01764df25a4c5650ad22d229c1c47708e217f487053818a8e06849b9537f8eda208a9bec299079e1944828537b8ace4de62a381a126ef4dcc86885808f0f1e1c41c5375815e065a124c5350a5e1412122c24906ca09129b9c3a7014606229b8c56915514dbe0d08a06a6db0684462536b896a12829b4c1e306454d9e1df871aa607158498153458ac24d129b2c10f05f94d8e2eb86430b621aba9b0c5df03a14d262b09348a6bf077c108535d8692078c10842918d9615d439f428d85220e0c146535b822246c2995c3b726554d6625c8520a6af07741915355822213829a9c1dd23e60a2a9a8c633054a4bc29a7c5730e964d361ed8740a69715548325349821e4d129a3c5530ae61d1c2c85345877e0fba9a1c3bf2176125c20153418ca209ea994c55326514cfe26180eca67b0d7c99dc75307f942661e99098a5631d3c1d9855325621c6a99cc3d307624cde1af875707f94c661af9318a66b0ecc86a5333855e0fe2998c7570b1d4bae1d6835107f921ce9758872a65f0f543a483fca65b026c120532b821e063a3e4c27b0f9212ba953c0ef254d4ca63aa90d4a64f0f441fc5325843e4942990c0e9263b19f4262531785364a7a98ac7db0f6e090a987c35307f94c36366873ea60b0ec494952d78a9e49d21b9d305153e0d7496b8a63260a2a7c98b8373261e0fe41e983d526290dce98e8ab3260a2a7c96b8a6306e62ac41d88a090fea21b43e0904506ee0de49908a93261a0c7c358909ca61b074c0ee8a752522087c14d930ca64707741455321a63a2acc9828a9f25ae298c1b98ab1076228243fa886d208a4c7e1e692b2a63b4c1454f93170e9a100298dc37b06ee0de40ee828b0e5a0c7a98cc3b107f94c5e14a9305153e0abc53a9317262b4c545595317a60a2a7c1ea92d714c60dcc558863307524c5c1fe83b114121fd405188750f7a4c1a98bd3050e9a2a7a98ad2d714c629d41b98ab10c660ea43269291253e143489550678f8209ea1b9d2d714c60dcc1d38a0907422a142b09305153e419c98a81a7155d4c561d9875525010dce9828a9f0ea60dca987c29505360fe41e98a748e3b177c2ed871e86e71c745579305153e0ecc2ae871b25261a8c5498a85056e4bdc55983cd034e0dcc4dd8a7506be481297bc3d526110dce96b8a63043e1c745579305153e0ecc201862b0aba1c6c37f85690c9a1ca443f83730ec2026c0bc92f68e3b4c1454f83b30806157438d862b25ae298c47b88f30e3a2acc98a8a752522087c328929324ea1a8c5498aad150a15b435b9159261e05e443f8a09219e433404d9306a62b2a7c989c3b326230f4c15783fea61f29d494886510e554c363268276a6170ecc1ea874926130d741fe5307843e0a6c12352f7a17628221b9c6810f96433c9828a9f25ae298c97b832906b626ec0ce8a0907de03bc177837315094bde20083fd052a0f4c97b824686e70dcc1708295056e0ffc1e88a92a60b4b5c531819f03562824557855526022acc15192f10aaa))) (q (q (ReplayFast.packedGroup 6 0x33762b7937c99b30ef49574cd587464a22003c02f000d32f61da92aa9967017c8cd4c4b8556312a5e6c3cd17992e2e1dc8b8a96e70eac5b94cab807e4902653c06724c5328e2a492d4992f0ecc9974c7f807a47e263dc06b24cd31ae2ad9282907f154c95d406580ca20fa41ac17b1069319e1d8819284b7176c12d4c5f87664ca262dc56126cd014e029915c98970f6c32a81e1216530962b492be98430ae408e9104983b0eac2a687972092061c953905c97f3152407b83ab030d2fae0ee8f54979b15b493c4bcb8ae60f6439f4bc587360a8c1f244a79d9a3a5475d86dd0dd217342538ecb1d862f064228c42977b152c9b94bbb8ad215fa5dbc6a909c52ed61dd92b897631b341904b9b8aca3b425cccb9b173214fa186d0450e521c9428d830d0fb52ebe0d48582975b15fc3af872697430f5c9354b9d8a4614b45cbc6a925792e2e3518718970b0e241bc8b7f8382097a5b9c54d03112d6602884d70bb124be320840292371b248d2425b8096096c0e848018bae319a165c05b0595129e3fc9101094d1ea603580e502d605223bdc6210eef180c32b471596fe2e0c0648bb088e30b6c0df4467801e43e21c2c42108ed07ee32b86cb251d031e18381da809b01345b68385018e1ea4672877b03f6113424d817f02f602d41188497194604a47914385811207ee23387a919ca125c3bd849b03f62e84037806d1e460e1462885f908e10e160bf817b016a08c40948ca283f733943d4849b0ef6125c0fd838501221c542088b8b06c2084a38acce502fe05ec05a82310ef631443bb8c4b195604a62e68128870b1ea4672817f02f602d431c849700de01b4034891a83f7339424b81fd088e0e140fd8470870b33943d484970ef6126c0bf817b088e083c0fe817d06fa14cc1c2852b071614e4048814f0e2a00ac40086e90dc6137c17c8501063e049c0a6817090030df41c283fb173a30aa38ac37d0a660e1429587150b160fec4008c2a8e2b33943bd817d0a660e141c585390dd21b8c280831f029a24bc8b482690e2924be672817f02f602d431c891b96e611c2400cb9712091ea60078041018d1dee0bd817f04b602d23bbc17b02fe02d41188ca30b823c8c094c03f02511c5662f8f2319be325c5fc8cbd19ba17cc826447199b20e3c1c2828b08e1015e01f85cd223d0136672804d00ae33fc2478cd488e3030c5e584a91979015e63f8057018e01d45ac405798fe33940688497179601d485e404d99ca013424b8466809b015c0268cc280af015c85e877680af31fc03a8b84809b01340178b9919ca013402b8035085a01f424d84711839015e2478497220d01366728467092e01342338c7f00ae329c2ffc073228511c6238837280af0e3c1c2828b01862e12026c46718fe339402b85cf0c420134321849704b63c8c67284970bf2188432d82690bfe0a1c5c245ff99ca125c02e8c5f2396498c8489240809b3394233804d02f605fc32080b48a7b007c89b41fb803a007c2e786210bf216e432b8533070a0e2c29c891a8253106c864911e809b31fc00780c700960134016805710021c5409485ff125e07ec5d7805d177a1dec3d4853d17691ea65e08cb28ef7003c063804917d612a45d6453d8a7a05843bd87a8975f03445e2492f801e450c06345ff801e031c0268cfe8253015c38a85ff001e031c00b8ce50b9e188409491308e2b24bc400800f018e005400b8ce500ae173c38a800f18b631ac6128bb6925f003c02b8ce503a624bc6128b5981a22f32497c00f018e005400b85cf0e2b18842fc85b9025324bc3108015002e0df4295865702521c52497c0b10c85200602b800f21fe335229ec5cd2469015e672846700ae126c679405799c2015c2338ce50a7a01d424b8777970a31ea29ec77700ae14f4672838f070a2d6485e82888a7b31fc06886670a791dde02b877700f642f45dd80cf18251dde400807b01a21dda400c07b125e20025c2c0d1179520065e680d118fd1dde85e853d0cce2eea29ec53d0a6614ac29c90bd17ad015e2339395272e015c01a91cb19c9015e672817b02fe015c24b80b50eee08c412d87fd27323c8a02bcce5001e012402b87f90eef45048e5405780ae05f43bb8801010a034406d814f184217ac21d84eb217a05145d68153175d015e0bf805d00b6015c5c253998ece03129cbd39719c94e562338ce5272a4e5e24b8c7aa72b3394333849719b1472e24b849b19451c562998385071614e433f87150e7d45062e0841a99e733cc67050dfa1be1c4264ec34106b2051a5decbbd19391d8e3b191ca96ff033c06a8b7e999304f40b84bbd89522ef2653cbcb095233625cec17b11e2067c45b4b9782f64dba5c9c17d02fe16cc2da802a971f180432d4b8b82fa05fc0d9807b00552e262a683ab0e212d960cd888e96bb1ef43f74129a28204a25acc6030d81119e23380c716b22e2c06a80cb16ca01a45dd4b5981b603640698b5900d22dfa233c0c718262e0c06680d7176201a45ae40c79992031c0478c7f06fa05ec1c28b8907f2451c2338b8297133324063808f02f60d748a38c2a818f31fc06380d918fe031c233c0cd217a2ec2063cb8318fe0dcc0638b8901a62dfa063c46719922e5c247838f070a2e4c147828b018e2e3a5c9c46719922e5c247838f070a42f47728289171f07f45c78b9d089e2e4a628cca719c2) (ReplayFast.packedGroup 6 0x152482487109c2b183c3384deb82fa0aec8354a4d8a9a0eac5268186972704649ba4a4da1564172400c7bd0f351ce6061932f1b891cce083811900551cc684383ea8717155c95742e7804a02fa0f5c3c714f5074e399939b15162b1417388011bd60e7c15481d30d9a4df41f587eb20921b7437183b5071632f40e0838905760bf4398808f042e07ac0ba47318e621c0c84a86e30dba1cbc5c98265247e457439c891b0aae41f21c5c38b14992e4e381862b0c7e18e49cf41d385520e7c0e9937d07d61fa43e08b929bd70acc6064a4d873e4df41f587eb209232f48198a4c981b0aa499e4b93a6fa4cbc0618a7b1532193c6f5827d061238520e9c2b907b20c7c0e9932f14f60f1c754864f0fd21f0413e4b7fa066283a400d32f0186385c39bc64f14f50b9e39982e70b4246ba24cc1d3221d0b9e5628a8b27361ccc17387350e5a1c0c24c82a921721cdc30f839f26fa0fac3f59049234a1bda39bc2b30552113418182b9063e06cc302861f0e6e3b247658ec30cea17a48b98cfe8e6f0e7c34d91a510f21dc47548acd128618cc89b85b919ca289431391c089331cd439687030552126430f839f0c8a0aa49be83eb0fd220243f590490e6e1bda39cc04923851cde34086a90e1e14442868549160a189605d84ae89330ed415c8321063e01dc0e08cbd0c3e0bdc354869b094e31340fa816b0931129e30281b3100216e4113839504ca01245c9449981ca187c226821b011a04840bd8395227e103c25342e7981a0b9c15492b885cf187c37d869b0df21ce439b8c3f05cd12560e082fc85cf1b2c30083b50e0642541cf86810d520b9c2dc82a9128641f47548541258d0b9e1da87030c42089c312839505760b9c26282650a7e126424a91ec92cb3c2c78186631e111cce4b28ac515164e6c3998b7f24694e7e388891b0a8241f25bfcb7f05520e7c366939707d61fbc3c286c90dc61b7460d83db273e3b040e493a1275643849d4807d03ea0a4c05b80dea73f24245bf86c30d921b8c15483db0e063b049cf920d87120dec1c7920ca73f2424154839f0d9a4e5c1f587ef0f0a1b0c3648c1b07b64eb49d5939f0b72008c0d980bf05254eae0ef8089042d4e7e15490e1247e4eac14981f5273d4eae05b93ab00fa037a9d6c6c918360f6c0d8820103da246c14993ab00ea11cc23a848f247d4eae87090fd08e611d42478628a753108c23953a187120dec17c539f88ea123c239523585520f6c1cf9279272e0fac3f59049274e469634086a923492dfe3998909246a169c2d18b7ea46b0f6c39e9115272e24249a685330a5e0aa41cf8703246a0fac48d87eb045618a4824862b0e1a1a049cec61f0df50af615e867ea34b1c3438786330a922bba4b2cac515164e6c3298733234a1cb44b293a10c8525965628a8b2736469439689650c37186c9cf47638ec631fa4b2cac515164e6c8d2872d0ca6195439982a907b61c0c9ce8965274f187c37b53a5921216e24b2c39f0d021a6c499863319ca1c3491a88790b721dc44b283c507d524ce49889330b714e7639683db24f30ae48f1c1dd063d1e4e3c987f0a34b0f6c8d286530caa478c30d86a70df548d64989095226e0edc46551e3921224142dc51a5857a1a6c3d147338e66478c91a863f0c7218ac1cf870324f21b2415480550a661f8c9cb83eb0fd64124388870d0a9a152434091a4a46b4e9c1cf91e3044648d438183db274a0aa493c86170d92015429987e3272e0fac3f590490dee293634086a90e1e41742a48a4ca4f324241ed870324f2015436e83b507b61c0c9ce891b071606c417c52798a664ea28f1c3b507b61c0c9a6873d0a66425448491e30c7218fc48d51e3a69a24241da83db0e0614cc84a873d044648d4606891a98771dc483a4c1b8d96478a606c5a30b4e16945bfc6a724f1233615d802a8e670f6c38186450caa194c9d1872d0e662dfc315863f119a0aac02648cda73a41f4154855f11992dfe9d3870307b6194c32a8b7f05064ea41c58c1b181a30ec18f830915314ea6484939c96ff088c1da8b7ea74f073430d86a722b94e8e15593a2919b0e7c466854d22554e9611183b502f6157c059906b04ca0b940cb53a385523b329d0c5d70b9e1bda9cfc6a70ded4e761da906b212a0af42dc539b86ae2a2a9ccc10700551b5e1ed87030dae1b54906d095241a0e529cbc3c515314e5614e82a315994df61e3937ca717421c1f64d7f9afe3afa9bec3c515f54d9e29e85b9004a03029aed13105fd4cf60618dc3265f02ec53d53298042052298bc845220206ea96ac55f1dea4afe24b914ea57b19f42dc52bb8abe453c24b8ebea3db11dc8f6846ea34b2adc8d28a0ea5730acc76652af88421272955c11d032d4a9e32a85b8a5130a747545283844e48fa93cc6fb0dea186c48d526b81de1a048a052678ee20fa2931c83b235549061dd80b304c548d6329923ea4531dc41f54c6b876e31aa8fcc3b5023a02cc0cb51cb822e13928d2c11d2281466e2a69372a2bb108c2f151418842139289bc7f50a9a42ac9b941e98b7244140f4831ea2630e24132510783720912882c6c70da216e2864c27b0f821fa285ec3b707dd42461e793168f231bfc3c85089873e4222826c5cd24513e0e0088f8298431aa46104ed1879e4a2a67fc5bf188511c62e5847099e70ecc99e4ce1810e4d7266fc19d2715)) (q (ReplayFast.packedGroup 6 0x37ec386538d817e4e32a08c5db0c8507860f0828ca8171adc395469b85721a9c34d81e88d7b1c1c35e53b98976155c21084dea73316a432153958aae413a99ec389045202d488cc049277142f61dc86a32231216e2ab885a84830d5c1204f838d461d1462d4b938abe0edc5c94acd8f2e4dca3eec4c30a7d09061828241272912661cd83ea848309043a987dc84830c1424c82b304820a8499e483598d60edc0bd855f243a20d47c190bc848309041db830516162b34153863309320acc95d8ec4893312643a687dca17b4e6485e54018c66193467e53f58ada1adc5e684b9025a208208ec6a90ab6047224cc7dd04820edc182875914d229ec56193f507a2308456283a9043e0a6455b86330c9a152424c886d0e214fd654c8ac507521bf410f82990c9a0c34a0847dd860a1f749cad39505664cf2986c3d926194f5e17b85df05f51c4e1d482471bf61c4a9cad39528262c023eec2410fba4aae3518c5aa46b03bc9a247dd84820edc9eb87dca1430be41ca81b9043a090a3eecac3060a09041db8a690fba0ea453d8299043e2b14319864d255612643db886d246a42843884499a7d61bf482287c1061a1c9413b8a990d621262955c64d043e0ea437e838107a20be454c81b9061a1edc8e1411d823a413a3eec241076e4f5c3ee50a1813615249558ab68fbb0c145348a7b15862b1414c83a90c66193485087dc960b026c86647dd8d021c4c2a486a9156d1efe109821b00da43c215ac0430241090650793f7077250041828179282a2c14a0993f9074e028c10f824127ea0ad42ae871f0c56091c3df87bd0ede4dcc289940b078e1f72a09c29d05322ba2582d41527ee0c14580839d272a504c2ae8745160a2c343f593a4a82b4fdc3a99412960b0c1456683a70f2e433c5825413a7ee0ee4a0093bc900320041235403a8061c42a08c633281f2134337430d879e1f0418653a587920faa120c3a70f2a1edc0c293a504814fd61d382f905f606e407793f4a81b087c12053f5a7ea06129d2c0ef2749502e15a82b90fb60f2c59754098ee60faaa03c77320b94d061e79340a80b155c24e54038a1a1ca2a00c6a327ed4ffe1e583cf16714ff63158402a7f721b482293c8a7f30c1453453f7860a4ec29fac80104814ebe9d78adea7634ec456153eb879e2b12182c30527d642329f9d08707d14fc605d80dca7db152c9f653b5873a4ed2943c56f250d4fbe2a5839d27db03dc0c353eb8d460c129f4c13925c54f9e0e98aa4a7bf03dc83c53c78b5a16cc32b4bdd802e00a409044a78c0a1962182cbdd060a0f4c9ef4305894e2f7418283d515490c162538305278e2d325bfc3ab10dd0c161a98ac305620c145bf42bd89821b1434d82bca7c30ae418e4bdd894e2f749f053e590da4df68228bcc970b3a946e182751d8d0c160e083b507560c1465e82f70d0203bc82e90ab10dd0c162a683ab07122e14840862b26f909ce1828272a7c3129c9f083b507f22a928fcc04101212f761a98aa49757156c8fc4b7d97ba2df40648baaa7c71d341fe521f9df23bec3318ef685cb0b941ca427387960c24139921ea7c30ac49efc4a715494f767de8e9102b635829edc2b90d9a0c7a9e3cb010c9a1d649e353cd8c1e4f329ecc61f042d47061d591c0a7af0f541fe53d5856210029e9cf8b1f0e198c7c453d1889a18529e7c06d0c11129e1ef84a6a79b18ac33944a7a066129a831d3a120c541de0959076a557156c95553c587d61fa495cd0452515129e15484a6a2630ae40e687e30e0a44c252ac3c5065e0fa2253c4a7257229545aac39d207126ae07793c4894f3b041558357076a074c5aa8703038226ac15c86cd07b2073465e82f706420c7c354869b01ca01dc0908145002e15d42538742935707ac0e989ab0fd62b0c1cf91c1141d2d565aa8a57161a0e7c8e087eb1d5128e615d80e505ed26ae1f683eb073a26ac1978a38a7870e7c38741d3a786074a9e5ca69177a2ada0e9c2a903a640e41ce8a0ea79315b476853c78cba3c2a9e2c09b030944c615c87e307ae1c1c0f451078d52045c17e4af5855240e2577c3b522620bda0e9c1d3278e4d249df8af505460e6c1dc86a306b2295c05191070fd64f1459c82b905f60be457781b90f361ef4120836d20e94f161ac86a3277e2bd452b91070fd60e6c9e2510781460a8c1cd83b90f2e433c2ae8aef220d4f1e9e081d2a78b0f1483a53c3821e4d140e953c18d4642329dfc6a307721d149dec55d0e35074e0e98ac2a777028c6bc53b9838e0bda577c0ef022e061c0c2854b01462bba582c3b9159a028c5de8185160a03bc35691078e3e0bf43159106a76f044c17b53b58a960622945c56f25154ece35886f483a748740e993b194d244dc50753afa26e28e29d6c22907294eae09d843f0a0d4ea6292853509494e960dc82fca73f06dc466539b987e31043f141d38552074a9bec09b0e224dd68558b7283a7074c9ba90831d7d4dd615581d2a65b195432993a4a593148c96451c1a0921e5c437905d01de47020e9c1d3258f0aa495cc39f2071074e0e98ac4a55f1c1c1138394839b0ed40e686a705f10c361868276a46b212c53451c38c66087c12151af8166063a0e9c709058e1c840e991aea3831a0424a51af81864cbc25a8dcaa34b4cb40cb517394d2466c507515d897645da889c09b222541ae2a687109e07) (q (ReplayFast.packedGroup 6 0x50be21084b486270cb4189542b944a0124a05c3af05624a629ffc27b0f921f0c28d8760a7f318ac13053f381620972512ca25158949fe15b927e944b28940e38a0f15160e8c55293b120714f16160831ea7630aa455242df856e0b7a993c2ab03ba0f5c85952d188c602428eec6f923ba1bea77ac4b51de946e68dc821085871c141618394a51b16bc2da8656a16f1a2c2a480f9216d2896512914d009149fe19682dca29b0f4c1d782ab2299289650781c7151601245128a7b16164fac552829d07460ef41f587eb0c821e5c6e48933156d2c2e1588af786ba4b4256fc56d281528965628adf03d6071c9468a2515ee2c2c1ce854d275e275c1b0839d07be2c2c0e38af70eb24ec493f8ed8a51b071c5458adf03d60e6414e93c495bf2b140e38a8b009229ec9938aa5141e0ac41d783a302f24fac37f8ac31532153415b928d16e6026c9f9887f20922b7c3b053f3a7d64a2a993caa506960ebc1589326a7c71a84846533b90de4174077933aa7970e6481c50ab926642ac65153b1879241d29d7c33127e6335295cc1c30116086a946d2b90f29499e4ce9266a4ff26743f552158ea650aa834c55924fd3c36325864f16192d362d0865894af04b407d49fb857e0c82024ca69285e27ec52182a3038e28bc1d0804927621d1452b8a4293f70124a1793b1169a1d1455280a3074e0a8c9cb83eb0fd61e5c0c280ef26e614343f49045038e27ec1b092ab20d23ae25a6d42f00922d34786874527613c36051834b16723c3490a941f01460e9c56283c907d61fa43f590450f2e4dcc0c293cb0a1a03bc16c91ef20d23b2290ac3a701460d2ca0f8b391e1a0fb475c87e90fd641143cb9373030a14340779069958a4f2c97091ef0d6205dc10686f69e1b3c3419889c09e1b071c834928c969b50bc55240498092283a594c34b063d0126024942f169a507c552939715322ce419593ff16512d369d88049285e028c1d38aa5272e2a6459c832b178a1fac3cb818501de4ebc594836128692ce60e38a8a9653028c1d3832b242a2f124fdd3f901460e9c0e38b3916522d344fd83c527c63c329fcc1c7154a2a2c05183a7274a48563f58797030a41a607a89c09e1b03d45e29087030937f62ae9214809350bc024941f1d9919b61099069043101260e380491515037635086f4809303749d882950aba0f5c0ee80a3074e071c1a58d871db2012416c82d51e1a3a8c34f94308093361c0c28e2f0f3601244288dfd016a0084114812705261a849fc86450e2e183c315866ca86b4fe41068176a86740e458d542fa7621d4ca17543180960742a17c0dd26264ec206ec0dd14d1485631d869f0e2d100e2ae84030e3618d431d9214a85b0f44a15c34307f5037615380dd141d50a62fe85b881bb4cbc051873701b94ffe1b08eb8a7f31a8437d53f78d421c5a1bac7cd06e92bee9ff8afb079a2c329f3c61f04314eb61ec86cd0e9a1cfa99dc681209d4aae545832b15314a366bd8e2323d301248f4499d87562672940c2bf17d5295e81c8a56a2e70f145e250a9879619342b69158a0d301149b04fc3879a1f4631982a725dd03ee1e686b70fa22f32078c0f101f61d923f2c7e510f21c3259ac1e7051109fe13f91f284fb19347e1427984fa0db413c4adf843a4a34388499d8f2e412443782d920b91a963528699254d25ee16d905c92670e8c2a580fd030d1cbe1e283e88d230eac2a6879720921a4236bc043023d1a465b990a90e210c163cb818684830f4c15683fa83a71a942dc41c78d220d041828adf0772071c2b082410d220f5c15c870102f61af484a81dd166a0c7c95586a305f2507c0e486d70d8e1b44882893312f63b7c4ce41c78d220d04120869107ae0ae456f83b903a62fac0ee831f0d460bec17c81b10392071c75a855920d218d48b946d78e5e41f436b5173a20a428620a840f09bd2e0e1dc928083a70c141208adf0e020ee434882b907ae45cc84c8beb2142074c09c813512f625dc99d802b17064eb28b9d11922e54cee57480a314851a4654c933b06ae1a449f18ed2a6774cec55253e3865e270299dcadf04820f4c34ac3b906a64cea348d3e327cd165e34a85970d214f8e56f8241276f0f4c67953afa796283a99ec3c925654bb61cd8242a54f194c9534247a19e091a6fcc00f0241369e6fc8da70192355a2ffc28f0bfe0a2a961c025002e02d28b9d33d016a05fc1ca50a1838e4eda834c3b90d5a156438f40dda0d20372781c557094a14d42734b2f8c564bba56fcac315be0cf41208adf07ae2cbc0ee93da965f2b1456f824107ae3c0c1828aa5073e1d646208c3f283e0ae459793a514d20edc3f586330d7a433c78481cf21412cbe5348aa522e60ea45974f0395be090459ac2af20792b7e1ab8ade8f271e4c0b34b2fa10e4e9256fc30525da507c9618adf165e0ea49cb8633275e0fac63587eb1e062cd2961c30525da507c9f193f907524fdc6358aa513822adc9cb832f0c66152496153e3a7ce4bb612092ed07b60eb49f152ed860a4fdc6358a9914d22b1455b83cd075218cc2a492eca84f21b482e5425879a4bbaa11c22901520262a10c2370e194a8e34092a28ba317542e882fca83f0aa41538ae8a83b04b455e50698efe1e044049068a83712eca0cc42121c9073e2eb8642823304640e782fca82f0774109541587520a9c319884b2827) (ReplayFast.packedGroup 6 0x34440478c4d1bb9351625a8f7c9a23012413b8f831a89250e13b804905020a144a18d1122a60d848618f849ab30d2c0ee91f3174134c60388144928709dc59c804905020a1436186c91a22454c48489431f0a0d849ce808f2056086c90e81110bbe1aba4a1c3db271a1c0c30f861d096a4a9c90685ff051607f44a14d1185023b3266cc5db03a12ce614080c3265e379a3a0c6190df10a161d89298850309dc57d8d1119b20f6c59c915306c20a0439e8283050a2a643a0861f041a12d469880cf1ab11d061b086f8850324248a9836104ee0aac02486c31bba446c90e82810e82032c5348aa515864aac3198fb31b3a125c7e04741809209dc155855f06c20f6c70887411c024e740478e589c0312d4701474186c2380c25a8e0127390a062af82ab07b6465c14092730a5e1d026eec6c907b61c0c6ee5273a0ca0d840869273273a023c9f95273821a41941b084b524a2085c04391430df606448c3849ea4a3014c0e885db093937a6319866e9a6312d46984b3999b209dc1ed829115f6344454c8de906c22a9459c832b1f79446e30f84b52011396614182170bbe06c49534e018e82385c29686631c264d8c24793549bd3051c13e8e589bbb05ec1df90950805351662d86a1077e30f401484029a6338046f483091bb9344613b83d90d9a44541a58cd905062ca40db82c10df218749964cd995f60124597d03305652bee024827707624bda13ed41d13810126024827d289d250e88d8d1101b235123ddc8cb033e25da13ec04904fa09dc1ea83af281e0ff239bcd791a6203246e14719a0fa4af429f4327836e009c00e8145064d0b16162839486eb18f434f871884fb0dd413e827707aa0124679859484fb09f41bad44f009109f613e827707aa4bac5458ac314d2012413e8a0f06b610041578a7b043e336431982950dfa09dc2a680a30e6e1c4c1ba868115321b3437a43758796494213ec595009109de562827d125e09f41ba93030c561eec1e48277283e4bba395c3a30e5525061b081748f7709dc552437584ee513c1ba472b8a9649ca13bcb2f04ee146e1af93d484ef09f459793b7165e0d7c1ba827d07662cbc695943d26924c0c31590bb01362bec200829515324d1408080ef2712316c9b086810a3629a413b895512a650ea28dc27d287a316c597934921764d14080938926c2250c4a0943a84ef0e8415b86ff0c9a087c98392510f6e1eec28d90450f821f34395827706120b82a1ec37504fa2cbc9db8cd9076629a49fe8d2b15320f3437f8a7b0c9a0a849288a8b0d464ef2928c21f056e0e8492f80cb24a133660bc8a0e965f09f41ba835d076610041fe83d107a629ec2ca8a9918b64c0c66c934521761a043158a6901de026c59786a315152cbe15b83a1260e1eec4e087cd287909f6561827d06ea2cbc819944e969b175c3574b2f84fa507c55283c9169a29a2086c55f021a2cba940c1352501513e552819f141d1fce3f98bcca857433c4254b4d8c664bba13ecb4d06ea09f4819940f86be16525a6d3d504fb503c1af8ac314d209f41d48401052a0abc5a6427da81e0f449758a8b0c66100414a82af14f60f3c13e91c3109e50aaa26c21f2151503e1ba8a691586503c1a38a9914d23f0c561540f875216541d883fd08020f441e98295169b2a645a68a7a848f091c4274b4d8c9a1bfc319821f061a503a13ec27d169a3f028d7c3bb235d2b7e1e68adea89703dc71747e5874208d416b82c90fc951263698144a42b0ecc1e89214a88f0ecc834543386f2453a1bac37515892cbe057819086eb0dd40248b2f28652b5e1cc839b15ad2cbe1e482a9165e4c0aa19c37507be071c1549447164e0e7ca19544786ea511615493caa887095c15954418fd2411499e543f873e1c42a1cc6c509821402894c60722512c3607c90788ec3087c1d0876086eb2c341ba8aa4a2b70d2c5f543758092456c62d83bf26220d748349439287e0dd2a1dc3bf015250eaa1fd34502024e2485d81c72606096c1df80a9120a2424a1dc4030056306630c808703ca085a1bacac514f62ce4a1d86ff15f60d743408a69156e270454c83a1043e03e419682e118320dd2a1ec32d05c150ee15b8a98a8730efc94954378aee14faa18c65d0c194fce9b08216987b4d149c48124961b2a948ad8ac300920ec4988804914d20a9c319943115f62a6461e92ef161930f659c82b714d21bf415383a90c66087c61e93f2a8634c1402442cfa19e1d841678242a857193433751c38c660ea482491c30a2a1c425a6d0b90c422d329f9cb0524a1470e10f83a90dfa433c3b082c9238524be1de892e843b0cc49c58cd4809350ac10e804905562a941548ec08387070c9f95261877a49829c6c023003a4e32a17c3bd07293e1625a8f8492f7473429a8c0c843b08745074097812e303210ec1c7151650ac024821d12f650c40f583bd072e0aa41b083eb0fd62b0c8248797072e26744378eb904a23a5a4bdc3bd072e2a940f58ac30a9a4ebc4e0486f92f621ba606c557094a50bc251421da86208746064a2585520fb239cc0f5023e388205ec023003a02f210ec049144a08743a2892e843b087450742d18d96463210ecac3038e2a2c1d586fd02f2012414a943103d60fac3f487eb0f2e41244ce8b7310de41ac82e809b0c560b443ed821d04ca07fc39c54358d9a1d0aa18d42b1549))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c05b842d0e062ccc2b78c2111061db42585201840232040f788431be23f3a8e9c16b01ca482288fc6010cc1435e38387050362103c2f085b89f9f08246714f4984d219826f8c7070e0a06c46f884111e9217842dc86030cd2199c67e848f19b53d2620887070e0a06c47a485b90bca180c900866719693d262ed85df1e9217b43348c689e9319a48fd8d009be336946628d4d195136d62f585ed18b936963348d9999ce123c66b4d8f98c632048588bce9b1b331c656845116e132de2e085bf196d362625992489ad317dc659883b00ad359e1d994689acb08ec88f4d53847636226a6c5c1089e45ba0c7c3b1031d09ee1e3829f07d60d9413d4d418c9a1e4269ec3a90c66514269dc3b90aa64bca62ac0f7033a2dfc8688b9a806f1b8c62a803717bf07f47b04037806e1134a4386e317be3f74a398d6097bf1b8c01b8d0318aa2f7c690c1f71ec1340ea488ff497bf1b8c36f9487006e3154a4890091a4248e469d8bdf1ad2353469e803f05ae490c3d38edb1a060ce269dd4931c1934867a48d531f9e07dc91c8f7101a237c262ac6e30dbe521c01b8c549a070f8c69d4c55889a3f74812900918aa52446b08ff5006a51cc8e792391d2231d6706830729263b9c1018f2e98ab08241068f2f1f2200fc92187a10cbe31548e78ff50bee329c65982690186383262ad2430f42197c748883d060e018c7fa81af247209b47064bdf841207c46a04037806e1b8c804446782b23c020fdc6e319e100de207844d0c3a17ec3718491006e48e46b28467070e0dfc38283910e0e2f7c0fd85b91a1206c40d9848f04ca315463a82931a0608fc13a891888cf1b8c677844d006e348401b844d0bf6119a6b2c4910dc636c2690c4fd0c3a1b7c2fd842b091a120c26b948a89fb13f494740378922521c36f86e3006e3484104820d091e35946da8da51b1a36646d98d8f05ae172c11d81bb0f42197c1508ca69acb348410686e31f2203647804d219a421b8c2488db10dc603547804d218dc6358268bd0d7233900de24881fd03e207dc7979025091e00dc6b081631e0100de01b80d79f22035c6d840379a9a345c6b280371dce0c0c0668d2123a619946b34e4b85aa0b5c725549381a23e42a48cd6108a23f72a47c83b107952360348090a917413c22154898da6050a89ac5f72269521e37386e31f79521616b823b0375520e7938fb72032520601f9242a8ff0b5c7ec4d39847e34e2a3ec79728f720bc81754798aa249d2293c5350a4e137aa3bc5712551162e296858a87f70eb4a0f83faa8eb155c26f4df9803637e2a39c45102b63fd48e78e90a8e30eb4a0f83fca8df153c26f852d0b1d51b62a1856520f251ae8ec857ca8d31d5438d54678a9e413a9aec3b503824d72412c54d0af6209482e4a57856e295aa32c2a509314a8615c833f2541518e15883af049d51861cf82a50c664b0424c545f8ea64cd2a1dc6a328755176325902f28b719bc4288832984b18ac6125459854a0f9aa2bc32b07cd511e3a99446a8ab0f6c39e54538bfa110a91fc635247d21ce651868b10e54f6e1d18186a73f0f3c5d6528b8ee20fb26c9c34127b535fe6c98d7ea5030e749cf4375877a0dd266fc349250130861e7928a88e30edc610403b807611c21c7c3a319bd0df61c7804d0c560df413147ad80ce1eb28ffc07123fd45661e69158a8a3151486f42c382fa0b0a861c8b7033a224a835c3c9078e0f1457e4ddfa0d6377c704826f1bc541ae861906b1e6546ce09e91b2a7c30ddc190539f874e4f82915ca91179a2aa2883c359220d410e081922a9b9715a42b28ac09ad701dc7424d19983a2dcc1c490429a1b01e422440198032003c05a47378e6e343468c80d71ad534d62b0934505ea50ea314cd351b9508b61168628a6cf1fac1f34d51a6ce35449cf8d5aa87b0e9c0c3543b87721c7aa0fc38106ee0be2a0ec5690792393aa07c5831bae0fb2a04c0e902414e960d893a4a7f3158438f53f787921e429f9c3ad22714f861d58aea857712fc15d53d5897e05320b3c08302cd4f1622a8fd0a7630e740c45367a6ce3f4c2288feaa74b06d412f539f889e35529b3c45308aa3f129aac39f27494cbe315804ca457130c915532d8be24422994c5d308554bde2a2854316854bae1e48fb2a57b0f441e990da8d3b0ee434e871e975b15a45d64733876e4e7c17d82f903621cca8ebc1b123ad4aae1aa811720554a660d89298a3fb0a8c14e891885770aec8fe522b857648aa69acebf01a234d2527c5450a8e150c527529983660842939cfe91ffe114c6ab520d9d2e08fc76a46d587b21b549e24d0d81a2033468651db8af227ba88dcf85223501ce038807327c123361db817b212a23341ca51978ee60fb288dca61053229ca861c27104da3d6a835c2751f153f063408fb3873e50249e14f8585460a7452d4ea99b2a08fc78a4e59878e3aa424c8a6a9c233d8c79e826f1f7138062bc91529bbb203c2c14d9d8aca13ba6a2c01926511a6600d800f024d074e34c81d28f734c1c3dc8ed09a2315649fb4b3987922b1257dc3ab0f2e41245b9906b01364fe24a1c13903ce0c8a379c5cf0bae1bca024c04915f64ec213ec27d15310a0605e936684ef01a48ed4049809209dc1408b3907b64e344a18c5b0d3e1a5c688932d0e793446024894318b609dc59c83db05024e3436486df1a8a) (ReplayFast.packedGroup 6 0x94e64c80450c1e08642ed85f118c6114c02e842d21ae1794016886124aa210c32f81d904d202ec3ba86010f6609541298ba30cc62e923d9d255108e3b6c02982c710811dd63068ba917b601c48f2403198c61de486b85e50eea00c45f3477588a61c0c43e87750b7a193c134865d0b7633f2042c45300ba10b486b85e50bc2183c02287050e0249243578475058e070417a84910f66318c042877982c22f9a042c0850eea1de41348edb1083478415947b3805e00c45c045db808a183c10c85bb082e17ec3318ce6888b192c581426b8e064f1a063c391070e1914137828b0c3e24fa016cc9904d6080c02280c70be200b46328bff00b617d48d1815b0f660c9457c8cad006a02142268d8d10a60b1c22285db26c2074467c85a124a62102222c00f009e2fa4222917c95f3080c632815b0bb6014c16388528bb7080c12982ab173e03240618bd0805b09ac063802d0b76176c3318c688bb716ec2f8805b23461ecc19286631802056c42982c70bb6142c65845db8b76014c1298ba301aa30ca016c0c704d617c42f485bb005a31a45f88c6d0b7a2be430a8843224201942ed4af988a6176e3bb8c5c805b16ec2f4805b2276197c421802d180630048c984530eee2fda2ddc7070e02176a016c05b2276197c42187b3064a17a40ad8853058e2be44308085000e464c2dd802d03a209541298ba295f3056c02d913b0f660c9428584530bf51dde38387030eed17ee6628ca919d2180c86b45f1808a2dba2edc25528210ba632b8b76818f09ac101804505d22dbc63180c70c0e33b2285c4552495031e20887070e0a06c486b85b90b76142c671805b018e2ff2285cce308aa32a2174c26b04060e341c3831d008a142c86b82d31a4e17ec2ed8b7116c60ba45b545db8bf617c42ed45fb8e0a1c0c5ff8c0717ee2fd46da86db09d610ec8c78d4c8be30c1c0ad85f1107a0c6c66345f18e0a1c0c3d887b30f1a0c948c5808509d600d436d8cb88bb731945f88c5d18b2056c2e0925a8a17318c2f280451a4e09ac101850b0c0233ec5bd8c07199e114c18d815b0f66197c1928843000e02148fd8ba90062342c129910317dd142e2f280451a4e09ac101838d070e0c74306850b060e2fdc60185db1086197c3278ca68a1717948d5865f10861ec476d85a1040601143838701198a176c28582690556190c2f885fb16e22ddc3318b748be3179402285f116e2464c5ba45f18b4217940ad87750be20cd22fdc04502b6114c19a8d8d058e014a2f8c2c7005a07422edcb5b17fe114c8fd8c090dba3012285c7030a162bf43258ce88a17193c674426b808a086430c81b1071a0e1c18e80450432175413587070e0a435c2dc841105a6187c29885370822142c1c68387063a1c0c4ae8983130e1adc6508c71060e301a169cb6f198a1144654426b8e0e1c1429887030bf61b6c9c785b8808b07bc1008205008a11347e782d304d649bc1c68387063a1c1429887030a6e140c36d86010bb509ae7e78045040217c413547a9a6de513a169c045089a0b4c8e785f188223f3c102820104121c1c38281b10dee177c2dc86030bb7320427fc66719d110f63338cda85a708040228fcf04d706bc6d28c80835f33142278ca880c3199c68440458412011403081af198d018602282092402197c1028c9b03de31941008c8300c22ffc890870300ce17dc653919d226a1424659826906062f64275919119ed06be10481ef040208140228c830822480432f8c9b18ca01845ff87070a760e4c2988529036206bc67b85f104de075c1358309225233ea135ccf71906176c3328cf4835f020457c40618e0e1c0c0319233060e14242f281af1e9233da022d2010cbe081410087070e063204022843d0bda2ff40319233231207642848c9f194209a488f404583de08046408df1108a1fe403085e50bda01146da406183de08041029201190237c44238edb0cbe1c143818061087a42c40ec91ab04d20c0c5ec826b0c0e13fc36d426ba242197c28491ab060631840ec826b04d242c429d870506fe14c41c385290e0614dc5dc87a90db618046668b5717ae2fb489a856b07f230d41f1815f177e0ce404782d322b22cf25dcc7070e0613ac21d8bb898c31c143818c9f0c021b6c27584ff087632525ecc303040a3264900865f0a12448489d8bdb1a0e2be4667926522692efe890913509d647fa21ec1ef18c501160f78411008a1c1c38285290a6e06c486b85b918b2177c0e48c6f18fe474c5f04061887a02045df80609773447c666406183de10f4100870707220e1c3818061216a0a2a030cc5d00c2030c5dc443d83de10f46318bbf80ce3312599cc2300ce303a21ec1ef040210f457c838707220a2c0614af9840a104410487070e0a06c430192fb0b7110f621e81ef040208149008c810cbe2be48588bdb06122efa57ccc6108c60dcc607443d871a0e1c0f78205063e08049008c810cbe1c1c1c88703087a0a2457c8d05216209bc5998bd89a0b1c1c3818bb904e22ccc6364af983ae2be42318c60887b07bc900865f087a075c631443d83de080464087070e0609a421e8c7104de341c599c6030cc110f60f78c6303de08041029201190209bc134838d070e0c7c035885d1666023c20887070e0a1c0c0d880c11a8a13ac21e86bf0b72198433a85df1a092cce0f78201040a3204137838d070e)) (q (ReplayFast.packedGroup 6 0x171421e820903fa083c37486e3035a17dc2078cb30f5e44040dd94831fa906ee35582e90b8a10f410481fd041e1ba437181ad0bee32cc3d79101081e12a424985c7047606ec202947f1f39124e35582e90b8a10f410481fd041e16b437486e3035a17dc65987b1105216cc78d8f2b1e5a0c2479486750d761c8432b4405847635a20d6c405081e3d0479e8f111eb23d747af81ad0b9a00fc6b282d70cea17cc3d087a70eb62164316868e887b0b9c207841118a21aac2268493089e37bc2d985ad081e10f432b84a91fad124e17386ab1c0a124c254900e8927103c2088c51089a16cc2d68657087b12d42a885ba85d3125c21e84930c561d8c2e2844d003e104c20a80250ef214fc3ba82e9278e403c6d7820d1f16033405f8e088eeb10f43ba47798b661694380837f0722001c6718643041a09723bac6ab0b8a007c01280bf0ef21ecc10687748f67365476080cb1bc51de6012801f017e1de46c080d31ad91de6012801f017e1aac25480d91b9910f631587630d561134208840f089e06bc20784b5087a3f723bac4a91c091d8e2e28411081e3144106804c85cf007c17346ab88223fa42268411198a330c7fa843d0969192611c8dac8c473f442278ffe8bf7476426645c98066490a2e2c44d0b92171425a45f1834202e22f5c3091a2d1716207841105a617142e4843d1a05175676e8ee108a234da2e4cd570822103c7e884511fd11716208840f21ed10f620984150b0e162429f40b9881e3b7405c843d0b8a113c77b45c588223b8221ec4111dc210f478044a79076490a21ec4a708a200dc37486ef1a6e3bf477f8ed30be608240fe8e9d1d5e00fc033830924c6490a21cc0f71c4907c615c83b5259d03c6428866a817302e407881f1131a42ac2ea41f1887a23da078c40f082a43942df85ea8173153481784a7080a103c416882f10121e5c82485c516fe2dcc82e8b8901de026c0f886810c561fdc3fe8f03111244dc316809d0ace24b405c868526ba254205cc5c90ec61d6c0788649017210e425845eb8aae42822efc411081e187c0478472887b12cc21e45db87920fa221ec551087917560e389548b8b1e5c8248b7f099241722dfc68101de29322ddc7030ae641f2253c40f1db910f6209840f0d56127c315809b08774dd45c4441d9f1e13b4734428f8c42188c147441b8836107469b80d11b99107606d80d31a35106e6f18d47019e3b02192c6ad25410bb61d486330a8a1c420f8c5c503e10bae2e38d6485d315cc25a426b807e1072129c5531acd081e22f918483ff0d0488841fb8e0e17e401841f18072106a042d0d30af9018638387030506129a02ecc3509522eca022c453198900c63818656800f0114018800703e22dc40f68b670e0e1c0c33391e716ed00c600381ed1902036c616400798c617c40038031010a197c421805d08a60184018916f018f16fc67540618dd633c202ec0850cbe210c3d787f90062001c0ff805d00c2031c86b405d80ba01860308c81196e495422a86670bf50186382870105da177c35784c70dd632ec2e084552341017602e8c810dd6018202ec48f00ba07ec22d8c7883f7017422d8669199501761c8837f0a5214dc924849109c6098c02e40c798fa32fc301843c810b016c018800703fe021422a8453018d0186030877719a1031e64085090bf5021600381ff0062021406382a10595031e2f6805b18ee00d42e080c7191e18542e0884510921fe419291a118fe142c2638be5029e013c175812501ca2fcc0ab8c16818f1704382870105da177c35784c7083a42fc92a4085800e07fc640805b0a12021466d8031059609a48b3408580b6142486b8031000e081c042860119d10216334805b0a12435c06386030109031e2478cfc810b435c16582690e0650c202ec2eb00a500c6003820719c5001e018800719c500c630c81b10baa00b410180310e0e1c1486b85b9198a14c41c38703071a14dc654845103f60c7c02e861f130e257435b8501130501766388c9107220e1c30f826b0516341c137893e8063001c02281b116e2080c2ea861921ae2dac01687070e0a16e45b38b630e0e1c0c01880c705d100c620b82d2805b1c1c38284112851001e2f88031008a183c10c8c99005a02142298007006a17041298d4c800f114c2f58c590bb632e42dd845300ba17ac38188431092197c890832503b246ac21d8269060613ac8c88cb509522f0c03891691722307c0b180068bb7468c89785da810b00c40428ca88bb717b42ddd1930b7632c2042cc99005a170422a85db010a1fe4422861524aa36d40408c70810b11542e08085064a212492a8c62810b326404284550eea1de46378c7f17c11de602d87790a151dd62e084552342131c0168c990bb606c402780e518c6016c285814f02c604940e48c230e0e14ec1c985310a5210448948cec8bb711542e085e90c2a210c32f91a318c5021622a85c1006a02142f4861504a721143fc841a810b177c22a85c10e0e14ec38283930a6214a438081b1198a10442dc91290bca185442288490ff20c948d08085098e0bd4357408598e22fbc02d81610a1500c664c80450c1e08642ed85f1010a00b401880e518c6094c3ba85bd0b7e16ec6804775805e114c43e814f0f5a03240388bce810b00c426e808484a732642f8877504a6058c61647758b7a16fc5d3849b1a01) (ReplayFast.packedGroup 6 0x104034816d01210196890865f052a01946318d8f17fa05b48ff42cb852a2bf20f9c1f916de43cc022c04506e630b2062cc8119e2335c5b38b5707ee07cc06282cb04162dba165c45308aa3314654877719d2198c2478ce6818b17b430a88451086440432f80c506e6082c5af40c580660b2c0628b8784d23b8a0f9c1f318c52d9e0038c4896af1bac0634b358ec21faa57ec007042917a692a86150bd231c24c2c00715fa26146274afd847608e45d14acd800e0e441bf825d09362bf220fc4c7083d261e3778cf0930b08f45c349838c9e192c58444458c9e1112135c03f0ff24404135868b037d14f629e90f8927f01dc190493b808601ac0b5809086fb005c131825f0126415a039c01707ae088c15c87e31bd605fc1be9119005601cc59a4929925229a249bc9371ca634cc0a98e22926f386469181511a5124b600991808dab005c36a92a6925327fc0d18a60922f27fc0ce89b08eeb13b4770475b8d464d9200bc75b002d16163078584802f005c3ba4673855219ca00bcb57002d1056154940e802f005c44b8415122d247e5dd8791105e41243328710921f0a8c24c89099bba1fc244bc3c90ad2225c2c148f18a8e2eec6eb886091bf0f242b488db873a151c469c2a91c9d22ee1cc833107d122de2b486231da122be2b9873a802f005c4784897a59a20b2446c64b0f2121861ce85da8caf192c81045f18756062a249c753253902e615083cf253d005e00b849312122d9c2f880b90ea6195a2f8c8df002e124c4848b67082a124c48488b7122e151c2074017a066005a014c3d1005116b619d910e882315a4768440f879e35021b1c3d3055a42ca127c3af213102e693e80178172005c45b40b9892624241278017081e151c2d6882f0f2e20b482290c301724dcc20a893b071e247c2a38411125a4acc43083630bbf03bc0c345ad8926242412780172186160a207c89726f6223205cc017049e124c484840f0b5a02e445d85b38ace34f22d6c8d326f624da207c1a70be2103a2d2c363256510469f68363074e4acc49d40c1874e4fb202ec753171500a619d923c803f0abc5ad4017803e093c02e855f076200a400b83ef024a00961a982af27e5007e249824f004a007c06089090b5a10445ab85a480bb156c0bd805d20fa511c2d984931212158c46d8d3d121d16ce127849316ae24222d2cefb09533b842548dcc89432b34417424f8bbe093c24984b4893b0f5439e4413a5360bb2127c75b092624245ab824e881f234c0ce88ae849f017412789830941093e2d985a50826103c291849d0c8612843a9895c835b0ec4127405d835a1c043818493121201744948985130e0dcc173c5691a79017649f8c4d082216b417384931212023c5ab805d18452e7e1e7865101764a1a49fc61f035a0dfc1c387010e0624a44c28987092624242b4835d0c664244999893e95fb0e4457e45f18be222325c8c80f1b9d2e061a2875c91ef0eb447b4b77879a1e425bac19d0fee0e3a5b8c3c707d52cf6a2d858295fb001c12f465795fa22da2d6c5b30b5a2cf432b4b6b8ea64a4a250c5b30b4a104c20792c3093e12842ae864296cf068445b4b5b87620fe259ec493082a242247ec1611c35224e1a59356882b1d6c5ab84151e021d1448785671a7a40cc46d44158eb6224c45b80b9167a243c20a8bdd289623f25abc1a711252be61ea8af8967b1d1457ec0b9121d2be63a6931889cf1d1449744158052005c20784150ab21a84273498d9bae0fa23c0c54703421e024c1c17b0abe41f24aed303077e4b524aac6a3106f1d4c62d481b8d52472a273c837023e139a267c9331036133a10ec19b043925461df819691ef0cec909483b875a20ea444c3b905f521f615c83d91761218620784150d5a15642734853873e4b12424c3a5210a328a423c4ed1d192106843818690770ae419d82fa8ffb0f4418e449586ae12523fbd0d10b051ece76982d71d391de6417904919451dd624989088ec70f646c9475b835a177c47b46ab8ad24b82347c1a10af9188e3af857a8bef14cc2c745f38be634540678d708be703540658d1e81b717cc06a80db1b2d17ce6a480d91a25171e06580cf1a25171668e80d51add16ee15690928927124c30f81ad11ee104420784b308dd142635786fa892706b447b441d883a3dca21ec5710a05101605d8de485d30d449f941bb8aaa163a0d6c6ab081e17140d6862303fa06ec7a08067041e3ebc1048f2305d2402420786e90dc63f647ed82d722760c2484d833285d3103c2e286ab035a188c0dd820f1f5e08347be83e31db906ee20786ab035a1714311820f1f5e082479181fd007e3d4c0339009006e1ba48038493200906b60d685c5087a082479786ab0a1206ec0d682e9081e3f7480e840505ce3832284c1ad0b8a2f7c21e41bb835a171421e820d1f2106b62e2843d041e07f4104820d0d56103c37486e3035a3dbc7b18f151e663e347c7803f00ce124a0d6c43d0dc61ba42e2820f03fa082410682e90d56103c0d685f700ce16ec28487af220206ec78f8f9d1fb2171ca4241bb8b8a10f410681fd041e1b8c35582e904121ba40d685f70376019c28487af2202103c2dd85f305ce376a2f9c23b00ad14262d985ad0a12076413485f32276196c70845f38b6616b432d901e8b773f54793901b1f6e406401f8493894e44ea0ddc6ab05d2))) (q (q (ReplayFast.packedGroup 6 0x41143f7858f11da244c9aa86ab132d2efe0c68d80966706cc00a801d036214a41bf8c0b181e30bc1f785c30bda05ac048844d03b64304599845f183d09b61a580a1002a06d400e81b70362008c6c28c371dae30e475080b50db2005c5df8ec904da0e540c68e2b05aa2474151894884db06cc75b83d7017a09b46ea4bbf802a008c0508d85016a30e436c8c3717ae0efc5df909497af008c00a834b003a02846c280b5002e30e436c8ed7056606c47508c39186e16d42d381b5036e0f5c1ca8643031a3c1c71582d517972474319895684db47f4136893c979343e42834bbb923a225407a88b88db305ec5dd40a197ae23745f080a117ae235c0518299017a1b641a180bb17951b661ec809b0366007401381b7063e0c746e286d9019205146998bc911652f865eb8bdf91ae237466e891297af0f5c9c688d70146028404d85b50b4e06c45ef80c9116642ec321920d04162f5a5efc8d717be028c04d85b50b4e190c85d88b297bf00740d88023017e36fc11f8dd08143028446b4bdda8920c7a5edc08f27b12f66194801d004e06dc30f86d318ae0acc0a28bea97a318cc4564bcf979e3a7c11c8ec4979f08fc11e8e94814302841948bcf17a12f5e69c8d2e97a3028c5e885b50b4e06d40db8bd7072a2f6432181b11df208fc74e4bd987720efc1d988bf176a0cc44624bd78b6a169c0d887011816190c11f8c3297a305ec4594bcf813606cc00a801d03620f441eb80bd0566084462b8d7f08da02425e5c2b31b85028605180a111652efe1eb82b281432efc04d8329029e028400e81b100460c0c7738bc91a5e032405f8dbe979306cc0db855f237a453c0b58bc386ee0c725dfc09b2656169c2db90bb26b61abc2da81b11d4208fc3218f0697770f441d890949773026c8668bb59116028c44a4313856e0c4a5d9c6ad24591e1e06f87870b012ec615c833f05f52ea693b86ae974f19049204ba58ad610bc258422b845648fa5d1c65528a92e6614b9126972b1d2c2674b8d8aca21ca00fc35d003d2e2e010801b002d2006051880127012dee1cf92c107d52de62b9874f07aa1cfa5b4c39d108221825b3c79720924cea5b1c0ef0f2e2dfa5b0c4e31916137a5afc3c903360e642a693ae96af18aca2f427784ee36f2588c79720922dfc839870e95fb0f245d644cf8aaa4bd212cc54b01fa133a126c24d04b20e5242ed2430cea1e8442e86be959b15cc32e4ac986160c1c79b450b9cd60c2472f405b8b82016c92b850a83d316a41a082b90b5616840f4498785464e2c9b94985877a49841ba90d50c6e0c824a3c6cd1795246e07a83312716061203ac07521f51886310860306412336366911690e7150c2bf4439833a10e241ac57123e11cce8379270802f005c399469d802e1a723bbc0171199074e00b81d28807005c201469b802e1a6a352c017254d185600b86a48bd3005c41a45b9802e44c229ec017123513fe00b8bb483d3005c0f44391802e44121c6c01721cd0e1e00b90e88667005c89f4321802e16e2015c01700550b4e2ba86cb0e750b2e1a0910e83f715142b490de835f12e4032c54910e50186157875880af0184032805703f632a487980071892170c662916f108a1fe4655406580ae07ec032806183f6015c6cc86630cd233a40308c8080cb43cc0d7405783f6183c032800700ae085a062c32b0e5d019e937850280af07ec0328cf100ce2d9c02b893b1932318c5f3910b05aa1e9c76d80c506121b7467640c599320cd419981a51859015e5b38707070e1c041c6831d1932318c5fe830706361ebc880910b17ce461c65480570462073c0628ce680cf001c0338c4884bf0c1c8bf406780ca07ec12f860f0a521c0c29b8c9918c60b2c2f686f7239e3314033904d1952011c88e816b09c62f9c2ec910b19ce1e8432f81d90cc609a432e8ce884bf01940fd825f00de183c8f586f684bf019464c8c2d0596318c6628bfd02b249620fdcce303f6083412f42cb89fe326212fcce319e207ec032825f03ee0b2c3748b7885972d8c0038b6116d21c1c382837f070e0e3434082d705f207cc3718b7a83e7005c3588309063e251c0f9425f800e312467181fb19e201940fb825f05961b8c67686e319d60e341c3831f000e0dfc17c8c9918c60b5c1848b108597338c3748cf084bf097c1698cd7092214ec29885290a6e30b406a8b9884bf338c30e87050bfa1c1c29e41fb99c607ec38280650e0e005c94c81f283f7338c0328cf1000e0dfc1c681fb0dd20be20fdccf100ca338c0fd86e300d617a412f8c81185a0f8c64c425f870e0dfc1fc8703163e14c41c685370f56140458c8ced0d6e2c3c0fe8b2883f71c0467880650bd20e1c1bf83f90a6214a4381838d0a6e1b8c19085050eb216341658c8103f62c7c5878b190d6e33b20fdc0070e0e0e441bf870103f6097c2e7849704ba190a12fc007072214ec1bf83870a52097c252829f0bfe0a8c56442cb89222b3424782cb15a20aa464045e98dd2001c64c8c4909ff0b5c67543f78b9e190a165c007130a31145c6823f191107ce30c91c4818f523c92140c58c662a6a032c065130e338a032c0c500ca1ddc27f406980de0d848fc4065818a01943348d99035d019606281f3130e33c437586e5018e33b416585370a62140400385e9108a210c880865f00ca311c62e924d216246245ca8bc917ee) (ReplayFast.packedGroup 6 0x226444a821f17a22ee438946d98eae005400e835d273a02420aec4490b8e0c9c0a485a70b6e12a43578015004e04943ab835d08021bec106814b8296353c0af8d248297052c0ae8e348bab0d1c0a145c58b8a055c0ae8e1a8b8b34940a88d2c89530c9c3ab85c70b5e16dc2a792d7260212a41ae90c50ffa1b6a254c5c7004e0c9c3ab92770a5a164c2a7814908920054254811f09c212442478015003a024400e8023017e0d745af82b117ba1712254c5c7002a00740488149064e0dcc3ab92d70b5e43842c992690922340a1f9c16302ae39ba0a4c3270b8e05241a387fc8293232400a8023064e05241d880b5004e171c08f801d0362050c25483f322e2226c5da8d771ae60b546bd44a9a2ae0c9a0a4c3270eae171c00a801d004e4a4c0a4811f02860d748b886d882930c9c3ab85932526171c2d78015003a009c011855524d2133c93a8491029209b405f90e1251a024425485d51cae47dc45148c9864e1d5c1d781b50362164c15893a5092e0972458c0f511911ece00e802702890c9e47684490b8e16443a59145116216bc00a801d004e2f9c193855122f212cc87c8be9024a1ecc1f79033072e028415483eb1322255a193c32711c522c644d889f288a22c22c8c1b3036a0074011895b0b2215cc05f928d11e640c4731837705262f7a479c98f12b616442b985310a5a155493a85c70892164c946801d0b5e438401180bf02f606cc00a81b5036e40cc1368491012243944b2818d01420e541ee828d052a23b400a801d012216bc8708ad911e6340c19388a2931f256c2c88573251a00742aa8023017e171c0d98015036a009c09283ef06ee0eec14982b30b26007401180bf002a12cc048841a92cb340c1b945918aaa49d40bd85c7002a009c2db92710b22049443884c507de0dfc243853e92b7171c224914725be256c44d88ad113e22c41d28af492b74b7c2e391470b261ecc938928d003a153c0138015023e14b427092d7028a1ccc8b886ed091e2592479c9492072256a3d9c0270b8e005408f84490f6623cc4b7898f129923ce07b8e248f67171c3d988a48e7716d42d7873f11e61cea5f5cba911d9255e4ab93cb133d171e2e3836103622fb41cf8bf1033e238c5fa87eb17d62f9c83a4bf58f2e41244ce886f1d2d2fc65f8903311652fc62e3844917e12fce32686331f252fc6485855126022fc25e9c1b3036202847668eb91d4a3a5437486e31d922f4c7654bf191ae4d444894ba9833e22ca2e3c8ed06c211242d385b70eae4b6c28d82af0b8e083437d8ba90ae62f7a5eec90b0c66235a467c8cf0c6622e22e3c3610eae146c0d9801d004e06dc8eb817502ee187c5ee9275029a02841e88373006e0c7a2e2c5c70b892fbe319864d20512f7600a802717b92fb6224890a97bb153c2aa812693231fa43f59045209226446518bdc9323257c98f899097d71d2c7804bdda67a256a44ec54f26011ff60d9801d004e06dc1e88bdd0ff91b6636c889c96bf06cc00a801d036246e462b47fd836606dc3fe498f931e23245af899097d315c400e80272552522441a432791fe2f9c1cc833107d21fa4822814f0366244c52b856d2792239c97088dd0d620f5c19343138d6e0c4a5f3c3c912252f861a593a691e70f6c32d477399461dcc45d47b38892226c45690ab111503de07b80f9117d11263a8855308920efc98192bf0b2511264598027002a112408f88e30aa64c04447891301ea4a343258e448cc30054011892f016904c60988f2088930d843a888e30892164c3308d110d42123ca3746619166005401388f9024e1eca224c32911c61d440d98015004e22cc5f38be906ee41a447c812701fa2f84476832b11ce0f5c5ec88ff11ba244c2da85af003a40ac47984490cc210bc3288e3c97c31d442a983d124ea2f825f4cbe907664cda5f4c8ed0656239c0cf81b70ea2154c38081b50b1e0284299942e97cf1d444a392b111ce0cac4764be18b5e005400e80270b6e053436d817101ba049a5ecc13d09d12f5e3a892a4977f1a84827423984722eea36cc5c911c622cc4478199111e03d401380150b92047c36c8e2296670e8c0cd93ae85a315d416847b381fa38da36cc5c911c60cb444745c9802a009c0db81b105f20bdc354812084db12cc2c940a18366005400e81b70362008c050834b04da1a042e487b3063e0c7436c82f9002e0bf41d680b502d635ec5ec80908db31b6447147b38db209b4340834b0362507c471477f82f61c041df90948db30d2c13681b10f651726136834b014206c40d98211042e06dc181861f0db20acc1eb8beb063e473c7698eaf1dc206c48ce87af22023a742e48d368db306cc00a81b700460f4418f86e325260ec43bf426d869606cc0d886d907a20f5c5df834b04da1b641e883d703662ccc19186df17ad2cce5f08015003a02440a7830301420d2c36c83770b5e06dc0d8816b027a0bdc2248b3317ca35ec6b98d7d1aee0b5468b4be5802a008c90c80b4966706cc0d88ea71d262ccc70f4be18db20f441eb834b0c3e2f5e1598c56977f0acc1084b3385aa238a36cc26d0142005401186d90eff02d46c046d983660d2c0db831d063e02842d38015036a00742db8023060605ec36686df0dba315c8eb829516661ddc1ca83bf0d5e156c5df81910db201f40d981b7063e1ac4776849101c213843bf87850a5a)) (q (ReplayFast.packedGroup 6 0xc9c013801d261a0534381846d076a067c23483df064e0ed41ac81b302ea05c417986fb041a3ae47288ea5060e08da236d0950a5617da1e0c3df064e0ddc1e08359033e09ba1e0c37707be0c9c3a58573002a009c0db81b10b920f0437082ff24e204821e0c74b0ae61cea12cc4b904b10d3e19e927883e706cc0da829503e64a34145431d8a9a4bac9aa86810fd62d8c17e42f78f3e21e43fa41298252244a135c54d28c20c741374129916609ac194890b033e0f241ef8327036606dc0d8826f06ee0ed417b868105fa03bc5bf87950f3e411443c8b89069e0c7c0948bcd11fd0d3e35887270ada23fa17bc3df064e09bc1da854d25d6417443b876f16e60a542da85a70362190c5e788d684df06dc0d882f90b7e0bda135c8b304d6067c137431d876a24e2137c3df064e0d640d8890b04de244a182c0ef060909ae1ef83270b5e06cc00e80270b6e06dc13586db068217241bb8145063909be1e4839d0a9a09ba135c8b316ca0f7c193826b11660e7447f8be712260fa43f49045179a239a137c8a525462da2135c1b306821ecc1914239a34e0fb210ac545205d04a609489208077036c2d381b3002a00740db81b1004600ec0a7836118ae4a6430f8469042a0b1c883842b0472005ca0f82fd02d60c7411b834f0dc63e4211bc015004602d446082372776248211cc1b303621ba436f8f391e323dac7cc8f710612173401f923a842b036c01d836118ae11a4193826b042a1ba411c426b8dc608e676681ab0091085606d832700760d8462b8469253206cc10a816b06460d3c4b181ab17a5085611c80db064e00ec1b08c5708d2187c9a282150eb223cc760826b04de0cac236426f8356254a135c5b50b4e190c0d88f671c623c4c7b282db179508e606d832708d21ea47604237833e230210ac26f0de903de37487a91d9900ee06d81b3002a007401381b1004609ac5af80b506ae047c19389ef046e03dc37286ef00760854048844d047238ac7138e1d1c5a35cc2e58c87248d08e61518bba846f009c00a811f03623a8c7668e2f0472361a01dc0db04d60c9c254803b1d9103de37486eb18ad00ee13580db064e12a40138015023e388407b84c71776304c0d88e95182a304460b88990b960b6c01d88bf0f4e21642cb86930e121c4c33b83c11d8a2f3c84a823716e60f0c3ce44a98952222c0d188aa84d709ac1ab8b5e84d706cc00a801d004e06c4464891d16be1a3445c8ecd1d4a3b2474a86e50dde172c76582151d8602442268cff108a210c135865f1d7646248cc8e510f5a3af242bc545234d1a3648c891d098e232406d846916be06cc00a801d03623b347648e950dca1bbc2e58ecb042a3b0c33a80910d1a113442b8bc0923b036c193888f0352241248cc8c901b60c9c0138c3d16be0ca41a5891d1232223a48ec027187a226449a894b129a247249ac935129b0a8c760494b92961a2c3b98ec9054622524a5c6fd0362257c495898b078a45cc15b82a321121fa46088e95046e1f6a3b9c77306d642da48cc1a912a6265c4c58963056e42da479c1b3036e0f6459448c996be1bac7c888b981b611a2458c545278522b614b83e4914b501c1f448a39ac23a440a98e4691370f14473489987320e6c48e47fd8ad21ca23b0c6ff043e1934186470b81460612224c80f205d03de07b8449114903de07b88b11299142e2b0895088db24842da85a70362190c0948f951e2e0b5c7b2446985520a9c491426f81b606c4a438037129625ac72582a91e3107ce0f98919054a24f20f9c29b053e248a06dc1b70362036c1bb826f06a60be482f81f2869f0d3c234850b1ccd11a61878ac91e610d3e7b48ac91cd509be1a7826f01b60f4c46b88dd053605741ae890518ae151430786330e150d3e06d890b07a6237446b826f11c60f44013801d0926050c447829b07a2239c19681b306ba3cc462b8e671ece0c3c36f8f6884df0d3c485846d08d2151437e80db07a60f441ea83c3036606c446b88e31226239c46e83a90ad20adc10f826f10da1c44328872910fe1d84629823b192509be82287db0e52324c1378c7288db0d3c06d83d307aa16d42d785a72296190c46b891311ba0a6c5f9446982ba24121a7c6810ea6036c1bb93bc81b70d7406d837f07f107ce1a78c5681b706d40db80db07660e542958b570099036e1ae83f9072e0eb41d880db126a247420088b903621d5c3a68931127206842b4854d17ea449206dc0db0c66242a094c63312cd036e026909501b607cc1d88015004602d42da85a7036606c41088643025107ce23683b1002a008c05a83ad0b6a083c1fb81b11b063b542008e9f179e1ba448e82d71e0d04a61d883ad002a009c0d8835b227a360c7148bcf1775036e02690950762005401180b5075a0574094871301b63e040f9846908db0d7462b446988da4daa0f9c1b31e6a06c478b85b5002a00742db81b708d202441ad8f650802315c3748f9505ae1b8c0f9901a8e2716d42d386428253013484a83ad0762057400a8023016a16d42d3864301b206c406d8d8b1b5212d422684691b420a9c09446d9836a06dc1d793a5265e0e522e3c641077a4e9207dc32b056e03ea224c449113512a625481a9033a2312254c8cb033625da224c0fd111505762e383270b4e16dc22484a90d5e1b640ae889b115a2294345854906ba4a6414a82af0562) (q (ReplayFast.packedGroup 6 0x184476870302f60f6c84a839710de0fd43198015078a258c0d5856728a10056319870302f60f6c84a81b50046007400a8777052a0c741cb86fd03623a7c61883eb16f61fac2a2904912a61c3416782db046a38a40c68d8287eb24c4490854503560f142b388d2802f09ac14a8015003a008c1fa846d02ba1d2c1ab8017119631ac49c8681112a24ac1e481a50a923eca236c3f504d60fc4319839f002a0074011815d06ae0edc00b88cb1cc61a0404d870d282a21e41b68771228a51921fac26b07e20a5400a801d0046248c319874b02ba0d5c1db80171cc61a0404d941506da11b2135c3f1056602f414a8015004602d41fa826b0242248c462863301461fd443a87bd10960db43a5846c84d70184330886f04d6248c89b88c484d70e7c459854d226e24c449083c50ace09aa1fac2950b7e0e7c09083f48b7f169c2da86431246231431980a31b650fd62d385b50c86012433080a11e12361c31988cf0b7e248a1f8c0bd07e20ebc1d883f5055e169c2da8643002a008c05a85af0b6e0a045ee8e131b66032c78443f1817a16d42d785a707e20abc38985f7212a1964158864311ba244ca0088d68e2702f42da85a70e26339415886428e2718cc15888d687e3169c2da83d307aa1c4c1f880bd0562190c48988dd17de235a46ac64d1c2d232e1db810f17ca4caa464c15b1a6d23060e988bf8ab60e1c827471f8ea60ecc20143198aba1c7a18bc319062e0e52279c76b09e522f6297852d1d6226aca0c40378dea00dc37d48b989665012455c3bf27f1229e1d482a5232e1c42452ca111946282a44fc38f21a2222a44cc39d1c9d1a6e1a0869a849b001c126488b833a2e6a00fc3d3003d01a6231806890fb0cb452b486f8d9a23ca42cc34d17b120462ac8bbe84830ebc12047e580262e2a3ddc19b27dd16b61e885ac8f67153c94247ad868221f2192c3b906491e763a589468f0318e4941477f88c641b2167c3a1059d09d611f87e484e709d4139473b8536470a186c6ff06191ce61d0944c8d370f5c34d45b9868216e2349d0bb0d42372424d84de895f1d14834446987aa1d341484363878e143428884af0f9220441b2922884df26342bf4027817a0a840138693206600c41b188dc806309bc18e40278d26009c01880bd052a0ebc0da81b104ba02cc23445f7836a06dc38183d5072911a623482a1128911a614a81b503620ebc12e809b274a18ac21d82a111790526380942e806317dc013c6930552009c01881b503620a5405e897d08d24e9481d83bb118a2bec2a6882f029240bc4bb44698c5602f44be81b3036a06c414a846904ba0ddc1dd828b118a191457d884f0cd6183c1b08c5688d3026c059843b118900c61b18692804f0aa43498015036a009c0d8829500620604234836312fa227c57d882f0e721e7c43c8b8920ba18ac340903b1292047c855896f0aae05248278977173625ca39cc54d036a06c45b98cd5013641fc4a4436383660d8c1938703251911a6380832708d100c634985b50b5e06cc39c836300620c9a39cc2a90d2606d40d88295118a0eec059825c8d270a5406d86928e4f196c3278f0a8e2b3bec780873525191c4e2da85af07aa452236cc35702b91a4e01d89228cef23144a48015004e1ce444f43c18db2036a05ec693017a12a418e82a9078242ec04d877f0cee0e6c1e0903311ad19de1e183eb0fd21fbc822878527e2237499e83db122516fe2a385bf078a159c72743c191661a4c33b80bd095219842a3839d078251f40c443c1836a06c404d80a307811a4e05e88ec8783235c1de83c08d1b151c1ce941c8cef12a405e86610092232c4bb846916aa1d144cc46618f7606ac9b640bd895202f43bf890507a60f541e18561122623742b4864d05422d5c43d43ff87fe241205ec0bd0e020c9c15780da864f0f4c15686d8817b12a448283ff017a0f0c1ea88dd12260c9c45940bd8ea602f21ffc1a1116502f638083b3212a02f433083ff07fa1c541058b6c817315a405c45f785520a8449e45cb853202ec3c045c98a8e4dda2e3c39b0a8650722dfc8c101462482234c2950b8e11a22cbc39d123512a669d815c88db4bbc4bf43c18c820992193c5471a810c7647681ab12090bfe1ce83eb0fd61e5c0c4854712090bf645e864d11a909be09088ec84d70a547274237873a226c19483e906c21fac824879710de007401381b1028608dc75184bb16ce1b9491742378fd61fc43cb880f071e2e6c45341f3916607cc48588e3034642ac47c41f3824222cc4cb89531316067c855412184de08dc09088b307be0c9c2e4837705fe066c0f9839d055209ac3a582fc84d70a4417e41f391660bfc0cd83df064e09bc11b85c9076a0ddc09081b103e60a44135893905520c72135c8b305fe066c89b41f387be0c9c3a581f317ce09aa17fc237111d09be1ef8357064d08de0d9812107be0c9c1ac8bd9175222cc1ef83270ae208dc44d839d07be09bc1bb83b503e609ac17ed039133d09be137890a84d706c418e826a846f1d2c365873a82530ed41374121921604a42b988b307be005401381b703620c9c3a5930d07821cfc11b8b6505fa1b84938812105fe0ed444d854d28c2235a17ec8b302521d2c2b9930d121608dc5b2889b0a9a0f7c19385c9076a005401381b108d249c40908fc105f908de094874b0ae622cc48583c107be) (ReplayFast.packedGroup 6 0x1034205857f0ab620b41b483670a41046e27f869b0bd2046c47788fb0e9e06a619881a908291d3e63588e48e2b30a490846d98792242445d455b881a102c137836f06e2484208dc3b102360fbc2ad88fa82371b6408d88fa8db304ac1d8812d11f623a42ad9155034e432c054802b0b061034204882d103a3674358834326d11b5626e8edc8d3713fc0d384ff0aca102420684f10ed620c42c14621814246c22fbc759009117a61b289070a8617a42b686ff080e103434d86d50e9e188440985f68dab101c6528cd308121b5422d8cc08dab1a6c2f485430ada13ac203840d081233048e881511a7e2fea34dc5e90a8615b42be882d18521d3a2d3c3410b4d17a61b285e9034e241a2fbc151099917a645a85e9121a24542a48365081a102448385650db22e34472882d103a13c4095812d0f5a23a22f4c407081a15841df84ff0aca150ca35869a89ff241c1b2c81f06ca21bc48a8dc70f062de21b2c86f0e2a101c20686ff103e15b41b281790a961d3c40984ff099a132c35b80ef01fa1a04474883b11c90d9645a855106ca207c2b6888910de1c542f48407081a477c07788f51006133444886d510310d9640f856d0812102c1b28813101217da1b2c81f0ada1024205836510461db42fb43658e2a15242a0881f0ada22244378407081a102427786b7111e0ecc129868106ca03bc8ef92931185223e468930512d122263ab886e900721bc38a8407081a10248ef83b101de34ac2668813103a13bc35b88e88f07191435888028e9f103420586ff0ada148238ac74f0e2a1e0c4c0889d12e11d3e3c1874f122a15cc93b4803881a1024205856b09564dfc27744ff881a102427f474f8f06264c3a7857325b91f4e3a784ce8f0721bc40f878310061d5c206840911f622d463583b118ce2394949889111d204b41e683130fa613c240fc81f1201200e40f856d12011e0e40f886f0f06158c2b6927713111e0e401886f06be23ec3ab86ff0bd2511c0bc840d081623d448680370a9a1a043c1480390de23ec0bc86ff103e17a4203840d0812102c3ab944724e2158c48088f5112224342a688890fbe04b440188e908ae0d1c0ad8fbc91131bfc2b6862090df1c54477484d8eae06ea40fc5710e2a23bc2a893308c4310342048620901b4d1c3a393428f071484a1347778ae2463205ec0bd005610a427046ad8d5a4232393c5490db2239238fc0570a7d13d69bf84f48e331d444974715a5be198448a46d5900e1b52389c07921f11b66203840d19461a2c89644ff89fe493a36ac4070812020c22b46a58106101c20480e108ae20143c1469d808e01bc048469ba5f20fba2f4c4b30bd119de34084ca8bd341c448a85e90cc30f24959880d0c29196614e91268c4313fc40f84f08c2b15bc204840b0bef192c25545e98966458c47745bf914225c497f88c68b73154487645b78c8a306a2dac3071e9513563a7858e89a30eb4899436589a2143c26a436381760f1c0d5856706c6393c817836520ce20b22d7c8a51405169e15c88888b23120c26d910c8a7b103c2888b9e89ff102c20687de89530f5c9a9449d87565142236cca300ca21dc28b880f10e510ee1558ba088070e6ca2c43ff8ad22aea1fac39b28390fc67f784ed1d150f063f8880f0ad215142c040f181e221d21c8c74d09390e363a588ae870f213442790452092500a1bed0a52565005600a88c0864f005445f4321802a1c7a18ec0150c410bfe00a898483d300540f44073802a01ca17ec01506f90a0600a86d4805b0054016426b802a1a72132c0150e31074e00a81d2836f005420141b5802a1a6a0d9c0150d4906c600a861482bb00542f44129802a16e2090c0150a7903de00a839081b700549c840bd802a0e32050c015070d00ee00a84fe80630054190402b802a00aa013c063233d008e1e79050802b00540119033004e00ec4764027802a40cc06d4023802a16d42d785a7036616dc018802301b606d41d78231017a026c9d2862b009a17dc0138c171d9a0f04193914b0e2a0a0417e8b8508762512011c0230062005401d8231004e3b02011c0bd118a00c401180150b6a169c0d8897d01ee25f446280150462009c050867681ef248c3218633179e10ea011c0f7024203dc254897d118a03dc018815d0db204a401140f791da00540d981b106c2084c01881b700760aa474a8eb901ee3b2465e82d711c500c605e803106ba00c400a84010eae0ffa0dac015036a06c48da80da83e718cc0f94237877e12ba0f9c54522550486254815d269604820c6c21f26810186319912a804704844628923226e25f200ec3cf0a8a350200bc5452536328a00ac015017a242a00ac0bd07e2005400e8023002e01843ac815d02422314050c3570251018600b8023002a018443780bd11661534090839f052a06d40d8889b16f60fac17f862b0fd6026c13283b511c607cc5fa8237120901861f888ec8047005481983f117d5007600a83f1017a005c00e812117d616d42d782ab0e4e24f200ec6611e01005e819801587e202f41358015002e007449186330b4e16d43218f090b22232c8a2401d803a18cc2c888cb112a0694780401d8b4e16d43218f09034a1644465888e802f00541f880bd0b4e16d43218049002e0e7c0d580a11e1218cc1fa4017924618cc18e8f08802b09ac1f882b3017a169c2da8643002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5227fc727157903860708abe850b02dc7d840e1937e232c27f80e1050a236453381a505461f84467c8cf09312366533839f034a0a8c46c87ef10a215cc3a5934d0c8a37a246cc3eb0f3a222246bc549287d23461518a6691970a1407084ff11960aa41cf87e1034a0fac467c7e9208a4cf456048cb834a1d2c9d147e187922b023b2c8290fc113fe3b280e107be0acc0d2839f050a13fc1548ecd20721d2c58444ff8eca03841ef82b3034a0a1414e84ff118b19744c18ec689ff0a741ef82b3034a13fa3b2c0e1050a29e40d2829d0eca0e7c45ad03915811d960d292890fd61e5c3b287bb0ae61d2c9388ab48ecb40cc506400980121d92413c009104d167e004859e8fc300243f0400d80120032070c9bf116a2a8c1428a0d118a0382463c3ad262123163ab881f24fa299a070ca0d01c20a12461c08301bd03863ab80e11033030c4c1865d25b229e2070c199117e20645b9879b0f0a038240cc0a31031038653c8aad05420382460c2a7143522fe2a884b3256d038604180e0916b2a8c142903324d2026c3e98ac114ce0a9c319864b25de19bc1b6942b109d166e5608a7914ce0ea42cd48b385620d0a237c46f0c0e47b23b4c64f01761da2457c54d05520872454c54d19a9229e82486fd287e448c28a82ce914b0bb443b880f06cd2286154829086c70aa4327836291370a741e3821f21922f1244bc2a307e922564178839133a4a2a40fc199226d07ce1d481f28cc3026c6064285957a0a148a9881f157e19848a98aa3137e22442b3839f07b6151415488d3078a2a5c81986cd141a08741a78a889123159c2eb4889878a2a5a330c28522a62afc6e5854515462b041cf8660903f2afc5518a7910ae4a22142cabd106e207c55f88891122283444a82ad0509225653382a71045224689b8a67111f1d3493e4889957e151441b8dcb0bae0ebc81982ad10df160450688638d2220ba41bc1a7137d207e3938abf14f20a8440f8a0d10460ac414248238e9a1a9240fd1371033502c533481187aa1d34987480385723072393cabf14f2007456046a58a8a175c5338563075218cc6e086158c8a44aa2ebcd3d14cd00a60148d6b0b5916761e486d48b3715bc31987b88afb0d4c5ad434387a20d0c5ad455b87920a7c81b8ed089ff1d2c766442587925182206c92f23de4232205c39b236d102614f83c71c9d101e1d5849d283a19949fb43e98c964fda1e0c6810ded0e4611182ab174d0a461e0935482370ab481f40e38eae4a4a042c4252705002608d839109fe151c0bc840d081600244808291121a1bf42eb400982360214477857d072213fc2a3859d001210342cd84090aca2e6c2ad882d105e20743cb84f11b3a40b4185861501c50a461c8811b09fe151c148902f0236021447784ff105e1e5c393902c852315f448a8745072223ec35288e5077213fc14883818ace21ca148c08511de15f448a8ead11d20f141c886a511ca046c1ce84ff0a8e101c206882f10721e5c40a8771205a132c1f480ef0d020ca417d83810521021640183df072211a40428900900715f448a478f8d524ee22bec4ff0236151c1c8840d08164e1ca3d43918236068427f43658d5220ea042c8ef0f1e046c27f8547010a15f4358882d072220241b24085823613fc2a3840d081202146ce478f8ace13fa160c2c123511e0e090873e8d4b13fc08d893301fa1e6440b86a48e9f1b3c36280308e4f03bc4084715827202ba36ad44108051a6e3508d11279a1bc2330c3c911a50b4e3a282d30c060efc3a281b68bf704ec2f4d0bb015f02a4057802a8b7f0cac424431d8c66229a011c21f0045046e45a831d09fe046c2fd88910ad21bfc2f481ab11de319c2df88fa8bd315142f445fb8a8a15a437f840d0816069c38a45e9881a102c38a411b823617a434d88a9132a13fc18e88b5034e15a43308989246a17ea330d4470cc225d234dc5e9063a13fc45a869b121a1b544488727288e23ea393c56912aa239407c85fa8dab069c448469b921a0c7427f869b0356225a352c407081a150c266469b916a42ec2f488a10d3622d418e84ff034e02cc492809b01de15a420382a70bf61a944b8896d0daa4ee234dd345116917a618e84ff116a15a434d80ef022217a234dd345121917ee203840d0a8617ec43946778d0220da1b2c6450ced0c7645a811b063a24541b2890108d223ba1b2c90d09fe15141b2839f0dfa10342058367055220e43b883eb06de175e2b3921086cb0d940d58906863b0c743a28914863b24544808c5b26060c7424d90ba863b1a5c2eb840708120b4c18e8fc48cef102420584aa8237046c45a46158f1e218c35d43678356160a08dc11b06ce243430a90eb18ce13fc2b288ef11b20e7c33b46158c2a23ea33bc5450dfa103420581ab054648441b78e4e8c2b24342dfd21d0e4d0d9e08d836718ce4d1407785bf0aca17a6203840d11f6150c8e845bf86ca14863a9804886cf0d941b389790a4219844cd452186ca0da63a2804886cf046c0a783670b7e150c1b489810aca15ec41688090c290da62a18565080e10342bd882f0e8a205433b8c5a86cf046c0d592ff0aca0d9c206840b06de0dc4908854311f50d9e3308565081a102420582a9082a160c4168839103a1dc46ce84f107d604ac185836906ce0e64290854312c2264c3d6894e8237224408d88b48ab7) (ReplayFast.packedGroup 6 0x1e48c6493987920f1454e4935987620e2135c55d04d5108e490903311d2108c49a8939140e151c817882f0f2e4f6c077941a9273108c81988e9140e151c817882f0f2e24c249ac42315051d0e14e8b708847248481988e908461d0c2a3902f105e20e43cb8771205a24cc1c780c501de506c4de893515291d0e3a183bd1272150c50586411b9124e62b3858110721dc40628a0512720fa450949398aea1d1498647438e86151450847438ace1604508882f107241243b893c3018a1a0450286d317c1116e1e28b328847248481988e90ace280c2a3902f105e20e43cb90490ee240b42118a8d125e1d141f48a8e8847151c077941b150e4a249e1893914de13245478eed1dba15d436583db0e86108c22d9439036524e62a38406926b0d34664493195422a0c4998a06925715142a38a44924b151c2a18a3e9247151c2a18a0a924323a448cc579123124765a28b1f1266291a48dce3309923dba48cc4b51dd9245655d8a8f158e11b44e247dd82fa1f722ccc5f5061e166443287b52355110622080ab0055244e1318261009e0cca1f7c3bb07dd21668d990f310b124361cf8695878a1a52485c56704dd18fe292922e8c7318fc31c803088831104015490784460aac12e449f896a127c5ac84a285cb001c172490591fe27a419589e09203130428248ff865e0cc458a446d81f211b247ac5450a8623d2220c3330131079622081e50c1919fe260867e91f70d5415581c1010e4d7a47cc3c5153a1b4c09e8892818b0e6406248e38276238a47ac53d160d02b629e8a76814f029c0564149857e0522479c06f25a123be2bc87591e011a562b38255865e09ba02ec3510d2a1a8c02e849304aa507a474c57920661ea42ca81a111d228443a9851a91d306842348a1306be1d74500864d0542104444188510ce2183c442880f10fe41242b4854511d223b46e78a0a91db12ec2ab8b9691d31c242d78a030976155c1d2870f0d021bdc26f86c50d9e109c473c0310cba1e02472c06f0a0d238e09b802a91b304dc080817091a31d4c96942d38d960b4c28347678ece167a3afc56908221d7c6e748cf906e24bc070463d8c7a03842cd88370ac2432c832933504b623161af9345020215848658321183202ba41bc0e10ea6166a31ec0e10b361584a2f90cb092e1d4c31e8593009118f641b895c8917122ca1b45c78036003c092459b8c7a171c2cd8aa28b8f40cc07085c711a22a8c3a88b9526062b0431592f09183033c6a548918f2e1caa444cd1101ba18d407b483fa686164a31ecaa30b8e038431e87190f070aa44488ac08c7b20fc55185c701c21d1c4978573055234ec6fe879d0c7a222450688c507ca23048348d1106ee18d43c148c595120cac54b48c18fd61e5c5338bbd156920fe2e3883f01c1224676f8a66907f1d444ae4819907e03823f0c3bd20d10dd61ba81208d1b0484a2a45c98736393a2e3c5c7157902b6056802a8b8f171c0d58aa28b8f1f842e380e10b920aa434682a911c518f61ce8399145917263f085c701c229045a485470b921604573882f077a1e5c320908d1b921a8c59f89331631171e070863d0fc2206455188d125fe2b0453385c71569206607083910fc240cc159881911891f863f088c111ca28323f0c0e10fc21b261df874518b637f40db86970d911f863f08aa285ff1d141ba82ff24c21b260d986c928a91f861b18a788c7b1f845a3889111a223640e38b2515e20e8431e87e100921d14070489b8c9e226a346c68d073640e49bd8a528d1b286c3468af28fc323644488aa311ce1f8446888cf14cd239e551889111a20384473855d217a26fc5068547043a2a22361c6c30365239e44888d901c20efc4688745268606dc75f86c917460aca33ec67d01d61312448c891157a40cc46c80e115462304471c8e30a8e150c9f18a4a91c71f846e58e4f073a283246ec341246118f681c8b528c6f18f431b803091b323644fc81a5168d23660d581a713d9230627380e084a30f5c99140e19182094414a80e125b62362460c8c104a223741538af091832364070825111ba238c14a83d306b62d6c46088e5a6f6299a471c2a1054e2b2a46ec0e111b2093c12882a114f1234646882a715cd2366128889185522a8a40cc2a105522bfa352c3a30311094655f86a51032224412848cb8aa2161c259871e916b01ac0a6489181c20abc96d48278c564ea240cc6a510320942186c64d043e0c3443648198aa21d5c98088188d4b094496f8aa3073e1a940cf88b48d4b28348198ac126a2299a2cdc19f14190e1e1c3866e84a32af435283df0b36094407081a1104e2244529824f1436192c0f948918d4a0f7c2cd80e110df0ec484c48278d4a0f7c12881a101c22be450646a5957a21bc55181ab0d4a21bc55181ab0a8a03844138889141a40bc41788390f2e41243b88b7f11620fb4077868105b22a241da8bb090df2a8c0d590331121209e1cf885707d5166e1288aa30b362af2411c7f50e4f37ec425459b8b360684506459ba066038457c90cd0136166a2ebd09f1945094612885d715451a96533913714190ba615682e88baf2af407086a51046372c2eb400d801a209a352c54506be0f4c1d782ad04822d6c3a68dcb10dd147e04d80ef0d0225ea27fc7971a310e5628f925e84a32a8c07084ff06be0f543a6804921b21a92125c24b04a2)) (q (ReplayFast.packedGroup 6 0xe74469455b8736156a513c0ef235d27ee8d39288914f1aa49ca48998a8e226212ac565078a0e7c2a282548de7155c4a743d98de642e200ac57518361b2c32a893d00290b7e15b83a10fd60f643e582de8fb705dc88186fa817b155c05e43d98dfa1fa43f587db20925082164c3d90d9a0d3413ac13513f5090e10f86330dfa090c164827507c92226315911284871bf498a82cd2826090a0a2c07902891e8e1ce855a8e7b003c08f468d86f22f0a289c2bf020a4ad21f2c29b26490b862ae8970830b0f141cd83e50fd605e407a82b703090b7619586d4859f18ac97641218e8a37f425786a11a220de41bb87a30c6a0484018873d0bf21bc211ac0f7069d08ae1a68dfd111106163e58797030e061416e82e10a2608fc11a82ce836f0f6c3a28dfd0d1a06dc1bc88a7036608ac01848a78e8a1a5c3d1468d8b521954346426b8c7609aa38ec21f11ce2d7497646a787361a9a025c3bf0ac21c7402547f3873e0cac45393668e7f0f243f947178c9a0a7c7cb421b8c3a071410d469f8e8a1a7a1aac35520550dd61ec943485ff0f6c3a282fe8227040c089802a85ff0bfc291934d0e7e194c1ba469fa61a1b3488a834d0a5a148c32a8653058200c434f86f30e2d287e2b8884c943702ec4d941cb839600aa4fcc19f134527be2b593588d4f4c1c5ae86a693db1f4c4e249d58a9e138a4dfc3ab162126164c28442915b0f1c19582b7166a22b24d5c32b1349261603a828c8293088c1eb81488cb7269c4f580fd13b90a3630190f30519189e15082a913a909fe19d874d0d9a261488a827f0c4e196a21ac435086e0032410c569079a1adc410850f1759267e325866e9337427c1764821979a04b441048038682200a456c39b078e22b24ccc3ad2525265e0968a90932b1a2c5864993828e39524c8c6a90df5263e2b2857e931b0a9452d498b83ba1d8a4c4c6a90929196e5c7865b0c0a16b24c2c74d285923fe47f898507da1cbc1518ae2930f08a44b148bb923622ea474ca6d11d22a724c2c39b07322b6a17dc38906f60bea4c1ca27264e287a2d3c6a30b4d260607c946c90431adc410497f80ee05124bec3b316d525e6156921492ef0ab494a4787816e1e1a4bad37d1059237635b8e8e827f4e247bf934480e704a41c9807282331b4c1eb817b076e0d040f482b9057a23740a086bd006204fc0da93d7023200ac17c822905c925cea3e838e92e31d4c5c144a18942160a4b7d31f15b925b61ae8b5a92d7007c6dd49698ea64c4a4b3c753262125960ee821692c70f5c8994073868201ca4b0c39f073a28424afc39b13fd07ce32781f292b7069c4d949578ad2188c391468fa1a21a3a4a9d0d10181252e3278efa928f307450948cf8c96193c4ec47738c9629fa2cbc19d128d0bc619887728297066c2cb40ad829602b2172c2f105c90dd63a28374831b0a6c0c645fb826e17ea268c3d109a122e621088b8919305644644313879a0c4a3adc3590eb520461cc894a8d8f022446742c18d8e0b0234ec3ad1021117e22f869c8877088c21d434f87ae0d3a0f4c3d703d125461d58bf4929f0eac5b348d38356234a13ac6fd04e909ce37f8272862704b418947338a9e1cca400c3a7100125360cf898691e3068c4784073876a01ca347c5470d1d17262a185c892370f1c1e48a7e8f030cbc3c04915865a41ea474c39b14a9239e1e3829709311e061ce872e8d4f0e6c5cc41f3853607ca336c6eb0cd9120615e86a7006108b6240822c80970744027804b0a15016e22a805a8e6f1b9428244ff8c962dda225d049255a13fa06bc0d71ac1059e22581668587350c0648d908387088c0e182231056077c0d982c3088119e629191948c6f149429185028c1b199c779443f808e010c27042fd8a7a2b1a118d0f324de0c8a0f7c33305f9074e05d8a7e8113022431b40b192363e32044c231229a0222056d1751a6d0236291852f0949022605882310112030c158861f06ba023c10d81c504324ae423483af0cba023421f90db257a4e4c15f8440811b11cc23a84910f02123c3a782630a0e4eac09b83328113030c058861f04620ac41ae8753075e23a494a87370112023405693cf03de43c433c86f70b5616842208a3901ca506c35740ad846211a432e80b111d21cdc158861f06ba1d4c10981c1038a239c3c0874f0dee18340e980ac91cf118c7764737875e0ac494a861f06ba086486d861f056211cc23a84910e6d19fe9d485008c53389477e84c91db902c6118835d0eba030c31480b10116021c22081370cfe1b8c30c8bc88cff08c415884690af2197425a894e816318a411882b1075e239c37486e30c32082433f80b1129919fe130825d0c720e2433f48e78c5208c4158835d08d215e448a80b1012201bc036806b0a0e084c36786c5038a239a48ac2b111eb12d46bf4629818608c415888e90af212d4314474183824e848404679a1b61824283450986ba1d02274c6790a11079e7c88d6101a23832056c915015a23d420789508283079c0a084e892a329f4537846d1365253e8018f7d0cce3ffa4a6c09100d623924a5c3a5074629124a4c9211bb1251e43990d117f125162ac8bb2924302ec539463791d23c02226c6372875108e2bc8ef4846308c421193c111d223ba118c6cb084623a4490844d1dfe0b1c11881c10c3e3a7477b85c3262e310a49ec4bb0a02) (ReplayFast.packedGroup 6 0x18d411a82e1277e0b9459288010f06222c38e4801905a20e4822877110012c9653c8aa291d321cc4c78ab4900323a42d18a67179a297a172c26b07721a8c18c8635058e007411a82e1277e0b942c14781924640ba172c8390ee20b9452f8a610f0227fa172c8390ee220bc3cb85a3140e20042a382e48b4724e4a32426b8b42168c13547d98fb234c257dcafb1361251e15c8963000e0be2463c74d118d23f635e81b48fef27245e689d28e831fdc4f946239d0613b47f442c3a7a60b0c332866720190b0e80b8669201d034616180cd01a2343a2e4c2290131112e2e5824d003a380434e81a7138a36ec4aa8c6b131a09fe2b286232791007612685cb0b92007434e8741089609fc20789c4889731ac2254741a88e112e4de8b8d105a41149e489c484ff15142a389ac839b23f4696401d8b9209342e5844b04fe0ae41708353075a13ac00e836508e200a44fd86b1131e295c9cf8947105d007613f82b905c20d4c1d684eb131a263c52b882d105e3074822801d039a4f2450941cd85720d4c0e683d1075a05ec8d792af01ee00a200ec98f105e412400e82ed14d909fe1d6870304fd112e2e4824d0b960b841a9869d163215144c7882f20920eb43a0840f05da29b45d58a130562112a58cca9b10422b1a3a0c98d131e295c207882f157620548248c5505da284c53691af016603bc83c868105621d02060ca1115720304535486b85da29923c7c2ed14bd17262e5824d0b921e3c43590330aca27ec4c788390ee20f1c14f928911322842435d0331256263c5538a07105e0eac3cb9049030e0624388870f01de026c31587a38d024d723c7d3c10b93172c12685c90f4627ec3c747a38f1e31ac4c6478f862e263c417883920921dc472c8a610c770bb455345c98b9609349df85c90d460ee42b283170f461e3c18c82b9068218d431d80f7163221ac018861922212c6618b892315e20f1c2ef47a3934227143d189b88f1f159453c83c711321c765098821140917262b093bf0d4650ec31583b90b96093418b8c6b0b920ae41a082f903722bc438e8a650f1e29b2578caa10f1e2aa22e4c2b30b9129e654888211551172612683170aca17242758147049a0c5c2b28e69025a265c52f855b1539200655080c1140d17264dc89b1137a0f1c2e445cb94f2172c12683ad0c7a038441b8a0d05421b1c53393fd10012b760d08a1294f3172c1268a7915e22b723afcac70ebe2ae2578d21d05c202245784b1583422842578c1a115e227fa588c1f314d92b7690e808908d22b7257fca13226e29b256ecadd15fd0aee53582bb14212c1e5738a6a94f3172c53c824c958303bc453494f8aae253ca3d4a7985c211a42bc8089160e165453c8ac116134334393c09b0e4d2c1e08e8a570112103c2d98a6c823b263408e89fa833b270c0ce8a1095ff14f45364afb8b66270a4a9c5b3205e254c55c4af183e62842573d37b14212b762b393790a7a284a560c1a713611c9e10f829b0e4e0bb253cc1a71385295e2078ac693f715142a38a108bbf393c52b895e8b97172c2ef824c8f1f150c20745df8f1e2afc2a28aa30bbe27ea3c7caa3053e0f1c1dc86a3277e0c646128ac08b9709342e585df0f1d288e4ff82ed142126362a2854315711e3e14f808915cd172e2e5824c83ff15d436582d10f1e12ec453893d0a0243bc3d581fe9313103c55445cb811229842e585df9c0248749b745cb8bbe172c50345df823a2a842a1840f15523e0c257c5b3154d0c5e14f829b14c1093653781ad849a017490e893e80bb0934257831714fe01742ef85690a8a0eb43638581105a20bc8228bcd14e206b44018a0080bb177c02e8a7c8bbf177c52d82e714fd177e1708a7c862f1a742574009897203cc34184350012367435c859e84ff1eb49d6876304fe14cc18b44af849a12bc2ef898d14ee045c4c4498d86b2022453c8b8d105e47048198a008bbf2b74257c98d049a177c53e83b9095e25141928a7314b629fc53c8a7120d62f3481a94648bbf288c2ef4acb8c321bda2efc5df14e629f49df83e914fd288e126934914f922d60b888b520b526369e08a7c92b71b343ac424b8a8a104a0d6d0650a52043c0bd8351075a0f4415c81ad0496483a49fc1a11401177e2a38543144509361268a6e85cb0e9c2ef88a6849b26344d9895b0d3a29fc2b482e114fa15141d6824d1402165c53b8557205e15a42cb8a77105e200c4a78a79104229c2126c56905c229f41a983ad02f634f452d86c7175646bc059882114ee03bc0838a7128da0f4415c8681039a0be49578007049a092c17280f7122624fc8f9498d93662bc44c691db140229f45398acb076a1b1c12a8baf14e22bce401882e931b4f049df91db14e6280453f891b131a151c1ce85691c9d2bc6700903322362b9e1598ec095bb16cc52d4acb94e629f44528a5a9593067450049e3874e177a413c82f17191f26327829b16791f1e5b98b890136209a224c3cb0532087c2b380bb22da1f243e3851108911f9e40787e7208215ea3fbcbcd13c50e2e1c582571d610aee3fb93808217150c1f440eb8576042c07591cc952f0d5c37b4a578346226214bc39b052e5032204c39d0346102252ac5670b2d089611280988813151c2044a538566446c7664a4b8a8a151c51844098ace1022400c21f100112560778681092929061e28a2d8a8e))) (q (q (ReplayFast.packedGroup 6 0x4de450941e9834227fa0c7d21d00520b8458a405d8ad22b72014c01d031e150401490bd04d500a60c785430a8e150416380290b96159402e801d03d209ae90e89fa83d325c41358291021e142c3ad92ff013606e40f48aa08523281c2ad8a1284d727fc97f8a64831f0a440c782c70052017413585cb0aca15fc417883920921dc4473863a85234efc163818f04d600a42e5856500ba15fc41c877111ce26220c7c69d05c209ac163802900ba0074148810f031e1c9c52b4291858e00a42e585650afe20bc3cb805d081e0302135c2c7005209ac34e8a61052229ac1cf805d078e172c2b283171c9d0a46163802900ba09ac34e8a61078e172c2b28f83062e177a135ca6d058e00a4207805c83d3239c5ae8296805300740f488ed00520bfc0708565052209ac15ec34113fd0a4600e81e905fe23b407085650052045c1a78367052100a600e81e90af223b417f91070d520d6408b802907be05c482d806b041203ac37d911112b60532014c01d03d20bfc3548117005220ec15e402983020d9400e81e905fe23b407085650a8e0af44638583105a20bc822879700522f340604365803a07a417f88ed01c2045c5358a6106ca231c2c18a5f12ea2bfa1b3c2e706cd0d3e00e8325057a319c1a0cd3d14210c964ff8c6714c100a682483250fea00a2192c2ed14750bfe4a283250ab2045c1ac8b97097e22d2179ca9b158e2f3455f41ff878a2a6a0f4c2f3003a07a49a4898d04d6043c14881ff0c7a15942c082e7905e20e4824877128ca0f143c78a9a83ff00740f4835903fd0a4600e8a6b14be0f1415482911d3629b41738a6685e700740f49349004a0af62578a6084d7043c1db817b05720f5c47e8bb083ff410c08783b71726157c0cb80a9015e238c043817283d309ac0f482ff14d907a6135892303d2007415e81fe84d7248c0f4826b069e281c15282f3036e284a135c92303d206dc1a0826b1b96007415e8939074e0a94727426b803a0d64135434192460d040f4434f83d24edc00e4341803a0af41a082e115210d060db82e109fe2aa215ec35907721c0409485a684d70af435183b904d60c6431a80310e9e2b2a17fc1b703d10bce2b483c90bbd0b9e1ac82bd0d96306c32a8653036612042e886f6858324e41f542678ad20f2451641e983d21e0450841e983d20aec9bd83ad0b0620b441790451006297c463931f14d907a69bd9281149e29840f48a6d04ab15a41e488d283d300741ac8a4f1316297c1e281e901c20af43658c1b1232186c0d941e98aca234a0e4c2f9000e04a615c93e90226046e0bf898682330bcc1334073966e2f345a84029a6f22b8200ec029058e00742bc811b023204a403981e90a7214ac2998c3f03921d64160844c83931d8c141837482330b1c00e802902361b1c2b2810b206626e44db8a411341042e01482c7003a042c381811918561f8a08cc02920660b1c00e8029055600a436382c7003a046c08c83b505ce026c4fd898f105e1e5c0e493b11422095450242e7844642020e4ca070d222a9a08cc02902160b1c17f801c821700a49e082c7003a046c2bc8759273600a49e082c7003a046c085856514f22c6449c82550a8a0e7c54e891f1c9d042e36380288183284c9b98a6c8053042c57d80c10052486c077810b18d626341db817b058e007417381190ace23a4417881520920bb44358a6714c2095483c8a5f0d020f5c15c8341069e1af417c81c901ed0466163801d023216cc530890d14bd0b9e06080292436041c0858c6b131a2a9c53582a507360b9c2b38e4f07920f145638a9b0f5a25fc3b142e7858e007408c8695153504761e2890a8053042c57d80c11726042c163801d023a1514173863d131e20b44179045103a412417680290f1e2f344638a6c805315941e98353076e05ec15c84710d7a00a443542e78a8a0b1c00e8469023216cc53681ff89fe297a08ecb93058e007408e8abf0aca160c416881d03fe231c17341ff957e0f4c1a983b702f60ae423886bd157200a60da883b128e1f94014822900561ac483b92e2823b0b1c00e84690232047456384ff153503060858afb058e007406081ff0ace042c21284071a7a299c5308a6d04aa262c52f440793f615a469e8a61080e27fa212c10b058e007455f8a1114d62a9c2b282a511320f241e28ac713162a6a0ffc5a3084a1e0c0ff876f0f0316cc4ff476f8b66295453244258b46042c4fd80c10ede281c21289fe8edf15a42d1810b13f603043b7887705da101c530476f8ede203c5bf8ac10f01168e08589fb142229ac2d1878303fe254a2d1c10b01822a9c4fd83e88183042c34e8afb075a042c4fd87f10b46030453389ff14d62bcc4c740c19b9627ec69e8abf14222b1c4c780c1105e0d943cb89e28fe3042c2d18dcb05ce34f45338a5f104229b2173cb19157d03063f882e70181168e08589fb0f0615a42d189ff14d6165c5328557097626fc89245a38ad2168a3f8c7970f3e20bc43c887305da2ae22d1c10b0b46229c07789fb0b0234f44178a110f2e50f23c1c10b15fe2b1a2d1c9fb12a60b962d98a1082174efc170810b046b26e44d8840b1389042e13582c7003a0ee435183190c6a08d417093bf05ca31ac3c185a314da042c53245a38b461fc4407840b07022aea3c1ca9115521c7655083cd0a862232172c26b058e00741dc86a30632) (ReplayFast.packedGroup 6 0x8f65468a8f0ad2092a0f6c01f062d016e011802500962312019c0230066016c0f6846900ba08f41a0856915fe296211ed0ab0575017658a805d049507b602d803301c207b413782ba83db03842b2824b1629016e01980230926008c3a983b30aba1c6c190835f1f7a053c012805b0a1218647978607202a0b547fa8e47230e3c049c28fdc80670b84167802307be0d7c01282e703da00ca11dc23b1d5208f46a9423b9e4e19247c4404f9e823f4c18d8e728067053c7608ed306721f5c880804f1d3a08ec0198ef901164d8c2ec8efd29023b72027c04f0116082466c8ef70cd23be2027c17702ea013c09b812683db0d7c1ef836680b7014c0f6820104063f747b08d6100b640521b3c14f1da60ce43eb87d52202197c1b38e9d006607d41068eaf1dee0c6c9128e5502d63892019c17702ea34dc09b8033024e06fc02885cd1db90d9e02981ed0402080c76e8eaf1a6e016c77b42e78342280a167c025059d0b862a180230ea60ecc1af9205049a325c45b840685b70d7c0ba41af81fa06ba167ca89069e2a32162c565154508be2b4822e832f0f1c53e4121878a515a011c12100462982060c7650d75008e0908023095e030409081b7223606dc3a282b3018624846f340c182420304530414186922592060c121004603049b88d3d154e0a9c55492ff1542150c2c0840f105a29cc82281970b364acc1e183cd15220d34369814104ea17a20cbd37125fe2a842a18581105e20b482283bf15521bfc2af817b09d612e4915834d07ae065c1b787df08f20d3455085430e022aa42bc857705c2517429f86b10c5609d418c86970989065e1eb8bad0d6209d44a185e882430b141678121032e008c5358215032e0b14167812114d6009452e80c1022215e4417904911621a048a084e5096a014c16d8f22859f03040cb82c525fe009456c8a6d14d615a41e4854511a50b160cb802301820b1416788390ee220bc824802514ba29941cc8ca30e8629ac3648a5a859f0e0453242c5832e009452e8a6514da09561cc854304a909be3bc8b8c845f0f2413741978182008c11785671a7a0e6c15182c50abe2ae481c811106c62b1c53e836106ce0bfc36682c91286065a164c3db0d9a478a0cbc0af06f2065a162d2ff20720d8c55d81b714ed08be0128023045e0a5c06082a30736150ca0e855f0ace160472782e707860f1c00b834d14fa2b1c36682c9128602bc0ee9433063d0a5e2d98a8c845f008c01280c105460e6c2a1941d0abe08bc14b85fb05a6159c72788f912350a5e1df85430736159c2cd85811c9e20bc41c836d219e1dc41f6829728da03bc16a91a4852f1a0416b82cf115508be2a083630b45008e01181ab14c1077e24884e0804706ac01182ed154d008e0d581df14e60acc06090bb268a040405783bf004a012c38082a702f6159c06189210c9e33846f380231bca1cd48df822f0589077e06090bb268a040405781ab25fe2a84012804b054e159c04381df036e0d8414b82170c96183c3388b9110a90bb61768877101e15142bd44a98ace005a204c5d72679100e327877287d32c4453f43178ebe29f2119c2ed158d068e5a78b4521562c7a011ca7315521934011418f968616cc57240c1818208cc0c74023862e008a0c7ca070183030406183e9031e068c2a391a70346237c53682a9004a29742a383ed036e2c1c2b3899d22490fa69bd818e85ff04d4289418f831e156c01284031405063e2b380c1016e0bfc509818f0952248a0c7c0c1016e0bfc5098579125200940c7929b1445063e0db8121031d0bfe325933d0fce2212060c0c10466281c060c0c126de0bfc2a3802526f629748178409105e296c3cb89332762299404d83e885ff4dbc4ff856706c60d040db8a00818303045038233a6f62982060d36f05fe16141ce854702f200942a085670b0220bc41c87970ee2030481693b1283a08cc04d8f8507d317241f44585a6de156e509840b13fd0bfe9b782ff0a8e00942a085670ab6160217fd36f004a248c17f85408a6706dc553448182fe1202295c6cd0a650fa61f4902e895304844fd44118c8a1ac414a83290951100e2d3858287d320e43b8882f004a29744ff80c507d2297c53690490f2e155c09086cd14d614cc4df84290f8d0bfe4ff902f0816169c509418f940215ec1e381a30a5620b441788331072411482488510ee210442d78403031e0cac17f87450b0a23322adc82f10721dc42ad457b8ace15ea2d3c9ff105e20e48248771144603144738a050d3e28022d1c1b70499156e3cb817912661a949ed8a6504662aea2a0ca5d08162a3a29cca0712662a82295c52b1505136e093817d09b514ce1a6894307ae09d4015452b8346280a16dce3f05b6401227fca2b27022b4a240c5570a7e11fc05e4407804a101c51943f59e06014c4a8423387421bfc1e483f50466176a238c08f0c3e085c86d8472889b045421484e486eb0e641ba42a5854e267a11cc2a5047110961e288d2880f00949bd8ada8773291c5e68a34875b2f3481a80c486eb0cac39f42e18c96255a014c64b00c10096014802505c238021b2c96f15d90d3e2b2824a85ff2a440d18a0485c34874012936f00510a5e0d58aa8831f06840d58a46804b0b1c0c780250895063e90e818e80c30ea4030418f80521a7402e81e9031e0b1c176886d208a00940d68ed104d7)) (q (ReplayFast.packedGroup 6 0x16c012807f0af240cc3d4405b80b601fc0d58a8280cb058400e80a1004a088c1da83db11f60aac84085ff22860194144411b876a0cfc08d81290572483c9f481ca82c3016c1628225046e016c162827914961b1c2b280a1044a160441c8771105e1e5c5018a8d093a40b41548a2d0c5618bc31683ed078a0ca45408281136a058418e4281844a016c1628a4b0aca16044179049151a22c43408797140640b40778b73013a027c04d8579105a20743668eff0cea0a044bd8a86850303bc4708565097203cc21a84f1025605c213cc2c5044a016c8198236802b306c329817b0e06216c23f8014846f29744528a8c844b016c03f8a828013159c25c8009086e04bc27840a180b602841b1824c8143016c03f80a102162a0a050c05b00fe08942b28237050209e45538a830b0220bc3cb90490142281c5bf849520b909e62a2827913e1089602d807f03d21b1c00b89dc8143016c1ff822480b7016c0d4807f00b6053c05091db06ce06dc495897305c90d9e050807f00b6053c8ed82e5113e1b1c1b342e580fe02845034215878a0b92006c6b9025e003202dc0a100fe15e43d4805a83ff02ec5004097817629f202dc05b0e12025c363837c812f016c10a80a10aca104c2b28545073202840ff8581105e20e482487710e1e1c4406286810c560e5400b826f014215e45058a05089a025c29541ff8aca15141cc8581055222540ff441393420e562a282a9112a1602167c425140907fe2248a0080b7028410a82c51386005c02d85650d8d016e00b8399059e27ec11c805b055207fc077834d02ee01f418ec78708750b3e0cb8238858b01fc3a284e7036e294a11cca2d1421085603f82150d8e005c4dc4215847209bc1d285450aca028403f8579140e2a8410a85570589025e0e18093012d0b16a28882f0c561e5c4df86a50a6a198211cc07f0a6601fc5538237818601fc16740a1847208dc050807f2066005c70082c506fa0cc4154885707d90b160508239046e0b1211cc07f0826022400b8e0101420e5411c854506fa11b4198831d14c9104e03f818f00fe166c050841304de40cc4528a6488270e54209423986fa29ac4c6833104710e5603f87450d920e52224c3c711a5104e05082c5a066005c0d489c2814301fc050818f87fe3802050c17b0e06063c16285750d9612ec42d893d08fe0284310848921c90b1603f82c5031e08dc8198407954e34f45304367818624841b34381a1d6005a0c7c07f0702101c04492f7031e40bc417904919462a9a203c07f0702166c819818f04de2a9a1ffd033002d0e562738a52870301fc36480c3059f1d144a442bd8f2e209a0cec5590af24fc4327819d01360b3c210850b08f2127a14bc01713964de44d34279a5ee43ac495407f80fe223c13c807f036e0a040d38025052e2972140c017004a26d213cc27900fe1d3493e801712d509e6140807f07aa09e41d782ad252d09e603f827907621d34988427984f211a40708567113e0af213cc38104f21b2403f438184f20ce6819837c84f309e4140c1b700fd09e603f888f04f2270c4d09137136109e603f888f002d076e99381dd050101fe985807e833b0a8432793f1059e19bc04d84790c564ea429f407fa8161d3423480e10aca01fc2a2841314b6030c05d8e0c80ff067423480e114d629f415381a70b0620cc4288785105a20243e080bb0c9e2e943e4844901be09e4338863100fe076a0ced40b033907ce00b89c3161226c20cec74d07aa0df40ce83b12611067600b8917033a07cc19c437d802e2bea1b7c1a10d1e24ca0b3c167205d0d9e159911b1b850d3e2938c0c868302ec53b42998176087c14c839527fd0ce656489b2864b0de49f0432181ea03e451f43178a3a12aa173c5b31345089611289b4831741243cb83ab1712062c315809b24410b961d1882f24ce20e2168c7030aea12ec168813702760b8624080bc82530cfc09442cf8ace1892164c5c51c490aee0d58896850f0d2c164412187320482125c54b27bd08f62a4899482fb06ac20a414982fa0522085c14f02150896163844a83d30b1c2e541c3815608920d6c2c70359019614381c2805312342c840238c960df200bc029004a297401181e9047a151c00b944706be29aca3d85570f2e41244df806512a107a60148023002e319c0f4423d8052008c00b83df0649019602987c680974dec50440298046005c63380290096019489b8ae680cb00a40258023002e319c172405da6f2280202dc9fb142251f40c3404b8046005c6339447162a012c234834f01c1012e0118017288e319c02e4033a15a0742014c023288e005e0148a650052008c019802514ba2be4536856900b6005c53540338052009452e8543004627fc0f489330f2e20bc5c6858114ce15a42348a6c805300cc011804b15f22aec0328ab9131a00a2032c02300962be4019875319e60f4c981862b157602e453b404b804600cc50593790aca0ffc2348ab4806701940194029854e00a2019c025004600cc11e84a9160d00ce0198023004a012a11eca0326f215a42b28a8f08d22a22025c04b0ea60d7c1d98cf316d60f4c04790c50c3e40ac3ed82170d321822025c75306be0ecc02590bb26324c0c5b583d3093611c20f6c1a1094100ce019806580b6008c57c8025047a07b400b851700ca03bc2af91de83db016c0118af903d9) (q (ReplayFast.packedGroup 6 0x18ac43089cd0b76196a0d1c10b00fe293c07b8009002e04fc152810b00fe293c07b85690afe20bc3cb810912662d0c4ce834d00b615e43ac8fbc821301fc0858a4f01ee15a42bf882f209216ba07bc07f00b6042411781cb044a159407b81a3072a2d42117c07f0212098c2b382e4844b0424004805b002e072c15683af01ee2e6c4318b508213042c02d8a5114b211b413781cb135d01fe08581090ad208bc03f81cb05ca08941cc82551212176a12ac331135508960858109045e01fc0e581230ad20b94112827902160a02112c10b001225a44d3407f8ad201fc1e488db075a042c12a8a3680ff002403f8547113e03dc5cd882d105e41143cb8bcd0d4a2cb44f2809b044a005a03fc55d0216016c2c1882d105e411412c881507722f344d283b3146e150c03f4259802e042c02d904516160ee2117c1090ad2042c12c81cb05ca08bc16242e58d8e072c2a3857f105e1e5c1c7893326f22732162c10b058a25f449242c5821225f42b4857f105e1e5c085853884b3042412c8399058908be11785430db226a2117c3c9073215a40048afd045e1e442088e4e858b0f2415fc9350b050af600482a587921e44322932684b304242b48259054a227c07b89eb26f20aec4e642a582160964091897d054901fe03f8b0c85770ecc4bb8008854b042c4d382818642389212cc1090ad2042c004801703c60ef41118641124a15fc417879704b2078c0b0c10b140d0476085805b023a28f2084c1610216017402d810903961b1c1408291938a29b4198894c821305841ef810b00b60a441318109135d098e02d889f04c50a46085805d0aca15fc41787970012005c1de82230c820a2412cc6a501360962144c10b0503016c509416182c21b1c135827992d20022135c10b00b6291c9bd8aec82c3042c02e870900b615942bf882f0f2e24740b081e3135e098e07b89f683c72c2c00b413f80122e0400b410b83c6042c09f8263049a15a469e903314b9098e131813f03c6042c1358a8c84c7098c819813f03c6042c02d854084c704fc0f1810b04c62a340f18569021604fc543887300120e440f1810b027e157c41988511506517c31582a514b9098e09f81e30216093602d8a8e827f078c0d4813e846f042c02d88fe827f08dc1268569027e1c2400483a503f618ac20383bb044602cc12cc2ab04c504fe09f8259154e09340f182790c7a21f45484259827e096213cc3bf0976157c349413f827e2a9c135c3bf2176372424b8eec827f2a9c0f1814f021630f409f82bf22b6002212cc24d0e3a2a42126c227046f007c004423380b62b1a113c05b155107a600e88a113bd078e19c80090722078c11383c907fe00741548909093207a41f54227877e00244b383ff1371078e1ff81e2844b19042dd41e98732271a0f1c05b1389072e3638016838b450425a41ad935a24cc4fa419d80b615e4206416180b6227c52c8a510aba0ecc03f89808213016c44f80f98352291a07bc2bd1265019602d89c516ea2a3a02ec05b0a8e150c528400980ca1b1c07c85690012017452d8d3d14f9017602d840f0a8a0bf2004c0f90ad2019436380090aae03dc084805d14b504262b4805b081e02e42a3862b13fe517c14840f780ca1b1c00480f70396296a07cc0650d8e016c536810901f20fa4563410980b6159c13540f980b629fc07bc0650d8e0a840b0800880cb002402d856500ca03e429e824d1366227c43e8a010b0629c4417883920921dc445d8a7307620f440ce8a7d0a8a0e9469e871114b618ac05991af02120ac4920826112260e2411381c501ed0676126805b0b0620e43b888bb288e29ca07cc0650aca00242bc8381025227ec2078581049a29f4500882f093a1e5c824862b27b61a9428f905c80cb1594004805b00ca2a3c012801d022e1ab45d58ac713f6284c24e85810c5620bc3cb904916e6417404d87a280cb016c53f800900ca271444f8a130b0620bc41c87cb20921dc445d8aa9076203e456382330a8a0e943888a6d0c5602cc8d780ef02120ac4920826112260e241c182270372071407b927f153903de0f180f7165103e62c1883310a21e14416880900b6227c509817b054213ac2bc87010aee0672032c05b0aca00242bc83811426151c2c0882f0f2e41249ed86a501de026c0328ac720ba2e24340862b12f50196094800980121b1c00b81ad0ad214f41268a7714b626cc2a1887300ba0aec07c882f14e61f2c032846d14f9019652d83a113661d4c4be8c5b00ca29c20d6c0090d8e005c0f4805b15762a3c53689c50a8611b41d081ed01f2160c5638a13105e20e43e5877111762aa43a9897d18b62a74032c681122900260328025035a002411b898d081d00260d68025076a00742b2805b12222aec5c6882d105e20e440e879720921dc41128ac725122aa490e8351142630744128b7316fe2e2415c8687013e02743168009153901960328259131a103c1268a7d04de29da12cc065046e005c29e824d136629dc52d887d0a860aec538897d14e508de84686810a7a093453b825928da289c50040658aca016c53f8abb151e150c137806506de2bc45638a1307fe271433b898080cb016c48d8064844b4f0401241cb854e0586a2383bf00b615e4159895d257647bc18c4129a7c6005a050c05b002e0e049f18a5880ff1a043a9871a80cb0e64469405b80ca) (ReplayFast.packedGroup 6 0x84012801d00120ba4085805d00e615140e58565140e0e7c167407380ca0084012801d00120ba408581cb0aca01749e08a9b154e0f3411c405d801200840128223003a0ba41da805b0af201743ac8c3f1882258a032c28900ca1c240108025003a002417485790396159402d8759187e31043f18aa9127228b2032c021004a4f04119405d8e02052408d402181ee01fc03280730ad20314050854500ba00840858009226e160424e89c7105e20cc315879720921e144038b7f16e64174077809b0d023c0c20b842109fe020c22c86690cc60abc461895716ee02dc3588d59159d03de032807303460282062c0a100e6005c0d18064814301cc2a2870900ba016c2bc875900fe15a405083ab0afe07ec417862b0f2e41245bf8b7320ba03bc04d86811e06108421140a180e6008408588a1145101fe010824c80e70084546805d288e01cc02e8021014215a49bc80c5033a01fa062c26715a102862a3805b165607b40ce8ada80ff099c58e407380ba00840858a31288e042c02d8021146628a41e4800904d2160c15f882d0736411450a86ab0ffa1b1c35b864513050176032807f00ba15a401080730346005c9bc8ad50b2e271a039c06500fe1c2402e8569004202842cb807303d22772050c267162d01fe032854700ba15a401080090afe20b441790450f2e2054050807f01f203dc3638821018903de2a3805d0ad215fc4178797105a4114010937901ee2b5207ccb2101ef16949f640c5a11a25e4340824b162501fe03280a101ee042c03f8123018903de46f805c818b008421c8b16814301fc032854700ba15a42bf882d208a00844ef937904ce271c4ee86c7179a0aec4ed407f804201cc0f18a8c80e7017403285470ad215fc416904503962f3400b802100e60af40108a8280e7099c58740658042042c501405d8042042c02d857912b22c8c519805d00ca2cac89b8adb0d8e15945cd84b9093a068c412882d105e18bc3168b1f0eb21a04341881d0f2e05f49d88b7f0652027c04e80f3086a4ecc277406580b60084085805d14662c8c03289e10b0607b44178adb102a1b1c846868104950196085805d0042016c5198b23002e072c2b28b9b097220bc3cb8815211a190434084cb082e01945858b1e80cb05e451693b106e2026c9088479218d012e1e686b717590086039807f00ca028406285690042151c2bf882d105e41143cb838f009603dc0d180f90de6038207cc05b27021fda07bc5690a8e15fc416904513ce4de45e686c713a1012e2b485470afe20bc3cb838f105a4114085805b0096267447882970e821b1a025c9f113ce0cac4784021818a15a4039807f00ca0284085800901ee03e42a283a503f615fc315882f1062412418a870f0d02042436380e109764ee42ab904f28ea03bc0298051023e008405a811d02520cb40b4808300962862094ca17055e08ea08ec10b05cd042603f8065018a03e42a285690afe20b4822810b021103de2b480a10216204407b85450afe20e43b88a07021609542ed40f7821626b436c8a44818b01cc03f80650142031408e854702c2068c07b894f01c10476050810b00b626bc51e8a59065a0e94094854500b6042c4c7812d105e20c40b39049062a2924387926b02c90316039807f00ca028402d80c50a8e047409f86c701c209ac25d89050aae26fc4a687eb046e274a09fc05b113e2e6c4f4821513e504762a3805b169e27f422d8b3a818b042c408805b135e296452383310a8a0472050c05b002e072c04480a1173620b482281a9039602845cd882f027e072c0508b9b105a41140628bcd04ce2cc2062c0a103962e6c4169045002e022402d80c50353068c17940c58142072c5cd882f10721dc4062813f933a0d8476940c580b62d3c0628b3a8143072c2b2810b014203e42a2857f105a4114084cbcd140902860e58565002e042c004805b147a29642a2857f105a20e48228771018a093c1dc406580fe01cc0508109027e151c1d1834700ca15a42bf882f0f2e412435293db013603bc0d481a303f64174315868107e906a62a385690afe20bc3cb838f068e00249bc875d13a101960848065027d068e00486c7055a0ebc4318b9a82c3016c5ba89fc827f02840b0813f02161e020b0c07f01f104fe1a3875d001104a636385b31439042609f80a081f3042c50840a180fe016c477407f80e6511c050807f0ad201cc085812901f2151c2bf882f10721e5c3b8838f26f2067414b80c5139103e603f8073014204a49f1810901f2166c35093b9123103e643e80f88213042c51a8255082903e62b4810b134a0eb414b40a180e6511c03f8569021603e405085470afe20bc3cb838f04ce0a5a050c07f014203e40b083c90352042c48789a281f30674039407f80e6511c039807f01f204a42a3805b033a09ac482894d13a6116c57140f980fe01cc05080f905762dd42a3805b03da274a07cc54700b60674148826a81ef016c2b2889f26f2274a050c00900e6005c5c0819d002d01fe039944700b6042c03f80f9135d01fe38480a080e7042c004805b00fe293c0d180f70ad215fc416882f107241143cb877102120e8c172838f0d4a24cc5e6809b13ca01cc00b81fb133a18ac43085bb1659068e085807f149e002407b85690afe20bc41c87970ee204241d1838f0d4a4f6c499809b034606b40fd899d2336))))) (q (q (q (ReplayFast.packedGroup 6 0x21645ca805b00762a9c044ca911f862aa203fc11122ba12ec0c9935b018a0de405480a702da4cfc05e86e111c901ce004903300b600ec5a58b410a922ba400b863d00122d2c1d485f7054e18cc3b4912b0b6e2c0201dc00900762a9202dd033002e18f402d85710aaa163c3a89179172a16e442c893900e60aa403f8a6b14ca29742df8a5e80ff01fc9a88939151e2aec2df8a9c80ff24e45638a8d05ba2a6a039c4bb0111016e02d80170c7a03e41688009002e18f48198073158629a454582a9156e01fc31985490c2a306a07cc05b01ef00242fb405b802e18f402d85fb05a5016e00490bb20662ce400e8ac5001229a436a8cdd06520cac53d805b15310316086816f237a02a447140a782224d6c46c8171027602ba04bcd57278a3ffa039c00915ad01560048aae80670eec19980a704b9005e90e801700aa4ce40198055206600ec5ca8a83151a2a3c9a88a5c80771d4441f403380aa005c99c8055172a00cc01d81bb0b2614b481993430112031407b80728113155408881df26b500ee0198055172a15543a8903301f204449ad81090d021bac0b8812b0112025c01d80fb0201025e02a8b9500661d4481980f903260e5c9ad85550222042434086eb02e205dc03580af097e0dfc0bd84e10912158c044812b154e2a4435b8bcd012e220428784f281132aa45638a9d06560222084d1cd09ca14b4248858c81f30154819875100662e5403980f901ef00ec07b8101a6a2297a07cc055172a00cc3a89033018b01cc5538a91179a0f3443f904919461f445724073955224e45638a9d05520cac039403b81ee2a6a019c03b00aa09b408690330376158c1a6801707ae2e542758cdf03ba414c02d802b212e398c1148379072e456c18f8c7b0d6200cc14a80c502821b7c07c8101079200dc9708373206d040601b8ab281f300dc54f40c584061f6a019c28b0066084201dc0550076015400b84eb021a40cc1a6855502f6337c829805b0056425c731847f06f20f5c0ee915b063e31ec371931d042e232c928408992722a7453682a3018901560048a8b002e21bc07c802101120024384801704d217dc9cb903312060aa454c8a69056e0cac0908633109203143f487ef0fe62adc34086890d0a1f3c4288221022213948bb84270a5a12f40d980550cde19cc35885e703aa0c442cf812f20c103e6004801701121c242fb810d0abe14ac1439423012650ca062c3a507ce214c28a82de8113002404487210bee0024062802101122a6407bc2a906e9031600b90bb069a016e66f805a817302dc21d408980122b0c00480170d922b1200bc01701124d2c5379033017202249a5801719ba297205cc089172a4d2c00b8a8e814300245624097a7ca1c3a044c017243a00760048a8a802f007400b8089012e2e54875891b1f0a028453f8375007629c2050cb9521d60e940508375279221fc44387710cb21cec01d8a5e81431da45364097801204441ef83a503d629ec14e90eb26b629a4159809b043e18cca0a86a705b22f8c1214089803a005c03f8b95011229fc2048a768113007414e801700fe2e541ef90330566030c327865d080901fe00483df074a1c2416381eb156e29ec3458549053a214c8198a690566090c3198c8d26c6321201dc111212e0d3401d407390922aea02dd053015d00ee17f871502e1007600b803b003a29cc1d88c670fa629dc53f8ca3266e21b41e192e4803b00ec00e805b0fa60ec400b83a50dfa21343ab9337159a34ac1e180c30c9e01cc05d88d480e729b454e82b70531016e15892da803b00ec5ca801d155100ee0048017154a29ec6338af9156e2b149fd8ca2802f016c53e801700b6065c14f806500e615b4326872906ea220c54d87c5069a414c01d8a6b012e0632039c05b00ca2e54563406580122b0a02dc01707be0efc02d805d1cc62e54154875103764c0c566944300c3100c7cb405d801229ea02dc01700b601841df8e6307be0172030c01700b60efc73183df053a1d449818b95288606ec56680c303a6100c6f2405d8ea24c0ca2181bb159a1c5a02dc009002e016c14e8375153242ec9a2810120aa02ba02dc00906d22b1200bc05b00ba012c53e801700b60174025903307621c840308d2b018619743288a6b012e2a6c5ea873880c3016c3ab805d8012016c00b8ac30abe477c08090cd18ce1c8427587530e0205ec62d9303091619ec262401da066446c159872101861974325801c80b7005c0108aa721761d44981944314e6193415081bb159a030c00ec9211bc9005e00b8af9158e0074025c7552686458a00bc009002e2aa4004880d10be0126004804880430024552401d8012148200bcb4b172a2d3a004c0090356005c0d08008802f005c00e8dbb00110076010801f003900961538060803b40cc53082ed0039008600b801d004200240d38709136640cc0f94021a06629cc113805b26e20074530899b1da1005e00e802107fe005c1278009127e016c50980170e120224070854504fd0086004857907fe1ea200ec01d00422c5400440218012069c1ff89c2803b0024012801d03c636ea00ec0250042007400f85610012069c4d98b570171009600485790f52063c004402180b62b1c02d8a13044e00240d3805b138a007646880168013019403f82670042009400e800905d20174039854500ca072c0258a9080ff) (ReplayFast.packedGroup 6 0xa5e3d481a285231d2ca3c428d906e166c99a80e0851712ec49e918d026e0b82144c6c5120101ce0398e5484c315441308d8909450a1e6aa81631f490a0607287570c3e0a1c0b5835d05021b5c4c882b4850f0a1c25981c0850f1d5c072808100f21be41af85d48503287c0718146846715c4119427f880617ca041c083006d00964f6864b0ade49a48b1849718be12cc01b903304fe4c7c441876d004a287c31e4025885e12ac28889b1004a270a13fc3b10eae4a4c4db427d974a00da03dc60b00f615c4870412f825e00da125d0fb1a7e05d46fc41cb926e092c0e542799d16055c6af426f9dde183475f4097812e11dc01b424b82aa056c69242419de23bbc3348ebe847b120c42d422f885e00da0b3c75302cd08460cc81fb834600720edc56f0e45070623a9273006d06e66a88036812b02540d1915312aa165204ac1a326921ea412a83510236325c0e0401f81f60ea400f805d043e0a6c58280490422212c3a6817d0f6e1d840504007800e01740e683d30af9001e07d800702fa02544aa8064812b0a6c635818d07521524117869d0141001e07d829b04d205ec19d81fb0372001c0ed84d12176025469a42118762084410f81cd252908460248633054e0ea458283b110961ef443a87110a1a4a543a681cd0f7202820fdc3b105720be44cc903d11661a040e680fb043e2c14a0a80650e92070666e80a0823707349f9805c8177155c2a683ab0f2e41244df8189171214d444440559bd6046a01bc26f06e602ec02a803704f228244dd81c1156222a45bf8bf9150a03bc555875703f5070602a8553038225c454241c1817609e45048933288e2aaa05dc0bb150a01541088037137602ec5428055047a2ac43cc881704820d4c3ab824b14c60ac40e083fa849709e417b8a08848309e450486810d52092a11ec0e100aa1d5c1208353047a2a4c36988f70df207dc2d6424181762a1211ec46904fa1e5205dc037137609fc02a875701761e7c43c87950f9e411413c8a0915622ab411e8ab306264f243fa8a9314ea298c1a38240847b01543cc881704fe2ac405d8aad047a2274555427f81761e6440b8055006e09e45048253288e1a044dd8aad0497092c55540bb80aa1d5c05d427da08a4c7c55940bba8f2015201bc37300aa09f494e8037055e4b7c222865d018602ec6e9427d8eae015213cc05504de1d5c2c9826f0fa6038c2af875724ea0dcc5598a930c7a1adc77f83b1206649a49a18497240e09e4988844484f30dcc7828a630c662ac2137ca9f04de2acc96f805484df0f241378a0925ce0e741e4837320e909be8198a6306e6102a135c55122f1099e3a2804884c7080ca38425d8a4a162a12cc7510d423444a37848f0b25095607d80770b29093e3a680a0849b017461080a082c305840b7839d029105861cc83a302c1091e05d805c848703d40518e2123d235e211dc28d088d08e60a88e36846f47e491141ad8bea06b2119c7ff0b1d042e0cd810a845f18cc1868710844f0e740cf88410e8507c619e81f081e303c45c442259fde119480742218442100c77d42218806086e7dc81591d150866292922682a717140a942179da6232472a4153859234dc0a98e54842b18fc8bc42118aa625c20fdc6a90e6507ce221928f0c060e320f6c57309a9038e1d880e283d73fec3348ff883930ae40e492ca83d3509405041df9f62192c2b786330752032c43d866f06da091a0edc0fb00ca2c1463583a90c6609143de88750e2215240c641cd855e017401bc1cd055e00dc0ed92691402028c958865d080636ba0edc0370eaa164c01b849718bd00de01b82af14f9073615882af14b500de15782b114b61d5c31982af052a030c01b92690fa6073470984971c05073632e81d30c9618cc8148497201500de01b8dc70c8a219c5004037875218cc0ed835b04da07340f4803683b7076c0ef41e98d021c3443a8851080619ba0f1c8b90a5e45420efc9d914363ec20edc81f140107562d09398839b2c0c94892ee8397073473741c783021ea40d190ab003906ee18287ea836711ac023842a835b0c2433a885d0d7e000443287b52275002600481ea8357002478641a9801209f20d3c0091671068e00481c6834300249f5419d80124e5a0cbc0091381064e00489ce831f00244eb418d80122ada0c5c009120505f60048a9882df002458d416780122c9a0b0c009148505260048a2e82830e9c385413f86920aac0ed931b105504ee10d8100825f40547ee844f1fe904a6509819f155104862aa9065007504763318e8682232204441876b0eda0c5c277410d8e0a1c1c018410b873a47543dd41018e9604041ed925c82031b0c9a74077a1ba0f541278077056219740048a7b00120a84763864d158901de12790dd07aa518c158805d0542028432681010186042c03b88c11bc9042e0049033049e017486e83d50142193428d875305420d6c15882190c1e05dc0778671141e2b0c427854d031501de30290f100ee412a080c24f0562023c08080c311e90406043824f00ba0a841589169020202ec6f04101811e12d207dc00914d103e60048abd158a4f2453d40c58012283a054c00925662b12053cd0306e63c0203fc2090ded01ce3ba8efe8077005c31e903300b600ec03f80730ae22e542dc88591506029c5728aeb0bae0d92053c0170c7a01fc03985710b72)) (q (ReplayFast.packedGroup 6 0x6860d080c4867f09ac8c2433d9faa403415d8fec857b34dc76e82bd1dc10cee8a190fd094906de2fa81b6867313dc947432f8b121c7a09fc13f20710cb62328ece859b01e474280ac854340347f682bf1ab90a5e6ae828f9faa0b2480642459aba3f5415e8fec844f43fc3718500827f0e744af407f9ce605647ce40098042099c03282a9052e04fc3668245018a15340cf839d069a002402e801d07d63ecc11387eb0d0203bc0bb807f12a104fe1228267018a1ea40248065226e04fc07d4245818a065c1338021042222bc03241a181ea0842054c1cd207d007e02480fb0342007c05441a180920734062821f01531d4c032405386ba0b1c07d82a70092091403286fd0c6632147b2828f1f2a1a2c16b82cd00963c543a68053069e03ec1d0809b015206841f2428f81f60914032863307421a0438688750f7a0a3c04d930701510a3e07d82a7048a01943198d9701460ce2122c0fb00920ecc3a480a119ba44e402e40a981f60a9c04d80490ea60a3c05480650c660914867884f0cdd02a60e680fb07420a9c04d80490ea61d3403286331eca0b5c386941510da0db482280a8851f01243a6864b0141095e16380490ea61d341a3828f04b60cb41d7825725290a3e31583d105420cec0e6805d051e5044197433b81f6019410f8339a19a0312150c0a1229a017415081a125dd0cb61e880490ea61d3419681cd00ba0a3c197c3f7282d0cb60508cdd01f50c861e782a125de01940628633206603ea0a4c21102910c7631989b0828303bc0a042fd85fa0c740cb80250622192c153886713410bf60cb82fd13850c760cb89b10eae0a6a18cc2a70cdd087e051821e862f0a9c433429b853627142b7831724fa197450d80c30c96385a18bc92f22be27144dc89c30c9627141e48729110e1dc415493548627120c26b4311938a0a6e96f8196843f087c14d8822861b3e1c7b782bb1ee50c161bb886885fb1d441d992b126222bdc32e81cd0186286c3278e1685f30aa415389ca85ef188c80342f39c1636f42768df285e337bc6f982bb1c090bb6117859a85d336ac173cd9f0576368a16fc17128ce4f544ea42cf845201dc15380fa802f005c31e422985520082111c2cf141502d6114822301690b7680982bb1fb50ade2b8885a84bb097421e41b7804e0c3c3fd418d801e10aa08fce6f1f4a13b47dd403380860394035816b0066047a0c2c2dd1fe105ce2aa801724ea18f2025c13b1542012c55d940b14ca06343e98a0b014605e49588ab90dfa15cc9d68a9505ce0d743ab84010d3a073454383cb056e18cc1f2404b82762a841ae818d0eae100414a81cd05620f3c3268a6500962ae41d48633070d012e09d8aa106ba06343ab8401039a0ac4532821f0522012c5eb897d150e282c55a8a95074205e4854413b827618ac15480df137a06340b98751052224bc9818a8714ca282c174818505e22aea0b9c0df137a063455c839f02e62aec45f808305bd05ce1cf82f715e904ee15480df137a05cc04181b715720e7c09d82df81be26f417b818d0f3a005454a8ab5065e1cbc0968792836f037c4de82f7031a1d44148892f1bfa2a1c5328331036e2aec0808a770682226a0dbc18d0ea20bdc174895d141505ce0c682a9117e04ee9788aba81bf0f7c0c6812114160ba455d818d01be2ae41798a6507be048416f8a0b02f20bdc3ce8015052206dc0f98a95156a2a1c53b8341018608bc5e388ac81bf0f7c0c68121141605cc17c8a650e120aa41768abb01be04ec1558c4b011e021c87c874b002a3dec1178ab481bf0aa417b8a7725121fbc3c2834101bd0be617b82f9233505ce03e813b14ee0f1c1ef818d0242282c154839d05ee1cc403e83df031a0484505854d073a0bdc5bf818901de032409d870907be06340908a0b05da2aec3a583610f3a005445f8173238e2ad40f9822f1bed04ee38483df031a048450582ed15760bdc89b8a6505560d8409d42f98e120aa41768abb031a0bdc1ce87970fd60fac1e282f085ef0f7c0c6819f034a282c09089bc85e71d1c49742f18f3a2a52174c39d05d22bd2176c2e9258e2ae2174c3df059d01561eb805485cf0eac1d489fe85cb12cc75842df89664d1a16ec84720450b4e77b8ee105763b72168d2750433149431f926f087908562b885030a4a4bf493a40678ae208640338214859f067c550403788ae00da164c455006d0b1620c8036857f114c01b42bd88a200da15dc44f006d0ae62198036856b10c401b42ad8c2600da13cc611006d066e13c8efa830b066c0c2425584aa1ea20f9c01503e5072619f81c8854b0f7c01d429f86c22f6a14ec4fb0cf906ce2e981b2852334ec04a42658a9a26fa042c00f010906161978184838f043413241b18aaa425c0218870821f006c39e405b925a458200ac291021e15d423486cb04ce0a7402d918d09760aa415291530aae00545b08681038e016c25d8557021e1b2c2ba918d054a00545b081b11835071e004829e802b11a41529153053a016c1548575002a071a152c2d100b50a8e25885190959016e14e8267021e11a402d9153003a01940cb82f10319071e0618247165e370a02dc29d04ce043c234805b00ca03140e3818c821f0a44234810f24360a5a14fc065018a15347d9429d88d20082087c29108d2043c8a981a285333a7c75981ad1e0d043e2348291021e) (ReplayFast.packedGroup 6 0x1f5c3ea91010f1606fc0008003239204cc73041c5811e05bc02b808b11c60c6427c8fc4835b02cc1a9410d82de12ec872810505c1019603191c8809b11940d68065009a08340c981fd0412023c08681c5000e0b147f881d7829e13247908e3b1dce05ac19f41ad841e11947d2410d8dbe1ba41194065841e0cb40fe806504d211940d68eab021a3bfa0d6c6e31dd5043627586b1061217d40eb87b110521afc33a82330dd23ba2032c61d0c320434106819303fa0824126808f010e022c0b784eb06a6042c37186e900ca3bfc3ee802b02fe0b3c260803106920d44116877f1d563a640d68ee886a3446c260863886933c5475281ad1d91013602686df0dd21194119405f80be4722026c04d08ca3f2a026c35106a60834315804d03fa083c104824d011e021c0b784eb0dc60194167836908ca0d221b4c4eb1f363cec7d184f90cea06dc73643518c3a18640fe820f04120934047808701160d4c1a884651f350d4e079819c86a304340b784eb02161b8c03287dd005605fc16784c1006208b43bf83499e3a3cfc0d68fcc868702cc37c433f8b6a39ea197ce3b1c720aec72043218576405208cc3dd02310c66079817f211d0c5625d90e485e7403c15d8fee85cb3f447f482bb1ffd001e1c3800685bf0e0400342d1867e001a167c32f000d086610c800682e705cc00342b785a2001a10ac215000d0a16a3b800684bb09740034281887a001a136c2e5000d09ae15b800683db07b4003426785be001a03dc07b000d09861408006836306c4003425984c2001a033c067000d08ce119800684af2064003425584b2001a129d26d000d07ce0f98006849f1c6400341e383c6001a126c26b000d091e5eb80068203040400341098212001a090c121000d090e4658006846b1ddc00342298b72001a110c79d000d087e5bc80068423133c00341fb906a001a0f4cacd000d07861368006838b1ecc00341b984a6001a0d5cd89000d06a6a378006834f4cdc00341a398be001a0d0d179000d067693a8006832f4b5c0034193a5b6001a0c7d0a3000d062e8bd80068303458c003417d9b8e001a0b7c571000d05a62a7800682cf15cc00341658eaa001a0b0c4b3000d056e3a8800682971d2c00341498b26001a09dc58f000d046e2c680068217162400340fb8b0e001a07cc555000d03de2a9800681e7154400340e39ede0b246a340c585fa08d2060c64b062102ce3ab80068153168421540a194da44dc5634095a602001a03bc0070a6214a42c7853b072614dc4654065a1fe46b202ec0b3120d014e0d28996809301bc901403b88e606e2010c0c101c5007e037806b25f900761178e7a8013004400780410c41001e01d8197001201dc00f800900921d4c00480490e9a00241af82cf00420fe41bd8077000e007405b824724f642b485c8052803b0174062800900ee007403280a11f620952010c0210011017616780090092056c3a6835f16b600861e980c3048e19740d58de4803b03ec89b806480130024010400783f60d4c00e803b012a001c054818e800f025401d80f30326007402e821f000e0312079c09522ca07ea04ac01d00ba01dc90e80c5012a087c07d409586a2046a02ec05d012a019202ec0090092059c0b7400980920f7c004805c801b1a0c079856b086a13c400684ee8013025415483df06a600741cc80092072028201dc0f7004203dc024803b00bb00243ac403b80ba068c07b810b144a1fb418a87eb0f2e00ec0249345018a0684004836d01f247bc8a0410b8662007201dc0f700ba068c01d801d0662008201dc0f700ba00ec18a87ed144a008201dc0ef00ba05a402e80ef00760594095834b018100ee01d805d01de053c0d4816481f3020c0b440f780921d4c01d805d034603dc0858149018a019445491370f2a411407c914d01f5042e3a6804881ef00ec0b0805d0346012441b801d02fa21f4127405d833203141a98161033203141a98049007620dc0be824f27ea21f40258c6b003900ee0a7803b018a165410881a300ba03ec15382430146007c0a5802080bb053c01d8595018a084400a804900ba1d4c03288a90f2a41148a6824c80bb00ec0628211002a03dc01081a705520cc408593e3027500ee00a80a1009200ec3a9809506a60084a22801c8077005405080490eb2019402e80fb000e0a9c319801d007606040be828504ad060600a81e880bb012400a8759030202848a6832100b90586012834281c70dc469640258692038c0b0834902b600943e98147055e0d7432e822082c3287c1a4415b86921d5c0b940c187e63b4c0ad8e54817701cc20e80d305e500ee00e801f00a50026004822906a6068c01d8197002a099c010818b00ca00741cf833107da1fac824903301f618cc38686850d120da41f687ef10a21c8418186cd1dfe0c642f786470181002611483530346058400480c504ce00840ce83eb0fd61e5c824801d126604ec0328b7f20ba03bc34081c50175072615581e0836b0ed402a81c90e0e06d21c3c12104450e06261843c86ff34ac20081f50d190df67ec8ff1057640421a9c7a906a600ec8a94373845e3fd21b8c8c91a9d01fe15d807e86df08bc7f5436d809624cc00e43698352264a1b3c22f1ee503de00a80f68437086c77d4363a67a192c8524353834648748a99033000d0d3e241805109ae4ca21a4c2b1003d))) (q (q (ReplayFast.packedGroup 6 0x5d2015d2ab022e05a440d8429048a091c0a58359173a441c3548bb7114e444482d81710236080424782fb021203ac25b88370d6204ac035802b013202dc12b826704a21914117856b09ea0a8a12bc65d0585019e033828a81e303c477b424782d22e7409d424586b2416c1049106847f451c0864221958e00540f9822104ae051c54d812d003908f62d58713051108ce89d8f4081631be437d928f016200ea116c3211fb906860a480f3034220dc168822f1fd1089e0458017018101868a390330566446c030422385063d52071c2b32236038a0ffc921034a067c50d812103fd062e0e9865d0166195a074c1991419033e800802d819e00b412240cf892235746d680d51df102a602880e910e25022016c0a9005a105c14b40a9815217f4371901b0dde3edca2986e90602381c27590f30836080c14c80cf1ab902a61a99452806303cc09d402d8152403401880a9005a3394a2987ab001e4ca41358483031500c60548fdf0bfa491473b945309d643cc7a280f3005a339401884f7203606dc33a8fe30dd23f92018c16f051211f430e8030805b33d465885d3005902a60548d5c843303cc24183388153086480080a900ea124470380c91b5902a68008ce719ca05bc11e90f31eb212446d6816f09d6339c67280f3090614fc27b84f920363a2418780270f621e3449380c91c86381c02880a90601063687d84430b42063210cc60f051d07ee16e8ff2820317e42e786c1020243d20f5c15f02b238ec63d8e7a83af065c0eb81eb057e3814138900e83d7346c1388d5e83af3fbc1388df2838b358480a82c91fb906ce7df81631ac5065e7c38d47057e3dca0b6c92d223904de88d82b3061904ce0d98fa481c7038c7c3411983320694510410d9a6e3bdc1648edc81e334dc15f8ee08163461c0bb408b8c9604a2031c003085a05bc079822900c612ec21f828503f6015c033406386a602cc090808b000610b41a992fd02e2010c07780630a0e1b8c16982810a6a086400a824700ae05bc0a784db058e1b8c35882230252192c84e888310a202c43158caf0cd60aec7eb40b1a13a21fc3cb842d2752026c90b82f101622a9c2a485f1140d02c615482b5085a429c18682bb032e07d47398f41194a0f8468b82732211022e126811906a60434111806306a604640b780b1002a04a4325824700ae000c2168133055203640458aa705ce019c503867f0c5603c2099c353023205bc0588015025205b40358859000604dc31593a9044e04cc0d94137a5e250945484133826e01ac001842d00ae0c34099808b005504ce0b58003029e004403381f50402071416e40b182da01ac0b58057000610b40a780412286238c03381c301621ba416e81b302660c3410081f5038904ce1f18132838b075c71c8f41038a3c7a0ebc2bb1e4a39047ab81c585aa17aa0d9cfb5032f0aec7ce40b18dee083405882a902670a9c5304119826e01ac0b580af23790436001842d00c60b4c0b586e90c52012a06dd48f037d018e1b0800310b2105c02381b30bb210ac924905901e60684248848302de015c0d68063085a019c14084b702e203bc3ee8015215a04840939063243e088c06d81290c9636bc794823f202d036e4ff854b099a204c822819f06c9019e0b788e309f60c62031c04700c50196059813a809b3ca47dc92251c89000e0b780f3027602cc001808701b6019c0d98361009a0192033c18b032e12ec241824280cb000c0478859010e022c0b7842b249203cc2d081a10922120c02b87dd005611042e482b30f7d013604390fd00ca0484026406586c2021c00180db011e022c0b780f3034204ec16784bb053a018e0d990590ded01360b780c304d2021c87e808b06c2005400180db011e053c10c8067056e05c424782cf230e015c25d84db036610ac16386f7215a49bc03181f5009a07ac33386651fed018e032827900c63ea473f91091e9d01967a68ff91f4e4cb473e406384f2198c7d58f5122123a02026cf791eea198c7bb400386c20054123804d049a023c42c8087011606b402b810d00c6000c09482d31dca49bc22386f700ca487a001c087011e093402681ad002a091c0798057021a0d8442c808b029e000c772926f21e6111c37b85ab0b420194357833b058e192c7ad8fb9203e017c704400380c6000c043808f049a01340d68015048e05bc0798057021a04ec1b0808b029e0b4ca1c8fa50446192c08c81330dee3fac1798ff3215a1abc85c82c706760cf4178866900be0c340fa8f4a8267192c04782c506c23e9435886dd213a220c3b682a301a60c340fa820103ae0df208cc16f287203cc08c86cf0c720cec0e1844111c60b7a08cc16f287203cc1b086f70a0e04dc22080c30676420c5a6406582de03cc24287dd005605fc18c84c109f207540b88b4d21060ccc08c4063835a0482001c1ad0242021c047804d02de03cc02b810d02760d84045814f038a05c4031813324de43cc032800282673f1c2838f6d0cd2199c19e8caf1f9101960b786f704920bd426d406382de04ec0fa820100061b749378fcb1f363f1c7388f3f1e3a0b5c12f400380ae05bc275850704923b9422384db0bca0b1c0018e751e863f840328f9e80070ab40018fa11f463cec73680630c961662001c1330006396c0328f0e82673d1c7f38e790c9e4422001c00306120c2c7304003866a) (ReplayFast.packedGroup 6 0x9c2318148804f00c4017802701e604ec097816f230900c60138e91006200d4107804302aa0564717404384723b6201ac027000600d2018c02700fa00c401ac20f041a100403f4031804e01f4107820d0086523474884671db23dac0698dec805f05240138031004e117c016c48f01e604ec0b783730519009e80480571d2200bc0e28cef1ac2405415f8ff5006a409c241848f092243cc0168db11ec2009c3d79101037a03247978e0d035609ac03a40359ac20afc7fa8cef00ae0862017c035085a029c01788a327ba461c0289329050a026402e86e7204d00be01a842d014e1244748835300be017481386df290e40940178f2f0406035a017cd611b6200bc77383071a42035a02fc59b00b3006417e4035806a003c87f8ff4806b3fd4a298e91012648e47068d6100b213ac0b780b1006a1bb436f8fbd204e14148c6830b098643cc7b0805f227617d416387b122fa3b6c7238337024a0a94093403589d648e481280a5204e521c01a8f6103ee079a01acd611fba00d491c8c7481633a449ee86e70dda409c052d0250cea43cc0db8f6081274ca4241849100ae48e4a298b7d04d501762768e908027004c02081b08017002c002820f041a063a005c005041208340b6859b0016024c039841d05f2189c1dd805c8127002c1888721000a1864049820d0dc61b6c14d90af05f203047c54093800a07f4107820d02da0c8c34686e3285a002c03fc29b05f23e42005c16d000a07f4104820f00160c8c03f86e30dbe3f747978fbd1fea3d84812803f018d01fe18183231cf639cc7378e5d1cca1b7c01f919d094e3a32005c59b000a07f4104820f041a051c0058e7b1ce639a472e8e65057200fc2e68e8300fe1ebc88082eb246e3a2424b8d7480ff329c659826904ed002e2cd899700163c547b18f731ede3ccc2e68331007e036a036c31d138500a60bd84911bfe46f41db831300510116322914702fa0114325804f8332284a022c64b138900f66af86631ab500e6671804516dd001600282d2801704b41548a90800b001406980d900160bc404982e8801700ec069904705e10016172830d007601fc2cd820b02660014100803b00fa46ec036893b041604cc01e803900160c6c02782bb1e9500e673d82bb1ce5002e3d791010076082c099893b007a002c1738497067a08bc2de803b00fa46ec7e28cc31e4200fc92181bf1fea0df416384870b8e1364121400b8f5e44043fc803b00fa46ec1178fc51e42170401c800a807b00ec03e91bb00da3c947f58fd31d0e3d5c2e6803f107a1ebc3fc9101001706fc163841f0b8d001603f859b06de02c403f830d05ca02d405d8fc501c23c8488582d50f421e943d3865f0efa1e2476d80e51e9617b416980051fea0b9c24b833d05ca042c07d8cc3066a198c18183091fde07ec30086dd0e5a121c36d85e30b62071a002c03d030603fc002800b03b22e1c05240e5861a07d401d40e18076080418640bb80fe0bb2058c03b061a082c0588132816b38e415d8e3a80ff00ec186801905fa082c099807f01630b4c0af832e80ff0c3401d8019041604cc17e893b05a60564743807f03d502662cd81b901c101ce8a3807280cb03cc0324087811e018c8c2801906ce166a03ec16b0005019e084811502de019a01bcadf267a2a42015c9410007023c015842d00064612015c1a100c6005c00c859b0062042c0a7814b06c205c402180370c1e1ba4371818500e6047c1138129045e01f404c802b265208940808087041a0cec05d409984122a0c16b813080fb0f8c1b1403786c205c4018814b02b6068403180190b3603ec02b814f006e01cc37b8227230e07ec1f88087215a42bc03e810509b20b8203ec6af0206044c2628318806f0d840b8803102960684031810b01f6015c3588099006e30ac241853f06264c8201bc41700c6005c00c859b00fa04a4117909d1102201401b40998d62052c00b80190b36053c1698227025215ac1178111213900c6047801900624614026c3730b3500c6001819d085a18da00cc181006200640b2835b07660ff41e980c3032606b40d18497091e0834047918501d500c600c808f022e02c402690ad035a00648c280310132100c059822d1ff9026608b835b0bba02cc37d404d813206b400c8117230a02c40c98017009a04ac07582f1008207d40a6860103160f4c05a8292809b064c00c8047085603940c9811701620abc0c9812b06b60f7c0a7865d0166062c37d84dd034e100c02641a78cba100c70741698cba100c6fa4099822e03cc00c81ad0162064c1ad812b0166477409d899902d214b427482ff06fe01ac0b580bd21ca124404c416987060dec0d3414d86b60d0a095c2af0185045e0c9820d003103ae17882d301960ba2058c0f303d900c6157819280330d7c0598031003206b405840e58bc2492401582b103a100c61af80ea8033064c00c812b00620d141e881a706f207dc18f4019825600c410f80b306be064c37a817702ea09848c382bd05620abc1af817502ee03940d680170cba05348e3801904fd00c60c98031022e0d140bb8175016609840534117806206b400b80b306be1b7c0d4817702ea039408b8699029900c60c084910166073415780310186059c0f4827f129504ae0958461030104ae2fe81ad1a1a0b6a08bc0b304c504260b783150852019a075c17704c2)) (q (ReplayFast.packedGroup 6 0x14b400e80010066001400780791d0a5062007c01d00020084019800f003600bc07d80351e0100be1c28004801f05bc291852d040e003c26f86eb005d00ce0108001003a01ec0b7852f0a4614b40199185040e118c8f684df241616a4350826d03c6096c0e7838b042500ce0108001003a006c0b782cd02de00cc37d86f701f60e1494740338396137404b80fb27b90086000801d003605bc291852d0bfa1194a29845d21c2137c03c86ed0041003e0b78032800300740078001006e003c0008039003a006c0b7803b015a092c6fc90e121c6185c37b403b86ae003a01cc01d003605bc90d8107028a00dc1ab8020806f05bc8c28465040e118c2378a968003003c00e801b02de000490d810705de0514010806f02b900060078291003a01ec00d816f228e0004496814700f205140408d3f193a3ad416590e1015a0ddc2d4861708c628e40f8820128220902000c00102a60bbc10b4001858e01ec0b7918508ca081c231846f23da052477f85e50dd63bdc8b88ed305ea3c8c2e193d1108a210c880865f037e000401f8232801f007400d816f001e00dc8a381230072054c8b8918508c61bac0a44039801e00740b7814700f2020469f90e10b56168430b86af02b60d2c37c4037801e006c01b8039015a001437581e0807300dc90c837b06ee148c0c883ef001e007403d816f230a11940248463242e052414982b30cd900de007801d02de171c87085ab0b421abc0ad93032176125c0a4400f803a05bc01b80390b8e3a1487090e321f6185c37880fb1dda006c0b7859b17c2003a01cc01d0036148c296921903220de401c815301da01bc0574039803a05bc01c4037803a006c0b79147024600dc01cc14701022f8469f403782de054c8b8918508ca0124231820b04dd007600e8eed003a00c607d8f00803b00740b08030806b3a440ab8d60806305bc2cd814900621b9417b80338696051a018c01b1f5e057c0b1815902de38fc6ab8c7b1d050076002816f0b3600741178fa4803b001400d816f0b360564018816d003900c60b7859b045e0a1a00dc16f003600b60f0804d004f00140b784fd28a61be200dc0fb00363bb200fc1a10381006e4dc815b1386059c4e2915f26a226c200ac1730032053c0458129006e067402f400f80a63a0a002c005029200c4007800503820d841ae80150b360b94023809100d61b9417b40158062003c00281c106c20b94023809100d6007c12e400586c200140078031003600540078031000a02cc016803a8037003c01880050076006c24890cc8037003c0188005007200ec014816f01f6013200ad14701e10016007803106c20d2c00a948d008e460c10a8004802b003c00a836104160d740fc83050036011c048806b00660854013859a806712446ff402780e61b94026401b86c2082c018800f000a0c34178801b012201ac10a401b8082033417440158186005400d80f306c2003c01880f1012a19740eb835d165e451a00dc015041607e46ef80f30035005600a802706c2082c188835d0e42189c32e88cf1f15009e00a800f006200ec1b083110e42123c248865d119e0a846d7803d0192382200ac35d01e600c4007801506ae082c102801b004e00141698137042a046401983ee804f123c1614015829e003c018803b007200540f480f10052046200dc0950cb900560078031007200ec0a780f10232005407d8028802b053c08c821100c1003e018800f06c20d7400d8015230a038c8af810c802b006c007835d06ae0d8400a845f03e634fc8fa90fb00ae009c07d8029021e451c0a9809280370d8401a845f06ae0d74007801500ea0ca402b848f1a7e110c8fa90fb004e072407d815b0052043c00d4035801e0d741a5835706c200c419480751a7e461422191f5130a16842d481c9052a166c0e2815b021a190c06780350622017456c859d0e7e272201ac19b00a6047200ac031002a025c00791f500ea45ac24d8da6802b4614007c24d06960d5c1b0835d002a00c41a986e50dd6015c021800f00a200d40348485049201e411f820b046e23ca034c031002a0d741b0834b06a61b9402b83570dd6010c0078051006a048c0b7823d00d21dec31c81e5047e082c4798011228e02fc6e6862904760d02034c031002a0d741b0834b06a61b9402b83570dd6010c0078051006a03cc2528069047d00d6079816f08be123c248848304b21f74155865d00fe01e401a91470127233c77d407f8cba117c8a381431df600d44674051801e0d841ab83530dca1bac02b80430696014403c90f90b4201fc04991830855024e1b0835d006208fa03fc05100f23b94018835d06c20d4c0ad800f00fe082c161405180620d741b0835302b60d5c37286eb00ae010c007807f024605bc028873680ff123c0ea8447047d01461b0835d0652006c22f80692751006e0a980cf06220be402e859d13f204fa007c36106ae0d4c37286eb00ae010c0ad80f306960d7400a83292066014400d800f00de01e42e388712432054c24b839706220be4067805d12724ba202ec9f10c66272a028c35300ae05bc1b0802920660d5c37286eb0086056c1a590f903aa014439b84c3015e4ea2028c16f02f603cc27c82cf090e460c0ca404381e605bc25d8235127a0c641938b60806b05bc28282350152054a018c3610dde00c4377835280630d2c0a38026805f) (q (ReplayFast.packedGroup 6 0x2c188800d85f201b497889b8801743cc0d28aa71552298432580890c66086c1188323195e033a003c007000203e408d8095002200548198229005203140058009021a491415e40098022002488e400b8002020c07c811b0276004469b800911e6002c28386e305a5001e0068007001e008450340078002001c006801b001e00845538229000a007c5bf80ef02ee018c8c280250b35007e007801b154e44dc53087210c96008c3ca904510124c7c54888590b3602e413e400d800e00ac00c8001003e001c00d800f15522b1c154800d0a9a08a40028027027a018c16081bb02ed009e2cd8d3f004b08bc770401f8032284a003c001003e0c4400d800f01e608a404a811b04422aa4509854d0552028410e8a8f2106001a00fc00f0e42192c010801f0047030c32e89211ba500860068af4803f0004079811b002a006c0078aa7001e281c4dc881f14c2153432582ab21062a0c07a8cd5215629343ca804b0d0241140ed931f0d622a4444980430fb2356200ec7950f361e7c822885110f21c94338870f0d62183c1e0401b800203dc0ad813a803303cc04a40138cba09fa006c39d001900260048012802f15342f8401580ee309a008c0190241003e032800180020044059800f2041004600880010032059c20183d3008a0054000400f800207a41e9800f002b00944b6400f83d2000400c816f02ce005c00780b3002a481c9498999068e094c1bc805b0445005600080b302de01640088199002a006400d8147140a04b4748401b800202cc00c816f252626641a3805b0649005e0b7800100b200440a88167009e066400a8019002e051c90388dd1409005e00080b300b200440af83471f79003e000801102de01640b3819903d2003c07d927d13fe006c90386d112fa43d400b401b801e00440008059033207a407d927d13fe059c02780151c9a1adc502897d068e0f6400bca110c66392200ac01102de000402c863d01d1004600080310301003e0c08000800f030c32e840303a6374a000c16f0002056c01640018002059c0b78017000e284c503933d110e1dc41e482a9001a0f9c19480030b36003c5018375140a04d409c88830eda21fc82492f10c56192c2968a110b5e4d440f180bd13fe09f405b81c2801f059c0b78001002e001c5098a07267a221c3b883c9055200341f3832915ea000c43f904925e218ac011860f173a0a4406f8a110a921c3c00d868101f61bdc33c8081003e039c0e0400d873225841488a02800f05bc000859b02ce158c298852f0a5a0034554864b001e2a9c18b8a61000e004443f880b24561ca49e4909d069a0f0c53986b104ea01544a18a832156012c01380bc8023001c006800102ce2aa4325800f154e0c5c530854d075605bc00b85230a5a1e5c82482650312061c5c48931013603bc3158359259202340d58aee800f00340078aa70a9a00040b781671552192c2cd85230a5a0054003801d002221fc44190490eda2e2482e862b0d02078c271827d01de032c2f8401180020054003800d02ce2aa4325800f154e0c5c530816f0b36158c297852d24561ca49e4909d069a0bfc1e18a730d62250c05e81dd00220c7c1bc802110ea1db4013c43b015602dc136827c80431fd45c48a610c5610ec15581ee803b000400a800702de00340078aa702ce2aa4325859b0a4614b43ca879f208a202443c922b279242743fa8b8920ba0d3417f8a730d622984315868112861bdc0f184e3017a1eac117827d00fa0aac05580d0802b00340078aa702ce2aa40b780010b3614c400a87950f3e411443c922b27921fd46518a7314c201545414015801a00040b7800f003603ec2638aa70a9a0eac0b38aa90c96166c0d78a8306b2000c00a85f101de05dc035835502de166c11790fb1fd1006e0b7802c802b05bc297852301360364895862b0946023407d8161031a0132007c167001a2aa4325816f0b360a44541800f0036095402580150e55006e0ad80cb004d00560b7859b001e056c0b3800d1552192c00085230f2a1e6c8228851002a42741a686b1004e1be40698e14801f00341488a830746056c0b38aa90c961bfc00088eb02f205bc2cd8563001e1e543cd8799208a21443e6881724561ca484e834d06d61ac435a86b301ba1bd437c804b0d02183c25c854b01fa27bc17184d30ce219ac23d803f0b9a1d9c175400f8522056c006816f0002005c291852d12621f843508a610282138a006c2a9033e0e7481c800d033e00040b38531001e2a3c1488ac701420ed402a8803080629fc0e987c30fd609ea007c167000200341a6839d033e0aa40b7859b00361fac405874314fe077400780a108764c9c15580b70c8a021c9f3827c801f0b1c000816f0b36056c1278021001d006e006819f0002059c291852d0f2e24cc0258265158e056c115400d873a067c154816f0b36059c291852d05821fa43f587ef208a1e5c428933d153a003454789330656012c132801b158e0074002822f02b61a6c0408fac801b059c154839d033e0b043f49045267a2a7448887eb20921e5c40e8939000205bc2cd8b9d0522037c56384b90a964ed446b8fb316fe027c04e862d0c5e0032013c29115060784127827d04aa2984405804b01462242010c08f02de14bc2918161010a494414f401d8056000200dc1611179000e0018174801f009c1b9400182de) (ReplayFast.packedGroup 4 0x1c0058011001e000400c812880030004007800b0022002400d87210c9608a4001819f05520d8c9788a110c1e18cc4ff80050556030c0ff865d1c110016043819680070004005800f003600443908229000a000c02b80f30236192c0048aa7002a3ec45038a610a9a0eac00b809b01b203540c1912b0c56004c00e908b00e20cec0bf8319001a00040029187069e0c4c14e86f6803b00041148d1b00c601f42cd822f1b6d004e061865d002601f46dc40178022192c0018fb114c2281c390801d263e2a4442c859b045e09f440587972092005c82e801f018605a200fc8590b3608bc09c81b508762a0c8a182d91b35007643f88830f2e1db400b827d01de166c0318176802b000400d800f154e002c0088229000a192c05b80d30196248450388670a9a0eac530843b15220f3400e801701de0036155808702ed002e00d800f001a451c0d280f920662a9c04a8a6115520a9c0ef40098002002411480048013000400a81a5029e002c03c801b001e451c55380f9012a2aa481982290c96298487c80091dca18cc0ea81b2802b002c006800100f2020400d822900ae34fc3d590f900ce018c11e84f90dee16840bb86af0632044a006c01b001e0c448af800c8017003c00191470002000c00d800f01f2025409d90330452)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32832 : (runProg 6 (evenMask 217) (s32832,get4 s32832 0) p32832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h15 h39 h44 h56 h64 h72 h79 h80 h84 h102 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R (R (R Z7798 u40 40) u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u84 Z1027 84),(R (R Z5059 u15 15) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1657 u80 80),Z6276,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2612 113),(R Z7150 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3883,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1180,(R (R Z5235 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u109 Z1917 109),(R (R Z6468 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2946,Z7366,Z2946,Z2946⟩⟩,⟨⟨Z486,(R (R Z4231 u15 15) u79 79),Z486,Z486⟩,⟨Z1359,Z5537,Z1359,Z1359⟩,⟨(R Z2236 u108 108),Z6680,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z671,Z4551,Z671,Z671⟩,⟨(R u93 Z1489 93),Z6036,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R (R Z6939 u44 44) u80 80) u108 108),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3393,(R Z7662 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u65 Z28 65)⟩,⟨(R u29 Z1051 29),Z5104,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1749 102),(R Z6314 u80 80),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2708 113),(R Z7190 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z259 8),Z4079,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R Z5261 u15 15) u79 79),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u102 Z1973 102),Z6528,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z2984 124),(R Z7408 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z507,Z4322,Z507,Z507⟩,⟨Z1409,Z5636,Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R Z6747 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R (R Z7532 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u8 Z792 8),(R (R Z4904 u15 15) u79 79),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u29 Z1505 29),Z6082,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6996,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7693,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z5142,Z1116,Z1116⟩,⟨Z1811,(R (R Z6348 u64 64) u80 80),Z1811,Z1811⟩,⟨(R u102 Z2780 102),(R (R Z7272 u44 44) u108 108),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4142,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z6573 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3024 u60 60),(R (R (R Z7427 u44 44) u80 80) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z558,Z4402,Z558,Z558⟩,⟨(R u124 Z1443 124),Z5733,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,(R Z6817 u64 64),Z2329,Z2329⟩,⟨Z3261,(R (R Z7590 u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4932 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1552,Z6130,Z1552,Z1552⟩,⟨(R u49 Z2525 49),(R Z7069 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R Z7726 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3855,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1144,(R (R Z5211 u15 15) u79 79),Z1144,Z1144⟩,⟨Z1850,(R Z6420 u40 40),Z1850,Z1850⟩,⟨(R Z2839 u103 103),Z7322,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),(R (R Z4201 u15 15) u79 79),(R (R u8 Z379 8) u40 40),(R (R u8 Z379 8) u40 40)⟩,⟨Z1330,Z5452,Z1330,Z1330⟩,⟨(R Z2184 u108 108),(R (R Z6630 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3082 124),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z579,Z4487,Z579,Z579⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5976,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2365 109),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3325,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z969 84),Z4990,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1618,Z6184,Z1618,Z1618⟩,⟨(R u113 Z2558 113),(R Z7110 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3594,Z7757,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3680,(R (R (R (R Z7802 u40 40) u44 44) u64 64) u108 108),(R u1 Z11 1)⟩,⟨(R u84 Z1031 84),(R (R Z5063 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6292 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3946,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1195,(R (R Z5241 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u102 Z1957 102),Z6476,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2964,(R (R Z7378 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨Z492,(R (R Z4236 u15 15) u79 79),Z492,Z492⟩,⟨Z1369,Z5576,Z1369,Z1369⟩,⟨(R Z2240 u108 108),(R Z6700 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3158,(R (R Z7482 u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z695,Z4651,Z695,Z695⟩,⟨(R u93 Z1493 93),Z6050,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2475,(R (R Z6952 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3417,(R (R Z7668 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7845 u64 64),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z5116,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1756 102),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2731,(R Z7197 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u102 Z282 102),Z4099,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z5267 u15 15) u79 79),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u39 Z1996 39),(R (R Z6544 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2988 124),(R Z7413 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z511,Z4332,Z511,Z511⟩,⟨Z1413,Z5646,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6768,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R (R Z7548 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z796,Z4914,Z796,Z796⟩,⟨(R u29 Z1509 29),Z6096,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),(R Z7011 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z7700,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,Z5156,Z1121,Z1121⟩,⟨Z1815,(R (R Z6376 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7286 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u8 Z354 8),Z4162,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1309,Z5418,Z1309,Z1309⟩,⟨Z2156,Z6582,Z2156,Z2156⟩,⟨(R u124 Z3030 124),(R Z7431 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z562,Z4426,Z562,Z562⟩,⟨(R u84 Z1447 84),Z5742,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2335 45),Z6824,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3294,(R Z7596 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u84 Z924 84),Z4954,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1557 29),Z6136,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R Z7073 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3543,Z7737,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R (R Z5217 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1857,Z6432,Z1857,Z1857⟩,⟨(R u56 Z2853 56),(R (R Z7336 u44 44) u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4207 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z5459,Z1343,Z1343⟩,⟨(R Z2188 u108 108),(R (R Z6640 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3089 124),(R Z7458 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4507,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1472 29),Z5988,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),(R Z6882 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3331,Z7641,Z3331,Z3331⟩⟩,⟨⟨Z980,Z5001,Z980,Z980⟩,⟨(R Z1629 u64 64),Z6212,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2577 49),(R Z7120 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3614,(R (R (R Z7769 u40 40) u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R (R Z7820 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z1036 84),(R (R Z5071 u15 15) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6301 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2634 56),(R Z7162 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4055 u15 15) u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1199,(R (R Z5247 u15 15) u79 79),Z1199,Z1199⟩,⟨(R u102 Z1963 102),Z6488,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2969 u60 60),(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z498,(R (R Z4249 u15 15) u79 79),Z498,Z498⟩,⟨Z1382,Z5588,Z1382,Z1382⟩,⟨(R u45 Z2299 45),(R Z6723 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),(R (R Z7494 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4670,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),Z6064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2485 u80 80),Z6973,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3434,(R (R (R Z7672 u44 44) u64 64) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z5125,Z1095,Z1095⟩,⟨(R u39 Z1771 39),(R Z6329 u80 80),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u56 Z2747 56),Z7227,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u102 Z292 102),Z4118,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1238 84),(R (R Z5275 u15 15) u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R u39 Z2002 39) u40 40),Z6552,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2999,(R Z7417 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z533 u15 15),Z4350,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1425,Z5661,Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R Z6781 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3244,Z7567,Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4922 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R Z6110 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,(R Z7707 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1132,Z5177,Z1132,Z1132⟩,⟨Z1822,Z6386,Z1822,Z1822⟩,⟨(R u39 Z2807 39),(R Z7295 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u8 Z359 8),Z4183,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1317,Z5432,Z1317,Z1317⟩,⟨(R Z2160 u44 44),(R Z6600 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z3034 124),(R (R Z7436 u40 40) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z566,Z4444,Z566,Z566⟩,⟨Z1451,Z5852,Z1451,Z1451⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6841 u44 44) u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u124 Z3302 124),Z7601,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z934,Z4964,Z934,Z934⟩,⟨(R u93 Z1580 93),Z6148,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R Z7077 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,(R (R (R Z7741 u40 40) u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,(R (R Z5223 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z1866 u108 108),Z6444,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z7353,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z465,(R (R Z4212 u15 15) u79 79),Z465,Z465⟩,⟨Z1350,Z5494,Z1350,Z1350⟩,⟨(R Z2211 u44 44),(R (R (R Z6652 u44 44) u64 64) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7463 u40 40) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4527,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1476 29),Z6008,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),Z6897,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,(R Z7651 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1019 84),Z5010,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1641,Z6244,Z1641,Z1641⟩,⟨(R u49 Z2588 49),(R Z7136 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,(R (R Z7779 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R (R Z7824 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z1040 84),Z5092,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1727,(R Z6305 u80 80),Z1727,Z1727⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7177,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z244,Z4066,Z244,Z244⟩,⟨(R u8 Z1204 8),(R (R Z5253 u15 15) u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u102 Z1968 102),(R (R Z6508 u44 44) u108 108),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 Z2975 124),(R Z7402 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z502,Z4314,Z502,Z502⟩,⟨Z1403,Z5602,Z1403,Z1403⟩,⟨(R u45 Z2303 45),(R Z6733 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3206,(R Z7511 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u8 Z788 8),Z4706,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u29 Z1501 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),(R Z6981 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3454,(R Z7687 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z5133,Z1107,Z1107⟩,⟨(R u39 Z1784 39),(R Z6340 u80 80),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u102 Z2770 102),(R (R Z7250 u44 44) u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4130,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u93 Z1281 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6564,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3019,(R Z7423 u80 80),Z3019,Z3019⟩⟩,⟨⟨Z546,Z4366,Z546,Z546⟩,⟨(R (R Z1439 u20 20) u60 60),Z5701,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),(R Z6788 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3255,(R Z7577 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z883,(R (R Z4926 u15 15) u79 79),Z883,Z883⟩,⟨(R u93 Z1533 93),Z6120,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),Z7049,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,(R (R Z7714 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3847,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,Z5192,Z1139,Z1139⟩,⟨(R (R Z1844 u40 40) u44 44),Z6412,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2835 u120 120),(R (R Z7306 u64 64) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u8 Z367 8),(R (R Z4195 u15 15) u79 79),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1323,Z5441,Z1323,Z1323⟩,⟨Z2172,(R Z6614 u40 40),Z2172,Z2172⟩,⟨Z3044,(R (R Z7443 u64 64) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z571,Z4465,Z571,Z571⟩,⟨(R u124 Z1455 124),Z5954,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2361 109),(R (R Z6862 u40 40) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3314 u120 120),(R (R Z7613 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z959 u20 20),Z4978,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1592 93),Z6156,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2554 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3585,(R (R Z7751 u44 44) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,(R (R Z5229 u15 15) u79 79),Z1171,Z1171⟩,⟨Z1871,Z6460,Z1871,Z1871⟩,⟨(R u113 Z2921 113),Z7360,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,(R (R Z4226 u15 15) u79 79),Z475,Z475⟩,⟨Z1355,Z5522,Z1355,Z1355⟩,⟨Z2230,Z6664,Z2230,Z2230⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4535,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z6020,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z6934 u80 80),Z2435,Z2435⟩,⟨Z3355,Z7656,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z1023 84),Z5042,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1653 u80 80),(R Z6262 u40 40),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),(R (R (R Z7145 u40 40) u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3633,Z7783,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R (R (R Z7799 u40 40) u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u84 Z1028 84),(R (R Z5060 u15 15) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1658 u80 80),Z6280,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2613 113),(R (R Z7151 u40 40) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3884,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1181,(R (R Z5236 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u102 Z1951 102),Z6472,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2952,(R (R (R Z7370 u40 40) u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z488,(R (R Z4233 u15 15) u79 79),Z488,Z488⟩,⟨Z1360,Z5550,Z1360,Z1360⟩,⟨(R Z2237 u108 108),(R Z6688 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7478 u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z682,Z4568,Z682,Z682⟩,⟨(R u93 Z1490 93),(R Z6042 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z6941 u80 80),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3394,(R Z7663 u40 40),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R (R Z7830 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5108,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1750 102),(R Z6316 u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2714 113),(R Z7191 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4082,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1215 8),(R (R Z5262 u15 15) u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u102 Z1974 102),(R Z6538 u40 40),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u124 Z2985 124),(R (R Z7410 u64 64) u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z508,Z4326,Z508,Z508⟩,⟨Z1410,Z5637,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6753,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R (R (R Z7539 u40 40) u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z793,Z4906,Z793,Z793⟩,⟨(R u29 Z1506 29),Z6084,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,Z7695,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1117,Z5143,Z1117,Z1117⟩,⟨(R Z1812 u103 103),Z6354,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2782 u120 120),(R (R Z7273 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4143,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5305 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z6574 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),(R Z7428 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4404,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u84 Z1444 84),Z5736,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2330 45),Z6820,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z7591,Z3263,Z3263⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4935 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1553,Z6132,Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R Z7070 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3538,(R Z7729 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3856,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1145,(R (R Z5212 u15 15) u79 79),Z1145,Z1145⟩,⟨Z1851,(R (R Z6424 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u56 Z2841 56),Z7323,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4202 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1332,Z5453,Z1332,Z1332⟩,⟨(R Z2185 u108 108),(R (R Z6632 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3083 124),(R Z7455 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z582,Z4494,Z582,Z582⟩,⟨(R u29 Z1468 29),Z5980,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6874,Z2382,Z2382⟩,⟨Z3326,(R (R Z7636 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z970 84),Z4991,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1623,Z6185,Z1623,Z1623⟩,⟨Z2574,(R (R Z7111 u44 44) u108 108),Z2574,Z2574⟩,⟨Z3595,Z7760,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R (R Z7814 u40 40) u64 64),(R u1 Z12 1)⟩,⟨(R u84 Z1032 84),(R (R Z5066 u15 15) u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6296 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4050,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1196,(R (R Z5242 u15 15) u79 79),Z1196,Z1196⟩,⟨(R u102 Z1960 102),Z6478,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2965,(R (R Z7379 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z495,(R (R Z4246 u15 15) u79 79),Z495,Z495⟩,⟨Z1370,Z5579,Z1370,Z1370⟩,⟨Z2241,Z6704,Z2241,Z2241⟩,⟨(R Z3179 u64 64),(R (R Z7485 u64 64) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z696,Z4654,Z696,Z696⟩,⟨(R u93 Z1494 93),Z6054,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u108 108),Z6954,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3422,(R (R Z7669 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z5117,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1762,(R (R (R Z6322 u44 44) u80 80) u108 108),Z1762,Z1762⟩,⟨Z2734,(R Z7199 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z283 102),Z4102,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u84 Z1228 84),(R (R Z5270 u15 15) u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R u39 Z1998 39) u40 40),Z6546,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2990,(R Z7414 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z512,Z4342,Z512,Z512⟩,⟨Z1414,Z5652,Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z6770,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R (R Z7549 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u8 Z797 8),Z4916,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u29 Z1510 29),(R Z6098 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z7701,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1122,Z5172,Z1122,Z1122⟩,⟨(R Z1817 u103 103),Z6378,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7291 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u8 Z355 8),Z4170,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1310,Z5425,Z1310,Z1310⟩,⟨(R Z2157 u44 44),Z6584,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3031 124),(R Z7432 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4430,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5745,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2336 45),Z6825,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3296 124),(R (R Z7598 u44 44) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z926,Z4955,Z926,Z926⟩,⟨(R u29 Z1564 29),(R Z6138 u40 40),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R (R Z7074 u40 40) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,Z7738,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1149,(R (R Z5220 u15 15) u79 79),Z1149,Z1149⟩,⟨Z1860,Z6434,Z1860,Z1860⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7341,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4209 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5462,Z1347,Z1347⟩,⟨Z2189,(R (R Z6644 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u124 Z3091 124),(R (R Z7460 u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z593,Z4514,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5992,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6886 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3333,(R Z7642 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z988,Z5005,Z988,Z988⟩,⟨(R Z1630 u64 64),Z6218,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2578 49),Z7124,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3615,(R (R Z7776 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R (R Z7821 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z1037 84),(R (R Z5072 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6302 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2640 56),(R Z7166 u64 64),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4056 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R (R Z5248 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u102 Z1964 102),(R Z6489 u64 64),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2970 u60 60),(R Z7398 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z499,(R (R Z4250 u15 15) u79 79),Z499,Z499⟩,⟨Z1383,Z5591,Z1383,Z1383⟩,⟨(R u45 Z2300 45),Z6726,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3183,Z7501,Z3183,Z3183⟩⟩,⟨⟨(R Z720 u80 80),Z4671,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),Z6066,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6974 u40 40),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3437,Z7678,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,Z5126,Z1098,Z1098⟩,⟨Z1773,(R Z6332 u80 80),Z1773,Z1773⟩,⟨(R u56 Z2749 56),(R (R Z7231 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4122 u15 15) u79 79),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5276 u15 15) u79 79),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u102 Z2067 102),Z6554,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3011,(R Z7418 u80 80),Z3011,Z3011⟩⟩,⟨⟨Z536,Z4352,Z536,Z536⟩,⟨(R (R Z1435 u20 20) u60 60),Z5671,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),(R Z6782 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3245,(R (R Z7571 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4923 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R Z6112 u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),(R Z7030 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,(R (R Z7711 u40 40) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1133,Z5182,Z1133,Z1133⟩,⟨Z1828,(R Z6397 u64 64),Z1828,Z1828⟩,⟨Z2828,(R Z7296 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u8 Z361 8),Z4184,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1319,Z5433,Z1319,Z1319⟩,⟨Z2161,(R (R (R Z6601 u40 40) u44 44) u108 108),Z2161,Z2161⟩,⟨(R u124 Z3035 124),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z567,Z4450,Z567,Z567⟩,⟨(R u124 Z1452 124),Z5856,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2358 109),(R Z6847 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3303 124),(R (R (R Z7605 u40 40) u44 44) u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z936,Z4965,Z936,Z936⟩,⟨(R u93 Z1581 93),Z6150,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R Z7078 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3578,(R (R Z7748 u44 44) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,(R (R Z5224 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z1868 u108 108),(R Z6445 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z7355 u44 44) u108 108),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4214 u15 15) u79 79),Z466,Z466⟩,⟨Z1352,Z5498,Z1352,Z1352⟩,⟨(R Z2212 u44 44),Z6654,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3100 124),(R (R Z7464 u40 40) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4530,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1477 29),Z6010,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),(R Z6902 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3341,(R (R Z7653 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1020 84),Z5011,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1643,Z6248,Z1643,Z1643⟩,⟨(R u49 Z2589 49),(R (R Z7138 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R (R Z7780 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R (R Z7825 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z1041 84),Z5096,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1735 u38 38),(R Z6306 u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2668 124),(R (R Z7181 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z247,Z4070,Z247,Z247⟩,⟨(R u56 Z1205 56),(R (R Z5256 u15 15) u79 79),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u102 Z1969 102),Z6512,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z2976 124),(R (R Z7403 u40 40) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z503,Z4316,Z503,Z503⟩,⟨Z1406,Z5603,Z1406,Z1406⟩,⟨(R u45 Z2305 45),(R (R Z6741 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3207,(R (R Z7515 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z789,Z4707,Z789,Z789⟩,⟨(R u29 Z1502 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),Z6983,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3455,Z7688,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z5136,Z1108,Z1108⟩,⟨Z1789,(R Z6342 u80 80),Z1789,Z1789⟩,⟨(R u102 Z2777 102),(R (R Z7258 u44 44) u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4132,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1286 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z6568 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3021 u60 60),(R Z7424 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z547,Z4368,Z547,Z547⟩,⟨Z1440,Z5707,Z1440,Z1440⟩,⟨(R u109 Z2325 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,Z7578,Z3258,Z3258⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4927 u15 15) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1534 93),Z6122,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,(R Z7053 u80 80),Z2522,Z2522⟩,⟨Z3530,(R (R Z7716 u44 44) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R (R Z5208 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1845,Z6414,Z1845,Z1845⟩,⟨(R (R Z2836 u103 103) u120 120),Z7310,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z370 8),(R (R Z4196 u15 15) u79 79),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1327,Z5442,Z1327,Z1327⟩,⟨Z2180,(R Z6616 u40 40),Z2180,Z2180⟩,⟨Z3051,(R Z7444 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z573,Z4466,Z573,Z573⟩,⟨(R u84 Z1456 84),Z5968,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2362 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,(R (R Z7614 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z960 u20 20),Z4979,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1594 93),Z6164,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,(R (R Z7752 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1172,(R (R Z5230 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6462 u40 40),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2927 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z476,(R (R Z4227 u15 15) u79 79),Z476,Z476⟩,⟨Z1356,Z5527,Z1356,Z1356⟩,⟨Z2231,Z6668,Z2231,Z2231⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z6024,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6935 u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3357,(R Z7659 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1024 84),Z5050,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1654,(R (R Z6265 u44 44) u108 108),Z1654,Z1654⟩,⟨(R u113 Z2603 113),(R Z7146 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,Z7787,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R (R (R Z7800 u40 40) u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u84 Z1029 84),(R (R Z5061 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1659,Z6284,Z1659,Z1659⟩,⟨(R u113 Z2614 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3885,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1184,(R (R Z5237 u15 15) u79 79),Z1184,Z1184⟩,⟨(R u102 Z1953 102),Z6473,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2953,(R (R Z7376 u40 40) u64 64),Z2953,Z2953⟩⟩,⟨⟨Z489,(R (R Z4234 u15 15) u79 79),Z489,Z489⟩,⟨Z1362,Z5567,Z1362,Z1362⟩,⟨(R Z2238 u108 108),Z6692,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7479 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z692,Z4584,Z692,Z692⟩,⟨(R u93 Z1491 93),Z6046,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z6943 u80 80),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3395,(R (R Z7666 u40 40) u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z5110,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1751 102),(R (R Z6318 u40 40) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4094,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u56 Z1216 56),(R (R Z5263 u15 15) u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 Z1975 102),(R (R Z6541 u44 44) u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z2986 124),(R Z7411 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z509,Z4327,Z509,Z509⟩,⟨Z1411,Z5638,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R (R Z7546 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u8 Z794 8),Z4909,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1507 29),Z6088,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),(R Z7008 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R (R Z7698 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,Z5146,Z1118,Z1118⟩,⟨(R Z1813 u103 103),Z6356,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2787,(R (R Z7274 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4146,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1304,(R (R Z5306 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2133,(R (R Z6576 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u124 Z3028 124),(R Z7429 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4414,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1445,Z5737,Z1445,Z1445⟩,⟨(R u45 Z2332 45),(R Z6821 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3291 124),Z7592,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4936 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1554 29),Z6134,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R Z7071 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3540,(R (R Z7734 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3857,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,(R (R Z5215 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1854,Z6428,Z1854,Z1854⟩,⟨(R u56 Z2844 56),(R (R Z7325 u44 44) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4203 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R (R Z6634 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7456 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4496,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1470 29),Z5982,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R Z6877 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,Z7638,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z972 84),Z4995,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1627,Z6188,Z1627,Z1627⟩,⟨Z2575,Z7114,Z2575,Z2575⟩,⟨Z3596,(R Z7762 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R (R Z7818 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z1034 84),(R (R Z5067 u15 15) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6298 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2626,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u84 Z183 84),Z4052,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1197,(R (R Z5245 u15 15) u79 79),Z1197,Z1197⟩,⟨(R u102 Z1961 102),Z6481,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2967 u60 60),(R (R Z7380 u44 44) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z496,(R (R Z4247 u15 15) u79 79),Z496,Z496⟩,⟨Z1375,Z5580,Z1375,Z1375⟩,⟨(R u45 Z2297 45),(R Z6716 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3180 u64 64),(R (R Z7487 u64 64) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z714,Z4656,Z714,Z714⟩,⟨(R u93 Z1495 93),Z6056,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6958 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3427,(R (R Z7670 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u93 Z1088 93),Z5121,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1765,(R (R (R Z6324 u44 44) u80 80) u108 108),Z1765,Z1765⟩,⟨(R u56 Z2736 56),(R Z7200 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z290,Z4114,Z290,Z290⟩,⟨Z1229,(R (R Z5271 u15 15) u79 79),Z1229,Z1229⟩,⟨(R (R u39 Z2000 39) u40 40),Z6548,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2991,(R (R Z7415 u40 40) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z522,Z4344,Z522,Z522⟩,⟨Z1416,Z5656,Z1416,Z1416⟩,⟨(R u109 Z2318 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R (R Z7550 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4919,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z6102,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,(R Z7704 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z5173,Z1128,Z1128⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨(R u56 Z2796 56),(R Z7292 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u8 Z356 8),Z4172,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1311,Z5426,Z1311,Z1311⟩,⟨(R Z2158 u44 44),Z6588,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3032 124),(R (R Z7433 u64 64) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4442,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 Z1449 124),Z5746,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2339 45),(R Z6828 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3297 124),Z7599,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z927,Z4959,Z927,Z927⟩,⟨(R u29 Z1566 29),(R (R Z6142 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3566,Z7739,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R (R Z5221 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1863,Z6436,Z1863,Z1863⟩,⟨(R (R u56 Z2862 56) u64 64),Z7343,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4210 u15 15) u79 79),Z455,Z455⟩,⟨Z1348,Z5463,Z1348,Z1348⟩,⟨Z2209,(R (R Z6648 u44 44) u108 108),Z2209,Z2209⟩,⟨(R u124 Z3093 124),(R (R (R (R Z7461 u40 40) u44 44) u80 80) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z599,Z4515,Z599,Z599⟩,⟨(R u29 Z1474 29),(R (R Z6002 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R (R Z6894 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z7643,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1016 84),Z5006,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1631 u64 64),Z6220,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2579 49),(R Z7127 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,(R (R Z7777 u44 44) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z1038 84),Z5089,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6303 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7168,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,(R (R Z5251 u15 15) u79 79),Z1201,Z1201⟩,⟨(R u102 Z1965 102),Z6500,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2972 u60 60),(R Z7399 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z500,(R (R Z4251 u15 15) u79 79),Z500,Z500⟩,⟨Z1394,Z5597,Z1394,Z1394⟩,⟨(R u45 Z2301 45),Z6727,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3195,(R (R Z7505 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z721 u80 80),Z4687,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),Z6068,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6975 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3451,Z7679,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z5127,Z1101,Z1101⟩,⟨(R u39 Z1782 39),(R Z6336 u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u102 Z2768 102),(R (R Z7241 u44 44) u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4123 u15 15) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1254,(R (R Z5292 u15 15) u79 79),Z1254,Z1254⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6556,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3016,(R Z7419 u80 80),Z3016,Z3016⟩⟩,⟨⟨Z541,Z4362,Z541,Z541⟩,⟨(R (R Z1437 u20 20) u60 60),Z5688,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R (R Z6785 u40 40) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3246,Z7573,Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4924 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z6114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z7035 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,(R (R Z7712 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨Z1134,Z5185,Z1134,Z1134⟩,⟨Z1834,(R Z6400 u64 64),Z1834,Z1834⟩,⟨Z2831,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u8 Z364 8),Z4186,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1321,Z5436,Z1321,Z1321⟩,⟨(R Z2162 u44 44),(R (R (R Z6602 u40 40) u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3038,(R Z7439 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z568,Z4452,Z568,Z568⟩,⟨(R u84 Z1453 84),Z5868,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2359 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3306,(R (R Z7611 u40 40) u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z957 u20 20),Z4968,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1583 93),Z6153,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),(R Z7079 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3581,(R (R Z7749 u44 44) u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5225 u15 15) u79 79),Z1167,Z1167⟩,⟨(R Z1869 u108 108),(R Z6448 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2895 49),Z7356,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z471,(R (R Z4215 u15 15) u79 79),Z471,Z471⟩,⟨Z1353,Z5502,Z1353,Z1353⟩,⟨Z2215,Z6656,Z2215,Z2215⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4531,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1483 29),Z6012,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),(R (R Z6925 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3351,Z7654,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1021 84),Z5040,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1647,Z6256,Z1647,Z1647⟩,⟨(R u49 Z2590 49),Z7141,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z26 65)⟩,⟨Z1042,Z5101,Z1042,Z1042⟩,⟨Z1736,(R Z6310 u80 80),Z1736,Z1736⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7188 u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u8 Z249 8),Z4074,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u8 Z1209 8),(R (R Z5257 u15 15) u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u102 Z1971 102),Z6518,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2979,(R (R (R Z7404 u44 44) u80 80) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z504,Z4318,Z504,Z504⟩,⟨Z1407,Z5606,Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6743,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,Z7522,Z3208,Z3208⟩⟩,⟨⟨Z790,Z4708,Z790,Z790⟩,⟨(R u29 Z1503 29),Z6078,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2502 49),(R Z6991 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3456,(R (R Z7690 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,Z5137,Z1111,Z1111⟩,⟨Z1799,(R (R Z6345 u64 64) u80 80),Z1799,Z1799⟩,⟨Z2778,Z7261,Z2778,Z2778⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4134,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1287 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R Z6570 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3022 u60 60),(R Z7425 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z548,Z4378,Z548,Z548⟩,⟨(R u84 Z1441 84),Z5716,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2326 109),(R Z6805 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,(R (R Z7581 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4930 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1535 93),Z6126,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),(R (R Z7061 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3850,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,(R (R Z5209 u15 15) u79 79),Z1142,Z1142⟩,⟨Z1847,Z6416,Z1847,Z1847⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7313 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),(R (R Z4198 u15 15) u79 79),(R (R u8 Z377 8) u40 40),(R (R u8 Z377 8) u40 40)⟩,⟨Z1328,Z5443,Z1328,Z1328⟩,⟨Z2182,(R Z6618 u40 40),Z2182,Z2182⟩,⟨(R u124 Z3079 124),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z576,Z4476,Z576,Z576⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5970 u80 80),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6864 u44 44) u108 108),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3320,(R (R Z7615 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z967 84),Z4980,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1604 u79 79),(R Z6166 u64 64),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2556 113),(R Z7099 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3591,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1173,(R (R Z5233 u15 15) u79 79),Z1173,Z1173⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6464 u40 40),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2933 113),Z7364,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,(R (R Z4228 u15 15) u79 79),Z478,Z478⟩,⟨Z1357,Z5531,Z1357,Z1357⟩,⟨Z2232,Z6676,Z2232,Z2232⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4546,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R Z6026 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2457 u40 40) u44 44),(R Z6937 u80 80),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3375,(R (R (R Z7660 u40 40) u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1025 84),Z5056,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1655 u80 80),(R (R Z6268 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),(R Z7147 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,(R Z7793 u64 64),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3656,(R (R (R Z7801 u40 40) u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u84 Z1030 84),(R (R Z5062 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6288,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3886,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1193,(R (R Z5240 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u102 Z1954 102),Z6474,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2963,(R (R Z7377 u44 44) u108 108),Z2963,Z2963⟩⟩,⟨⟨Z491,(R (R Z4235 u15 15) u79 79),Z491,Z491⟩,⟨Z1368,Z5570,Z1368,Z1368⟩,⟨(R Z2239 u108 108),Z6696,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7480 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z694,Z4588,Z694,Z694⟩,⟨(R u93 Z1492 93),Z6048,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,(R (R Z6945 u64 64) u80 80),Z2469,Z2469⟩,⟨Z3399,(R (R Z7667 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z5115,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1755 102),(R (R Z6320 u40 40) u80 80),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2720 113),(R Z7196 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z4098,Z281,Z281⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z5266 u15 15) u79 79),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u102 Z1976 102),(R (R Z6542 u44 44) u108 108),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u124 Z2987 124),(R Z7412 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z510,Z4330,Z510,Z510⟩,⟨Z1412,Z5645,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6766,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R Z7547 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u8 Z795 8),Z4910,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1508 29),Z6092,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z7009 u40 40) u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z7699,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,Z5147,Z1119,Z1119⟩,⟨(R Z1814 u103 103),Z6368,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4147,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1307,(R (R Z5312 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2136,Z6580,Z2136,Z2136⟩,⟨(R u124 Z3029 124),(R Z7430 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4422,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 Z1446 124),Z5738,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2333 45),(R (R Z6822 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3293,Z7595,Z3293,Z3293⟩⟩,⟨⟨(R u84 Z923 84),Z4953,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1555 29),Z6135,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R Z7072 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3542,Z7735,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1147,(R (R Z5216 u15 15) u79 79),Z1147,Z1147⟩,⟨Z1856,Z6430,Z1856,Z1856⟩,⟨(R u56 Z2847 56),Z7332,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4206 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,Z5458,Z1342,Z1342⟩,⟨Z2187,(R (R Z6636 u44 44) u108 108),Z2187,Z2187⟩,⟨(R u124 Z3087 124),(R Z7457 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4506,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u29 Z1471 29),Z5984,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6880 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3328,Z7640,Z3328,Z3328⟩⟩,⟨⟨Z979,Z5000,Z979,Z979⟩,⟨(R Z1628 u64 64),(R (R Z6208 u44 44) u108 108),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2576 49),(R Z7117 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,Z7764,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R (R Z7819 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z1035 84),(R (R Z5068 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6300 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z7159,Z2628,Z2628⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4054 u15 15) u79 79),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1198,(R (R Z5246 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u102 Z1962 102),Z6484,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2968 u60 60),(R (R Z7381 u44 44) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z497,(R (R Z4248 u15 15) u79 79),Z497,Z497⟩,⟨Z1380,Z5587,Z1380,Z1380⟩,⟨(R u45 Z2298 45),Z6722,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),Z7491,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4666,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),Z6062,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6970 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3428,(R (R Z7671 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,Z5122,Z1091,Z1091⟩,⟨(R u39 Z1770 39),(R Z6328 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2745 56),(R (R Z7201 u64 64) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u102 Z291 102),Z4116,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1232 84),(R (R Z5272 u15 15) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u39 Z2001 39) u40 40),Z6550,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2997,(R (R (R Z7416 u44 44) u80 80) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z532,Z4346,Z532,Z532⟩,⟨Z1419,Z5658,Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z6779 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3243,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3243,Z3243⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4920,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z6106,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R (R Z7018 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,(R (R (R Z7705 u40 40) u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,Z5176,Z1131,Z1131⟩,⟨Z1821,Z6384,Z1821,Z1821⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7294 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u8 Z358 8),Z4182,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1316,Z5431,Z1316,Z1316⟩,⟨(R Z2159 u44 44),Z6596,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3033 124),(R Z7435 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z565,Z4443,Z565,Z565⟩,⟨(R u84 Z1450 84),Z5752,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2356 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3300,Z7600,Z3300,Z3300⟩⟩,⟨⟨Z929,Z4961,Z929,Z929⟩,⟨(R u29 Z1568 29),(R (R Z6144 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),(R Z7076 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,(R Z7740 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,(R (R Z5222 u15 15) u79 79),Z1155,Z1155⟩,⟨(R Z1865 u108 108),Z6440,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z7346 u44 44) u108 108),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4211 u15 15) u79 79),Z459,Z459⟩,⟨Z1349,Z5489,Z1349,Z1349⟩,⟨(R Z2210 u44 44),(R (R (R Z6650 u44 44) u64 64) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3096 124),(R (R Z7462 u40 40) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4526,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1475 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6896,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3337,(R (R Z7645 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1018 84),Z5007,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1632 u64 64),Z6228,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2586 49),(R (R Z7130 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3617,(R (R Z7778 u44 44) u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R (R Z7823 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z1039 84),Z5090,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1712,(R Z6304 u80 80),Z1712,Z1712⟩,⟨(R u124 Z2662 124),(R Z7169 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4064,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,(R (R Z5252 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u102 Z1966 102),(R Z6502 u40 40),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z2973 124),(R Z7400 u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z501,(R (R Z4252 u15 15) u79 79),Z501,Z501⟩,⟨Z1400,Z5601,Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R Z6730 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3205,Z7507,Z3205,Z3205⟩⟩,⟨⟨Z722,Z4702,Z722,Z722⟩,⟨Z1500,(R Z6070 u40 40),Z1500,Z1500⟩,⟨(R u49 Z2492 49),Z6977,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3452,(R Z7684 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,Z5131,Z1102,Z1102⟩,⟨(R u39 Z1783 39),(R Z6338 u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2769,(R Z7247 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z300,(R (R Z4124 u15 15) u79 79),Z300,Z300⟩,⟨(R u29 Z1255 29),(R (R Z5293 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6560,Z2083,Z2083⟩,⟨Z3018,(R Z7420 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z542,Z4364,Z542,Z542⟩,⟨(R (R Z1438 u20 20) u60 60),Z5691,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3254,Z7576,Z3254,Z3254⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4925 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),Z6118,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),Z7044,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3527,(R (R Z7713 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1137,Z5186,Z1137,Z1137⟩,⟨(R (R Z1840 u40 40) u44 44),Z6402,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7303 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4194 u15 15) u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨Z2171,(R (R (R Z6604 u40 40) u44 44) u108 108),Z2171,Z2171⟩,⟨Z3043,(R Z7441 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z570,Z4462,Z570,Z570⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5938,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z6856 u40 40) u44 44) u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u124 Z3309 124),(R (R Z7612 u44 44) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4974,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1590 93),Z6154,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),(R Z7080 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3582,(R (R Z7750 u44 44) u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1170,(R (R Z5228 u15 15) u79 79),Z1170,Z1170⟩,⟨(R Z1870 u108 108),Z6456,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2902 49),Z7357,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z472,(R (R Z4216 u15 15) u79 79),Z472,Z472⟩,⟨Z1354,Z5516,Z1354,Z1354⟩,⟨Z2229,Z6660,Z2229,Z2229⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4534,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z6016,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6932 u80 80),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3352,Z7655,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1022 84),Z5041,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1650,Z6260,Z1650,Z1650⟩,⟨(R u49 Z2591 49),(R Z7144 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,Z7782,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R (R Z7828 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z5102,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1737 u38 38),(R Z6312 u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7189 u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u8 Z258 8),Z4078,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u56 Z1210 56),(R (R Z5258 u15 15) u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z1972 102),Z6520,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2983 124),(R Z7406 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z506,Z4320,Z506,Z506⟩,⟨Z1408,Z5607,Z1408,Z1408⟩,⟨(R u45 Z2310 45),Z6744,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3209,(R (R Z7524 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u8 Z791 8),Z4730,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u29 Z1504 29),Z6080,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,Z7691,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5141,Z1114,Z1114⟩,⟨Z1800,(R (R Z6346 u64 64) u80 80),Z1800,Z1800⟩,⟨(R u102 Z2779 102),(R (R (R Z7265 u40 40) u44 44) u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4138,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R Z6572 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3023 u60 60),(R (R Z7426 u40 40) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z554,Z4384,Z554,Z554⟩,⟨Z1442,Z5732,Z1442,Z1442⟩,⟨(R u109 Z2328 109),Z6809,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z7588,Z3260,Z3260⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4931 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1536 93),Z6128,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),(R Z7068 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3533,Z7723,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1143,(R (R Z5210 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1848,(R Z6418 u40 40),Z1848,Z1848⟩,⟨(R (R Z2838 u103 103) u120 120),Z7320,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),(R (R Z4200 u15 15) u79 79),(R (R u8 Z378 8) u40 40),(R (R u8 Z378 8) u40 40)⟩,⟨Z1329,Z5449,Z1329,Z1329⟩,⟨(R Z2183 u108 108),(R Z6622 u40 40),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7453 u40 40) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z577,Z4486,Z577,Z577⟩,⟨(R u124 Z1458 124),(R Z5972 u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6865 u44 44) u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3324,(R (R Z7616 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z968 84),Z4989,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1606,(R Z6168 u64 64),Z1606,Z1606⟩,⟨(R u113 Z2557 113),(R (R Z7100 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3593,Z7754,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3882,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1175,(R (R Z5234 u15 15) u79 79),Z1175,Z1175⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6466 u44 44) u108 108),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2942,Z7365,Z2942,Z2942⟩⟩,⟨⟨Z480,(R (R Z4230 u15 15) u79 79),Z480,Z480⟩,⟨Z1358,Z5536,Z1358,Z1358⟩,⟨Z2235,Z6678,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4550,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z6030,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z6938 u40 40) u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3392,(R Z7661 u40 40),Z3392,Z3392⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z5058 u15 15) u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1656 u80 80),Z6272,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2605 113),(R Z7148 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3642,(R (R (R Z7797 u40 40) u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32832 ok32832)
