import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 882786895388868628) (lf 57349)) (node (lf 846771849111306380) (lf 112161863598126) (lf 1062958370958999622) (lf 846771849111306380)) (node (lf 42336231399437) (lf 963880277192114248) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1044942876092203076) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 4899020807) (lf 3342711) (lf 118759605059606) (lf 4899020807)) (node (lf 134702859493557) (lf 131956428636256) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415303) (lf 1062934733338279944) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175186152) (lf 1130534364192292972) (lf 16175186152) (lf 16175186152))) (node (node (lf 98966046916740) (lf 900812289282998307) (lf 108862657576996) (lf 98966046916740)) (node (lf 1564851) (lf 8855220876281263800364) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 1107970730014720014) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968363702) (lf 972885280778911752) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811084653856798556166) (lf 1117002669690388552) (lf 134148203872304) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 9150593962542034059310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 91269867372582) (lf 7449927751) (lf 7449927751)) (node (lf 3482023) (lf 1044953870201847820) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3211601) (lf 7305793440084505690132) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 136351522422836) (lf 1769552) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 9150593979034708475980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 1044943975603830854) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167489035) (lf 3441023) (lf 1062931982679932950) (lf 5167489035)) (node (lf 11437512784544503578646) (lf 8855211866882985787432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 747682759690207244) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306044981) (lf 78074452492296) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 153933104447496) (lf 810742501865848876) (lf 1107976775717486630) (lf 153933104447496)) (node (lf 4094074925) (lf 7527172396562072010796) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 118757658886164) (lf 827427) (lf 827427)) (node (lf 136905641238745) (lf 1044953869933412360) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 26940786663433) (lf 131954482479188) (lf 118760410644548) (lf 26940786663433)) (node (lf 12027736550504384708614) (lf 918833285667848244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1071947981182058534) (lf 1908841) (lf 1908841)) (node (lf 3408153) (lf 972867688995258382) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 1108004265522020372) (lf 11074084997)) (node (lf 35737416622125) (lf 117660629778496) (lf 16376332404) (lf 35737416622125)) (node (lf 130856783495310) (lf 9298276023513268551766) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194343) (lf 129752774836304) (lf 16175194343) (lf 16175194343))) (node (node (lf 148437156880390) (lf 13423108168) (lf 7305658340891777351716) (lf 148437156880390)) (node (lf 9076653869361651925142) (lf 8855256902879259574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1062934733606715404) (lf 1810587) (lf 1810587)) (node (lf 1135041812513980596) (lf 8559964864919107715080) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 319523) (lf 1135001675037114412) (lf 1044926379995037734) (lf 319523)) (node (lf 4228309039) (lf 9150593961442522431532) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 882790749182656534) (lf 1925283) (lf 1925283)) (node (lf 2056427) (lf 81373255860236) (lf 2056427) (lf 2056427))) (node (node (lf 128105521160357) (lf 1144052854756982908) (lf 1769656) (lf 128105521160357)) (node (lf 57729259986953) (lf 9371810780636921724982) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 127553751547952) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 107761669537806) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3359083) (lf 9002749780780306956310) (lf 4764852231)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 747682759421771784) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 138005085618292) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 16107724912) (lf 1062950678135930916) (lf 12013707411)) (node (lf 1116994424628740264) (lf 9371864816135868874792) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6241820749) (lf 101165472792590) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538391) (lf 101164196954120) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517145063557) (lf 963869287243235380) (lf 135252279214128) (lf 99517145063557)) (node (lf 12953575609) (lf 7527136368864564609070) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 90170355744804) (lf 15906709733) (lf 15906709733)) (node (lf 115457101795695841518534718) (lf 118756651433996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1417261) (lf 98967589650476) (lf 1098986069003206724) (lf 1417261)) (node (lf 128107668906121) (lf 918839882737614912) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 16846094520) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 7305586274501646270484) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 1062930883168043028) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 131953073193006) (lf 1044953874094161990) (lf 8707709974640019669132)) (node (lf 59929625468997) (lf 8855401035659521736776) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 1071964473856475204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11342520455) (lf 3187075) (lf 12349259798) (lf 11342520455)) (node (lf 134702322458773) (lf 136355548954736) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 1130537656016338952) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 16846258284) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 918826693899681832) (lf 1071975469576732708) (lf 3691175955)) (node (lf 1466539) (lf 7527082324569524437036) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 698140415546802196) (lf 1843297) (lf 1843297)) (node (lf 9372058511608756486326) (lf 107761266884616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 96218610196615) (lf 112161125466188) (lf 134154915053616) (lf 96218610196615)) (node (lf 112713432342661) (lf 9372026949020989390894) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 882796796832153638) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 127552744914956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3375445) (lf 8707745989688981749780) (lf 872488965)) (node (lf 91277957943850287122137102) (lf 109963377180726) (lf 1108013059601662032) (lf 91277957943850287122137102)) (node (lf 1062970472097415308) (lf 1080981565829988436) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 1071965573368102982) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988683) (lf 136350381572163) (lf 1044953870872936470) (lf 11610988683)) (node (lf 135802102669491) (lf 6715398561528040243240) (lf 135802102669491) (lf 135802102669491)) (node (lf 1117015867454570696) (lf 101165472776204) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434528969722038816768052) (lf 828743704423596040) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 18790645768) (lf 900827139401121836) (lf 1044936279760633894) (lf 18790645768)) (node (lf 8389107757) (lf 9150485875051465343020) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1130533258775068692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933528) (lf 14496628744) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727649128485) (lf 1008923977362178134) (lf 13154844740) (lf 57727649128485)) (node (lf 127008023060679) (lf 963869282075836468) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 1107976778201088038) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375389) (lf 9002749776382260445198) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 129752305074196) (lf 13221601413)) (node (lf 62126769446959) (lf 138551351017536) (lf 135255500439656) (lf 62126769446959)) (node (lf 62128917192781) (lf 9298276029010826690656) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 134150821412944) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171591) (lf 13691805772) (lf 91270471270436) (lf 1171591)) (node (lf 106115288719541) (lf 900812290088566824) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 1098963530625744908) (lf 1826971) (lf 1826971)) (node (lf 66528440377431) (lf 7305649318299359805448) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1368227) (lf 819750800632234030) (lf 1044953871946678310) (lf 1368227)) (node (lf 12953575599) (lf 9372080991117006307372) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 85222218137622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050138345532) (lf 6125057699778824273932) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1044936279962468516) (lf 100066832859176) (lf 1071986466035187820) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 918834385179476022) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 138004682096688) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457321) (lf 1071934784022380558) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 828753600967917590) (lf 9597689991)) (node (lf 16308920467) (lf 139651667968076) (lf 16308920467) (lf 16308920467)) (node (lf 12544200348022960848916) (lf 101165472743432) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129722695729) (lf 2056408) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 16912449571) (lf 972885282657959972) (lf 7748434236364146507923)) (node (lf 499763) (lf 8265105207707556298792) (lf 499763) (lf 499763)) (node (lf 761933) (lf 891797947900542990) (lf 761933) (lf 761933)) (node (lf 140204444672183) (lf 118756382998536) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125905692565637) (lf 1144013272338382900) (lf 118760409694256) (lf 125905692565637)) (node (lf 581699) (lf 7896107279136445759534) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1130511269615927332) (lf 16443613413) (lf 16443613413)) (node (lf 1148555359906676926) (lf 1062950676525318156) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 59926672416781) (lf 112161729380396) (lf 1062968272469459012) (lf 59926672416781)) (node (lf 1044953874296258696) (lf 1116998268757901376) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726091) (lf 138004548485228) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 82473304375316) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 891813891221798932) (lf 1597573)) (node (lf 26941189349391) (lf 100067638165556) (lf 9076843028238220197958) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 9372081006510169096264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 1107993270875504708) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490266249) (lf 3416479) (lf 8560172038198548529174) (lf 13490266249)) (node (lf 9002839869819446395028) (lf 139654620758136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 16845438984) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 1130538762373087342) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145171) (lf 1008913530189774888) (lf 8781695104366632828964) (lf 118209782145171)) (node (lf 2056363) (lf 7084369473998944649260) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 85222083657748) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 206716307161192) (lf 9002902895471056437256) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8486322024707362447522) (lf 1008918479804039244) (lf 1099005860212703280) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 8265006135112823734324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 91269867634726) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 972858892902105102) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 108861583835156) (lf 1409392645)) (node (lf 131404458746023) (lf 123157516910646) (lf 15972810832) (lf 131404458746023)) (node (lf 16040845511) (lf 1117015860944044116) (lf 16040845511) (lf 16040845511)) (node (lf 1957999) (lf 1130538759688732742) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 11678277678) (lf 127553416003606) (lf 13758734477)) (node (lf 135802102669479) (lf 783718699776720936) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 891797947766325260) (lf 778323) (lf 778323)) (node (lf 139104933028069) (lf 972858892499451912) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 156136825323532) (lf 963864889196724268) (lf 12349390886) (lf 156136825323532)) (node (lf 16980123837) (lf 7896125292435443646508) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 1107970730417373204) (lf 1876163) (lf 1876163)) (node (lf 1121530463204868280) (lf 127552476479496) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10920940888539839889416) (lf 1080987066810892384) (lf 14497022032) (lf 10920940888539839889416)) (node (lf 15503777927) (lf 1144013269855010868) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487591464) (lf 16845832240) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490077) (lf 747675608838094862) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3260771) (lf 738672805482364950) (lf 7231862348606289805445)) (node (lf 62126769446953) (lf 117661166649416) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271052884082760) (lf 1130480481410842632) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203773452463) (lf 1269840) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9597722761) (lf 1597524) (lf 118758262046756) (lf 9597722761)) (node (lf 136902151184567) (lf 9298059825442386935848) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056395) (lf 16845471756) (lf 2056395) (lf 2056395)) (node (lf 69827109511223) (lf 747672308155727880) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29140078370853) (lf 918841538044854318) (lf 130853024677926) (lf 29140078370853)) (node (lf 17114325167) (lf 8264952088618760306734) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 1062934734277804054) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054572732) (lf 7305649320498383061004) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1400875) (lf 11274977320) (lf 972886384317087812) (lf 1400875)) (node (lf 128106595147973) (lf 8265105215404137693238) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 2056240) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457325) (lf 127552879132686) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 91269531746326) (lf 10134610055)) (node (lf 11363464594523139899412) (lf 16643981396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1761367) (lf 891797947497889800) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 1130534363923857512) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5704425491) (lf 17046986878) (lf 9002893903664964468772) (lf 5704425491)) (node (lf 516139) (lf 9150666016837537234984) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 118757658837006) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421719) (lf 891813890416492552) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526037914533249156) (lf 1135007172595253302) (lf 118760543928368) (lf 8412526037914533249156)) (node (lf 1630403) (lf 9371846805035894243374) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1044925283906158628) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 972886380558991372) (lf 3195139) (lf 3195139))) (node (node (lf 90673421184014633310388236) (lf 131952938975276) (lf 8707908145663846449220) (lf 90673421184014633310388236)) (node (lf 1679563) (lf 9150666030031676768320) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 138005219573878) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 7231862348601457147924) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3539273) (lf 1062950677062189076) (lf 1597575)) (node (lf 25841409253391) (lf 12080283700) (lf 127557845188688) (lf 25841409253391)) (node (lf 130306960629957) (lf 1144026463994544204) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 16845930564) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476787339) (lf 3539325) (lf 8560181045397803286550) (lf 11476787339)) (node (lf 30239992635415) (lf 7379472340983537303592) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 666609718919331852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306159701) (lf 16510050422) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 117659959222418) (lf 1134999476013858856) (lf 101166210220070) (lf 117659959222418)) (node (lf 4362575925) (lf 7896071249239915102252) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 891797948303196180) (lf 15101305049) (lf 15101305049)) (node (lf 136905775554745) (lf 1062924286098538504) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1384489) (lf 1135019267223158860) (lf 15972810800) (lf 1384489)) (node (lf 12027736550504451858498) (lf 7527172400960118521908) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781959) (lf 1044926383417786406) (lf 16577781959) (lf 16577781959)) (node (lf 3211535) (lf 738668407435853838) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 1107966880113098772) (lf 4630683653)) (node (lf 1071952929991475342) (lf 139650191573046) (lf 1071984269159415912) (lf 1071952929991475342)) (node (lf 130856783528134) (lf 1144046255204073556) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735787) (lf 14496784464) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215997189164187654) (lf 13087719478) (lf 135249997512726) (lf 1215997189164187654)) (node (lf 105015642742935) (lf 9150395800859894513704) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 118757658820620) (lf 1827037) (lf 1827037)) (node (lf 1135043461982863588) (lf 828744803935240200) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1843393) (lf 1080958479508570156) (lf 972886382303821862) (lf 1843393)) (node (lf 1564735) (lf 1008900880974118956) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 738675561106538518) (lf 1892547) (lf 1892547)) (node (lf 1007723) (lf 135249057988616) (lf 1007723) (lf 1007723))) (node (node (lf 101716168335497) (lf 1117024662070427760) (lf 1507408) (lf 101716168335497)) (node (lf 57729259987013) (lf 9150593965840568942644) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 138001997414448) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227941) (lf 9529851918) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 972867689532129302) (lf 2617319431)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 698140414741495816) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 129756868862060) (lf 1974385) (lf 1974385))) (node (node (lf 9530605704) (lf 15033172035) (lf 882806693040783396) (lf 9530605704)) (node (lf 136901614280873) (lf 8265060171711282511912) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510321749) (lf 747682759824424974) (lf 6510321749) (lf 6510321749)) (node (lf 69826975162455) (lf 747672310303211528) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414891845003001860) (lf 864790095440904244) (lf 14497022000) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 7379517380278345973806) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 10403102742) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902529118) (lf 828753600296828940) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15772000427) (lf 136350717116456) (lf 108864805060676) (lf 15772000427)) (node (lf 128106595147913) (lf 9371954895824997842998) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 138001998348358) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211569) (lf 6124994653782087483412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 10066722838) (lf 13355901063)) (node (lf 101716973740197) (lf 131955757547606) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 118757658787848) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 1130538761970434152) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704687637) (lf 878296496611885096) (lf 8560181053094384680996) (lf 5704687637)) (node (lf 1548467) (lf 9372062974519473537064) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1062934733740933134) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323383) (lf 1062950676256882696) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 56628003282983) (lf 1135012670153392192) (lf 14496170032) (lf 56628003282983)) (node (lf 46734412161093) (lf 1080959575597416494) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 1098968479434702884) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 118756651696140) (lf 3326211) (lf 3326211))) (node (node (lf 130303739125925) (lf 98967723868206) (lf 130855037943876) (lf 130303739125925)) (node (lf 1663115) (lf 9372081002112122585152) (lf 1663115) (lf 1663115)) (node (lf 68727060930661) (lf 107762542051396) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 828753600833699860) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 81369229557780) (lf 90117)) (node (lf 1062952877763674276) (lf 11677630510) (lf 1098987168514834502) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 1080973869248577608) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1130531062973005892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 4899020805) (lf 3424633) (lf 1044936278686892054) (lf 4899020805)) (node (lf 101716973625493) (lf 136354475212896) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1130533257969762312) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175169768) (lf 1099008061853302892) (lf 16175169768) (lf 16175169768))) (node (node (lf 98966046916740) (lf 900812295390167080) (lf 11006509092) (lf 98966046916740)) (node (lf 1564843) (lf 9297942734051098345516) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 1130538755930636302) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968232630) (lf 8707745983091911983112) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811120682653817520134) (lf 1135017070347386952) (lf 655408) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 9298167915131978907694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 137999849750566) (lf 7449927719) (lf 7449927719)) (node (lf 3514795) (lf 1062968268711362572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3244369) (lf 882786896194338836) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 138550545711156) (lf 1062977062656868432) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 9298167931624653324364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 1130531063107223622) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167489029) (lf 3473791) (lf 1071939182068891670) (lf 5167489029)) (node (lf 11437512780695877238806) (lf 9150359772062875484200) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123159866687688) (lf 1130494775330652172) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528305913909) (lf 5534689829625983565832) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153933104447496) (lf 819749701120606252) (lf 11140464678) (lf 153933104447496)) (node (lf 499765) (lf 900814489111822380) (lf 499765) (lf 499765)) (node (lf 876647) (lf 1044920335634071572) (lf 876647) (lf 876647)) (node (lf 136905641238713) (lf 1062968268442927112) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727649128487) (lf 136350381572180) (lf 1044942878038360132) (lf 57727649128487)) (node (lf 14430052551) (lf 8265060178308352278580) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642313) (lf 1130534359494672422) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 8560027918612425900046) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 14496727060) (lf 13221568645)) (node (lf 62125695688749) (lf 123158187999296) (lf 16510550134) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 9372081014206750490710) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114734831) (lf 138004547862608) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222795) (lf 13423370312) (lf 972868789983297572) (lf 11745222795)) (node (lf 9076626847213796245654) (lf 8855301938875533361192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 1130533258238197772) (lf 1827027) (lf 1827027)) (node (lf 1135043461982748852) (lf 82472499068936) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 352291) (lf 1135014320024813612) (lf 1062940778772955174) (lf 352291)) (node (lf 8523341879) (lf 9298167914032467279916) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1130511268676403222) (lf 1990851) (lf 1990851)) (node (lf 2072701) (lf 6051207673089068548108) (lf 2072701) (lf 2072701))) (node (node (lf 128104447385737) (lf 94569274638376) (lf 1062977067757174888) (lf 128104447385737)) (node (lf 57729796874309) (lf 8855337975369133785142) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 138004279394352) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227943) (lf 8560181040999756775438) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3391851) (lf 9076536757075279380502) (lf 2617434119)) (node (lf 16308936883) (lf 131955086458956) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 1130494775062216712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856913457) (lf 138005219836022) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 16644333688) (lf 1098979475154960420) (lf 14161191059)) (node (lf 1116998273120780456) (lf 1116985074618368040) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369941) (lf 138001058480142) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538359) (lf 882780298319101960) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125905424130181) (lf 1080962877555081268) (lf 1507376) (lf 125905424130181)) (node (lf 12953559225) (lf 9371810776238875213870) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 137999715532836) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678942) (lf 9395634188) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 26941055131685) (lf 100067101294636) (lf 1107993268392165444) (lf 26941055131685)) (node (lf 1044953874296258756) (lf 963875879145603136) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449976939) (lf 127555698122856) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 675621313334919188) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1098959680723877908) (lf 1106053)) (node (lf 1062952877763625100) (lf 136351119769646) (lf 1062968272603676742) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 9298239987019668127816) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1130534361507938372) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13490004103) (lf 3219847) (lf 7305793441184017317910) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 138554572243056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 1107970729612066824) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662515) (lf 1099009161364930670) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659603) (lf 918841537642201128) (lf 1098997067341004836) (lf 5838659603)) (node (lf 1466523) (lf 810742496564248620) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 738675560972320788) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2039929) (lf 891787498379329544) (lf 2039929) (lf 2039929))) (node (node (lf 100617059360903) (lf 112163272949836) (lf 1769520) (lf 100617059360903)) (node (lf 125907840311429) (lf 819754093865517108) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1130511269750145062) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 129751768203276) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 107762072190996) (lf 1409359877)) (node (lf 91277957943849737030778894) (lf 112162400469046) (lf 15570108496) (lf 91277957943849737030778894)) (node (lf 16040681671) (lf 1117010363385823316) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368015970476) (lf 1130534361642156102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758472331) (lf 11275624488) (lf 1108004265656238102) (lf 13758472331)) (node (lf 105015777091735) (lf 7084333443002902364200) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007624) (lf 138001058463756) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104933028083) (lf 7231790284410349322248) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1062950678270148646) (lf 1269907)) (node (lf 1024061) (lf 9298059827641410191404) (lf 1024061) (lf 1024061)) (node (lf 1892581) (lf 1071941933398343700) (lf 1892581) (lf 1892581)) (node (lf 1121531563521933496) (lf 8707908112678497615880) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112224777) (lf 1117010366271782998) (lf 108863999836230) (lf 57727112224777)) (node (lf 118210990497927) (lf 1008905279020630068) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820840) (lf 1130538757541249062) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391773) (lf 9076536752677232869390) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 134150351650836) (lf 11074183301)) (node (lf 35737416605737) (lf 139650862661696) (lf 135255768875116) (lf 35737416605737)) (node (lf 62128917192777) (lf 9372063005305799114848) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 138005084799056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433743) (lf 688163) (lf 101166076002340) (lf 1433743)) (node (lf 101717107974313) (lf 7896107275837910876200) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 1130537656284774412) (lf 1728715) (lf 1728715)) (node (lf 66528440377399) (lf 972867688592605192) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1400995) (lf 900815593925050414) (lf 14496874534) (lf 1400995)) (node (lf 17114341567) (lf 7379508373079091216430) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 137998776270870) (lf 1876069) (lf 1876069)) (node (lf 114852565098911132447113276) (lf 738667307924226060) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1044928033423917192) (lf 105564391079976) (lf 15839199340) (lf 1044928033423917192)) (node (lf 12101532530700077023240) (lf 963870381587464246) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 128108474212521) (lf 138005084799024) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506473) (lf 9530114062) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 7305658333195195957270) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 14362001492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879316) (lf 138001058430984) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722499121) (lf 1062977065811017832) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 16912769148) (lf 8560172045895129923620) (lf 1220629)) (node (lf 499755) (lf 9150548923247225389096) (lf 499755) (lf 499755)) (node (lf 1024093) (lf 1130512367651176462) (lf 1024093) (lf 1024093)) (node (lf 136905775440087) (lf 1044909887320358920) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6641602578041397330052) (lf 918834390481076278) (lf 1044942872669356080) (lf 6641602578041397330052)) (node (lf 614467) (lf 8855337970971087274030) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 891802896575283236) (lf 15906676933) (lf 15906676933)) (node (lf 9408965512754617893054) (lf 12349177868) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 59926403915789) (lf 11543412780) (lf 1071975471724216388) (lf 59926403915789)) (node (lf 1044953874296242312) (lf 1135012667535818816) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943819) (lf 130854233006190) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 6125057704176870785044) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 101165002522644) (lf 1138823)) (node (lf 26941189316623) (lf 105565196386356) (lf 127556637229126) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 963882476215369804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 1130538759554515012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900812293645844612) (lf 3441021) (lf 8781532967083465801750) (lf 900812293645844612)) (node (lf 9002857884217955877012) (lf 139654889193596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 698136016963354636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 16846274670) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 1080971124227833896) (lf 9076843009546522525732) (lf 118209782145159)) (node (lf 2056347) (lf 819749695819005996) (lf 2056347) (lf 2056347)) (node (lf 193520556818512) (lf 101165472841748) (lf 193520556818512) (lf 193520556818512)) (node (lf 206716307144808) (lf 108860778528776) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 8486285992611741450374) (lf 1080976071694614604) (lf 15570108464) (lf 8486285992611741450374)) (node (lf 1026930679425286276) (lf 9150449850652492824628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 137999850012710) (lf 16577847527) (lf 16577847527)) (node (lf 3195149) (lf 6051207674188580175886) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 118757188567060) (lf 2483134469)) (node (lf 131403384938639) (lf 131953610063926) (lf 16375513168) (lf 131403384938639)) (node (lf 14966907023) (lf 1135030259721961556) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574767) (lf 13288824902) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835717) (lf 13087653934) (lf 129752439291926) (lf 112711552835717)) (node (lf 135802102669463) (lf 7527082322370501181480) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 1130512367516958732) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 8559955857719852957704) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 156136825651220) (lf 963877534184423468) (lf 882796791798988838) (lf 156136825651220)) (node (lf 12685058221) (lf 8265060173910305767468) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1130538756333289492) (lf 1876131) (lf 1876131)) (node (lf 2056315) (lf 129751499767816) (lf 2056315) (lf 2056315))) (node (node (lf 101716168335525) (lf 1080987068958376032) (lf 127555697705040) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 8265105214304626065460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 107762541953072) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522845) (lf 91268994875406) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3309923) (lf 828752501456273430) (lf 1105927)) (node (lf 11216124826914795126824) (lf 123158724870216) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271053890756684) (lf 698136016694919176) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16040911023) (lf 2056272) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171597) (lf 14362632278) (lf 1044925280483147812) (lf 1171597)) (node (lf 136901614297257) (lf 9371846801737359360040) (lf 136901614297257) (lf 136901614297257)) (node (lf 1663131) (lf 698139315632504846) (lf 1663131) (lf 1663131)) (node (lf 66528440148023) (lf 828753600028393480) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88253503491431971867082756) (lf 1080971124630487086) (lf 107764488110128) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 8855247898978539700270) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1071941933532561430) (lf 7047258149) (lf 7047258149)) (node (lf 1139548160517701820) (lf 972867688861040652) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3154485291) (lf 117659019165736) (lf 8707755023276515573828) (lf 3154485291)) (node (lf 110514274869385) (lf 9150548930943806783542) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 107764488822852) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359023) (lf 129751902421006) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 101165136478230) (lf 11208351879)) (node (lf 11363716799950764785700) (lf 16912449620) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 65426780905495) (lf 1130512367248523272) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312605488510795824) (lf 1099005862830047336) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 434197) (lf 17046683715) (lf 9076680879959936892964) (lf 434197)) (node (lf 417835) (lf 9298239969427482083368) (lf 417835) (lf 417835)) (node (lf 138553499295948) (lf 138003205963790) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310421687) (lf 101164197216264) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113556504708) (lf 1144014371850010678) (lf 1044943972181000240) (lf 8412526040113556504708)) (node (lf 1663171) (lf 8265060175009817395246) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1130531060825522212) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 8560181039900245147660) (lf 3219847) (lf 3219847))) (node (node (lf 90673421238059478307651596) (lf 136350985551916) (lf 9076843027138708570180) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 9298239982621621616704) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 2056376) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 7305649324896429572116) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1071957876316946452) (lf 1204363)) (node (lf 61026049810471) (lf 117659824472116) (lf 129756868477008) (lf 61026049810471)) (node (lf 121509793800333) (lf 9150548943038434689100) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 108862053679174) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 108861718052886) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 7527046293573482151976) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 1130484879725854732) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528306159669) (lf 16846340214) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 963870385950048390) (lf 1144006675268616232) (lf 91264834207782) (lf 963870385950048390)) (node (lf 4362575917) (lf 8855301941074556616748) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095064) (lf 1130512368053829652) (lf 123709958095064) (lf 123709958095064)) (node (lf 136905775456473) (lf 1098953083654373384) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 26940786663461) (lf 1135019269370642508) (lf 16509747248) (lf 26940786663461)) (node (lf 12027664485213765386246) (lf 900818887158333492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781927) (lf 1130531060959739942) (lf 16577781927) (lf 16577781927)) (node (lf 3244303) (lf 828752500919402510) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 9932767252) (lf 4630814725)) (node (lf 1071961176664260750) (lf 109964048269376) (lf 15571026024) (lf 1071961176664260750)) (node (lf 122059348295822) (lf 1144050653250650196) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194347) (lf 16846094416) (lf 16175194347) (lf 16175194347))) (node (node (lf 148435076464646) (lf 12886237248) (lf 747687701318516772) (lf 148435076464646)) (node (lf 135801968320663) (lf 9297969753449839362088) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 138003205947404) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513076) (lf 7231799291609604079624) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1835200) (lf 1080958476085649452) (lf 8560181054193896308774) (lf 1835200)) (node (lf 4362592311) (lf 1144008871808499756) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 747682760361295894) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 6051171644292049518604) (lf 2072827) (lf 2072827))) (node (node (lf 128105521160359) (lf 1135039060579942512) (lf 127557845844072) (lf 128105521160359)) (node (lf 40136939708425) (lf 9298167918430513791028) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 10402529328) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 1071957875914293262) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 8560027923010472411158) (lf 4764803079)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1130485978969063432) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 138004548747372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 15033983072) (lf 891813892295540772) (lf 1204243)) (node (lf 136902151184553) (lf 8855355982071061905448) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321741) (lf 1130494775464869902) (lf 6510321741) (lf 6510321741)) (node (lf 69826975031351) (lf 972868788104249352) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414894044026257412) (lf 918833290969448500) (lf 127555697705008) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 7527091332868290822190) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 16845553686) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902529086) (lf 101164465389580) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11745452171) (lf 138549740404776) (lf 118760409792580) (lf 11745452171)) (node (lf 128107668906181) (lf 7527172407557188288576) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 12349300816) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244337) (lf 675621311187435540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 882806692101259286) (lf 13356032135)) (node (lf 101716973740181) (lf 136353804124246) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 138003205914632) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 15570526312) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 98966046916740) (lf 783718705078321192) (lf 8707755005684329529380) (lf 98966046916740)) (node (lf 1548459) (lf 6641611587432091074604) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 1130533258372415502) (lf 8523604055) (lf 8523604055)) (node (lf 140204310192311) (lf 1071957875511640072) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724199943) (lf 918844280247222307) (lf 127550328799280) (lf 30239724199943)) (node (lf 55531042086981) (lf 1116988373153251374) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 1107975678689460260) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 1062926485121794060) (lf 3350935) (lf 3350935))) (node (node (lf 130303739125901) (lf 100067235512366) (lf 135253084520516) (lf 130303739125901)) (node (lf 15772246155) (lf 918844280784126024) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 138001863278660) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 747678907372978196) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 118757188304916) (lf 286725)) (node (lf 1062944631225090188) (lf 117659421818926) (lf 1107994367903793222) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 1135017065582329928) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 1062957274601717828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 4899282953) (lf 3449251) (lf 1062950677196406806) (lf 4899282953)) (node (lf 134702591025317) (lf 138553498501216) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 1071941932593037320) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913395) (lf 1130537662727225452) (lf 7986913395) (lf 7986913395))) (node (node (lf 12080816260) (lf 900827139132686376) (lf 1044953871812460580) (lf 12080816260)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 10403037198) (lf 17114587351) (lf 17114587351)) (node (lf 9150697582724241866934) (lf 9002893888271801679880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811120685952352403462) (lf 1144024267454660680) (lf 127557845188656) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 9371954891426951331886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 101166211096614) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 14496661516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 972885281584218132) (lf 7158066364012550996100)) (node (lf 91277957880799342247591950) (lf 139650057355316) (lf 1071984262045827152) (lf 91277957880799342247591950)) (node (lf 1062970472097464460) (lf 9298239989218691383372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 1062958374113345606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 3506559) (lf 1098960780235767830) (lf 5167751181)) (node (lf 11437512784544503480342) (lf 9297933724652820332584) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354476007638) (lf 85221546786828) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727329169461) (lf 6124985639985762959368) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18790662164) (lf 900814494413422636) (lf 882806693175001126) (lf 18790662164)) (node (lf 8389107765) (lf 7896107278036934131756) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 1130531059751780372) (lf 843843) (lf 843843)) (node (lf 136905641107641) (lf 1071975467697684488) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57727112241161) (lf 138549404860500) (lf 1062957276547874884) (lf 57727112241161)) (node (lf 15503794375) (lf 8855355988668131672116) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 1098969578946330662) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490073) (lf 8707601871202370748430) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 8707908119275567382548) (lf 10000375941)) (node (lf 35737416622121) (lf 131954281152576) (lf 8781713156148537688168) (lf 35737416622121)) (node (lf 53331750395977) (lf 9150666047623862812768) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 130852286480464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171595) (lf 13691543628) (lf 8560036937906308562980) (lf 1171595)) (node (lf 9076653869361651826838) (lf 9150449844055423057960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1071941932861472780) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 738665108900970504) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 1144008874291871788) (lf 1071947978161913894) (lf 417827)) (node (lf 8523341871) (lf 9298239971626505338924) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 891797948437413910) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347548) (lf 828744804203675660) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128105521160329) (lf 95668786282536) (lf 1071984267011932264) (lf 128105521160329)) (node (lf 44535120437257) (lf 9298059833138968330294) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 129752774836272) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 108861181181966) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3506539) (lf 90170020102166) (lf 4764917767)) (node (lf 12282388627) (lf 136353133035596) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 85221278351368) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 1769627) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 16643981379) (lf 12349374500) (lf 12013723795)) (node (lf 1116998273120764072) (lf 1134999473396285480) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 761941) (lf 882790748645785614) (lf 761941) (lf 761941)) (node (lf 140204444672231) (lf 891787497708060680) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99517413499013) (lf 1116991674574110772) (lf 891820483057057840) (lf 99517413499013)) (node (lf 106115624304824) (lf 7527172397661583638574) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 101166076878884) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443678910) (lf 882806691430170636) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 26941055082509) (lf 105564659515436) (lf 13153992772) (lf 26941055082509)) (node (lf 972888033719779464) (lf 1008911876090396736) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 109412288176133265261412394) (lf 138004280049768) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359031) (lf 972859992816402452) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 9932505108) (lf 1204357)) (node (lf 1433647) (lf 138550143057966) (lf 14497136710) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 9372026963314640552008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 1098986071620747332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520453) (lf 3375485) (lf 882787995705966614) (lf 11342520453)) (node (lf 9002857885867424759972) (lf 139654083887216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1130538755527983112) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 1130537662861443182) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175943) (lf 107213658685480) (lf 1108004266595762212) (lf 3691175943)) (node (lf 2056371) (lf 9297969755648862617644) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 747682760227078164) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393833) (lf 972886380290555912) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005875364007) (lf 963882481382768716) (lf 1062977062656868400) (lf 127005875364007)) (node (lf 1026932878649893058) (lf 864790090139303988) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 891803996086911014) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 6051198666989325418510) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 891794095449096212) (lf 2483101701)) (node (lf 131403384971431) (lf 12214501430) (lf 1071986461069115472) (lf 131403384971431)) (node (lf 13624729743) (lf 1144031961552699476) (lf 13624729743) (lf 13624729743)) (node (lf 9298226494919463764140) (lf 1130537660177088582) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 11544059948) (lf 14496743446) (lf 11610988677)) (node (lf 135802505339063) (lf 7379481348182792060968) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 882790748511567884) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 7305577260705321746440) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269899) (lf 918841537910636588) (lf 1071957877524906022) (lf 1269899)) (node (lf 12953559221) (lf 9371846803936382615596) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 1130534358286712852) (lf 1925349) (lf 1925349)) (node (lf 1121531563521802424) (lf 9003056017858387312648) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 57727649128457) (lf 1117010368419266646) (lf 1044943977549987910) (lf 57727649128457)) (node (lf 15503909063) (lf 1116991671688134708) (lf 15503909063) (lf 15503909063)) (node (lf 108807456308923179341512744) (lf 11141341222) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440925) (lf 90169483231246) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 135249863294996) (lf 13221666949)) (node (lf 62125695672361) (lf 112163608428616) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716473473078755400) (lf 10402881584) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943791) (lf 135250333057104) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 1335380) (lf 882795691481890852) (lf 11745222795)) (node (lf 136901614297269) (lf 8855337967672552390696) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056403) (lf 1107970729880502284) (lf 2056403) (lf 2056403)) (node (lf 69827109511271) (lf 8560027915313891016712) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1466531) (lf 900827139535339566) (lf 127554489745446) (lf 1466531)) (node (lf 12819292335) (lf 810743596075876398) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1044920335768289302) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703836) (lf 828752500785184780) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1044936279962468488) (lf 109962437656616) (lf 16510287990) (lf 1044936279962468488)) (node (lf 12101532530700077006856) (lf 1008906378532257846) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136905372803273) (lf 138005219033136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375405) (lf 1062968268845580302) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 972868789043773462) (lf 11208302727)) (node (lf 1482805) (lf 15033172052) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 882790748243132424) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129454063665) (lf 1130533264412213352) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 172051) (lf 16912449603) (lf 8707745998485074772004) (lf 172051)) (node (lf 1007677) (lf 9298167911833444024360) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 85221681266702) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440055) (lf 9127198728) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526040113757855906) (lf 963870386754863158) (lf 13153894448) (lf 8412526040113757855906)) (node (lf 680003) (lf 9150485876150976970798) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1130512369127571492) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 972885281047347212) (lf 3162371) (lf 3162371))) (node (node (lf 90671650296583557193433100) (lf 117659287601196) (lf 1098997069488488516) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 1144019866924777536) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 138004682702958) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 738671705970737172) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 118759605043220) (lf 1204359)) (node (lf 61026184060967) (lf 109963242962996) (lf 129755660517446) (lf 61026184060967)) (node (lf 130305886871749) (lf 1008918473160163404) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 13154607172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739467) (lf 3473789) (lf 107762206408726) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 6420241649148895789096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1130481581190922252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 16375832692) (lf 2007157) (lf 2007157))) (node (node (lf 100065692762246) (lf 1116985077504344104) (lf 127554355527716) (lf 100065692762246)) (node (lf 9224227824150015983770) (lf 7527136367765052981292) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802128) (lf 882790749048438804) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775554793) (lf 118756383260680) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8486322021408760414342) (lf 1080976073842098252) (lf 1071986461069115440) (lf 8486322021408760414342)) (node (lf 1026932878448541828) (lf 9298023803242437673012) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 118758397141030) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 82472901722126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 1044916484390387732) (lf 4630618117)) (node (lf 855780147877691534) (lf 136351656640566) (lf 16509747280) (lf 855780147877691534)) (node (lf 16040648847) (lf 1144037459110920276) (lf 16040648847) (lf 16040648847)) (node (lf 69826438324271) (lf 13288562758) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891447050372) (lf 12080930868) (lf 130851950936086) (lf 918828891447050372)) (node (lf 100617327796375) (lf 810740297540993064) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 85221547048972) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 9076464691784659927048) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 156136825651212) (lf 1008900885470511148) (lf 972885282792177702) (lf 156136825651212)) (node (lf 16980091061) (lf 8855355984270085161004) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 10403086356) (lf 1925351) (lf 1925351)) (node (lf 1024123) (lf 130851011411976) (lf 1024123) (lf 1024123))) (node (node (lf 92919941079177) (lf 1117015865977405536) (lf 129754720993360) (lf 92919941079177)) (node (lf 1646665) (lf 9298122882434240004148) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 138001863180336) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 101164599607310) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 7231862349700968775702) (lf 1006706695)) (node (lf 11216124835161333678124) (lf 131954818023496) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513271053890756680) (lf 698139315229851656) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114718383) (lf 127557845606504) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171593) (lf 14362001475) (lf 1071946878650023972) (lf 1171593)) (node (lf 106115288703145) (lf 918826688598081576) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956932425629850) (lf 698140415144149006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260759) (lf 7231871349203642138632) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414894044227608610) (lf 1135002774548742190) (lf 108863999754288) (lf 88255274414894044227608610)) (node (lf 1441187619047702576) (lf 9371756733043346669614) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 1130534358420930582) (lf 7852630117) (lf 7852630117)) (node (lf 9335178535360133824700) (lf 8560027917512914272268) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745468587) (lf 123156577386536) (lf 9002902928456405270596) (lf 11745468587)) (node (lf 128107668906183) (lf 9371909859828724056118) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 138001864130628) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457327) (lf 130851414065166) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3342703) (lf 118757322522646) (lf 13355835527)) (node (lf 11363716799950764785684) (lf 17046683732) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12618104422856248672278) (lf 85221278613512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13577312605488242360368) (lf 1130537662458789992) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 696341) (lf 17047249022) (lf 107763145932836) (lf 696341)) (node (lf 11585104751533025017898) (lf 9372026945722454507560) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826911) (lf 1044920335231418382) (lf 1826911) (lf 1826911)) (node (lf 135805995245751) (lf 118759604944904) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 105564055699520) (lf 1062958370958917680) (lf 1368103)) (node (lf 1728707) (lf 8855355985369596788782) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1062939682415673380) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8707754992490189996044) (lf 3227907) (lf 3227907))) (node (node (lf 90673421238057828838834188) (lf 138550008840236) (lf 127556503011396) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 9372026958916594040896) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 891820488761327684) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375425) (lf 972867689397911572) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1098979474081218580) (lf 1335435)) (node (lf 34637770711055) (lf 123157382692916) (lf 130856380121168) (lf 34637770711055)) (node (lf 130305886822541) (lf 9371909871923351961676) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 138001997496390) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 3383707) (lf 118757322784790) (lf 1155085)) (node (lf 11437260579116744491030) (lf 774711500521963560) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930391) (lf 698140415009931276) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867093) (lf 972854494452875272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117659959222406) (lf 783720904101576748) (lf 118758396264486) (lf 117659959222406)) (node (lf 532541) (lf 9150449846254446313516) (lf 532541) (lf 532541)) (node (lf 843877) (lf 85222083919892) (lf 843877) (lf 843877)) (node (lf 136905775456441) (lf 1107960283043332104) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 22542605918217) (lf 1144026466477916236) (lf 891820490707484740) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 8855337974269622157364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 1062940781927301158) (lf 15503777959) (lf 15503777959)) (node (lf 3326223) (lf 7231862345302922264590) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 1044953870738718740) (lf 9463472261)) (node (lf 1071961176664227982) (lf 112163071557696) (lf 15839461484) (lf 1071961176664227982)) (node (lf 130855441318030) (lf 1144052852273938516) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192090799) (lf 127553751547984) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215997189164187654) (lf 12885450816) (lf 828753601907441700) (lf 1215997189164187654)) (node (lf 7010591510958326464662) (lf 7527091329569755938856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635)) (node (lf 1135043461982863540) (lf 7305586267904576503816) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1335331) (lf 1080971124496269356) (lf 108862791794726) (lf 1335331)) (node (lf 4362592303) (lf 9150548925446248644652) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1130494776001740822) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 78074720927756) (lf 2089211) (lf 2089211))) (node (node (lf 128104447402121) (lf 1135043456478969976) (lf 130856380727406) (lf 128104447402121)) (node (lf 57729796874311) (lf 9372080995515052818484) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915945) (lf 16844980272) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326245) (lf 1107986672933322766) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 8707601875600417259542) (lf 1543626759)) (node (lf 92487031301390908245950482) (lf 13690896460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 738675560167014408) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 130856380489838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675923) (lf 16107462768) (lf 118759605174308) (lf 1543675923)) (node (lf 864792845495992488) (lf 9150503887250951602216) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389402717) (lf 85221681004558) (lf 8389402717) (lf 8389402717)) (node (lf 113038991888536552793096246) (lf 8560036922513145774088) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517413531813) (lf 918841538447507508) (lf 129754720993328) (lf 99517413531813)) (node (lf 175926223028272) (lf 819750795330633774) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 747687708499165220) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544902398014) (lf 891789696731316236) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15772016811) (lf 139649252048936) (lf 1044942872669454404) (lf 15772016811)) (node (lf 119310502109321) (lf 8855337980866691924032) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579047833768) (lf 16845832272) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277107) (lf 828744804740546580) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 891813891356016662) (lf 7305658333200028598407)) (node (lf 103916265447589) (lf 138552827412566) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 1044920334828765192) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990184) (lf 16846225512) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10000416900) (lf 810740302842593320) (lf 9002902910864219226148) (lf 10000416900)) (node (lf 1548443) (lf 7527055302971760164908) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1071941932995690510) (lf 15101321431) (lf 15101321431)) (node (lf 135805189939383) (lf 12349145096) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 56628540203047) (lf 918844288233209928) (lf 129749620490288) (lf 56628540203047)) (node (lf 97926681115943860034904130) (lf 1135002771931168814) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 11007123492) (lf 7047274535) (lf 7047274535)) (node (lf 3416479) (lf 1071933684510752780) (lf 3416479) (lf 3416479))) (node (node (lf 130304812884133) (lf 105564793733166) (lf 118760544010310) (lf 130304812884133)) (node (lf 1679437) (lf 8855355999663247949896) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 118760410406980) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 972868788909555732) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 1044916484390125588) (lf 90119)) (node (lf 1062952877763674252) (lf 123156980039726) (lf 13288210502) (lf 1062952877763674252)) (node (lf 59928820162573) (lf 1144024264971288648) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 1130533261996294212) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9740205152082650513412) (lf 3539321) (lf 1071957876451164182) (lf 9740205152082650513412)) (node (lf 134702591025301) (lf 139653010145376) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1130534357481406472) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 15838961772) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 918826688060915747) (lf 1062968270321975332) (lf 1237015)) (node (lf 2056383) (lf 7379508371979579588652) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 16845488142) (lf 2089183) (lf 2089183)) (node (lf 9372063017957162926262) (lf 9076680864566774104072) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100617059377319) (lf 112155823800355) (lf 129756868476976) (lf 100617059377319)) (node (lf 125907840344261) (lf 9150666020136072118318) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 138001058676774) (lf 7986798631) (lf 7986798631)) (node (lf 3383707) (lf 8707908114877520871436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3342673) (lf 8560172037099036901396) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 105565330604086) (lf 1099005860212703312) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1008923970718318676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 1130533262130511942) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 10066984982) (lf 9887797121270128132100)) (node (lf 101717107957927) (lf 9371720700947792756776) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221000) (lf 137998104920076) (lf 136354006221000) (lf 136354006221000)) (node (lf 112434676557187077582389332) (lf 666607514862911496) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 18790662152) (lf 900814488306475052) (lf 118759605190694) (lf 18790662152)) (node (lf 499757) (lf 8855337969871575646252) (lf 499757) (lf 499757)) (node (lf 843811) (lf 1062934734143586324) (lf 843811) (lf 843811)) (node (lf 136904835801273) (lf 1098997065461956616) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 26940786647049) (lf 139648916504660) (lf 1107993272821661764) (lf 26940786647049)) (node (lf 13490512007) (lf 9298077846437966217268) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 1130537658029604902) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522841) (lf 8781388847497343172622) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 127553281785876) (lf 11074117765)) (node (lf 62125695688745) (lf 136352327729216) (lf 129757942218856) (lf 62125695688745)) (node (lf 62127843418185) (lf 9298240000213807661152) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 138004682096720) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 13690830915) (lf 9076545771971115532324) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 7527172394363048755240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1130534357749841932) (lf 2056415) (lf 2056415)) (node (lf 69827109511283) (lf 828752500516749320) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1351843) (lf 810743601377476654) (lf 11140726822) (lf 1351843)) (node (lf 12953575607) (lf 9372062976718496792620) (lf 12953575607) (lf 12953575607)) (node (lf 1597603) (lf 1130512368188047382) (lf 1597603) (lf 1597603)) (node (lf 14020088513050675216444) (lf 82472767504396) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 828755251310133384) (lf 98967321215016) (lf 15570763880) (lf 828755251310133384)) (node (lf 57729259970569) (lf 9371846809433940754486) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 138004547862576) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326247) (lf 1062927584633421838) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 747680004737122326) (lf 4765048839)) (node (lf 16308953267) (lf 138552156323916) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879364) (lf 137997836484616) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722695761) (lf 1769595) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 16644595832) (lf 7305793448880598712356) (lf 14161207443)) (node (lf 516157) (lf 1144006672785244200) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 1130511268139532302) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672215) (lf 74772159791112) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229502117) (lf 1135006073083625524) (lf 107757508788272) (lf 125906229502117)) (node (lf 565315) (lf 900815588623450158) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 882795697320525860) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443547838) (lf 101164465651724) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 59926672416805) (lf 109962706092076) (lf 1044953873959944260) (lf 59926672416805)) (node (lf 1044945627757707400) (lf 1080969471202066496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 129754721378412) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 8559964871516177481748) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 882806691967041556) (lf 1335429)) (node (lf 26941189349415) (lf 139649654702126) (lf 8707908146763358076998) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 9372062992111659581512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 1130537660042870852) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004101) (lf 3391869) (lf 972885281718435862) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 138555109113976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 10402988040) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 1108016360619688046) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 1008898686447255592) (lf 14496858148) (lf 5838921751)) (node (lf 1400987) (lf 9371756731943835041836) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 1130494775867523092) (lf 193520556818524) (lf 193520556818524)) (node (lf 206716307161204) (lf 8560181037701221892104) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6715398561535624495238) (lf 1008918477656555596) (lf 1071984262045827120) (lf 6715398561535624495238)) (node (lf 918844288368394372) (lf 7896071253637961613364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 1130512369261789222) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 828743704826249230) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 8560181044298291658772) (lf 4630585349)) (node (lf 131403384971407) (lf 117659958689846) (lf 15838576720) (lf 131403384971407)) (node (lf 16040681615) (lf 1080987063388209236) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 1107994370387132486) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472325) (lf 13087637548) (lf 8707908120375079010326) (lf 13758472325)) (node (lf 101717107859607) (lf 7527055300772736909352) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 1130511268005314572) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 666607517010395144) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 156134677839884) (lf 94568939421740) (lf 1098979475289178150) (lf 156134677839884)) (node (lf 12953559213) (lf 918828887621337132) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 1098963531162615828) (lf 1990885) (lf 1990885)) (node (lf 1121531562716496056) (lf 9076842994153359736840) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10920940892388331929636) (lf 1135024764781297750) (lf 13289062470) (lf 10920940892388331929636)) (node (lf 14430036103) (lf 1135006070466052148) (lf 14430036103) (lf 14430036103)) (node (lf 108807751456828358694338600) (lf 16845684774) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473693) (lf 828753600431046670) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 6125057705276382412822) (lf 13221798021)) (node (lf 62126769446957) (lf 13422461000) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513262256791060552) (lf 698134917183275016) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718439) (lf 138005219033168) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222791) (lf 688195) (lf 891802890870849572) (lf 11745222791)) (node (lf 106115288719529) (lf 9150485872852442087464) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 1130538755796418572) (lf 1728667) (lf 1728667)) (node (lf 69827109511255) (lf 90169080578056) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1351717) (lf 918829992434565166) (lf 129753513033766) (lf 1351717)) (node (lf 17114325175) (lf 7896017207143898185774) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1130531059885998102) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703804) (lf 7231862344203410636812) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1044936279962452104) (lf 112161460944936) (lf 891820483728162884) (lf 1044936279962452104)) (node (lf 119310502125765) (lf 1144014369366638646) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803241) (lf 1269808) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391789) (lf 14496677902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 8707610882799672016918) (lf 13355786375)) (node (lf 64324987297813) (lf 16107044948) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509764628) (lf 1130511267736879112) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13577312605488510992464) (lf 1071984265065775208) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556941843) (lf 16913031292) (lf 8781532974780047196196) (lf 3556941843)) (node (lf 516147) (lf 9371954888128416448552) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 137998239399950) (lf 16980386013) (lf 16980386013)) (node (lf 136905775308983) (lf 882806691161735176) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8412490009117514285188) (lf 1116992774085738550) (lf 108857020432432) (lf 8412490009117514285188)) (node (lf 1614019) (lf 9298059828740921819182) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 118758262923300) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 107761535320076) (lf 3187075) (lf 3187075))) (node (node (lf 90673421238059478307651620) (lf 123156845821996) (lf 14497120324) (lf 90673421238059478307651620)) (node (lf 7181279307) (lf 8855401031261475225664) (lf 7181279307) (lf 7181279307)) (node (lf 9224444023324234301610) (lf 138005085356148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473723) (lf 828752501322055700) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1044936278552674324) (lf 1335431)) (node (lf 61026184060943) (lf 112162266251316) (lf 135253218738246) (lf 61026184060943)) (node (lf 112713566560397) (lf 1135019264605585484) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 13154345028) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 3506557) (lf 891795194960723990) (lf 9597722763)) (node (lf 1499191) (lf 6715389554328785485864) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 698139315498287116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867123) (lf 16846323828) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117657878806662) (lf 1116999921246863400) (lf 129753378816036) (lf 117657878806662)) (node (lf 1548349) (lf 864785692092792876) (lf 1548349) (lf 1548349)) (node (lf 15101321433) (lf 1130511268542185492) (lf 15101321433) (lf 15101321433)) (node (lf 136905775554777) (lf 1044909887320621064) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8486322024707295297670) (lf 1117004870861127756) (lf 15838576688) (lf 8486322024707295297670)) (node (lf 1630279) (lf 9371810779537410097204) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 138003206160422) (lf 16040911015) (lf 16040911015)) (node (lf 3162383) (lf 6125057700878335901710) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 1062930883168305172) (lf 2483200005)) (node (lf 1071961176664260774) (lf 138550679928886) (lf 1062977069904658536) (lf 1071961176664260774)) (node (lf 16040845455) (lf 1117024657037197396) (lf 16040845455) (lf 16040845455)) (node (lf 13503521126143666995246) (lf 16845946950) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 12215148598) (lf 134150485868566) (lf 1171471)) (node (lf 135801968418967) (lf 8264952085320225423400) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765696389844770111562) (lf 137998105182220) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664461493) (lf 6124994647185017716744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1279072875734794252) (lf 1008913530458210348) (lf 107763280150566) (lf 1279072875734794252)) (node (lf 16980091053) (lf 9298077842039919706156) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 16845537300) (lf 1990887) (lf 1990887)) (node (lf 1040507) (lf 134149546344456) (lf 1040507) (lf 1040507))) (node (node (lf 128104447402149) (lf 1135030262339436640) (lf 130854232637520) (lf 128104447402149)) (node (lf 44535120453701) (lf 9371909858729212428340) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 108862053597232) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 78070694674446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 7305649325995941199894) (lf 1543577607)) (node (lf 11216124835161333678120) (lf 136352864600136) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12396716473473078755400) (lf 1130484879457419272) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9372026984762366017710) (lf 138004280311912) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1155209) (lf 14362894422) (lf 11006246948) (lf 1155209)) (node (lf 136902151184565) (lf 7896125290236420390952) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 738675560569667598) (lf 1810525) (lf 1810525)) (node (lf 69826975260727) (lf 7305658325498614562824) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274378863047984037892) (lf 1144009973803499566) (lf 12348686384) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 7084369475098456277038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 1130538756467507222) (lf 7315693637) (lf 7315693637)) (node (lf 2089087) (lf 90169349013516) (lf 2089087) (lf 2089087))) (node (node (lf 11611234443) (lf 131952670539816) (lf 9076689904751377694788) (lf 11611234443)) (node (lf 119310502125705) (lf 9150593966940080570422) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579048063144) (lf 108864000450630) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178801) (lf 6051207677487115059220) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 1062931982679670806) (lf 11208417415)) (node (lf 11363716799950764670996) (lf 123159664394326) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 119311441748167) (lf 137997836746760) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 1108013062084804712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704687637) (lf 774711505823563816) (lf 972886382169604132) (lf 5704687637)) (node (lf 1564861) (lf 9298275998224501112872) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1130531059349127182) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323415) (lf 1044936277747367944) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30239724216359) (lf 1116998271643877440) (lf 13288128560) (lf 30239724216359)) (node (lf 1613893) (lf 9150503890549486485550) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1071946881670430756) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 108861046964236) (lf 3293443) (lf 3293443))) (node (node (lf 90673421238059478307602444) (lf 139649520484396) (lf 129755526299716) (lf 90673421238059478307602444)) (node (lf 1925323) (lf 9298276011418640646208) (lf 1925323) (lf 1925323)) (node (lf 68726792478765) (lf 1130512371275055172) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408193) (lf 9076536755975767752724) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3178833) (lf 12349243412) (lf 1597579)) (node (lf 61026049777679) (lf 131953475846196) (lf 134154915053648) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 8855446073854818779212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 118760544624710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020005387) (lf 3408255) (lf 1044917583902015510) (lf 3020005387)) (node (lf 11437512784544503578662) (lf 8264916056523206393896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043081) (lf 738675560435449868) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867061) (lf 972855593964519432) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1543675913) (lf 878297596391964716) (lf 1044926379994775590) (lf 1543675913)) (node (lf 8389140541) (lf 9371810775139363586092) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 137998642053140) (lf 876645) (lf 876645)) (node (lf 136905775325369) (lf 9127460872) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 57727112241189) (lf 123158389325908) (lf 107764488208452) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 9371846808334429126708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 1130533259983028262) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 7305649321597894688782) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 1062968269248233492) (lf 10000343173)) (node (lf 26941189365801) (lf 12885590080) (lf 15973679214) (lf 26941189365801)) (node (lf 130856783528078) (lf 9150593984532266614870) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735783) (lf 138004279394384) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 148437156880394) (lf 13087801408) (lf 7231871364596804927524) (lf 148437156880394)) (node (lf 9076653869361651925158) (lf 819747496795750440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1130531059214909452) (lf 2056413) (lf 2056413)) (node (lf 1117027414004498612) (lf 675614716265152520) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 303139) (lf 1116987276527599660) (lf 118758396526630) (lf 303139)) (node (lf 8523358271) (lf 8855446056262632734764) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 101165472858134) (lf 1925315) (lf 1925315)) (node (lf 2056435) (lf 7231790286609372577804) (lf 2056435) (lf 2056435))) (node (node (lf 101716168319113) (lf 1144050657881211000) (lf 135254427238518) (lf 101716168319113)) (node (lf 44535120453641) (lf 864791189650931766) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 16846094384) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 882783597659455502) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 8781388851895389683734) (lf 2617368583)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1130493675550572552) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 138004682965102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 16107044931) (lf 1044936279626416164) (lf 10134659219)) (node (lf 1116998273120780468) (lf 9298077839840896450600) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 794717) (lf 137998239137806) (lf 794717) (lf 794717)) (node (lf 140204444672243) (lf 91268592222216) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 95119098552453) (lf 98966985932852) (lf 134152767569968) (lf 95119098552453)) (node (lf 175926223011888) (lf 9371765740242601426990) (lf 175926223011888) (lf 175926223011888)) (node (lf 6778560549) (lf 1130494776941264932) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544365527102) (lf 76971183046668) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8633859947400709554314) (lf 95669054717996) (lf 1062957271447371844) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 9371846814931498893376) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 14497022107) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375413) (lf 7231799298206673846292) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3252619) (lf 101165136740374) (lf 1122313)) (node (lf 103916265447573) (lf 139652339056726) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1130531058946473992) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175186156) (lf 1071986464089030764) (lf 16175186156) (lf 16175186156))) (node (node (lf 12080816274) (lf 819747502097350696) (lf 9076689887159191650340) (lf 12080816274)) (node (lf 2056381) (lf 783720898799976492) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 1130534357884059662) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968363734) (lf 882780299124572168) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88858040197222780681601030) (lf 1080973872671359048) (lf 130849266335792) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 8855401021365870575662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986864231) (lf 16845668388) (lf 7986864231) (lf 7986864231)) (node (lf 3449251) (lf 9395896332) (lf 3449251) (lf 3449251))) (node (node (lf 130303739076749) (lf 109962840309806) (lf 1044943972181082182) (lf 130303739076749)) (node (lf 59928551710789) (lf 9298077857433082495048) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 138003206406212) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522881) (lf 101165002260500) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p38669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16341ea92dea7b316041ce5325a64a1f1a9ebc6df0a914f563458314a7a7147499553d188e2129a9e7c3d10bb122063f98880909b222c4268528a79b05240ca53cb901e4d229dcc56527714f261e885d4a78f0ac40ca53c586ce00bc1c153c388e20a5c08d53b986de4ee29e0c58926554e769ce8624a66f4cdc40253bf8282161c14d8182a77301349dc53bd828216240c152e58b224b929ddc58526554ee61ed8392a76f084c0c053b5808a4c1a42fc85f0f8d4976005801924b94ece952880ea7630f9c25553af8016005407e53ad90761f129d5c4c5083d4ea69af8802a74f14f432b447f88fe11ec26a53a58b5e4e8e1ce93a1a626215a9cfc21503014e7629e86b8a7371e44992c7f3102a0e721cdc3690735125e1b883d32649125624a84c3092d4e66343856f0a914e5e25583a309494e562b79326a7270a6c9bd485f8fe6217c2d553918b0a11cc1cf478f90761e3a9c7c06b01250b162cc806f07650b0e161830105894e362b187210bb54e2e2b187230bb54dee0a0937aa71301040378092a70f02e49c2c7c30f3721fc3cd53838a8614dc9c0c48307654dfe006800b02294df60058116a6f715f40318182a6f31a1c38c8704852b1b9c374811885230a5417c8290a6ef140c1d1848ea54701ec95153758a0e190c3b152b586a24ad2586cb0d172a0ca45824b0d863e0c6418d8b0c823b12fc25c834f0ecd046608e801502311b0e0a3804702d51af61f8843a8c5f1b0c29786bc8c5718bc296862aa6e722543e8c8790fa12fae34f86a317d54dc62bd85aea6df074c113536d8bce195a9b5c56f0d754da61a682bca6cf1514012536581be045a9b1c52b0a5a195a8dbd1b3236e196c8da53618fe6217a9afc889101a0e720abc13f006607ac0ab535d81be04029adc5e70c591c1e34386be8e071c0c29b8706a6b345f48bf865b22f54d5e0a481978b36065a9aac34925714d4e1b784ed07290a86150935191421fa644287e8a69f0dbc2b98394a69b0acc248487b911621ea9a5c14b03ae0092995c05b26554d262c4839d86d20e729a3c36900ce0e7a43ec87310f94d1612f8314a68705242cb8548a6831ffc3c4533f81ce11ec231489b877e226a99ec4ff08754cee0dc859700da064a99cc0870f6f1edc99bc88b0f154cd642d87db90fe1f6a999c5ad26630604997c7ff10ad209641d8824a64322243eb489ba642226c043532da626207a995c369073a021c406889b91121e22414c89b113a20a2994c1d5046920b6442882ca64f0dbc1ee932580860e4a991c5490e7e1a3426a532186d205043df880d03061b4c1cf531f87b6175298ec58b0bad4c6e09f929d02b5223e19e83568efb223c3be9319907e143a98bc31d06b1220e449870f0eff1dfc441438186ce0e021ccc36907314c563da931391122032988c4c109a61082987c13f02ad1d1639a8744a6131cfc984530d86ce15441e18380a6171e543dc53098d121352983c0df01f94bee97d850ea60b1cf428286fb0ecd4c0e2e68682a5b30cf496c53018e6e1b3c3ac52ff865218043a452fd8a224bee1ad92f9908a211c3fe52f78e7a0d2c3b4475389e21d4a97ac3f70e82141c3248769060617ba979c73b0ea21d4c34385690a9103fe07f800d02094bc60a380410ae20a140df81708ee701341c7477180121dcc3b852ef8a221d7c976d25710791e8e44287a2a5d70d443b552e98aca0e32973c567036e1762972c149055e06ec0ca52e38cc615dc2d852e18aa6055a96fc48107654b761338314a5b7097c15f52d9863e0d6a96bc88910ad4b5606f811a8ed71cf43b552d386de051c0278024a5a315ac20c838c90df22244374cfd99fe33f426a52cfa5962162966c573009e0e42404c83b10114b2e44587b68f7b09b416f477b8ef61ef204dc12d01354b2627692c787e21082962c63104754b0e39e81970b2e166c3b552c18292065a95fc0e502294af606f8114a57714f435d52b983aa08ea95bd29f0a214ad639e85070caa1da2959c1490b3a065a958c8070f2b21fc3ca486990fe21a2957c6870d714ab62768420a55713bc954c335254f1cec3a952a591162012951c59d032920c644e8830a5431eac41f47cf91221f3a94fd259107d20ce4238832a53b202441d87baa53713c421352998ba60faa94bc7e3110a1eb23b2c73d0ec94a56402888b10b14a4e34f83250e8d4a462f38626a51f1f8c4428892a51b075411b45df8b1a17522eec5dd0a56177a945c783112d4a2604e85f1250521de2c987008f031e0443b526b864e49aa943d257111949fe191927ea50b052c0a68314a507075410352818e760cdc31187548ceb169433a525f8e6a497a93fc73509d61a7c3a3527da4c60d6293dc7f70f5722443d55279a4c60d5a93bc15d24eb0ccc1005273863e0c6c59547e191221f82938c37306ea1352937c45b08e949b613c9266a4d713ac2fe8748a4d3097c933c1d506660c52932c4eb0265498e92c87f68f0f1e1c4188474a4c30cf419d8b58a4bf13ac3a3525d8ade0e4a425c7b50fff22243df47858f0a1ffa3b7c76f109614a292dc22711461f5643c87d48fa722743e952599122223a92bc89d1135495604e8206a4a70ccc101525186b63df644d889d0fe91e0e3c187b086bf3dec7af865f1ef90d761af82e706b9493e26f8515863a04ca289c515095a144a926c3f70871) (ReplayFast.packedGroup 6 0x51d686f83bd21b551ce7d183bd1f3d51c686783bd21a551be7d183c31f3951b686283c3217d51ae86983c3219951a62bd866d073a519e9968454a70b017c1098181270a0302a32c66d0cca4442a31d34928c34eb49de545f842602542c493868a4b3e7c7a880952182433c109805f0a4a02f406f879b02361f0c14b817ea8bb1014986545b8e621a1c39750eb877a0edc8755459a8aa3e84868939921854cc69989348a85702541ce88110f3602ea7d2c57b0b62215c42d931310460e74228806107fa3cec20284071f3a3e942b58390a833172438d87210d2615229f2c4c3099610ea292d0cf1f3e43047f98f510282084c02f8031012a02f43cc879b0f8605fc0c082970a4a046c06d8770a76f1594a014feba8aa3fb47c68feb27334d242c4821326614e4604a821f270f02f49c28180a69f43dc1de9104a66320543df8180a63f165c0c95301a1ee0edc874489d8972227297fd38703094b8e867866d21f14b8627f86bca58721c431b52938b3a0eca935c58f0765227625e843a9137161c44d489189be143a445c57d266122262be92e2910b013c9a7487f82924b0a43cc055285521ce32f941890cb01649db486386de4e62430c06727c921561b4939090a704fc97048518e6a4bfa423c4fb260121162b2931e8e971cd43a54155827e05520adc13f02b5054e09f815282b304fc0ac437d86ce0df21bfc36706fd0e161b38384830b05040c2417f828205fa1cfc369073d06060a081808eb71cdc3ad47618e6e1d823aec7370eb91d6639b875890771cd493548018e6a4a4a3a3c7350e8d0e861b483a08e931cd43a4475f8e6e1d7a3d9c8010f651e9e40087a68fe7211c42247a5908e1e923bcc7f30ef11e763f9879c8f231fcc3c8477790761dda409c83b1025207643c881c902f21e440b47c990f21f223f1c8850fc520e644888388fdb22443f6477591221dd240dc8911035213e44e884e8fdf22743f747e5913a1f9212ec87304b9208e43f88228f27222c3c9476d91121db22f2c8650bc9213e43085e49073218c2f2452990aa14a241bc8530a5120d642885288fe3213c29444b7907212da3f7c835096d1fb641b84b685eb1fc417a47dd8fde0bd23bac7ed05e909763ee825c80131dd4004476d8eda00223bbc77700111de63bc8008a7b301849ec538380f24e0a9dec06727790b161b882c4a677052499d41578ab2055a99fc375267d4dd639e9374a693019c9a447538e761d4a3b9c36f0ee54b461b792d0a5d30dbc97452e78b224b9a074c12b01d11a4e39f869283bf052c0ef47638e7a1d8a3b3c73d0ecd1da639e8768832705240c94191829206420b9c14702e505c60a3817082db051c0b6416f828e05ba0c7c149031d0e3e1b7838e872b0dbc1ca45ef8e8217ba3a8c73b0ea11d3e39d874e8e9b1cec3a643b386e20eca135c14d04d5118e1ba846282d7051c0b547558e761d5292fc32b24bd0e461b78390871b0dbc1c654218a0e5082a0fc599283d4b9603b92e4a8af0d3c98252b380f64aca966c36f25994a062789280a8ab01840338f96a8a70c2418182bea8a31e5c401544f8a3e18daa26c1b92545082e13680fe840b081417d820aa7c312f421f465b8cb616a29e1c04307a6024a999c6470d014cc60d19332a5af0f5c1b88481058949a62f38624830715ec0c192d726e120362b593e08f630d3493442318f620bd442387f0832b06e403681492676165c116823103291f1e03681b9278d1efe3f987c6830705041b487bf101a060c9e1839e832b06541538314a5c7068c0a092e3042a4cc2a25c3f108494cce0a082150cc64ccaa24d32f0b59511e02183dd271d51162f3924ca64b15ec99253a1a74216b2a21c4cb0931510610680bca87f0834060543d85621c7c171543b82920ac42cd819084ff0fc421c410584fe04129e3c149278d20ae448882a87270dbc1c95439a4f60d52a1bc59b05624de2a1ac141043e06021c1c367070550ce39284a6a86305040c1539b8af64e6a0cbc07702920aec0cb542f8af60e72a16c51f0b594a8e0a492a2819b0334012539f82824e7a951c2af254550ae2be93b6a85315442bb86630b594e8e2bd93a2a78f166c9e354278056021aa12d29526e14d863c893610b59508e9b08790a8431954975538180f24e02219c43309a9507e1b88079091a0eca1c9c04d07254bbe27c92ee90cf222c433541d808611060de8092887b10f42628440a83702f43cbc8890f2d21c643f8870a83307a42ab840b27d5505e9908252a7ef05049fb5415807e024aa09c63710eb1f1c3f98874a823141c93847eb913a1fac17a53c98b1e4f22a07c33305254ede0a081a1276d503627f851aa8171a1c37f54098ac2179c33b8628a80f14741ce488182924a8a36ec6dd11021f1aa02c32f0401500e1b78392a8030e749ffc0bd27fb1e6c40853fb8b1a175a9fcc4cb098a123a9e5c309046918f62eb854903ba18f411d4805900a222c03393caa7ef060412b9321a6421efa9fac2fb04694fce265848ea7c30dbc02493e0a7e312141598118a7df0a1c172427b84fe09ec18a53ed87e210fa9f5c5e30c054fa614380fea703163c1b89380a7cf1464255538187aa4e029f2c36905364e449de93ada75a204a9f1c3710ac201241e893e1883a0e429efc41b082e13529e4c56527914f7628184d4a7b7145c25452df86e2)) (q (ReplayFast.packedGroup 6 0x6640e28fa7217a01849cc90ca9f4f518c0e290da9f4b035c7a84a5194a2043c5144f978f3a3e947cb8fa31f32068c4e68fa50a4a3e5c3ce8fa31f323e9c8814ff7821e0e7a7d3c1a30cda15f47c9808d01123e9c7cf934910224c4c411885708a251ec2d683fd29623e727d3c1a30afa018c16294791f563e9c9c9821511161f0c28f92c29f4b1e742928fa51fee035ca57805d139a5204a4290c51e9215eca154ff79f4a1e742929103295e01740e48199011a035c7fb906107362044989882310ae52148628f49217615eca4e866d217e431e22885ad07fa52c2830c05d08e65164a4290c5218e42ec2bd871f0cda0e7482dc4a910221424a3e4ff7a1f243048678f510afa4d3a7d2c79d0a4a440c0379479076615d47fb8093004e010c01e803f1f4a1a0482d946514a9416e02e90d3217643347a58fed02820d9c04a945d01ba521a828d1050346430a7d2d05b209e3e940d190509fef01bc1d9857528f21e74881819901ae3fda82fc21303013e9682d904f20be017c10f866103021f0c3ff887110ae50b431b479da2061e747d28f9700da4a4ca45941d28e53e96292879d1f2643fc88180631f4a518c7cf948b0b1215949c383fd20c243b439394b5095217747d585090cb211cc1d0932d08a543b63ce8f9aa0c314943ce8f93220643fc7d281c51f353e96a398fa328de01bc16294790afa010c9ca8fab1f4e024c7d4829b0e1a19840cc854f10be4dea3ced0ff0a4a440c7d2806d252641840de85910126064c021803d041a528402e94ad0e4e12a42ee85db0a1219642b09101076e3d3c8768095080e1e72830cfa500da4a4c87f91031fd6010c25190f3071d3e9687f852522063e94830911101ae419402e9101076e515439384a902720b94171829728da3d3c8668095217e162410992fea8db097c9ca8565277252d4149946b85ee0b1aa2ad0bd220643fc7d290610a4a035c8329101295a0da49dc90d7028201741098f4d1fde025406e80310013002405e479d8f3a02f29fec3fd080a439c9c3c0430aca0e42888d061038a4392830cfa521fe1494881945500ba44449809475270e035c83094712902025410981a3017a1e6c40883a108e6444c38f84a6a70f4c04881852528aa017406b906128e24d3e04a9062a60315f42c490f8a22343041de90c4a1e7145c35e50619eaa0ef47a84fa5a1fe1494881806f058a49aca3c83b30aea418402e93010126010c01e946d1f4a0254888821f296e444c1e190f2a22344441e190eea603440c29290ff00de0b149359479076615d4830805d0a56066406b932728d63e9404a946d20c7084c9c35061a93e416c827906320be010c9ca805f0cc2087c04990610332153c386885f030143fe881930121fe3e82980d301008601b49498093037a4d3a87fd1032602149486e9483269e41642b281c500ba035c8688f53012a52d487f90c3221a16241098473017a4ff41d050ff8aca52d402e90c1042652cc87f94b785364bfaa5ac58d0e3a176aa59c5750b0e176c38e90fe8f3b114c3ce8826a9074c04021806f0766024c2ba819901ae520aa58c54b072152be827805f20ae416c82881a3273152b686d83b721b152ae2c68715281552a60a48024a94f437c85e81a3219552962328bfaa94714741c054a1a0ae0edc82a40098f360022a4fd05b07864152a4ec0350af651749d9839ea75300d4a2e857b2751526e7a1905b20ae41542bd8061006a4ea4a2e54999046201a980d30100de49ac87483c3220916ce42b85b18b6614742d85497a5c61142a4ac56b2895518e037926a9adb35ac6b684d4a8ab416c1de9056830b51547cb946326921624408881510461efc22882470309524e2028380a9231e643cd92a51022501ea038380a91f01ac08b548d8ac219dc2ec548b9f3e0edc7ce5489900e208c228866d1f31521e3b688028a4b01ac292800d022d5216030934910221e6c05d80c1012a084c7a55481a1f243040d190cea8bf3d2420290bea7234a54a3d5385a65e51ea875d0d9080a3d327f5d0eb21f20f0c8734fa59eaa0f0c7a74b53a8f6154401c8859254a0e0a292c06b012601ac292926b033206f40e290bd1f36432c86d85890426017c0c087c30f3602f404a80d71e99149603591030126035c0cc8b53272214940dc8f9b21be432c86d866d0af601847d2839d0e16204441184550a1212a486e4525833214947f59481270a142438584a928b13fae85d945f28c63fac14b92d4a70b4e147d194778cda3e929c2d455270a4e647d290c4a8bf51541b48f9921763d2c0a0934928c602540188815052e1de406d811aa723066488183b3252651e42ba8ff79fee51943408a549fef3e6485d90d51e96017c9c84b5380d6024c0cc80d722062d4ca3b947328e214941de9455218a517c7aa4b5380d64d94881806b01ae024c0cc9293076615d4a4181c90a5651e4a0f948528ca128c28b86810ec610fc08c83f105560b4c1658391047a51b45a9821328dd2d4e5bf8b8916a62e1c07986cf1fed5216881806b076614aca01946aa90743447d090c300be084c0c087c30f3602f404a8f52a90352047d18f9f1f2e19b4a339348a9034e1422a881f0ffe4c4ca4090f926924312a40d47f21825154a17547f80be084c2be8180a70b4b8c33690c50b124e12a3ec82308a951ee2a885aca8f316541d954778372) (q (ReplayFast.packedGroup 6 0x51060f28252a0af06dc82b4433885a10ca9cfc583273d50fe0e08567285b0a0c0b8542b87fa50962af8380a83b0eec1ce53ff8abe524a9fec58100524caa1f9c3f30bdd4f6612f82c0a75301249db53a5810e4e869a08180a7231604995538590260e729bdc58f0e4e4d3e1ea85daa6771c9c2eb5335850603ea980c59d03254b8e33683bd0b594b0e4118450a563017c9a7511380660794987511187c201040e1938ea21b15c40b8510b84a64cd42d851098972124a87fc041012543be1999282a1ab02c421150cd80da024a863c56702dd430e96588590b59418e0e28092a0af16442b38fada79a064c0b887b102dd3e8e2b981709f430c0c1034f9d8ae605ba7cbc04102d53d5628193ec9e9f140c2474f4ba5960562600c57d180110a62be81a50301108e21184bd08513d0e2c48067042a4cc279dc59d0196064a6b4c551284a1e923e5d2c707e212e421c479b8af60ef41ce88112626208c42b90c68f2708cc290c5972581147e119931e832b4e443d241058d56152205dc1051f42041405d83dd1f3a0f847d19103076a035c79d840529121e92082c793020a06f403680d70b22064c10680bb07be0f841da9103032a01848748f53012a101401a87ca832b041405d85a11f5904163c980bb076a3d0c1cb806121aa1f1c06b810522263d542c28095073a20443cd80bd041a4cec21e4105a2063d0c03080bb076a15ec1ce931310ae204443888230f36203c86a879300da06e406b8397218643341ee949b1e9611542848f97020a415c2d441058af6035c28f85210aa2418c6b48d671e9e43bc0ca803f02093d2e06b8f4aa19b01841da857b073a20443cd80d721a23d4c04a90db017a4424106933a9e9719b48668f4b26760254a2050fd868e0d92878c035080a43aa3f6c50f0fda20fa875c4511042207c9529313280d435688180bb076a3d0c86a83dd222a01842bd839d1022208c878845101ae43aa878c66d2195439e2b590e3883a0e5286ad0d52209436e03093d9042e4ffa86acf43017601843c9806d076a15ec1ce88110f3643542cb809101ae064c10680bd012a3d3286ac39708794336336866121a9416612f828aa0ab166c0c94f4381760ed4881905507ae3d0c7d680d71ea21e9420288071046525a82ad0f70176440c3c99055037201b406b859d2546064c1068f431f5a3d4c82c80950f4a0174a0d8802a0ab436c05d83d301ae445405d83b52206435c33690d921d641547a650c583ba1522060c4c3099610fa05fc7970182001c05f50c3855e50fc0c750bf8992134c21d5063842e18da830c57b0aa24e9282dc5350c493eb67d690f907c243da7d6c3d707b244127a4c7a5080a3fca3c9cfad01760ed4881879300c23d2485d90c307c20f7486290bf0af619b42a8839d10224c4c411885708aa16a428490578e1612927a4c0bb076a1e4c9a488110f36018486b821301811e4e05d83b522061e4c85d90c107b20f4c86280d7217e19b4a2f8f4920ab1144a4c87a49f4b155c04a803503d2029c95883808f27440c05d905520ae0f7c87390cf076a3e94109805f0f25415e86783b521f25204971930128fe1ffc42b947b1e85415602f83d707b2035c7a9910521a202542be81a320c51e4e04a8035080a02f43cc8797254a1e4c40f8381014e114428e824d20c5413e284813a9fe3162c2b086770bad3e7e2b085d69e9f4a9403083691fe23d3c06e80951f3e1dc27fac40326193fcea4c84509e873fcc1eb8f429fe743dc1e990e89f57158c2c687150bad3ea61f8841e9f4f0d3c18a4f9f8f4a00c47f84f9b89de1d327ccc89d28193e4e2a686670b513e362b583949e870f748734c01a8fe19b49c24901873a19849d0479d90ae14969899348836313b420f40bba20614943ce80bb00da4a4c0d88f931f3e01944808093004e010c01e803f1f3a3cec7c684051e863e8c2c88c01271a3e6c7d487c70ab611947d58385276621527a1c065275124060dc8f9a8363440c292879d017601b494981b1037a024c0138043007a16440c9820d120200fc7a18c01271a3e6439385dd0bb61584323867e9f330174106910321b23d348758fef21c6025423280bd28a20dfa600c591037a43a486e87c727163fd4886910b08e611946004f4380ba439c7a88ff321b602549fe938b017a43f43cc84650ab64a941c24901a0ae41547a18061012a10143e5d491017906c605d806d25261e742929103036201743e58093004e010c01e803f12023e5c7cc8fa7222a15ec336839d10224c4c411885708aa1424254870b0e4a16a42a7855121e13e9e87491050af60e7440792a50f4a3d4a7ccd0df1e9a4ea486c4f97a1a643349d48f4a9203017487c90e71ea23fcc1b387a5080a025406e8803100e1e5c3b687951202029c05c823f219d1f2e88185250f3a02ec0d8805d00da4a4c0cc81b921b6432c04680d721ba437c2bd866d28ee0e74385905a8f4b00d4a2e41b180da4a4c0d88093008600f4a4d41b18372414a0c2c36505f20af205dc0bb1f323e5ca318f9f0a4a3e4c3ce910301ae3cec0d88185052e29420d8c3fd080a4e1c7ce40bb9f2e16843ce852500fe3e9c830836900c243fc82789cd01ae3d2404a81b10f961e9405d87990f3620441ce839b0a4e042c3b88031025143fe830879d01ae5212879c65908a143b62ad8382a0c33e5ca3191009f4f) (ReplayFast.packedGroup 6 0x92ae0d5c1080e100c65655c1996a102c6fc55bfab7e066c0d38c60ab7f35740d08c5cab6f56dc0d481a31ab956de6b8819b1b314e1617e830f040e56bc095812d198236749c28025028e14cc6ba81e5033623dcadb8e052b7238942c48cc1028e35d40f288f7006614ccade8391076a4cac0488c80ab7b134c2608424ab73134c26095b9084a0e42adcc3d307a2072aadbc2fd061e081c0a38d751982079426984c106ee109cada892aa70b0bf418782072b5e330426984c106de109c70293852b6e35d29c2cd9d06e238942c4836f1c0a00d4298816f03324e1473581c319020eec9955385833236741b88e2500ce16241b78e05077215449c2858910ba4b8c72055af89a604ac260812d029200941b783710a62109cad78cc11c0a389401a95b91aea05bc0cc81b5036e320473583c72b7715ec99555b986de3814adbc1e5125a56d62028e40ab630dbc702855f03ca00d41b88e2511f206f464083bb2b6124a61b88e2506de38141dc81a910a624a447c87bb01221e3c64095b380b6021aad7c4c109a60dbc21395ad0982134c1b7842703ce24b4ad78cad080632d2ad7c36f2b5d56c602d94b8ab5b14c41b795ad03d224b4ad7c40b080e37e2ad6cc9f02de06cc65455ab998a33042a682fd061e081c652812b060a04b46508237042a247c0f38c9f028e4b4c0128cad06e232c403383b91115247e095812d123e247401255a983ce327aad3c12d02564b4c65680410096313c64b83c716a611946648571195206ccad254a18b3a01eca5055a5850a05b2ad1c0a50269058e2e881cb028e00940b185488c0f181c3098548ab430cec14e83592b3f1fa43fc45eb8e8217ac26a559d89be538aacdc36f06e6107aaccc6110c0a1522acbc6af0d6e1522acac4f929aa4bb428755938d961a6438755918a6e14ac35f54d5868653520fbd2a10a1d07c60fb82eb03e1510e2819443088547768ee8f17077647faac7c3b7078a3bc2ac6c3c507863cc2ac5d1e51e120f248fa5589830e08e2ac3c0c9075e10f2ac2d45d0875560e22d846aaaf30c6c1209578aa0b0bec17b81892a0956062b88172847b1b9c2828766847308f41818238aaff032c323823aaafb1b9c9ba54218dce5082abdc23f2af3074c0f955778c2e107a322c6452ae555d6280957386a21da2ab8c4ef254d55be2cd8190aadb1374400556b88be03a2ab4c3af0d79559e19892a6aacb01cc0c75563910210f2ab0d41f25260afaa9ed53d1125557e2d28712aabb0c840a88276aab715b40b754f581d653d29d3c537274d556627387489107220c92f55578a0e4bdaaaac077031d554e86b91972aa315b40b6554f8dd21d9aaa6c6330eb509ce12d8272aa971364285554982da15c42b68754a9ab13e4a6a554783a6090c0f9485189ce2142a87c6a52a1d551632380cb087d550e1d8843caa831acc3a8553f896211aaa9ec82d08d554ee1fc80c5013554e63bb8836aa6f1bcc37c95358c2a18242a454ff89f653faa99c33f0eb954c62f385690c4954be44c94daaa5b0c943528746aa5720cc23a482988b61b3c23588290eb9542e27783370a020d3c95387670ed21834a8554ed866e53b2a90c0ad2a4154a60ea80cb0caa0d4411d55278b4a46eaa92c5910ba9548e319875eaa4302a4012551f82ba071aa8ec4c50849546e2b59402a4f349e43a3551986ae545e9318748aa2b0cdca89c4ef0ea154462d28710aa1f0c949478746a9db13bca76550d8b2e0642a85c59325e5542692b875eaa0f0ac4249511f833a447aa82c0c70469540e3d9882eaa031e1444354ff8d9e1d72a7ec56d02e153ee19584eb0be21d22a7cc15d051953de1d68548a9eb1a5414754f382ee0a7aa78c0eb052153be0398024a9db186495354eb837e43faa74c61b0162081a9aac0cb26a9539e03c92bca6e717f441d937303dd53961a289fea9c703cc099528fa51e09d2a70c3090405537e1818202a9bb138c34e8746a9b71a7492f54d996f20de45b554d78db61d72a6ac6d10eb9534e19084e1014a03e409b54d18b220642452d4cb024120ce41988a4a99f15c40b654cd8efe1c4aa65c7ab0f41532610081d90c4905ae025816aa98f02944f854c5830e08d2835c56702d93ade83594c500ce019475b54c5a0d63b5c0318ebca0d7015c02c805b20d5530e2af9112a983159ca5fc04102dd518e1ec9462a79f15949e754bd81be4b4aa5dc589030152e699c9112a96f14740c054b5850603faa59c70b0b6152c603987928fbb00b499c948a844f15f402c84292862096c1a082270faa1f72a57c57d0aa619b42d650ed8a021d9a3e6c46521d9147e039851e843b09b40ac42198aa600b42be80550f161e2496587ff10a6056443c84292862096c1908219043a1fac3e681f284174b2c105543f809650fa105c20b02b152b6345826aa94315cc0278faca93f01dc15793cca93b012c2b8828902e1526e024838ea92f0f3ca015493879e0e3aa48c56f0729522e2a99112a913191c0c954878fee0d62a42c7db04a5520e2bd83c1005a52062a99360a8fb17b40ef54778aa615dc33190c3222551d60148055010d51ce0d992a2a8e3120c1e79292a8df15cc0279402a8db00a4043546590ba1e3c043545f805215dc3309361a6c2021aa2ec47d08ee1352a2cc3fd0701515610f8428a8a3037c99a49018aee240225bc81d096d)))) (q (q (ReplayFast.packedGroup 6 0x56b2435c86b10120e02ad6c5492b4f56943494777861e0c143bb94a9819608ea990ccc9052611941378b0a92a7254c027804318b9254e63680411acd25366a08dd312770abc9bf4929809a342c436c12b023e359469c82af02291dde17e830f040e24a49c289530cbe21b43bb8c5d1276253462a8d5c929b24a443687771276253462e82fd061e081c0b189530cbe4e14013932129524b04ad395ab83763592ad3c02718ba073c6b882af1a72015cad38087078e047c6b395a9809a342aad3c54d0cbe178c3c588670c06101c88154a98aea16742c88d6b1ae2016c2a683c126c14c869908aa0927731740cc95bf035a064c2c88d708eef21b44948777033256fc0d381a90326164463e47778ab2253443682fd061e081c49489530cbe178c9c281570f7221a4301840718ea253417e830f040e24a44a985e3270a197c2ac81570f7221a430184070fb61eec12982151b22570409f938502c6009c17e830f040e134c264804d1a3a10e42ce8193295202843bb83b507a251dc71e477792762c9c07680810eed52a633e81bb1bb5253643682fd061e081c0b1892912a6197c9c28027193e313c2ac81a7261e1ed43ff894d2952328402c939ea953197c64f8559004e069c98792cb10b252a465e81bb195152a62bb85ad078e0f046568cb119720134a389413992e047c64e494d85fa0c3c103894d15424c84650486d85fa0c3c10381631252254c9c2886d193e504c0cc81a9033632f44958ca0a8271564021865f0bc6009ca54930e90db130426981630086109c17e830f040e24a44a9865f0bc64e1443694130ab2055ca54c7b910d25704301545f842e094aa09c0431ace102c0468a9a90db010c32f819910da359c2058afd166a08549908d5c90db066402181a9033621b42058e0112563622436c19b0ab2066401f865f0bc6009c3018b3510da1dec990815b01e634324a9d38512a54e662058a9a92a7331426984c1084a391420389e89253058c17e830f040e134c09584c1025a4b4c020804b084e24a47048cc5190a34ac20581e912a605849afc0f31611254e54d81a1035a3684737892b8b22064a494c4c109a604b409592d3084e058c020802705fa0c3c10385e30cbe24ac4a98c4f125232840c985750b2232f40d695a69253068449449538cbe07a44a9840b0aae21cc57e8b3510d608544048381264231841e28d90a643064c652c5910cf9254e0f48c6d129a36240c9859d0b2237d4700805b078215340d6945f1bf1253610a81a1152924ae32f804b008204b409592d3004e06640b0892b03d2253463689531b12315610a858300b2094c990818092a704b409592d30366374a4a6c1e90816155c4398afd161221ac10a880907020e1407c8d0d18aa06dc1e38d229257066432f85e30082313c4948ca1036e32f42bb95a6925308542c18059282606020b1c2fd061e081c269812b060a130409681631252051c0a792d32b864d7c012842706e224ac65281e92b5a33146568cb1194256ac11b865f042a32f44a981c30ba2313c1dd894c994b0dc426084d3084e0c3c1828cc11cfe38147128ca5046e367410a80a512a132962c08035033206d40db8c811cd60eec02d80870cc6508ca3d492b85fa0c3c1038929025a04ac26084d325a6109c49595a905fa0c3c10384c109a604b4095892925a6109c4958147004a4d7c0a78163060a56b411b94a9273124a60b182fd061e081c0958305025a3294ade9385125624a411b8149004a0dbcae0836f2b533304ada8e0492534e14495812b025a247c9cc94a91cfe35d410a80331b3a052401285391252064c73581992b6152a648f892b09a604ac264812d080e391421c821506e252a46c85399923e04ac0968cc1198a08546508149004a0dbcae05385a70a56a4660538583ca07a46ba4dc59b8a085c1098da09b8b134c26484c1099e336410a8cfc994b0bf4187820709a613046e293851949058e17e830f040e134c26081631b8a32949af9385884a35840f5892b080e36ea9afcca51b8a0bf4187820709a604ac260812d028e4b4cae18025084e36cc0cc83710816155c01a8db726be25f41c08091101631943c895b2a6bf0ee41dd8dc1038631920b1c2fd061e081c269812b060a130409695af270a058c11a935f2b72051c96995c3004a109c1b895c71942324c6568cb100be4e641dc83bb197a070c62755c783d2573c48f55b9860a0bf418782072b5e058c11a938509a604ac260812d2b8e07a4adc891f004a0dbc21395cf9256102cae6cd8904263392ae3cca11926327c10981e7123d56e69c281e905fa0c3c103938502c656bc9af88f70a66134c26484c1084a10ec49595b92b814d7ead784d30982571c212935eab970dc421d55c3825604b4ae155c78332571a0b1d38505fa0c3c10395af09a61304212816303324d7cae3cca10336068c64f90c719794d7e095812d03d224acae0840725a6364449cc19b2205058e21a812b025a058c0f4892b2b82101c1b792d31b22386c01291030b12019c299815707221ed41da935e82c704ac0968cb50cd6571c64f81e7125657041b780250a8a14cc29d854111ee24e41c8809102c5571e21a8cb1196a04ac096814725a6009465695c1076e242c4ca95c712f9572604883e6ab8f02442e883e6ab8b4d0404355c382de051c2988024925704ac096892b125a) (q (ReplayFast.packedGroup 6 0x16ca414d27828e04ac0968405032a25f4563857b004a05840258b9901e63462690cc8f000e373c73f85a109a604ac260812d06e2569471c95c71ade051c96980251bfa10841f5804b080a349c69055c7835a1f74a3b80551cba10d467855a5800e373c6478e7f0b42569434055c386e204ac096814725a6009402595b51a2a56f67128d41823e3502adcc53d0c5956d61b881ad2b72216495295b50f4a047c7128d48ab7350a47a48e44ab4b1964ad38371005206b4095812d0bce1654ad2878b0f1e4a9442e8d7d028e15b496995b50a9238543d2947b0f9a15e472486871c9956d6095812d028e4b4c012804b1a3a1e9468a55a5805251d404380571c4a5692ad3c1ad0fba51dc02a80571c4a354cad2c43519a939fe32c81ad197232d4a1b83712912327c2a9802d193a1e2c3c792a5259621740ac94af19420524ad285ad195a15dc2bc83cf198a39fc2409478ab4b19640d685b10e1609b464f802d0aa60bf42608383285251ec3518cc50aea15e466485e71cfe4bcc3174c9d810e015c64e5489835a50dc1b8812b025a051c012804b192e047c64ece25193950de095812d196250dc2bd805b25a632b40179483a8ca51ea67cc02919f150de64f8cb12803016ca41538589a6132421c50db812a436a9b3c09500c25002990c1a929153a0e24094369cff06b46668d7b0fba51dc02d80551d1e38bc21a8d009cd7016c1cf4e598256012c07e4e418bce4d0a712c12b0906045a702c5510aa636cc0278d609bcf05941004d9d825604b42a193669aeb1e944038823080a0f0c2284d51ab5a1d42693c0f517f5330629a862c9903015c0434953801e00442b0830b099e19dc2f385d5283217623bbc7c510260e8231ec3db0e4e176a0b1c5910bb5001e6e7800705fa0c3c10381630eee381431e8c81008200fc69393850982134c2138cc11c8210149cc463d800e0bf4187820702c61ddc7028cc1004e003c00893211aea012c31e8e6b035a0f1c4a98d511c4a10d473f86630aee06547204d51878e33e60d695ba92a7001c17e830f040e058c3bb8e050022003c0138cc1264235d4025863d1cd60f1c0d68cf928ea1e2c95287a51c8118f670293211aea18f44a98d508c7b159c269830f060a06640d0816d1b3a379c2c881932b4e4f342a482cd0bde147c31e4d519c0a4c846ba85671a4e35443c58789254a4c4c3e68e831cb238949a48d9d036e56946f34e598ace163c72c872107aa176c0e08de69aa3047c0438e591aa2016c9c08e24a643069ca6187bb1012254c9ff8e4092a70f1472047779982009c0278043009a4e146ba8c811a4e069c3bb89531cb2047c6a893211cd6214c3da87ff02564dfc08b8de7052e120c1578e25277a3672990c027023e35449c08e2500b6021c1df8e4092a7069c3c592cb261e152c26984c1084a0e323bbc0431902013c6ba81a7004e1ddc3c592cb291639ac1ed8e588eef0ed4043805b1cb20f3c712400782c60bf418782070eee001c4a994890982010c01f84d3084e4c840f495b508162cbc07a8d20ab6b010c6fe548992a6001c63c5361812a029a4a9c2fd061e081c0b18777000e254c647535f876a4d824a9d32109a6130402184272912254c021803f1a2a07a4ae0808d153606a4047935f1c01522626084d30086109c01f804103d2102c9cc8d0b1a3a19ac59a808d1536066c686859729114e6607a8b2ea6bf010401f935f0b164e649c6535f85fa0c2c149935ea73300fc02082fd06160714145935ea643009c6278043008200fc6569385193e4e6465e858b264232e41f0938d038a32a2990cc97193e32b417e830b264156b62b187210ba94e660d488530f7620247fa8cb4a6c33fcc1c04007800e4d84658807f2b621dda9b0c0070eee058c01395b526c232f42c595ad27320efc65a5399804e016c043878b254a4b2cadc8c9f0ab24e62adcc027025604b49698cad0aae57041c055ad997a058c007801105fa0c3c1038305033206840d38ca1193e56b46548193279a159c0b6853d059a18f2adac02726c232f465a83bf2b6a06640d0851f194156d602d808726561e2c28e85892596328428f81b727334e149878c9ea6c3016c334854d035a0f042bd9360800f01fc3bb9399000e101cad9ce1b2b6310d406c4007a732134c2608425000e01fc3bb816305fa0c3c10380d92b6207a403f95b5164256cc21a83e6ab6b0f2421a8e20ab670134597843501ea34629ccc4d30982109400381e902c60bf41878207273256cc3358683166956ce02d839700fe04ac0968e3d0cd206b4a4183c122062c8496983e6a733016c20395c11c7a013c33481ad2906440a003c77702c64e640d3855922261ee43ca81e9004e56cc0538007297201fc06c84351ca20efc7194e1f9c3e0efc71c55b3834e156401384072b8256cc1da83d12972016c70d55b387fa4ba2ad8c4351c354e660f4816305fa0c3c10384d30256130409693991afa4b4c02581610382109cad88b0901e6344aad8c40b1ba556be1c095aba66e021a9ccd5ab1afa07a40b182fd061e081c269812b098204b4969804b0ace109c9cc95a52b5e06846c48d0d1b4a102c2328b2eab5f570454d539983d236146e981a1273156aead781b72b5556bead787769f4b102c7d255af8a3e01fc06c55a78616133c9e395a6ab5b0c2c2678c9f197a32a42b38591278e) (ReplayFast.packedGroup 6 0x35dc0a98d64813f373c0f281e10f2603bc078800709a6130421094091c12027c4becd771bd650fc695409f8052027c07a80ed06fe200c4c3876c81e3134c09584c1025a32f463e8e3d1c4200a41df836900b631a459081e51ae2051c969842107ce38044bd897d013e00940258d2301e21e2c04381a1023e3664a448de281e34a943b880f106fd2c8665e8c7d1c7a388463483bf09a604ac260812d18ba35c40a392d308420f9c590897d004a012c0b28d2301e62e6262ec05b077e00a462e4c6980b60efc014812b025a101470092d31ae231760d387d7a7a652e2077c79301de1f5c63e8c5d025a04ac1b88149004a0134691811f1a9a51c472a4c5d9b9e1e4c3eb8e3d18fa32f4096812b06e203bc0a48025004e38044938d710096348c62e8c61823e353262ec12d02560dc40a48025004e32f471e89271ae251cc6f14927878a249c63847d7825a04ac1b880ef02920094003830f05fa0c2c26785610fae179c33b9343125206dc10086290c4e4c441c493c925261b8462cc6ab0d2524a62b083710bce4d0c33b859d09a6130418584cf11024f3c7f886e308421a4c355862482a705240dd8152924b4c0479d823a90e337f41e28e3890df06dc2eb420b84161e2a2f0c59d0bc2032c96047d781de132426987d7087d1f6608f8d488faf032c95993010376377c2f0c30506164b7c9c082c081df373c187812b060a04b473780ef189e31d463085e12b6208dc64282150b06199443892d318ba00cc0f282530fb21f5c965886f289e4c3a438cc6118ea313c269830509820c2c2108c6d080a31e496f938119160b1c62c829b16b517860778e6f000e15840cc8c6926f631e20a9c5610616133c2f38ff10a921c8c38e869281df001c73785611b9e03bc0cc81a11b0a4dec6ca40ef9b9e39bc2c7837109a613040778ca100b2054c2f0842128ee021c3c487ff273e331449283d5197117860a980ef194201646e7812b025a4b4cad88cf9198a021c9a0939e82a703bc65a8e6f078a32b465c93b92702504a077ce6f0b1e0dc407785e102a636549dc93811a1a047c69d415381de0dc4737858f0bc256c4003856102a639749dc93811251054e02c82fd061e04b409592d304020ed40148dcf060a18c410a8583273e08dc3e087c32596208c0a9866527ee0d4c09d85091a42114a0a9c12d02564b4c88181e502a6247c079804d1a3917861da8dcf000e134c2608421124a569cad98059042a4e7c3e087c325961f6c2f08871078a31c488148719bf2359c33294408bc301649cf87c310e21f6c2c18215076a158409582fd099213040968147004a56d432c93f70c6e094c1a985e103c204ec316851b0ea24e340e08ddb078a3852adac3b50ac217640af86290c56178469386370cca38e2ad9cd91078a3622ad3ce45078a3822492c0070ac20c3c09582fd025a179c33b86290bb208040af8147004903be6e78e6f0b1e001c2b0837109a60c3c09582fd098204b40778421124a179c33b86290c4a08040a380250a92057c7f890f38d561d42492c0290b1e0dc4095812d124a051c012804b2b4e0164043878b0f121e3495287ff10464e7c7228e091a5610143e68e8b1cba0f5487995acab4f2494096812b06e2051c012804b2917343408f8d3b27023652492c029124a36446c48d5d2986249e94e93fe924b00a402c80870f161e2496587ff273e35dca618e0881df373c737858f06e2001c187812b05fa04b496983d1040256c407780591b5903be2b08dad0052021c3c688230f121ffc3c592cb025a04ac9698141273e35dc0f294b902a6249c4928a990aba00940e38e8b009a1c8c69585d501de19643b880a108a23912737c7931b9e32f463e8e3d1b32522cad88e6ea91701640d08029025604b43328215273e1f0c3e287db0f1e094c04381e5078a35c49698e00a91324ec6a650db994236846c690db19b151de014802f19594aee95d8626a86f069c6b24e7fa616029a6a8c7230ea1349e17e84c11aa133e60168029193d31c60d394c292ff38541dd8e328f27001c4bf8793076a373c095812d193a15ac9698cf9189e317463a81e5006606a4a4583bd0f7231c43ca843518a64d84690c3fd071933e63c9897f07920f04ad9497f8f2604ac096897f25a6327664e83c7079237e264ecc75078631b24bfc7931b9e323c095812d035a0f1c1e483c11bf238e465a8e452206386c1b7866303ca522c3dc87db04a608546c8814928e200946a4804d023e3472494cd2b023e354a3eece5d285237f23c9cdcf191e06b43c98cb9196a19b4a1b9489193e154c0168c9d0f1e21742d685772b6233123c9cdcf191e1e4c3ee8d270cda39423eed5b109a61304096812b0f264b4c2108dcf191e1f742d089290cda25fc6fe83eb080a2ff24bfcdcf191e1e4c494866d2b8524a6096812b25a638e47228df90cc656d23c9cdcf191e33e43c989292b4e571a494cdcf191e33e43c983710fba06b42d0812b025a35bc881866d1a4235dc2bb81951ace0f3c4bf8acd004a24a40e54d219b9e323c67c95b10f251f766e78c8f035a001c32c8e7f0052348469395bb0f2706b42d084d3099213042678d6d0fba51dc02c805500ae38a46c68ce91a8a147c3c982af039d573e6fa94011acd349e01481ad0b42134c09584c1025a4b4c21083e71a4e5696add8df49a4f00a46938e1b0af6))) (q (ReplayFast.packedGroup 6 0x42fc1b88025008200fc1008d711a4607949cc49298a3e134c264892896630e444a8800709a61324598851f18d232f4494c929087531a66e7839112a22cc428f85970326083404f814909a604ac264812d18d201046384c69829231f465683c30cda134c09584c9025a31a4638d5cb004931a664f81a9029231f4656803b0aa200fc64b8ca9278e33342bc947b16a6216442d846525961f6c6648cb902b2095c392826d06a60b92598c09f072206e46544951813e0e444a884d3099210e40a4812b025a2c861b8808d00492a5699087b9a90a1ee24a8c391061e0c144929384929738040d48d66923b0dc421c48f9996a079488147d7966232b21c8c95105fa0c3c590820111f2027c6e7800712961f5c6e2891d2b6e247c01981e5152a4c843dc87bb0f2a20241c887a52b990e462b5804301e202441c883fd26c2341254accf50426366248fcd5d0426335a48ec4d309921584a049311092e10ea3ebcdcf12960c1418782350fae0bf45908201013e247c299891d03ca02946b5894f092e4c4248fc8f91b9e252c182830f046a1f5c17e8b210402027c00384d3025613040968c7d084231a448f802518e256dc54a81e51ace0f0c6b84a95811a2a52638c4d3099231c263ec12b025a0dbc021802498d323e46e78305061e08d43eb82fd1642080404f800709a604ac26484c1025a108448f802518d256dc638d409087d31a6047808d1559252e18787d705fa2c8410088f9013e373c00384d302561324260812d196232846498c9f06e2066c21f894b004a010c2108cad18d250246008cbc9297001c26484d3013e23e4182830f046a1f5c6588b21193e373c650819b1926084c21f82fd040214cc47d80911296125c634c4d3098210846569409078632f2627c647046d2cc60f28d669643027c269812b099204b40a38041004a0dc421d895181aa027a48fc371013e373c6588df5080a03541b88d8d061e0c1411a8ce90426254247cc09f025604b43eb8e1b06e223e40a38041004923e66c88cb5013e373c18782fd060a080488181e50336035411a8ced04262a54046891e8faf0e5c04f879389a6132406a843a81e304ac09688f711f20092077c3972709027e04f8c7501de386c02d8c691b9e32d43c980f109a6132421c843b164231b46c8851f166206643eb9102964303bc04f8e1b18ea373c3c980f1000e0c3c09582fd025a0ed470f83bb06fe37e49698200813f001c6e7879301de03c4269830f02560bf4264812d013e0ff45908c69087210eca04820125a625fc5988c4f080a37d46c48c6d83424f02627ccb1194216246274c69825604b467c92d328ed313e99581a1034e328464f8ca9287e4b94a094b21813e0ff46e7879301de03c400384d3061e04ac17e84c9025a313c2028c6d25a60804590409f813e323a598c1b70a3d2ace06580d8930f0bf426085d50bb235440e3437f8ac2261a04fc0071b9e1e4c07780f10ac20c3c09582fd025a027c1da83bf078a387c6fa92d304020dfc71489878bce19dc2c58d270c4d0dfe26984c90c6210e204fcdcf000e1e4c07780f10ac204ac096809f1962016c1bf81990342069c6508c9f19524b4c6459477195a1964875437f80b604ac096837f193e4b4ca3b8cad1267021c3c592a527a60e021bfc05b000e15846e7830f05fa053c0168201010e1e2c3c4878d254a4c4c4119425195a321466285e70cee50243138c692692328204fc09f1b9e03bc71981a70052016c3eb409f813e373c3c980ef01e2001c269830f02560bf426484c1099e04b41bf82011ada261c0cc95bf286e052497293c71a7212646bd847312662cc443680252b524c424c3c05b005215849fe80871aee1e242f3867728124c4c63e437f813e373c3c980ef01e2134c09584c1025a4b4c210837f130e07046eb4987825a04ac0a389871536242c012804b02ca34640798ab2930f06844c38d8c86ff00a46e780ef00b60dfc40a8791010e06640d08c7098bb382462e8ce498e3134c26484390876147c6d6437f89a61304096812b25a6108404f8dcf0f2603bc078837f000d317628f8d8886ff016c096812b25a600a462e837f18e233849a4839d29463622670d43f00b604b409592d30ac24b94645865921e2350468a4c71a87e016c4058791010e0684638812b1a1a047c69d8d9527e2045c6d484710b0a39aa638c05b18ba4f1c6384c8b8b224b9c2eb872707c931c61ce85851d310dfe02d812d02564b4c0148dd306fe06846c28c711042322c403879526c2338428f8c851bd5322e096812b25a6374c1c0851d1cd639642388d13022e047c69f4c71a54a501a1bfc12d02564b4c6e98147010e2a6c485878b004a4a94025816506fe344c07c8ab298bb06dc0e093491b09027e6e780070f2603bc07881e5013e1e249898c5d18e13216332845098e3134c26484c1099e35b46b2805b18e206ec97293c71a7221546bd4c7d8c4e4c446348c71a6923572634c36f0b1604ac17e84c1025a05249a18025071243cc2ea4c5d83c2134c09584c9098204b496984211643502421c409f9b9e1e4c07780f1013e016c02c80571b1a35149728dd6813f373c0f280290f2603bc07880870342027c6c68d6b130f375c972943f1a8a047c68c409f9b9e09340d081e50f2603bc0788007025604b41b48451103e4c4c1ce85750b02027c1b792d31aba) (q (ReplayFast.packedGroup 6 0x21ca3d805500ae15e466a8d0105764dfa383c66d18561c1c3c5808700aa015c66a8e2519e11c1e2a8838318564b2c383885d0f1e021c02a8cd71b6e334a383d2cb0aa20e0c6158e8728f616c42bc870b197a342c698815904da1a8c69785690e0d32f6615947b0af250a4965855107060dc474387cd1b6e35dc6bd8d79189b179c34385692685089e12a8d191a9a01240238045185635846d98e051a22034c66e8055010e1e2c95292cb1b6e0e0a10ccd4d001634646748c2b0432021c02c80571a7638946ca421984aa353402380450092003c68c8ce9013a30ac3c7885d1ad6089c02c8218844f1e3c42e878b254a0dc46158e871b02362472c8d0d0cda179c2ca87cd28f636942bc85691b521a1c2a442198aa630ac3c592cb02b2214c190878f10ba1e243ff94af197a10a4626866103a608641134d6b9ace35846ae85510cda15f42d64d4d9a3233a41b8825518563a1c095812d1a0a35341fe841d1ad635b4043878b0f124a943ff9367261a359c6c4814710f2009403a90c29adb04ac096805300b200940a38d5c9ad7095468c8d4d19d20dc46828c2b1ad63a1c20e83fd18561e2c3c792a510ba4d9c98694af1b11353667483711a0a346412a8c2b025a02d40f08d4d10a61eec3c78d6b810e016402a80d319b13536743812d016a07fc0f083711a0a30ac6b08d5d0cda01642be894b010e35dc3c4878f0ffe217443c947b1a993466674837104aa01fc7438027005e00b40158d0521ce34626a6c435218534666b38d150ada35940ff817305060732674c25518563a1c9c285e71a9a33a4013802f005a00ac6b5866d1a321074ae78d150ada07fc0b982831ba534660968d189ad73a1c0968d45a602346605a81ff1f1a359a674cce92672386a674cd19185635143c5808700b601540698ce89a8b30ac74384d309921304267812d254a4b2c6b58d45261a0ff405a81e103fe214c99c8d6c9ad7439c7434d459856569268cce870bce02b40578047008a01246158d190f16021c02d805900ae36346a2893b1bad34666158e872596346468a95cf1ace19642a981590c5209bc2b48e0c9a334b2c9528c2b0aa20e0c99c8d191ad636de07b81589a9b30ac743812d1b6e016c2bd92b7010e1e2c3c792a5259621749a09367016a38142d686591a994d9e1fe841d1b764c346d9534198563a1c0f081ff10a6358295bc12d256d4ce661595baa66b078405a5301883a37e2861c12d19ca430c66b52b7804e00bc0168db31ac2430e20e81ff01693cee013932a9cdf00a46364255800e002c737802904aa32a2737c0071c9a39bc0398e332186370479d8c6d1b3143c697990db89920c143b350c38af60f04615932a9e9315441c04f3b877e38f2737ce4d217d39666cc8da128523622726c07f000e34e603a80d8996b33b465a8d911c9a02541098d389c9b021ca3a82549c934adc3a44c2b9d0e2cc60cc8b311aca30aa6fad0db1b01361616681189acb011c6b24b319662323c6be81a71b9d3196adf8d811ac206746324d658ada07fc0b74d518e3a4fea04fc12b025a027a6a6c2fd098218ac31485690ea13526095812d0a7e15040124b319662350606b80069663134c2648069166134fe01f80fc9a73506c3c44d27a68205fa690c84b261d3416095812d029201ec0124ce18abe00ec99c930e999b02dc21d4cc980ee0abc0c74cbd833a0f242be9480995b52641c04ca18b320eca64fc54d034a16b2649cc9d290637e2645c5a9252a1e92638cdbb1c8a4e7c6c84c6989d60cac3a44c5d80f64c02615c4d30992001c6158b3101b1314e1de9468985703240034b3180de10ea590c4d3099210fa54ec0c901b125461df93fc9253001c49480c918a5252e10a9417273d24a605b80d891f310043f747d78ac217621c8c6e7091d0956095802b19f24cd464b40f18076157c4a594c2813f14c42998024800f027c003839112a209540788e3d037a24a2078c09f0722052463e82551bf225442cb800702561324267812d0fae4f34078856d008205c401283711c36376c9e3949f25e20a0c1668e4d1a9212647248d1d08e61c342328c2a81e309546e783910fae027c0a48c7d1bf2134c2608421061e0bf410088f9220606a40788a9b011e2a6654c837915391f5e04f839104aa06e46ed4255813e0e440a48c7d1b9e04ac0968b3104aa06640de81b516421f5c7008d711c42101401a81e50abe4c3c1db894ba53a0e023ebc4d309921304267866d0fae252c3d28195101615ec3bd93211ad9252e6fa8d670af64c842a990c284ab027c1c8814918fa31a44a582550faf0ef41e18df484ab252c634839112a2165c0c9820d166218c404f814918fa05d412a8df518ba15ec9b34255825a04ac1c881490fae0094298894b1b9e31a433689510b2e064c10693cd0a3e2cc426984c1013e31f421082fd09920c1426784050f4a242c40381a90fb6208c22b850902760d4c1b28255278e527c16481e1093205cc05d47d79b9e31a433680070722027c0a48c7d12a224a4598830f05fa010410087d69297373c634866d000e0e4404f814918fa25442cb892903262cc4187812b05fa04b41b880250082080463887d79e9201043eb894b011e2a62638c66d0786191c3eb894b154131a6003839109a6130404f814918fa10844a889290a3e373c598830f02560bf40968e01080a) (ReplayFast.packedGroup 6 0xbc043878b0f124a943ff815302fe0ff4a128381123e52da0bfcc2b004e0dc468282191d0e4f8c0a38153005e021c3c487ff060a0c3c11a858f1b9e158403f812d016a18940f0898719c20e8c48f88fb030205fc2e98587052e1c146bd4153825a357443c815319c1147607782191d0e4f8c1b880271a0a373c615830f060a04b40298075046a1f746e287c31aca07fc0e080b507fa374c01780870f161e2495287ff070214740c08dac8fbb005c2c783710ac2179c33b86570a920e9c62685d48f871f743e18df918e200bcae247dd825a35dc704802d19c2021c0f0878b016a4a94a1547c3825a19943ee81e1016a0ff443c939f25861f0a43ccd5d1b1200b4ad594248fbb252c6ae8ce11b1103be7268c2b004e373c077800712fa21e4029801700323a1c10c8561196200a404387890ffe42fc0398d8d273e38a42f386770b161f74312497d80a6006470d8d0500ea32d46ed487987fa001c03f897d1a72001c02980ef1b9e08646158e871962324c01480870f1a208c43c497da62203bc10c83d11c6521e66428e2881df08640778029005621e467c8c97287e32a2077c0ef10f30e5c4a640ef872e3a1c10c80070032005c43c85e70cee162c07787dd8fba179c17e84c121e103be0038e8704320e5c0778879217e01cc2b085e70cee373c3128c6d26220f6c6ca487980b630ac04387890ffe1e2c00383691b9e086426984c90982133c43c8c9d00ee4cac28e85270b02331467e8d53297202543b880dd12f903be003839704323a1c64980ee993b0e5c6fa8dc5297521e6003807318da21e2649c017003215842f386770b1615242ea87dd189b132418286df0ecd1f7626984c90fba195a4a9c381253a4c3a4a6c4d3099221b6069843a8fbb033c21d42558e4e07fc0e3415387fa4cd2013cdcf0016009c10c8c2b061e0c140a987dd0b2221b412a894d0476064c0dd8dd7272237aa4a6c00b124b034c003486d9d0e08643ee85910992134c005800710da08cc0a9843a8fbb1f740a9800b000e3a1c10c8c2b061e0c14492858b10da24ce0658234924b002c00380491b1236341dd802710f34e446d047dd80b2054c0058007004e3a1c10c8c2b04aa1f742c5886d041a21e44928e2f0b0e4e92492c589266121e67438c2b02a6086412a87dd0cee162c00785610022179c00580070bc20bf426092f28fbb009c02c80870f121ffc989939f269238a212ac00b000e01244bf41538016001c10c8e8709a613242c7815304aa0f544a987dc84ab163c022804900160954024887100b2011c0138c2b1d0e021c3c58789254a1ffc9cf8879070235bc72e83fd19c20784a044879808e30ac743851d0abe06046bb820d10db003c008856105fa13042f386770cae43c42f0c6250166189a0a9ce87043221b42f08ddf0016163c0088e87061e0c140dd8153124917862c7800b0ac2134c26483d512a61c1c2f0843e90db08640058007008a522a3eec0d3087d1c1e0dd937a84ab3454ade8dfc843301fc743825504320ed44068c9d0432095474383b5101a38041e28e3c843330ac10c886d1b3221e471087070b123cea383c21910da366402c82550e0e3804017807f18563a1c3ee80871ae21e2c2b68d6503fe05cc95281cd05060a1469187cd1ce521e610c886d1b32016412a8dc10e0e38040178c2b1d0e04b443c800b00ea1f7467a80871ae21e2c3c481ff254a1ffc05a905f07fa528a43cc37104320954095812d10f235c40a38047004921e612a886d0432366461580590e0e380401780870f164b2c952855f0fba0e0c0ac804501ee348a436c21904aa21e41b88d0510da378c02b948890db086412a87071c0221e41b88d05008e35c42af80451a4601ec0178c2b010e1e2c95292cb10da0e0a43cc7071c0200bc6158e87025a388402d88791ae207fc02380b507fa24ca43cc05b0e0e38043ee80451a46157c02d802f18563a1c043878b0f12378c95292cb26261f340ac8e731caa09b42b487250d7e1a1c73b885529111f763838e010abe00bc615812d010e33843c581e1254a516405a47079d0e089e2b5804921c5086612a8e87025a08641138027005e00b46a24227843233a412a82270e0e31341b88d05009237e2383c25519d2089c1b887071a0a0124022894c8e0f33a410c82270fba30ac095812d0e0e4b4c8818e451b7636442a987bc8e0f1c1c6d947dd9856014c03d80751b7621e46c84227844e086467487dd189b364402c8dbb185610d443ccced2b8a21e23eec22706ee086461587071b751ef602c888a8e0f01fc72285770cc6364402c8c92844f095467483711a0a011410c8d1d185633a412a85510432089c3c592a525960e0c03d83711a0a011c2a8886c844f0dc46828045008e15446268087044e10d472294291b75089e02a8cec843333a412a8c2b1a3235340058049008a011c10c82270cda1c1c21a894d0aa23134a14947b0b6235dc69585790e163a3c6f582b126ae08343ee880710161f6c3bd825702b20d4c3de47dda8521f347458e830fb93136005885910ba4a94965878f0706021c02b886d1a1224ec689486d9b6e21b24a6cd15023e2532383c66d0092011c022837118563a1c3838d671a2a33942a98055010e1e2c3c792cb10ba05642d6826f0af215dc7068e11189a3822383c66d0016011c0228c2b0e0e202c952879110b2))))) (q (q (q (ReplayFast.packedGroup 6 0x52de1d2843ca95f16440e754a388ba1b8435682629c7b54d471e854897af3cc40d48ece97a32f5c3678bd0a92f0ee478554959dbe3bb40d18f30a91712ac8c554899dda403408f907898db0cac2758c6c9f1b3e34649548591321d2aa41c1f90629520692b8cf8a8b3175c199945888870fc4221547fa5164992a3bc06b022951d62dc8548a8e30e8ca34c50308714fc61848200a7af4fc476f5351a6a24f5aa2cc1670ac60a32a2ac0fd0515513e2cd807303251d962eb931d0b1a1d92a24c58d0e01510619592650f6654ba998c6312661261e2838c71130e1da2a1bc34529fd229619588a524c950ae44b87831a0150a60bb8ed2a84b164c9d387009953059c654541daa1a55bc3b2541b80da4f32a0bc5a5238d4d5e0e781c900da4d5a290c06d0a41504e318875aa80f13ec6745401869e4b8a9fbd50d27ed4ffe27384070e914ff603b9442a7f74f9424853f7a566559421e53f19d9e067c79853e386760d629ebc10f0db60a8a9e9c26101be0a2a9e7c30905254f2618f8746a7831bec3b553a58c3232f29ced439025d4e1e368954c8437086c3ad53858a0634ba9b9c15d04094da62e683e8a5d7194497553678dd204743a853418c36081299dc3a507c903363298025019a550a99cc5a30e254cc6362876aa6230e8c1f25301a4e24bca977c14f05194b8e32190c2a5bf141c9f652b78c2e1d4a453cddf114d4a761d1843ca527053c148526d829a38ba933c40b233d43c625c951ca1cf0c0414550e38e82076418a50c58666059c35a828c9cb31ba472c50c38a0e1da2830c4eb0e910a7e12c87ea84370bcc10d829e819f49643a440cd819e033282fc12b04c2499a7cec4eb065604cc7c6d28b24bd3ceeabc8e8f8fa21eba745c6b905193a0e03b81929cef1a543874da5893e3692739c177223139761a78e598a0e1d9a726c10f211138a618482fb061e38a24d9c30905f60a32131c2630d2524de146828f009605ba49ac935126e15224d8c9b113661522722c5fd166538f61fb85ee9c5f09840124de38df2378a710c2371c4208ea714d285218a0c52712c047218d388603993cc9c3f49ec1ae4e1b84c60c52708c52f0a561c126e2cdc5052524761b9891c9beb0ccc6fa487f80ee21fa706c16704091a3634685489c1305dc8914e0583aa0ccc013926d04013806179822283bf02640ef4dfd82ca08126fac20310fb09e418a46a98d5221f441a4deb8ca215226f1c6f30a910fce0ec83f29bbf1e141ac4ddb8996107a6ebc5fb2ab1374e2a48dc1031a0afa6e2c3090411370637186ed0a9136de31d86410a9136ce0ae81ce9b5b140c21f4da983aa080a6d2c3a30929368619593729b3b1cdc9774cdd89fe33723eec3bd0fb9327e2be8c9e9b3313642354901877a24026b4c3bd1ad136562bd92e2832b0f0c0ca4c01878630026c8c3b920c133a61a2952291f70fc4674465b8aee196a43cc54f11f515762ae8878924f00b44934d8d80b6507231ec5650c79362619194e29b030ccca7c4d7b835650026bcc05928a935de01993fe909f017c82f47398e72213a2f2c7390bc920e639c883884bb051412e4d71864e346267cc34319f135be27f93ec9adb13fc6724cbd866a32f2649c32b192531c62838c709ad713b4a254d67807650926b0c06729753576271952c9aa7163c9e747cd80721f326a6c04d292d35260d1947e90ab019442a497d8ada25f2682c3711a0935160278f9c9a770cc4ab84d3983865302698c3df270d34be03d92929a57136c22485109a3313a4ad14d1589d250e4ad14d1189d20d6493d95a29a1b137c191850f25425672685d2cd101a0802684c32b09d61eac92c813329ea497a680c4e301ea0cac0994cfd830e4da267cc4fb29ad33d637186ed0c0d33c6280834f0ecd33b627c850e99d35254210489189ee224265cccbb19721352672c4ed0a35337621f84bd0a353366124888e99af0fc42788623084933561a18a2899a7143c976875c998b0d34a624cbd8d661d3a65ac30905f205741014cb1846e08ec04b94ee99530ccca70828c993b0ccc16c815d29c253e264bc31f29b9324e275813498e3193c372876298db04d43d988990e91313603993569643188c3a949878c9215224bfc6e527ad25f602381ff02e5254e20a841909a90a962b48e4085470a9417782a288530164214465b8a9a196a4a6c10f146924a62408702923f15a49ce48fb8af21c342d7487984de0562438c49f0e5d1f7603389008f874a947a4479388ca09bc55a437f80f238920c0d449030108662af8218804f009c1bf806f1a8114760588624804f009c647437f8f26009c4a6892884ab002c01e8006843300ec4a9417f8b2206ec99d415381ae071a077c03b0abe4c3a013ce8701de009c0a9807f043201cc06c83b502fd08661da800702ff20344bf41539d0e086407780271c3e0ed42b0807f02a619dc2c58c9306fe17642ea8255000d054e9c28027804e086474384d3061e132418283711a0a054c0038075046a1f7421f415381a603bc1da8e87101a0dc40138d050432163c18784c9060a08d459085e70cee1f7432b887125be1d9a077c153129a03ba0a9c0ef01a60dc40138d0502a6016402a8cd882a70dc40138d051b9e04b4095851d004a051c6a48d9d01de086474393e318561f0c33b8e15028e086474393e306e2009c6828dcf1856) (ReplayFast.packedGroup 6 0xd0c39b82db15060c8c13a86d124ae086c3f58a070eb607441a480cb25893eee541962115091f7e1678a3084eb1ea43ef827484235a74b4f821114393ebe07a812484232a1c198836506920ce41818211150109d619180f31b1209d426b86950ea1084639b8a31140e0c8c12d863322c6090c4f78b2114c213a46c4965f0f52053c3f582010406084410780d30c1a3ebca6b8fbaad3f2a0450e969f2d330cbcb4c569f86ca5a64542830324cb4994518569d8d420cc4b4dc32f2d3524ce0c38932ad372874540969993de2a14275960510755a5e07f901ead2b2ee40a88b40ad27075418a82a704695a462b085690e555986af68a30a5231584948565d8ae21aea5ddd6612cba2eeab30c69f2cc15a3e1a790c284d70b3c16a826aad1b15c4360568b8ada05cab44c4a523151a3e3339182856f0adc347468da4e21a3426a5673943a28c4b398a6cad0f10d41f15685829a008400b8117058d5a0e30f86b10e9d533ea6795510e995a061a583310eca158c2b0874e8d1f0394347826a9c0305dc70094f2aa4746640bb9522acff0694891567d85ca458ab3dcff1263a158c3a75679833e3c5aaefc3432bbd59dea6795510e9d59d61989633868e58cab39c25b2c0d4a3e10f91229c8b4a3c72255f38dc257cab38c45d09a959be370845d091d59b637086eb2a6957ce3758606a64716649914e45864a1d2a611c52b0ada56ca5a1cb3f18462d0c2ff8c46967f2cfc2fd8e44967f57cc59f4b21866e2c82b35ce1f1b11567e9f1959f054543ce19b90f2acd30cdc18a54758b8a51d2b33c56d0c49581e19196072c3559962f88204acc703cc13b56618d3a2eaab2fc32301e6583eb078d88acbb1a8c619565b869658f2348c69108be09aa9f0c4b927c157a619f95e8ab43118434942a18686577c36d810f054130fe12d95a097a330fc5e8526584b64992aefc4fb2bbd59661d183e8acaf0c946eb5655ac364a2c6ae56538c361a0ab28d4c51b11593e0a38149039158ce168836484b30bcc12c9632ac0f03e4b0356178a56195a932c0f3064613acb0b926484371cdc368821aac9b0cfc1ac564b8c2e1d32b24c97f2c7713c4b1d56478ba21a0ab22c5f10ce1590e3438700ac8317c4ab3563f869258f616d8364ac771874358874ca7830d3c9e0410589e21d4c3a8860b0c3a0412350c347059e0d9234dc69b0d4214a2b1cc58f0a91551e278861728953a3e17c82c09a33551c7478d18ac6f1a1cac88700ac6b33141848cfc9cb30d3c72c422fab861eb204cc22f013158ce15f817504455886b10961ca57715a495d563181e609d2b13c2010ada589ab17c265062958b6101962b808e58a62b38170ac4f01040b848a5943a49fc541422981e62292112c22905e20892b12c5670409588e2f88422ac431ecc44c927eac3f1a54396561d89d63622b0dc32309ca03e4099550f89d603e4a8756198fee4f8a944c32b09d61eac92c9288ac2f1eb43d987e3113209c43a4814f0be2080a944cc9325121d22b0ac3590d2a5692b09c7ab026558460d591c69f47013c7d1560f8f5a1f8c138560d99260274211560b83a21faab04c34906c9581e94b8274ac0b225c3c18d88a90b13ac19594851925580e1038203008e4432b00c047008a0a2a61fc6d10db630fa6f5c64b1bd557fe2e881ceabfb0cd4ada8754abf70cd400895972bf30a3c025828cabef0e941f345b38ffe0ed42d955f58c8e4fb2af9c601183d19561f88655087d0ea61d483e8a9e31a54a7855f18ace158c14853fb87464feaaf7cd4508454fee28193faabdb043c53b5563aac608e2af5c53d0a6a1c12af4c8a70ebd579e0a58149046d1dae282876aabcb457486581eb1eb5578e2a285330d7157862b68626abbf1b6c3b04dd384be1ad43568dd2abbb19343298548abb715842eb95d98a6a189aaebd5d300ee08d2aeac28d00964c1a70dc73f1c35574e11d82352ba3165c9e6547d866a550204cc09928f9573e34b876eab9b174434055cb88be1352ae3c31b06b5110e2818442ab871e8c09255838d2a03acac154f7887e10f41fb94f6931f263c4c88024ab7f22343a4554f869e553aadec28b0ae20a3aaddc72b0e621bbc25154cb87e210fc31d94caab6f139c2fd874aab6b0a342b68936ab6707240e7806d258154e607180fc83e73a3c0f952938ada4a420bec33f06b505ee0be817b2a7107b694981ec84370d0492b87e504361faa14fc341053d56c67758b38a52703ac94955a98b9a1cc2ad3c35b24f63baaad2d26324bd496e319834524b633a2ad1c4e52b45359e2018d66ab4703d4237553f8f521eb492b882d2a7e1d7a091c07f024555e607a9440aae30eb421c555986820d145ec511fa23e555aaa6c34b06c9550e2e78682aa5f3a3c0f654858f665212a96c345150d53e61a592e2a99710fc32085490c0e15bc20f423183a608c2a62d27b06b1447e32494c4a1a7532c0944eeb89ca53e2762cec521a6447c7754ec59d8a06940d590baaa475434891551d89ca0c74a7cc0f5026553d6034806d0469537ea6f8364a9df1cec1998df5040613041428754a70f0d049c3548381ae3b467769123033a435a13cc33304f2520a762cec5033e3b42a71c0f52b055386008802301f9535e2cb8656a98b193cacb54c386661adc30f874ea8b31644a2c54c18b22175aa5dc1ad034244a2a5cc32b24c9)) (q (ReplayFast.packedGroup 6 0x36546ee57358af615f46c757338e821cfc0a3836f0ae615242c98df0ae6319b46ee4df19bc237c49ca88791bdd5cbe6ec8ded1e86361a656c5510a9e383a22bc4030aae32b422b484f8b12066c427884b01dd5cb61988750ae57079c987418180be068c10981809ea7079c7a9572985ae5822b93c4490bf63922b92c55107724dc2b91c58b0b2e072ab90c57d0b5d5c7e1db84030aae0e740008380830315f40c0571d81ea08bc7754745867e13743a2571b8c663672b8cc32f2511550619a84ef2a815c5e07a94b92e2b4a84448571386961d9a98dc55f26355c46035941486170c2c18282bcae134834b8491eeae1f0a5c3ff93bca68f00a49a3570d80b24d1e0d0808690e716249a3486b881600d44358872ae1719ac8c55709876e48820adc03b02b55c1e3d594b8914f229ca9957058986146ab81c32d2d820d92895cef921c2067489557019df245740d390e0adff035c211531ba6360e120c9c06d0325537e19794deac4702c4102554b8e3a1c6c8e04aa58bfe2a926efc3310e9d212641f87ab24b2324c634809d2c451fbe12795c68e8b0c7c67684679bbe21221ffc69d09ce1cd422d84f72a9620f441f882b24b2119c3a283ff0fdd545e18f824f0bfa545cae346738ce61e0442156fd86624adab7dc31906b15be627b850eaa7b3574352953c80e701cc49556c9ad9210f2b7bc34519a5314e0308c529803068c6005683866e5a0a2aec0370ab95676191959cab4309a4ad056f5861e009c2f882fd040d579e01691028307019c0c14cb1abce32c2ac2c5032b0920a627d8828a1d70edc87554198b7a506244dc0671135392626e8e48aac301e4ab053b1a72e4ec2b09d6130fed2d5e1a18b56adbb0c74b6e51418352066c8a056f395225bc6abc8a749953158c65456ef91ea54241a288b2ad2b5a5441f550989f2542428756ed89065b329f9c50327e52d7e19f833d06762d7ab75cf0107863c82b74c0d328955b9e1948746adcb0ce418a56e385ee0b02b70ca2719f2292a067c31f019d5b7e009800b01695b76a628134adb713e427b8a7eadb3459c77383bb22dd5b5e263843aadab4a2c42852559a12324c1849254ada734bc21e56d1898e134421f56cf8a061242b66c07907655b2e2ce8548ad9336b41d956c7835606748a04dc59b8a0e3a71ec54903b238f2b62c52b07655b0e19a8754aa13542441e56c186020bdc14652fd89f20cfc97e56ab828e5aaab5fcec504fa370c63381a51b055af619f8d9cad675acc6d856bb898e134421c56b9a5660732b5bc3c723b55ad62b580509a230c9c68856b398d606b46f256419a1220faab8c5032ae13b4e7699640ad630124a0156af863a04d2b56cf15213a047c81956ab8296080a0bec31f02f95aa62b6862cad4f51bc21156a58be2009ab51c1e703ca3deab50d157034e3bcab4fd2cd071a1dcc2b78290ad3b158c2b3828ca37f42048df829b224d37160278dc49a2b0c9c1258d14a9770cd4acb8754a5eb12e497a4cd389f2334a769d4bb2d3a068c769569da9763bdab4dc4f1083d56e629795b8832f065c2475693828e5a4ab4ccd7113c902be0578024998314ac6605267a4ce46d2b4ac7ab02695a4e0a481c6ad031eac6b8567ba3fa48641e08f14ab83570474353f3a7e610e2b39c56b07194b1617b8292a00f00fc149487da00e4b1213ec27d10f93e9e39e825f1f4d37161998049009a3712b32c5770b59592618482fb0525590688c8ee1034a456aad8c021001e03f2aa9c3b30a6e118aa91d57913e953ce1f1856b0c5938be9428e2f0629498e931835ca95b14dc29586b89d17051c0a68e8aa5eb12f421c5279863e49e2745c5450a663a2a962c9cb13fa08fc4f2527b992e0c7c93e5265a4b221427b0cf6103d643428ded159224e08548de5251868253ca830c6430a0e01a448e8024a00f401c4e282411385401e122824b13bd34663f98512914b35c493d95c6852b31c428382950c164bd2441d25119d10a56082964905ee1d9a10dc0a50bfe3462108ca1d11064ad4108834b04362a04283876720c20cbc1b282e1052a08f4b3089d5140e091c83c421b9106141caa78a8104224ad41a587670d8a27545038a83048e1694079821b150a5a0407f9006910728745439061065e229454088830422499439d95b12a464b141a480cb03aa0c54ae98235002a2204a56889d0ea1548e4418a30a4cb0cbc51892c503aa499454252c5940e091c3199522a0c32294540821120c20cc4b3b80ff01e627bc7f6c151049a3fb2830d06113dd229610889d49107220c50e46c39a8a5544361842291072a1c1a388a50e760cc41b2888304222a04b3a89d52b625904aa985a5258a281ab20c0cb2d2556c626096411855554e45296751505220e10888a5066259dc540832313aa220c2d2947f167256c435194cd0f5951fe0a8824d21ad4b163198247233259ec8c94883acea2d04b4a80f3049a220a830c151049a4182452d69b2c660c8c54288a501e651fa830d0d72aa63514aa886c308462d0a7ddc18d0ca608e2441c0ff1fd908461088a1c8fbf0cac3d592591926418404e966484230844283834b0ece4ad454087df11062a0c53686a32ce5220e1a582db047a0a54b2d9661065e41cc503824313dd1f7e54086a106625a6213ac6a32c0d086e34f888284232874543821105b61f7c7dd833104b6) (q (ReplayFast.packedGroup 6 0x345c6718d33812e4e2268bcd1719fe0ed4699946f1c05355667f81470ae617d46cd80971a8a370c0d0973e9a67345c1da83c91a6521de385870d1baa21dc7074d3da8de382a699d46f1bf5338e68b83b519c5345e68b83c3078e0ed404b938918ed34b615e8cee9a2f025c67f974318fe0ed49c44cff828e159cb1c4cef8e7e1cf42cc8de0999f4a543e64bf98cce16b442c92a50f36345c08f8d428f3700bc7fa45f58e821cfc1b896ca800b17d4002884c841f19b43308dc8812f025c0d98df2837f1cfc39e859b0dfd025e0df81991be65d1404b8d8318c61e6c6c58c811b1e2fe442c92a5041d2fe62a88d951b25083e04b9745037e318c3cd8d8b078e37cc0cc8d97041e369c5fc885c99030f1c6cb820f1b4e0fbc6d5887910b221749528bf98f1e2fe21f7c73f0e7a1c7c1f74bf9805e1f34687804b0506040406f8c811a791e6e0df809718c637cc6c1974503321e6c6c78d93177b5cbc2ca8da30cc6131c1b781470ae612fc3a084d106264c8c6d583c91b2e083c1e78da7259a21e41fe8929a586216a3cdc04f037e025c6318df31b065d140e08199072e016c48083e91b2619b43cd49019b26083c6d3854f0782016cb97804f120236546d1885710ba164c989878f1b5621540438d3d0056514468748778e7e1cecba547c58cda31da04bc1bf012e32421f7c59909021bfa04bd745012e0fbc1e08059264910a63a0873b2496333c0ff95e087df025c3ff88570f8a1e3cba2857d1be6066439f873b07de10a42b98cff10735cbc2b9836f028e1a642a78e608853340c21445af8aa20f1c9e243ef812e1ffc42b87c50f1e5d142be8df30332051c10785af06de15ccb9783ef0d3120de716870d1c610fbe02c854d0a9e0fbc6e58e2d1d0a0f249a383cf101a332a34cc699079216b433697328d331d042688313098e12fc6de8e1d1c964c8c2ca8e4f1c8e1c3433185aa8b5f37cc10780970ffe215c3e2878f2e8a0664214ccad08520f241e38dfa885315f42d684291b6a19b46fd442980b200bc043409780b25d140cc809707920f046de8d49273e391c70e843519dd0fbe2a78e4a841f1cfc39d82850e4a597204bcdf31a0606646f99745012e24a4107885d0f1e0fbc02c81991be65d1404b892910ae4e7c6a48e0b19ce10d42928df687df00bcb86420f995a066402c939f0afa50c414b97490b5a16bc336870b1c9621e434c802f06ce10a4124820f033201649cf857d28620504b86878b0f1e4a947a483ef27891a6639f873d1c2621dc70543ef8e761cf4351869d0d3220dc1f78839113e4e1c5fc82d5177924a62be805928620a5c39f873d1b6a15446818dcb1a6616bc43c870b1b9a36fc38089291a5a36e2699c02f28c9340e39f873b050a5a3204bc0971ba132de65b972f00b236e46968d031b9534b62a788791b9a164c6e489011b79340e2b9873f0e7633fe14286c0996f5cbc02c8857262632dc6e48595285e36e265bcd7919be21743c78059010e00a40698ca6812f0164ba2857d1be607040cc939f196e391c3368097050a0a0c7468d2d0a9e00ac4bec5ad28465c3204bc059273e352467f857306de15f4a1882970e82134418984c7097e1cf40a38d031d224c8c71585b1268e331c4be8e81193e215c9898873021e355403880968b631e243c7931310ba21cc2d884710e161c0a681c059273e352467f972f0e7e1cec36293930b3e355403a8097198e4d1c3c7885d10f216c4746870b2cb9025e02c897d012e3a049698c9f01be2174696878f284d32deba28d492e5e06642be8059286237cc39f873b0b2652f49cd93471a0634ccba488791aae4e8c4be8cb725aa332a9d1c73f0e76390c74292d58cda52ccb2e4d578ae61d0439d828502ba3a14665841d0c5934ceba281991be601649d194bc9a0701649a382971a06393c667866d010e00ac699828312fa492c64f8857262621cc238810f25aa355aa5ed72f0b2616546a4873f0e7633ac7188e1d272619b46a394bd0f1e217443c85b11c5a1c2cba5c2852cb952f60388059268e021c659802b012e52f468d57498cd2327aba3c11f1a495d166f981c11cf95d0e1e28e3eae83197c4a5573fae5e165473881e100b2370c4a586651c7d4b5603892d4ae7b1cfc39e86ff0e0211c414b9460ae771b3c74d5461a8c221cab1cc7410e7e0dc4b1c57398782016c9d156d18e82134418984c7097e384c6fb8ff786e24c8a64dc0290056326a6f8c7ff26263fdc9de4de189021c22671d46f18dd06fe0df8ce31be25b446f083b525ae51bc6ec83b91ba95b466f88ce3076a5b44a37973aada35ce467183b5098e1334037973d092651e406a96d0ae7b5ce46f88ce3037e06d40cc806f06e2010418884d1061a13340a380d701aa026c01280e92e7a5cfc7098d8b1b6a32bc673857925615cfe1e18ddcae7b15cc6a6573999c60ed40df81b5060e0c34b9c941f057e5cdc0df8de0ae7337c467197392e775cec1de83c31bed5cee70e83b91bf55ce61da946e9be3070c0df8de499c706fc0e18de501aa06d40df8df11b621ffc6c38d4919c55cde24181189be306fc6f88db0ae6719846dc85951b9137c642b81bf036a070c0cc8df11bc95cbe3a0873f028e0dbc2b985489be31d042688313098e12fc0a3972f06e25cc42b993231be15cc66c38dd50afa5cc4a3d572fae5e5ccc6ec8dd50aa2) (ReplayFast.packedGroup 6 0x1ec9e396b30d062b6a023c70d191a31ec1f78c6a800b1e5c6338e530f2e31bc201836718fe15dc2a6865d0c6217c41b8841f19c6025c18883070e760c34266860310d619f45ba8c5115b6309448b8237008e5acc03a9473278e32c468180e9191a322414180050d4a2e923cbce530cba18c42f8841f19c6025c3cb854d10aa19f4433840310d62ff41eb891701a232ea48bcadb0c620c44183823b18ba2dd410b8ad690cf153432e863106220c1c43380d10476339c62e81811b15219e2f8831105fe081c657840703d22cd242acce31ca6107c32e86310be236d433e840317fa0f5c6df47979ca619742f88e03080618c420f8ce30cfa2ff4353c3d71cad05ae141816a8c07083410a8c5d18c510a699b970c817b068402c93a12e1901a63a0873b2d51000e72980690852107c1cb8ce3012e1d04268873f098e1cf40a38abd017a159c2c585490022431c1be80030cae148e065843a80070c4417f8659040e148c2018dd10006341c28f8d5701a23242291cdc710aa147c6cf81a101a2320a1bec7410e7619dc31240bd80d2025c05e8403080a0df47368d65197d0df655e8069017a10145a940bd9cfa107c05e8857157a01a41cb8ce3012e0e6428f89170f4a200c403931310464d2422886671b3d02f655e809706fa02f46b28cbf0d4e245c64a40bd86fa196455e80690852338c04b8c8b1cda370c65f800319ee147c6cd81a101a231fa001c55700c211448758821103e000c43392a526261e5cb8f80bd0a4608fc3014c8b957a0df45a9c39709a2131c21d89178852025c28f891716a6360c0d680d118c52d4e21481a5034603446334917994e068c65146a7872e13442638ccc86fb1a0c034865919c60df473e857b0aa2322a1bec56d157a10a404b89171b5e0df40d286a686fb36bc2148dd1034631fc385842919c6025c0d18de525e2365473a8d931a4a0df473c4ad799ee337c0d18cda922f0e5c489c4d1098e20a242bc7410e76599a034c41f072e1d0439d80691c06159c42b8de11c0d215e55e88550be201a47018567012e1d04188873f05fe051c2c58549002205bc10380970a3e362c2148db5034203446374855872e0e6626896d680d337ec2148ce30af601a46738905102621746da8ce3012e06b40d1866d1baa31bc6c592f100da4f1c6568e1310ee16a2034c57b1bf610a467180971b6a06b40d1866d1baa31bc6c5806925e24f1c6568e1310ee16a442b9313073221542388d43120f0abc08c490580c250ba414c51f08751f362c596ba885310a470c46d78dae244c68b8af08daf17342db89170a9110a620f836919c6025c3a0873f0e761cf40a38829007210a42ab86d70ace394c2018ac715be242c4838ae10702152440185750b76162c2c685b715ba2b6c32e85f31d221b1c3b746d7885220a401c841f19c6025c39d86d70ae21f342bd89051c9611945728ad50bf62d4a482cff5252a332a3e6ce3f1cea100c2328ad48daf10a42ab88290072107c1b48ce3012e1d0439f873b0e7a051c3e689051c7e100c56f890b120e2b841c08adb0be61524401865d0aea1ffc738876f2686164c6cd8e790dae4ef2482c7cd0852107c04b8e530806199c56d47cd885217c434144299ca6107c6718097028e10a43e6857110f61c2c56b87410e7e1cec72d8e570c4a16d42e689050a912b5e04b84d1098e12fc2668d69121b396c6b28cb88f9b20a4214839719c6025c3e685a107c62b242328e608f9b20a4214841f072e338c04b87cd19861194564890d07ca0f8c6678d78885320a420f8ce3012e37bc21487cd1986156c2328ac9121a333c7368d7915ad333e04b87410e7e1cec0a38d650ada32fc2a485b70c491f3604b840501ea2b52214c41f1bde20a404b857b085210140ca8ad50cda11946e54429905237bc667870b0af603ac671809705fe1cec1868cc30f9a1194386880315ca2d4c989869f0cb219b455a842926920a3c2d78d82999f338c6b49725199e330a6f7c73f0e7615c435c870b0e4239f46b48e89012e35946684ddda6865aea665c57b0cce51ea661c0971d0a35946654ad799c6025c6618d651906016c01795ab278920a64148d37296a3772414cd3715ae20a26f0c6250cee5aea6bcc56719c6025c3a0873f028e371c6bc85490b22162c6cf8dab9e863a026bcc90507c2396a661c56719c61d0439d8c51198600bc31286772722331a56bc405080652d465580971aca37a2414cd37083e025c56a94b51a6e20a420f80970e762b7c6718ac71af21a7456e849f09422b5cb8b8ad89af334dc04b949d1bdd2af61cb96ba9053025c20f873b15be138c39e8ae11216338c56383970e821cfc2638307061a13340a383e30ace50fc2a485910b76163415f8add091e2af434e8ad7068620a243dc5711af11a9e0d08dc286fb0df470145af8e7e1cf42cd82b10e010df63e6880326260df42cd93491b350df639f873d0dfe1c0423882b110e6366a002c5510d0a1c342d48859254a21ec2d7838306fa1a9c0028c829b2b012ca164d939cfa1c3474b4d798e7e1cec35c4d579b5e06846e84d178b761522671c3b51a2e355c9668ce31af20efc1dd8dfa9af331dc1db8c6e99c7345c1da8d57259a338c6398df7078a38726abc3b528de107e04b84d1097e10846b2841e9a2f345c03484c719c6134421d4d17876a025c87f4ce3876a)))) (q (q (ReplayFast.packedGroup 6 0x366c6b28e6f197d00a60018ce3032a00a46e18d832692204441184511b7e0ff42a6402999c6000cb978195062600142ba80970052162c7368d9b1aca068412b932a8053016c001972f0aea338c0148d9b1b460e744088823190a0ff46cb854d87b64b32014c00500065cbc2b980971a8a338c3a0873f028e06847a18e811ce235942c684291d2200a444d86d7259a186c5664313872e1f3463f419599c606541898c6718c6321c0d18f42862716841cb80032e5e167c00280971f46338c39e805b00d20c4c2a68087005210a46b28dab1b8d15363c4970f0b6110a66538f43198d0c4e00280971b3e368c6b28951194506562d08003012e3e8c0ca80690626360c6cb89011b0d0c4e04b80031f461684034805b072e0014671841f062636c4ae28cb68627016c67183132e19107e0018573012e00ac12b8d651a5236546f4431399c64e6a12bc0030ae6025c0148c9b1b2a32aa0cac0032e5e164c04b8fa319c6319c6318c8d034631ac1428c890f3a21e20c0cdc90342368a0b5c05903425d02034c07f06220c4c18396b3035a5afa002c0970006351444284d1097e17c405884248007051c0ca80690bea152c0018cff000a394c671816b1c06370c0178403070219ac7f9416b828e065403485f50ae2152c04b8c5d041a22040018cff000a01fc729841f19c61cec39e866702d6100c3cd92a510b206046e582572d660ac46e685790e1a16a212bcac710f20fac6e683ef1b6106063cd88070fb6100c0178667035a095c5708adf0e8a115a0b5cdd51ca600146da81ad0006199c0a3819500d217d42a5809718ba08344408ce328e60ac470988770af2442c5fc81e102d501a6001819519fe00147298ce300d2199c2a684291b6a362c0c0805919ce222c21a8e0a8853394c0018ce3000a065467f80690cce1e6c9528859193e360c0d68c812e6101a67018dc31b3600bc2ab840308520e02001c19519fe00147298ce30006381c736802f0aa201a46cf8dc7050706942be866d12f901a600181470e7e1d040ca837100d23a042ca85490ae23a140028e07005e33fc7368e5319c6025c62e851f041a0a0c6e38cfb0cda0154043878d0f1e1f6c42e825710f2396c1a9924b287a37a2034c003032a025c18883070c6201a46cf94a918b901a60018e07032a33fc7368551000a338c02c888b1b8d000e32d819519fe0dc40028e53083e338c04b873f028e35942b6885700d254d42fa85950006101465f8cc7194e328c2a887bc8007051c0ca856d0bea33fc002800319c6380c43d96d11b6a362c43b80591111196e0ca841f012e0c4418381470cb6381c43d856d0c6217d46da8283046e362c10a8aae8cb7065467f8371000a107c671873f028e00bc32d8e6d0ada215c03495350bea370c2ba85951b3639c405ec2150179196e002802f00fe065467f8e530cb60fac20f8ce3012e1cf42a8930d10064a943ff885905062b843538857121a1964b3246a78aa20a0c0ca800519c61a9c6cf857d00b25c84a1882970da233bc92546a78506065467181470bea15c4742887924960fbc6f4465b883e338c04b8ac705070a0c0ca8cff000a051c6e18dc7034a15b42fa8d828507065467f8371000a107c39f8147035a06847368d9b10ae01a42ce9534832b001403f8e53083e000c67180971bee0a0c71183e7032a389c6b28cb31b7210140d68ac6832b000c6fb82831c461544729800500fe0f9c1b3841f19c6025c26884c70e76100c3cd8bff12f62b1c40192a5034a21646ec8d8f1a0620a47168e2b0bc615dcae7865a800b000c0ca80048507000c0caccff1c6d0016001800518e6394c0018df71c460a0c7138ce3012e36e40ca8cb30d4e363c60080d119d51a9eb5d809712250656333855110d63e940ca8e2b0a3e33aa141c0031bee1544729841f19c6025c6b2885700d232cc6dc865903c200d420287a5100e4a943ca885926c233ac0ca851f1c5615dc2d48dd91a061f1c41b41959b1e5cd40ca40059ca6107c04b8147000a0a0c3538c8318de35942b68857121a31442fa8c670cb215dc0ca8c628d4f219c43d86a71cb624361b88e53083e025c3a0873f028e35942b688570bea152432c85750b2a331c6e48da3032b068c0ca487b86e21d0439f81471c0e382c2b685950a91219e729841f0006338c0a3866110ce381c2b680690bea5b446da81e11b1621dc0d182152215219e2bb8e530cc2338c2a886a710ce16a442c92a50f4a025c26884c7097e133448648678e1621ec1b8874109a20c4c26384bf028e396c730856d0e1a4c8c73146a780de010404b8796850700141b88e53083e338c04b874106221cfc18381471cda380c63f8d650ada32fc2fa85491b8610146cd85951ce208dc10a86a716c9001667180050506219c70180d519ee035c6e18fa5197d219e0378041012e219c3cb8dfe90cf010404b885510ce397c671809709a2131c25f84cd0a3e36fc6798fa501ae32e2433ce530806199c02085f106e2107c67180970e821cfc0a388670b2a15242b889171b2e369c03783d7282a5294687491780de245c0d187971b7d245e2be84030cce153449485ac90cf368c6e4867d03462b6a42ac06f0f2f0f5c0494283800a17c41b88e53083e338c04b87410e7e051c63f8c8718de199c2ca84030a9215c46448047050624a47c9428398fe15f42bc8c63191a) (q (ReplayFast.packedGroup 6 0x70c0b8495189fe20dc1b8837306de10ec28d80d507ca25424bdc4ef12bb140428d495189de151c4c1493d8d821cc2496c92d132a180449e492d8bf617f4496493584b6543a494c1a90336452248ed175219e07ac7ae491786924ca22acc5592e55244e27784fd0a3524460f380ee921b079c427490b81ae3dc2480c1e51f05239e08788d69137141426a488b865a553243dc03b263521ae2788750900b13fc48e45478a8e055c1bac80506e20dcc1ba88371022145c28c83b71c6638dc26a483786e20dbcb84480586e20dbcb8486d786de145c28c8e191c2a49c20abc8370a8e0dc44358157078a1b5c1db8f1307860edc1b888050386484a402c3b710f620141b8917690f70dc4880480581aa035c1e183b703320dc401d855f100a07147e18f73012a079473f9112900b0dc48d7415790d620dc0ab8547100a035c43d888987763c7a43dc371240d21de1e39496900b151c011801900220dbc00f899f06f2263c21185f1285631a20abc1990a8e0dc41b78513107e1eac92c88052972324c92f8c69006202742ad85f108461534405877b02ae440cb0e895d02ba24b40f4916f2db20ee40e1917a90d70dbc8f2837106de476441b81990a8e0dbc1df83bd1e1247d406b81bd01aa3dbc89b916d1f821624958486781a610f241cc0d71ed920de2a383b5003200440498547106e3c7c1b8883910af0edc789483986de3c2241bc54706e20dbc41c8837107e144c424c3c5077e476241bc54706de1eac92c8837192631a404e85f10846021448548398a8e0214488483786de1e2440291e48eeb0ccc0ae93cf24ed1a9e35394b8828b5b546b84143828605143ba4829907e1eac6804803865a5ca22d4c24925b1151e2d48803133e03d42a38023002203f481d48038a8e200c408c5170a32394472992709007151c910465b84be0b2468445a98a8e144c2d4865b06de21222d4c5a9100620fc402c7ab24b2324c2058c689007151c28947c587ca1f141f147db86e20dcc34c439186e20dd446b839111e9196e2a385130b5220fc32d898a8f9b1eac3cec83f0a2516a62a385a88f1b346444b45a986de47922a3c8c3065613ac2a385a90f1a1e7424f84a113521f344cf479d91a2151c3c6879d065613acabc89ad0f9b116c77580f50f7b1eb441684688f3b126c3e6478d8a8e13ac3ce83fd0f1220fc287879b09f2127c3c6957911a11e363c689be8f3b151c27587bd107e23443cd849f0f391ef61b787ab24b21ef22d4c8d10dae230c2a3832b09d614fc29c853106e2150c1b7865b107e16a43ce849f0f36264477587b3113231a42f8842321aa24d42fe89b10b9a035c1f3479daaf2239a3cdc79d0a1d16a62a384a10b5255e44cb45478a8e0dc41b783e501aa3e622a3c36f06e20f8c3cd85cd0a8e1f364da9579133d1f1604885d68f37151c1b7837107ca1f143cd85a989da16a23cdc023002203f43a1853f0a620dbc312879b132a268436b80f52052035c2038f3e8f37008c00880fd06561e6c3d9889918d2375c335898b01ea40123cdcc93013a34044c586d70f351f163a1853f0a7214c401180190022150c1b7801f13621f14312898f0dae17ec8fb47c58a7e14e4298854306de267c68087b3113231a441d85f121aa24d23cdc36f0f36101c8fb479b86de3dba2a3c36f0a8e1e6c41f87ab24b21e243decc9318d202742f884231a02262a2a3c36f06e20f9427a84f90f7a23d42a38371004600441b9801f20c210ea3dec4f506ea0dc43ce848f06de0f8c1f285390a620244aa585d68f3b13dc46b479b89d6143a3c6c37106e6265c22485070d3226e23c4c32b0e8b1eac92c93ff19251b5e202840318d91a9e9458c688d33190c21c465b8f564964a5c846524bd180e34a80eb1f3916c639e850124e116a61b9836f2b3610842f8859f813a31b22bec7230d751536232838488a314ac29a8628885303d455a441f80da50521ccc0550792021a1c1c5530b590c4e19485fd09ba1d2212bc1e50066101c0ab930b26c103c620280f084a707a4ba0420f8352455a0cac3b7100a359a0c0c5e72c2e189205ed2a709de04ea04bc03b070501a6277972c808f013c0018d05294100a6375848e8007000c7294005865649f46344003800a000c06a83988007000c1e98d32800b000c2b98097005206046ca8047000a3554001972f0aea338c7118d1b0b1616440158db91c5602f46c74005808e025c0018573030236547d1828500525cbc2ba8d4503c20dbc67187410e7e051c0028e2d1a36153c0158db9035a19b414186991b1e216c9a187db1c56094ca2f811f041a33ac6a382af2ac900160a380030ae617d42d080470302025c7d18069000a2ef46c1400580065cbc2ca820f012e3e8c02381470ae617d42d0806903020a1401480050aea35140f0837719c6016420f80870f1e217441c85ad079e153c69e894b1b95011e04b80031f46060414280291a8a0784b97857319c6051c6398c8919fe17d42ca8c6718fe318c1078c87008e068c301910a830331ac01480032e5e06042ce8dd8830300a400280971bd235946ec80032e5e15d4671859504ae36c46f680bd1b0d00a61cb874100060dbc39f85731bba000cb9780290302319c3e2866518fe162c64341818052001467180971ba219b433281951d02368c0c08d651cde10a20cac0032e5e338c04b858b1cda) (ReplayFast.packedGroup 6 0x37443c980031afe38642af803b1cd20fbc74d8579050619b4a3d8daf10ba34bc3c78483010e015c6ad4ac78f2638647298dd101e3000c6bf80f1158d1e4e70c87931cfa0f0c72947939c321e4c64883c51ca51e4e2c78e191cd237cc0018d7f05fe0c3403781c5282a4e3469b82930f263a5a1f7cdf307de39a256bc73f0e7a5122563c0d719a12a5629586fe936b37440cc80031afe069c0cd8c91083e36ba4cdc0f502611dae1a5876a92a30c2417d828a928706a40f28a949223552c2ee48f59fd6440a0f8c15103e102be00880ab015d10a6079842891df092c1288b3491c300442b68e4091b700349be48d791ae236c7bc84031ed9236e203840b23b5235e90d8f83080a47a2459c31d27c5201626f87c599da007e97c854680230044402801f02751df628087628a8f0c74b264375869e1da21b7c1c10409007e1ba8547003e236c46b87c50a2220f492b877d06de004447a8ce926aa22ca46bc0112aad1df63be88e08a8f007c6564375803e236c3be836f0a8e26d41ba48c985924b6a461c4f919d122fe27c8d0c915f0d14b8d479b86961e6a433cfb9251e46623e5c5cf0d01142e28594d48efb151c1b780110c3219fa3a4c3271dd51b5e9eb819d0356453234cd4a7128606a40cd91288a2b17343974373866258f21b8c0cb04710dbe1b9801106e20dbc28a87ca8a471734340451580220dc4433439183d607948be437591921124470437386e200441b9843909ea007c46d84df0a1e20fc3d588c91ae222ba0abc77d0e91008e1888522803f2014008c02302ae004200cc1a7033606a476e401180220e4409c88da8023006400f84eb0022266a00fc4e9003322fc34c891106e900461c888db12a2145c28c80230032004400f873b29da49c405a800686eb0e4446d89510c620dd436b88c3093623d419f88d7113e1eac408840511de145246bc75f09f6235a4ddc71b0d05260e85e90cb03423b1a4a1d119033e456a496c4051f0d2446321802290230cfcb6e46998722236c408895087231a641c880230c62191c46488b309b6265a34cc0230d3223d2444d1e51112481a45cd1b3233e0ee48d54877a2f6459c1dc916e90db0cb456347db83ce3d5a313d0d70b6344540d190c88a7f0d0c6ce45398f9a5672298cf090a7e3c4a1c8c02302af260c2a3402386e60dbc011873d02ae151c278969b0be232120abc023195e236c1c8853902ae14c229cc8db0a0e1cf400c837306e210ec069800724e2538446487db10d914c64cd84491375109e9bc8766872314c429c8023072200441b9836f003e189c2d88427036202d22d8c4ef0b620bf495346278a6214e446d88af0a8e0dcc1b7969b0a2620fc3d58d71119114c601185390a6217c439e8c848a7f0ee479845318a7e14c46538628884f1cf428085190a7e14c4313837306de49c42138e87125a26ec4a185ff1335149629287b5122114e60118caf11b622e447086310a7214c41b883730a0e10ec56b85d501aa21dc4614ad791b6144c283837306e210ec65880d515ad32c6421878106de168433785f121aa232406989ac8ceb091c33a45b189de16c2657c023072214041b98371087600640698519000e16c2339c0b12591150e33985128047008c29c853f0cae18c41b8837306de032c44e843b084213d427f809d11b632b42a188f4995b137c46d4543aa12143c17396948a47000c10140238046151a21bd1e5240e0ee491542a7ab1a562a011c53f0a72148c27f88db086e132425c86570c62008a135c0eb013a04c2011ccad0e7614fc29c8531004600642a183490662559c31481d5062a0d9411a82a704d64f32656ccad09b62322656c8f5195a5422291c5390a7e195c1b983710a4532b619f88be91a30c9c0f4813484370c9c10d483781ea410a3e2c4f911e91e6e198836487230e4429c853106e20dbc3e2883711850e464a888db0c6214fc29c88b90cae254446d839111720dc41b980cb0876140c26f879b107a20fc92b87ab11ea23443af8cab85ce3baa653c4f10c4d328e18f8dd6993f1eacace450d89be143264dc31d2e3922e645c904e91cf0c8cb8e48b9803214e4011834b047a045c72c92b52582141cb89870b06e20dbc45c88b311ce2344a7080f51fbe3f947f08fd90e36019c0bb8d911fcd32561968c7290ef0dc41b7887723ba0ee41e08efe90ef0dc41b791cf10ee47fa645c3530275321e77580f521a53216013941099075a0441f420f841e46ca286c50d25425672640ce8f2c6531ce16b836498df043cb8e4c6b84b6597a445c2c911151a661b883730a0e1a62628d0e706c930960018fac97ff0cdc30c874e930713c44c14bfd85ee4b8a5fcd61b2a0611aa5dec08502512e9609487a30ff20d625bac6192acd2d9630c8da896a7074c1218da095c30b544454adbaa021c4a56bc37106de0f9a563c2c921f92af6202907e93530cb44d44aaf8d660cd414749bf8c8619fa4dcc69d24f126d61b9836f0c4602c494d49b1996a36024d6d1e508163dfa4d4c25f05920a3a4d0c31f27c5267e8a7919703423cca4c5c7cd1ae121b681d836f20560dc42788373119210144368f4091df03d44c547db89ae0dc41b9844901ea268497a95450fb618c4b7745478a8e23ba4cbc3452a1126560dc93cc932338641db8e52872313d427c84f70721142e976850a93070dcc1b7957692fb))) (q (ReplayFast.packedGroup 6 0x3672690c241111d346e2b192ae9a3332dc3b34d178d4611aa687c6f70de21522683c33f1a0753fc7be854699ff13fc24984bb0a3533ee18f951899ef127c67ac3a32d9d33ce37386ab199a33a2677c1d5257208d494188e1040133b618e96130a8d33ae0759706881b0de42064ce98a0a1d8a673c33f19c70c64275965099bf13bca064cdb866a1d42668c50109de1d9c65b8768999f0c74a628eea97f3139407c8bf8999b193c3248548897f0f1425f41fd805a067402c8d21286107e60fc81fd062903c62c480f11cd5332e3a884b909821d9c942897e998f4f949bb4cc383424e7a65fc3bd089a4cb4a174cbb805e0f1402c95ae814f07a40534cb9866e43ccb4192a70c1a152265bc593254e179c40746e98dd233c265ac58b291932ce2f385950a9132c625085cd0e5132be26c850e995b324c634809d0be235aa653c50707ee192421f4c918e0a3e9c37f4c858ade1d52008c0111c79314600894ba978b00449364bb1802238ba14ac01105292eb600895f297170044b3641058022041259ac0111ba52b5e00895dc95a300446f54acf8022532a565c01129ed2b1e0088db6930f00444c349b58022447a066c011019926460088e28930b00446f14981802254da4bfc01112fd25f60088cf49297004472042a580220a92482c0112a69240e0088dc090f30044acc46078022181a439c0112b2d2166008952090a70044a85484d80225062409c0112695203e00892f28a9300442a4402580220092406c32d18a11ffe28286e70ec51f761de946712091e4e020897c82af137427c81568f1f138ca9e46cb80860e3a2fad0550582063a2d7c8970f065672294c52b28051496008969328e913462b08624899b01b40de9414898f16440de941a897f35dc99b946c884b000c0d481ad18bd0fbe24184a6870731ec1e48e3a86fb49943fb421d89d65b720dfc8ab116208fc456418380060c4417f8201101a008a0b5c0d7040105660f3816a812f066c0d38c6280af000c6c18d63033a319a01bce69006e39f46f98727012e015c0018d7f1ba2066c6d78159094d025e01b8e7d1be60e0c04b80371cfa015c71b8df3098e13340df858d15ae060c159849106fa18f44c841bf812e015c71b84c7099a06fc247849906fa2644a23821c86fb015c71b8097006e39f46f981c5043b32441df8e52837f129c73441838e7e1cf42c686fe812f00dc73e8df30e7a025c2388383030636bc0dd81bf15a65cec5674183802237cc02b8e37006e39f404b83830e821cfc39e81831d26162c6e8821d0a920df44c243838e4e39a21bec4710e7e1cf437f973b130108760018d7f0aca158470c85251d11060e02b86312d75025e02b80972d75056626384cd02b1025e008821d006e39f402b8e371be6000c6bf87410e7e131c39d84cd0b16060c4818ad12716152474b854b0aca386404b880f10e636bc0acd2e50932552c2d7409780764a9496580970d4a05620c1c003030635fa10ec0371cfa015c71b8df3000635fc5658183837607146d78c911ba221cc01680f1902a1e44b8640379cd2015c71b83ef1be600dc38f85af1b5e08740018d7f0aa6015c71b973d0b263a4c3ee8e52806f015c71b803719220f040018d7f005a3a6c10e857b0aa616841b4813f0e761cf40788daf2e724dc43858d9306fa0a5c0c193bd28c23a243e087bf0d9e1b249658529182217dc429437d80ae38dc1e080031afe00b42bd85530e7a0df421286d3070639ac98a930e884b51843678bc6870707842d08d930e160f040018d7f005a15ec2a98369027e1cec36986cb1cd6203c40992cb109a21740ac85f7070609b4744865925750df639d873d18221b445e241838e7e1cec2b486b881e3015c71b8dd100220f042bd80031afe154c2d0873f01e24dc41c18d930cc619a474982a51d1103c61e080031afe016c0169464806f3a6c10e8df306fa00dc0dc82af26fe4e3a01bc0571c6e36bc6f9821d1ba2109401b8e1901e2394a01bc06b000635fc2a985a1272a3a5c6c988790306216406f92cb006e34da212c05707de38da1bece9b00ae38dc26384cd1ab61264239837d1b5e21841f7c3bd1ca50df602b8e371be606e40368acb01260ee40218e18843b000c1be8d7e80af000c6bf8057043a39f41bec1a91ba1087602b89b51a6e06641f78e9b1be6000c6bf84d105fe131c183873d061a163c9c58e97052609bc10e8e1908ca2ec473493810e4e17745d686d117160b1c03d95451255087631e8e6880af37cc7348057043a39f42c79381277218f46ad8d37038a047c648421d80ae39a41f78e9b1be6000c6bf85a10aa615e410e837d1a6e00dc96588591ca60f2464893951b2616ac3368dd086fb015c73484d1097e35342b58773084a087472983c901ae324210ec0031afe154c02b8e6907de3a6c6f984d1097e0df46ad85f5006e34dc6a6856b0ee6109406b8c9101fe00b410e45f58f6a4b2c3ff8859272621e46d78e97029215bc2fa4037800635fc01b873f0e7605642ae826d1d2e1c949b5437d9cd2015c1f78e9b1be6000c6bf96ed090614aca198d4d1d2e34dc43c92cf0ab9015e5638c910f26000c6bf8e190abe00ec7348dd10f1e39f49c08d5b00ae021c670878b03ce4a94744838107fa39a46f987270b1e1d0439d85610baa1c1c1be862d0cb236bc74981e112951e3e5638c911ca6) (q (ReplayFast.packedGroup 6 0x248609e85012a9e23ac360870f063a003c010814701fa5854148490f85ee1b04280954f0e1e0c740078021029a051c07e96150525234e09e8bfd0d82003c010814d028e355407e82930e324dd2454c2930e4a0a2a38bc71f0e2e0a4237fd51d13491b661658d3c8d531a543fb8ceb05210af60a68147122904f609e86c10a76052400b80210a8a05343548709059a355417b811705791b5619f831d09d61b52354c13d0d821aa418e88d312ea23c41ac87f524ae33e445b46d591ee53c467646a982920b34490413d863a04f448788f1067e1bfc45489bd135613ec6678ce70a8e001447b87f50aaa495c3af95330bc61b6436a86a89243360c16146ff91e20cfc37f8d03135d1bfe478833f0a8a14ec37f831d029205340a384eb1a0e23dc67686950d3e03ac4b0829305ee5a12487c8f1063a05340a3833f0a8e1fd43fb92570f56496448794ff135e001447b94b9192649fc2f8869501d602744b082931ad60ccc4c680a51261243e4d58cf912dd23fe2808ce491fb4a7cb7c48f7ab4a0d62460cf29215a047c82147db81e64032399c4f12c951c3e19d88b68a4b040c29288ad02761ccc38787f68e670c6c1ac835d067a25d412788b11a862372387c7ab2a3a2332292c1031175087e10f821722351256ace895a84631c3ca80835c83c703d446041bf86a205240a58c4e8207078c08181bf05ee0b5c6b341bf83c60d2c478854503c60d2c1a3853b0e0208c40818349092a0b540df88ab0a4a1b444714525829244840bb88b0892b040c0a381e305ee053424a42318206078c1a382f7029a051c491823111fe0b5424ad5b1051508c61a38349129208fc11882d722c508c61a38349129208fc17b814d028e12541188361051912560a390d684630d1c4b78545069614ec3808349129208fc0cc89730292005c01081470462067c76891632336464c367938b022a25b41ec83e1092908c60a491228207078c1b081e3069222c44568103116a0d1c45b87331156008400b834b11e204543ed824311ba14ec2a2964f0a4a173c38088e304621b447de47db868e22dc1a5814906c2446429d964f20e6457c14d91610e2a590a399c149028e08fc0bb8151217514962a085452c9e035429242318042003c07d8533029215140a3801d04263fe48978d470d765bf405a90bd03ca3d62081c103046223aa11bc63110ce085c10a8fb2846322d435288cc82071a54007801d03c60bdc3a884f1016a00840818349068e0d2c19c88ad046225a44b98957133a269c190825b03a6534c05280f90f5232643f54231916a1cdc19088c5119a22dc45894d304b608c20f1c2370fb6078c29985450e761aec4b28e9683c708dc4a082db03c6248447b41e3846e1f6c360894105b60b4449087330e761cf40a388fd1232246c48788ff064a137412d83431afe37440f181e70fd656fa4a0c23705fe0d923edc23705fe31cc11b82ff0e761f6c16a8e8a8fb708dc17f873b1d1608dc3ed8237124305240a38dd11b5e066c6bf47db85921f6a48ac28d0c060a2a3edc91511fe151439e853b0e02246c3688e9a846f003c0a58017029a007411b8331062a009c00385f10ea602d22bec5330a8a1afa11bc57d0fb608dc490493f8ebe1974288492192820cb44909655125d1f6e0a58017029a350418a42378afa08dc06b8147127e1f6c7b1893f828e07ac0f490d68afb15f41b1832d2d2622ac4a388b48afb08dc2998149029615140a68147062a0d9463289671156072c16a857d028e373c6be8e9503ce24fa4b3c2db115525964af89bd12ce1a8c4d2495f9346257c34e8964846f009c11b92848c4f05240a3862692c743848ae81e51ed108de1968149001e005c0a389b703320d8c34c823712c6035404983e107be0f64010800f01f605244c181511a8e403c7c78fff1ff2213c8084983828e43724b1c32d136e0d8c11b894786c60cb40a48147128e260c770819d2231251e0a481471306008400780fb029205440cd81a71a8e3a9211bc1470292248411b8ed1028e052434c8199001e005c04983e122b108de0a381490d32052c11f824d128e258c11a823701aa19dc89549a38d3e1a944d149b79b1e0cb44db4d9189d658143a549b780fe22d409c8d91136e137c07990d31b11364645a84eb2c0a31a26c7c149028e22ac1b181c69b17052c0a6832f2d565a9418a4d878c460cdcb554d83802e008408b4d798fbe58626bbc7f7195b1eac92c8cac92eb0cfc47846c18d8203d436088c181e6257a360c1390d8223044af8975064623ac67394b911e21eac37487f727c622da360c021001e03ec45a88c10d821a9447546c18a66151446086c12095230666f849d0942233446080170a760ecc299800f280600840808d7700fe03d46b44d77916a0c8c6434d699ad235dc81683c5204135de1dd83bf204535a67568eab076e3aba6b3cd55116a03cc010800f1aaa03ec80f4d57864659426aac00f004205340a39454927f24fc490869f1281351e07989209a87140432245ef8c0a350c3b484b9098a4a9c17d85ee9a870bdc18192a7097a17ba674c6f719d134f60c392da80e301c403c889c9a6f41fc809811f1de5252e11d894b046934ce2a48cb30b160f8a5a4c349065a0d925a3cb49167655e45a34d298a060e8c35e44b589d203d44cd83790f5e1eb440e882d081e12d42344d258c62) (ReplayFast.packedGroup 6 0x3c429414b801e21320a4c00f10c5051e007880e827b003c2a44025801e0092081c1f902dd03ee03193be80434f543a8401d834e3b7a00bc1a11d9d003e00b810303c22b2c007801d0e01005e00b800f003a092c45d4017801e189c8b180170e4e462a00bc00f0292051c7688627033214ec29985db07c2462a007c00f11562b2c5a38149028e37443a6836102a5003e09d800f09de503400b88ab0a4a003c0a3814b066e080401086a903c622c4b55853b0a66052406b81cb0baa13bc3a8857d0596045411383b507aa3adc5a3852503c2051c77690d719c245b2007c1390a6615140a686c10d762d1c09e897912b225dc007802101f603cc805414d829a22ac2928333028e56c414986950296494c5b282d524ee02742f8813d290a25e25b2c8ab0296149493b8149028e054a5a3c52503c200724bbc9770d3e256259ac35b0fbe1fda565c14b028e50140814305860a13243b449c1814a3cec6b849bd812a00ca153d58b054e48ac1e38f1e936f17ec00249afa26243940ce8efc93571c8c80f44e789ce33ea36bc6d727ae43240d29114934f13f424e8ce4934b190c96f49a38d3e49e24cec4dd19f50416198810493375434ab7876293331a042f38682932705945e242b9839a01040e442b585720ad418a476d81ba01743b6400980ba0254004499184ca55aa4c7c7931a72159c0a394630b1e0f642ec85db294600424afc07b12bd26362ac81e70f7126261df932a93071b8c13382c092eb1a547c64973850a443208dc00d0016046a4b8c041219925be09588592de925b627c95e892d75c54ace49699f46108a107c20f2205062e1a681d5046a062c39d833712d22164095962e92d30cdc39d834d03aa5bd496e8cee92cf0c7497d4965a02a047c77a439187223d7a498c2cd126107e600181f892c313944cd454d807215324afc00320ad256e02c8cc292af19dc9484955865e5822464c347119113361f084cc883f06e420f415b8abe056a188c30306211e4e2b3879280470bfc01143f38c1e0fca4a7c0031abd25260018c5e928f000c6b949458006358a0bdc14102f5250639d930092670d04700425985de0962498c34d166924be2818aca924759cc6e24011958e004248dc319187d24662b08c22921f003cafd4279800609e2066c53b019924262b08ca884fb000c13e431186222642478c5051a1e1d9a475c50511c70cc41a588ac918b099c34948ad9a324bda38cc5032be914761a5823c88cf119c28741e3866e1c620dfc0b126810076456814b029a007419796ab0be2009c0df88b706c2078a24ac2371faa084c8a841e3865e359a0dfc8eb0296051c1978201013a5aac2f88c6c803b22b40a58147003a5aac929833703c500760df88ad0296051c45d849505ee0ce4100809d003a14746c388e311a6253a00ec14b028e080404e85f10c32186c469801c892b17c4013814b029a22dc24a851c916f1cecb34451d916e147224ac5f10296051c30c861b003a12544aa8c6d013a080445bc33303c5125630c814b067a091424a891911a6027493b81e2892b0cf42f88004803b052c09e800f002e008400e8999129e263c6368c69048a027444b89090f0649dc24a41bf837e22b40a4814b028e22ec1978541122d06fe45681bf029605340a388ab116e1cec19b8d872d56080446285f1013a13a401396e52db922de18e8147029623ac6bc88b711bb0d3449941bf863a051c12888dd0e1e06fc47589750fbe521a2a0c0d3040114762a085330296051c100851d2d5500ce0198e7f261d238e124899311a713a4b6e46278292189c466c8b52246067c8c948b5833606a48a648b18a7614ccb279693012217523a6cd8b02051c6630c96aa8e1f0cdc5b247018292051ca4146ff8746331a36ac74d254e0cd435f46a9aa821b0215eced7033e3c3a140c31d09d204ca0f1c8eb116a5954466413d91d604f40f1849d11c5078e09e81e311d61bfc1408149029a051c36a82bd0d520bdc15f86fb11e11aa60a386d50d52248c4b9814511fe25aa354c31d06764f8c35488f6850323ac140890e8dff23ac140890f11d6078c387428183c61b046aa83330a49078e37f81e30d8a04f436082cd0e01078e0f1813d11d60a0437f4701802e008408a8cfe85031b0418e800f004203f43808695050223dc74c8e9b06724a12380c6c1029a051c14982f7047a1c0436046ff91c623aa0f1c13d03c61b0437387190dfe1c0627584fd063a14cc007802119ca0e5407e88d30e020cfc67688f7116211948f748b1931205144974701933a05144a246ff934a139407a8ccf19da0cec4e086fb12e1078e29d85330a8a22c438086b903c60b2c0f1800f004203f4469891b0fee1eac47186fe83c7243c0f189a513821394676491b8a8e0d745a3824b123522c609e8353001e008437d82df2bc603f446985248e1f0ccc15e413d827a23ac38789311a8624c418e814d028e2504458833d11ee0d643fb86950f5652e407592c525c524c6498894189d60c744a0889912be1d1a4a0c7b303c652e2498c14b028e2504649809d24ea24c24a0c7b3113231a42f8814b028e494c498c8dd115a248612792631075243e4af81e31f39238e466957911c5234e0a68147281d1c3e475813d0a0214ec0078021029a051c360954f11a6243c3b3892126f203f414983330e1e13ac46e95171159)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179c3a6467b8cf646226f0d1232326067c86b4029897612e40144691875a162ca3444cf899e1a426c3cd8721113776295905a9bb74d646ec92230cc648b26ecc65f0cd248926ead4c9040936b62f48dac9ba705744d992769b9f140c24f85cd07461a04341966f0c8215120c7d2b32aca54340c7956f27f924f6a2d893c884b109463f4dcd9dce3b640d18f169b9717ac32b4dc98b1614dc3a64dc793ba271445789d69b8b12ec6d094e7091d3706103856d04011a4622e86911b7f438c09e4db984b658c2565c2d9159533a63278ce8905320a46574aaf8d6657545574db78976376a6dad37f260d36ce6b98cbc92470e342b789229b6312c4657460f8c9e25643078e0c983303d460c48ab89e222aa6d7d46f040919ee802846522d10fce5ff86ab00221c042da867a871710aca2e40b38c1e02cc21a842307e60e2c09e4dab8256572a6d3c3e907ca15941ca4da383b2081a5fbc64325e92fae9f2849897d309a4ab54b95822604440124b93972a2e4c5fb86a517d12e565f58b950d3a2e326d0c4bb2211367e12f82c68c1f1884307813c96af1a742354acf867e0d145ab478f81ee1e3a298cacf0a6136762659470841307641044d9b88ba1a4a6cbd3970931365603f81c69b27075410049338da224ca00ec01d2191363e32086808203005400581009b1712948e04d87823e407a6c1c0f3273935fe70f951c9afb13a45fe480f87e24c244074979863a25e2426c6df109935ce30f860d02791fc62aa87f127d5359e3d5925497ab0cfc19d8bd499071cfc96e4869867e29fa3f6c7ed28f11fc643487f08edb320ca01436786ce1db2004c36700111a6e1b3869a82f70d9c0bd477986ce1de23f8c3670fe120d61b388348edf0d9c3b7477186ce1dc26b1ca7b2af229aa6afcd6b2a364b226aac4a12b51351e19796329a8303cc07a8ba89a7b00dc21946ad8d5a1ad4380495d89da12844ae4d33a43659cc8ed4d198942503260dcb3d028a306a627cc4f2971345e16a8db29923386c6484d0f84be3422372c6e50ef9340e19b88ba9597173c565872e99e718044e046c18a0e1b02677d6830d81339e311944a9907003423146c18ece1b7c3604ac781ee345a48ac33302ba097c48a48f38c060a32441c33f0492220a476c7f70b512396a6e929f195d237e5ff861929861abc38080110b6e19e246cc32b158e4bf432f96bc91ab0b24b2048d18b9a49aa467d3750c861b7c63885450022170433c48c78d665c0a45ec4eb0f5222344688c688ffb0ecc3f6c01508c511be17d963282fb1ff40be436d990634aa1b5c09d2db90da619d8d5686cf33bc47988d909be0db41b5836711da1cd43f684f7119e2354abc88e486cf23cc23788f311b2137c45e836d06d20dac3f683671cce38d41e784ab0a3a128a237c8d9118e144c41f882b08de233a463c4f5115a237c46348f399ce23ca677c8bd027533ae19b8b21071a59cc2b7874e99cf236427c84df06da0dac39b87ec99a319244784c5984ce3162665c73b28fa32f419a86b3097612e43088605199615f418086930ec618fc292441388261eba666c6eb0dc204f2663c33f199d330e04e95469973117413146078e7a1da418282f70c0e13542f492a6996f096c13a45ef8c7217ba46cc8bd11b132ce1d183f128d12e6e2e6872f10e64c0a3afc3a30ebe1d7431886c51735239628e88e4995310cc24c4c998c7e33a263ec63f0ffd23f626e88fd10010d9e1b3836d06d6385c3f64c738d2a4a02632c5071159238e28388e298bf1c943a84c5180de5b1424b48df917a236422494f911bd312607b8c48989f03ac4d44c498d4611b240cc7a7103130fe2748d5698630e3c1c6800b2d89308e1278e1f1ae12ff618e94391b112ee61a888ba917b22f45dc88ce97771a8c5fc4bb986ce0db45d6c4e501ea1ef4a8e48bd827222f2209c81d082512dea818eea881f12dc2074b9ba7f251c25c5c6e726ed2d962fd8c6888df13942374b478f66547259bc34f117511be1b3836d01ea11a2236c46d095e11ba584c3350d664d9a0fec29b03f924a6494905095af163c21e4ad184a20d72567cacf23ea0eec9094acf878e0f048ec4acb82ba4d5a563c32b1c91182e305813c8f1f35743c7889709621fcc65749b589de1c9438f875105ee43b24cec07524d51d56277875487235a8c1c84987965e2c24b2a8b36930b2eec5dc8c310d4a31224c0c06f038a0f64a0a497f80860f7c9db497d89f229d24bcd439026924fe3e68d00915b0d2c19884f111591ff63fe87f30fea495c19f84f909ba24fc4ce44e78bf6139a13fc4ff04fd25c607980f5173506d60da8970820b15a42f4813c801f003c082418b801e062a4b7c00f12dd22b600788ac91c7003c47148eb801e23aa478c00f11e125de0078cb292b3003c6664941801e343a498c00f1a6524be0078cb6920b003c65c4903801e33ca45dc00f19a102be00780ae9163003cb1c4011801e0042455c00f18a11a36007868c852b003c14a4879801e3fda439c00f1759218e0078b8a90b3003c4984853801e2b5a426c00f15a1203e0078ace8e9b003c4974701801e2b1a360c00f130d1aee00789b48d53003c4c24627801e2602303c00f128115f6007897e8a93003c4be4545801e241229dc00f120514ce0078c7c8a4b003c43c41e3801e181a0b7c00f10e5054e0078858829b) (ReplayFast.packedGroup 6 0x3d4512809d177a1acc16b8dd313b90dee1bd84db115e179452a84db115e144c42087a314de14e425a80f5177a287c04e89d70d660b5c6e9437b93fe280c2f28ceb06f24792078c0291b9600a4078904f06f60f3450444d382a635cc103820503b2204c0b4813c879b136c27c850f1086205c41f882b141617944ff8a030a160de473a83cd13f6568c4fc80850d2a0b2412f8d8113890dee26d80f1115e00a428484ab09f2143c41f882b0f56413c26d8a55151229bc22c83790a1639d45198a1f12460b248d040f1813200a4078807283bf14e451240f1888a11246064073805200c62848e26805301cc715807301320e8c24f920d076a11c401486ff01fe034c06a90431f0a3ca41f4918b006203c42e98dc680e7413c26d809906f6237c3c5889d09f2143c41f87ab00e60d1476b407389f2143c41f87ab074620f492b8503066254243af8631253a51c497a924d0d02573433f81df09a616dc03983e10a4a39f4641906b05c226bc6fa8e02913b283c26d88df074627dc54889ad0f5e1eb43d587d1105a20fc28784b112fa0c9c05281d30662136c07a8ac71b3211a45128695080621b43a8874f03ea55ec97a889d029e277433b80c9012237a246fc3a30a060cc45ba8bff0c32237c25d92f50d2a380434186310b42170c00886870932041c76e84f92a12143c1a28841299a282a76eca7511ce28923c5c37b209e02641d192210f16144c41f87ab09b63b3c6928ed79ae2277a692c3451a4a15c2767c5131d8f20fc3d589ad9ae227da3c5cb750c322274917868301a60f6c4d6437ba09e0dec3c584db195332a4505850b0a7227ec74dc86d13f132a645796f715121b4429c8a3310da287a3c5c44909f20e8c281873b09b6143c42087a314120d14b7b95090d8a18c4a38929d25ea29bc26584d31952041c7d745e589b613e4288883f0f561164457836d13bd11666b889f086f7413c04c837b08031124546437b88020dec5074401941e144c41f87ab23062a3453a853912c2091c512809d13ba024468b93730b7e057416a860d02de5c0a1bdc9f704362a320bdc503021a0494ac9845927ca042423480b7081610041bd822b0bca05ea086c1250252041c086810909321dc4362878b24a2021a706d18b042e08547e78dc780e6452a2b8d2312306085410b8681228e3f2c2e8807284fb091c6e3427ba2fe45141098fc88133413c284851d013212aca7c8dcb2441026682788eb1bda0e8c66880c50192141497b851d28ae0d2c3b385930de252c42b8809911d61304198879b01aa034c13d8e0d05c109ee39d8e4f04fa2ec413d96b48ae335cca61879b1bbe0b8406a85630ae2072a73bcd731cee377a6f8c29905e936763188d9c820715b40814dd980ca37c24bbd3a712ed36e63358dd899a33344aab4cef864636e2463c2d7118d31662838cee9717127c5c54c5187a63142371c6e318b133160ea8cc49a371c5468d495f9a0a257a36cc34d0db115362ad854c931f070c4c748f7863a23da498c5e7126137c62c48df085070f241414e9994c6112c5264b5b867a0cec5ad4e97999e2fea402c80514d13a5619e8a008f8b136c3e24dcb8892111452a46ffa53a372c2c986fe9d270cf419f8a0e9d2320146678a749d1f0cf45044e8d8c625422745c5ef066a39f40b784bb0e9e1844292894104c51e263c487f69d1327f4b7b8a4a9d0b03140124e2b893e0e8c2e6936907c638ac740c56b0d052f86abc8be08e8b0cac3a2883e97d7140c5f54e7fa94632f4a3e86110a4a12f438095709cf337b473c4e7d866a05bc3a84029997a51f4014936d25e939e628183a3253a4f94497849892071ac44814e7586f23122738d4c3128139be6c48a128f1b1e346eb4e6b999e2df2734cfcb228e084c8c14e678f0a151a731d5c31081398607a80f31719397e1238e729cb70ccc6b34b3baa3a2cea233c31d08cd19be2d1866e9c9f0cd435b874e879b168c1bc83cc9a430c6c6904e4b8e024f82285c4f90a153926b608e47a9461ad409e4e41a5664b04320843c92ef4d8c4bb4b0d86462c32337c6310cdd38fe6ff8682832f4acc0cb96ce9c7b08548a34d67a4b2359a71bc58f091d38d68b1913103423bf2718c1ab21ad38be0c7850318ba50ec15784989c5b09e4142874e833f067c8814e2b80860e526b3d4fb1acd38a63198996832f4acc0cb4e27895648826e5c3a3217e372a6d1c13d1ae6368a685d2cd1a16080a6e5c3a30a064a746f693e51b9507f62c381fc9c4706b40d0914c9c3f06b40d39114884b10946334e0d8b963832478c63911e132960c8950d1949219e334922e892b12544334e1d8c36591a70cc6810cfe10f42b083a3075a176a154c6f50dfa0aa270bc5c50279384e2f3858b0cee195a0cfd141033d383e2b482929c1b0f9c44281ca9c1740ec853811f1e3d380eace8ab89beb271c4e48cb713a1008e011832f1bea0d92478c34b11e1067e88d819f22f533461a58cd099070d1c6414ac1ab2a2b02700d5910e9d36fe13e820085530aa46df4ae78df6232244dc73d11352afe5739595157d37fe2b096249bf712e49d54df78a0a4f026f9ca0d13f255b45054deb88ba37aa6f7c3d507ae5ae26e0c2071b8218926f6c3a31139264608889909bd71bd44624de983965c8c960480194e2200453949299252434488e819f23093796b1682069bc7)) (q (ReplayFast.packedGroup 6 0x2abc41f87ab1ae22c3c4f9959510da278a587cd891ae22782563c61929dd2abe26d850e92fb032c323929c91ab21b44be440191aa1004014851d0e86200c55784f91b0e16bc5124aaf865620a4b938a6e92fb36246b88b0e91ab10040148803028a23a44f0878f13d5100601488d5080254a4050c14513e21124050440191aa00a4200883f0f564964b8c8c9316ca531a200c4db0a1e144c27c840091ab00a446a86458a0a1912478c0cb0c8e562470c48d580520d2447888e92afe0c2417d84db028a58844fb89e109f2565428788d513c524ae1648b4891e300a4474814513e523a61a4889d83aa55fa428cdab0049142e224850a8fcb158c341479d951229bc50f8cb714651e36282834b0ece1bdc37888eb098239c46b981d900451d7ea3e84b909760b5ca5186b3066236cc64a86eb06021cac557858f0931143653a8a25147203d46c483230a1a096c3d684b12e3a581c4168469020e1a541bc875114b612ec67b422b9be208aa3a2c33117fe186434a874514ea03d451280ff1b120c8c65b8bf90f5a321c51c84b10fc620b4350850d04ee568c4ee81a7080640223a2d4c30bcb1abc2a1c7010cfd07ce6b880a503e500c624f803089e714145b692f6821b0d1c377810c80e701cc07f904288f3173c16d86830d0226643088ccd0e021aac39542eb8d66528c65e82d7013214942e786eb0e5504361688c8080631bbc018402980522804175904f0a060434014850914d2298c28e8a6508f2299c471945725ee334425d8a2b0c62297465b8a172986393c4f485f1281215ac19382432e3a321c2a1810700fe3a649d88cf488f300a482782eb14d21474532957914b90bae26f8345021a00a453186332a1104360148a01209e53e40148a6909be0bac014810c85d7413c01484df09f22994aca8a2b05d321b411bcd0d142d04361a295090c62561c34085cf1c1a24ac4e78727046e035471a403185a21452014c02905d200c4224904f021a2a2c22485e50a3a2a32086c10d05d3413c174802905d6051423c42eba09e0ba40f08031088a00a417584f314b20e8c24f85cd26062664a7942eb89b60bac279c3290c02055a174c0310892413c17487450a3a13cc546474585d200c42248029151617962248a890ae355e453744f385d2043601884490052043454542e9806200a482782e909e614744fb851d088a373c52d44f3a09e00a4018844505d213cc4fa8dcf14b113ce086803085d3136c17482eb08f353e454942eb89f2143c41f87ab151e565451b959d10da288a174c10d05d253e4b7842e9a9f22a420bdd47114ad043627c84db0e8a143a051ca9310a227da018c03108f200a42f240a186561e32018d04f0142147423c80310052127c26d80a30a2213e4549893f12f9028e41e883f24ae496413d84f9068a1d7a050c4f308f200c4014904f113a14141d1851310821dfc3d1883f24b220ac3d5883d0fca1f4c3f983b509b615c451b8a8f11d229cc1a080f512c23bac05180a105d60ba40bd8d9d021915c65b2893f14dd13ce23c8029209e515c44e44b58a72287a23cc029209e11e425a84f30a3a283a279c4b50a2620fc92c8a0d141e37cc428850525ee23c464189de896b136c27c8511107e32a45638b59065a0b2412f8d09141911e6018879d209e00a40188ceb1a4a144c41f92590a1212d419692211ca639442b884f31b3214141a587672a9a11e416a84d5133610bc7344d9995222a4ca6d8a74896b3494289883f24b215c40ef84b516db2db44784d258a2620fc692888b065a0b2412f8d989a4b0d1c98281de99d700c426d8d248f3b127c91045e58a2620fc92c8a0d16ca2822018d04f005200c42f2879d19531eac5068d7106f6277c3c5c32d0dff0b5c6b345e5a09e00c40148513107e1bfc2f292590a3a09ea2f2c031209e1e2c16b86ff0a2600a426d88af107e0cb45458d670bc91e2e37f904f006200a428e8cea8dff32a4289883f209e00c428e802909b61e2c1968c9505ae0c0419c86ff1b33342454946ff89b61bfa3c5c51d0f16077a675c513107e496426d8ceb1b0f2a4c5129657151933ae4578a8b143e1e3c5374ca98062413c0148513107e49646a3886d0969320e0b387de896b1bec42884b496db0cbc30a954d05c217143414b5993f6142c5054ac78a2620fc92c8df291bf361c77e489d8a2620fc92c84db195209ee5498b651519087e13d821f1f6e08547d848178b2e3a0a409c9db16ca275a37dc539144512d629c89e0879b17ec2ff89f481e30d2c37d8df715ce0b249ec864f1d05026619886b3197a4e9464a82d7060256d2039c6b305ae1cb2014d04f00e603c4014809909b60f342228a5b0662539466995090d8a18c4340867f0b6a1494a5186ab01fe25c46cd904306021c9c1b243cd80e6413c0788099079a12d231dc9ad274a28921e6c813066258cc1e692311d9e18ec320968317fe1aac09e4813866258cc26d878b868a1bfea8483cd8c620f348c19587042a4b048a344b59cfe03fc81d80f5140501ce82780f10052026426d8073088a12d452d833109b614241a295090c621a04255918b1c1a085c10a86a10b723f3c8a580c9258112d65b88b6d09f256545ac886d1a1a2d2a1e6c6310d02561c8c185b9125638f21bdc53913f103c60148dcb209e03c4014809906f6144c42087a31d9e296c53a8539096a) (q (ReplayFast.packedGroup 6 0x9ec287478b89b621a46ab8bb68e8b097441a46d983aa237231dc7c500e50bb623482ed11f114fe2038e9c85cf1b6ca9541f1a90220f20efc24d03e101ce039850905ce077c09d426b82ba374c135829083bf00a426d96db0a1e142429f81df151a112413d880304fb1294910427b907e1eac6c48a2483bf046426d96db14fe143c41f92590f56283c546844903be26b413d8a39021e18ec463815d04fa41e231dca39021e1c0c64f8a908a7f2a34224886d03bd0b9e03980290a1204ec27c84db0c76143c41e883f24ae1eac92c8cf905ce28cc6b88449115e2d944f189fb146e14fc36c42e789b613e4287883f24b21eac41e92571b1235c43a28b650f1614fc5b68c8129fe0b9c77589ea8f17136c27c850f107e496441e92570f5636243a28b65089222bc5069675141653fc6558a028e8b1eac22c8a1f065e24ac1648a091ace50dc5459675151118ee27c874509f2136c3c58a791a5620fc3d5892b0c751e2e26d8a79089222bc502474589b61d143a18a79145e11244579595140a14fc53d474589b6143c41f925914f21c3e5b28a7c8dff2d9451b463b9b12286a051ccf913f650dc51a407380e6142409d863b112220fc3d58d710dfe028c1b689f6814720fc92c88e901451bfe448883f0f5635c441e925709b633e4474883713c518ee01496db09b623a4287883f0f563102039c70f0052136c37f807314fe224441f87ab1b1218ea039c4db0e8a01cc448883d107e495c3d58cf91b1235c450893a513c501ce284813b09b614245028a6b068a03d4a848cd30c621b1429184a300e51d16284967502751bfeb6d84db0dfe29fc448883f0f5649646c48a930146292c3c58a248dff136c37f8891107a20fc92b87ab19f236246b88745146e28444f1878b144d1d163d58d71117a29244f287451cdd22f66a3883790da2c3a37fca4109b6143c41f87ab1b1235c44f6832f14fa1bfc50d4745859a396a387c8bd0052136cb6d883711aa143c41e883f0f56306c38787451359306e92b95951905235660d8a90906f5b6c26d8c930a1e20fc3d588371496136c3a288d4906f5b6c649850f107a495c68688370d9e50dc74d8e88906f142409d886d094a2ea407f8836992729ec448883f0f563624523886d144122f601488bd0e060464b6d8c93152229fc51c810f193f1b4c85c4c9389b6306caca850f107a495c641ca2f286e27ea60dca7b112220f492b8cf9146922f601488bd09b65b6c60d8ec70a1d306e26d8c1b0a1e20f441f92570f5635c4620943713bd31066b889ec9837306c448883f0f5635c44f94c1b983631024c5c6cf2ded22f601496db09b622f45498a4b1a1a143c1978a25131620fa45ec4db0a1e20f441f92570f5649646c48c83192650dc4fe8a0d117a37ca649ca4114fa22f450d4c83948e2a3c45e8a2093170b246b348bd8592396a402c7f5117a571a322c44b0a25144619f8a68846f201451e4029a09e044411b851d14d204440148645046e137c4c58a2b0686144474c8e8d0801144626f84f90692144441f87ab192a2cea4c5c4f92cea299c4148a5c846f00a411b8111256a29a211bc0290222137c11b8b5892fb27a43a48a5c88df0d24abf846f12f91916014864512fa191401496751a8e262a322c111190600a43228a689907324c0888c82992723c40144c8389be2d66532959514552cee6c48a16846f13e4495823682c305840e74b1f867e3442563c2d52c112abe4f886011515271e1a6934492fb191c3e5897c9317140c32395450d0219fc1fb85c10c5925f606595628f9b093c1ae479d867e2a42088c111209d1d6622485128a7314e44e3470f9472292c19d8e908ca335c44f1450d9ae22cec58f4479945a5654538440181964a72088c1110a3a1004014834909b611e429f8a93151a0cc4b3a8449192a143229fc4f90692136c3289675192a2abc41f853f0f562c3a29fc4db107e1eac6c48a1f0a7e2842328ca8b1a56200c41f8c9f144511e6088851d080200a432884f91526032c32384792cea558a328c80306922d64b3a83730a17032c3239562888b58240658647088a08e40dd8680888b032c3238e1886db0cc4b04834903aa2ffc3878619158e580c0e086828223100401484450692136c088836d0a1619443ac84490a2620fc42087ab0efe26b46b88b0f0a0a1e6c3b382d50d8a54444e14759a56a2a32328d2b51521142e54589f50892262a1b6c1110a160d2419781d506da1cec3ac879d0892144c420877f0ca225f40ef479d951a1e343ce475995122a44224878d0a7228821b6c11106d9142e2859457151a26b422487cc8a17062c1b6d5291525044626d84f90222142c36c8c812b2a28cc1b689e28db31cec27c834909b60cbc0ea86d92b2a34344be8a108db3136c5448a350a7f112429f863126a9142e26d8a8b146e142c547411189f20d2426d8b6d17f20cc4640850f107a20fc42092570f561dfc6b88459161e0b2408881870db21b143ac863106e1044612f89c30b4a1c4438986c50d2a4f6414795f9022203f2640ca8906da27ca5fcca8b06da27d25b6c92b03162d666868a2292fb2d244a5d05f29de17c430f80271c0a386c0a980c7129519461a4850525ee1d9c32886c50de239da0c5c0cb0315111601486450802136c5ac8a9115261d144d687ab107e144c222897d14b52d6626d84f911d2) (ReplayFast.packedGroup 6 0xc8416780cb2c6a041c0efd71d14d90486079832114c217fc6b880a501961ebc3d687d10f46077c09089d484b3281c4be825928fa13c410d8a6084b325f44568a87140e18cca96824302762a0c3ea82d504b228c43689199284a458212cc32703a60d1c12c87a90e9229b212cc73724ae1f4c3f582590eb51f5610d8a6109e218cc12189d514121f545184a0984be0b24afe869514da03d43a484e52a7d280665b8c349353097c1648cfd019623747dd81dd02de243c98389a8935b07d40b792ee92571d246b88c1482430b3c46e81872c6a074408381f50242053c6ca48ad93de28044d68a6d0e9203d43d687a3125614144568a6104364ad45034a0192fa26b4164879a935b322c521497d842204ea4bcc15113a924ce1f88dab0a063d5435e8977075e24ca47dc6af1971226e28284f10e760fc49f686bd1b56329c1d780af11f625644a0845d21b6226a32ac507019619524a8c7ab0fee1fba499c0af289524aeb30812491571874455440d888e103247ec92f0ecd23e69e582c691ef326474548f393363822474c0c900491f563ea938691ab13a44bc47b1863a1ec245ec6330492466245dc32b0d4a586c94595b682cf059c47995bc915f250465c48a383ae54ea450c45b1775220e613961b1765210631987d4906f116c5ab4813866a22ea3f4c11920f11f5645187d511421fa449946f9933a10fa379c5c10c2a1a0a1abc33d048a0d5a313c501069e33c43b486270de61be431c86831bfe04f23f2c34f19e21da431386f30df218e470b86828f131e248c1460382ba49dc6e9860312a11aa63548cf08f8b1abc29246e5ace64ba4341463f8c7e1b923d8d4392c351e2e052952f1ae11d6612f82928e9f126c98847118196214cab1470f8cc648c237fd16d1ec61bee20291828db7454c8ab84051eb51aee8d48f6b080a46e2359c567052519d66ea83091c1d194634f88f68c7712743738cfe89b71b9c3be42e789f6220a11bc4db1b1101ce827801f846e007c17380730052142408c8a5f0b5e42b429c84a48b5f043c51542598d8a0962257c0f301ea2e82173c2e70a1208dc09d801f161200a428482c91b150ba6a7c801e85cf413c26f802900e6297c11b825f05920cb4b7c883f00e63424533423789be00a40398a5f2df220fc3d58b3a803f01cc00f8a6883e313e41a186db046e12bc669401fa09e01cc014801f14be01cc27c81f1095e08dc51541f1adf207c4515401f803e01cc2d78a6309be5be441e883f24ae1eac4618b3b1256280211bccf9021e0b9a00fc4df005201cc11b82e92df220fc3d5924f003e3062174cc1d09f2304c00f8cae846f16bc039823709be0ba4b7c883f0f562cec9d2897c85d3137cb7c883d107e495c3d58b3b147a29a4533832d05d233e451542e9859a343a11bc07309be08dc1748b5914d10ba603980292db60ba22d7c02900e6297a29cc34b1929136e079822e88cf0cbcaa64459821e289a08ec5ef16ea18645ff811d0fca1aa2224c10f0db649ba1bdc53b0e550266b3a88030d660b5c4638099110a173c39884a31bde5722176c9f10496275a13eca09049e277a039c07306a6413a050c0b7044901ce827807305da09f4014837b0142136c27b850f107e1eac1a5850908ce11642249221192a1292233cccb094a222c08c90ad021e1942050c53909ee02845fc437b85da09f4039802929f20dec16b8a79089246e21bdc07306f60cb41a580290a12129473285070d76430c3b3874f0c9e19246488629061238442b682c905190dee039802929f2119a176c509027609f4039802929f20bb41bd450d834e443a176c4db09ee143c41f882b0f5620f46b882ed1b122c2a1bdd2b514f227b410d8a0484fb0dec13e904f00e654a401481190a1a01cc1a585090a7216bc3cd94c3192a0b54b4484a50eca5074856914b2476043c0d189c88b5f14e4014811909b6143427b850f10821e8c41f925900e60d2c19985af021e41e41b282d5024e507440981a120e116be37f8a328a7353e4039450d80e64ad4039834b00521424a7c8a2f08ce1e6c64a82d5094a50748a58a0502ee274a233ca7914fa112449f8a6a87ff2ffc5ba85ef02de12e431f92f684fb00a413e84db08ce290213ec37b09b600a4039827d09ee143c41f87ab29f204641ff84490a1a043c853450d9b12284213ec5090a1a53e453c84490696316413e450da9f229e450d85af0e1d12d6495813a86f7413c1bd888b00e50dee1bd952900e50dee039802906f50bb622d8eeb12c203d4176437b89b614342338d4706f5119e27b850f107e1eac737437b89b613dc287883f0f560dec22494f907ff362450f437b89b613dc287883f0f5618ec197837b07fe12d43508539048e460a1ffc32f09b613dc28788410efe0ffc37d8b750c322ffc08e8e010d0e119a1ffc8fd07fe286231dcd89144114362868a4129f21d6453c450d907e1eacace8a1a88cf1b1473b427b90821dfc42187810b4a19d49988710826b097c165815d0516560c6c040738c7601cc014813514fe136c27b850f107e1eac1a9850c826b136c09a827b09ee143c41f87ab063a3bac233833b179d09ee5ea878a826b136c13d8a7f09ee143c41f87ab0f8a20dc39d831d026a027450796f50f6120de26d84f70a1e20fc3e2833315264a2450747c5867a119a3c5cccf185909ee26d878b09ee)))) (q (q (ReplayFast.packedGroup 6 0xb544e841258a06137c4fa8a73016203d410c844b14b232cc324860f0a5e1bc4457822b0d2a041c135850f096211ac41787a7024909ae07a8e62843327d40588a73151e0d2c26f8513107e210c13d87ab10561e044ed82d502ba4dcc13591030be2188434a92af2b461dac33782188ae30b54301422581ee0894264ca890ae22a2a112c4df044a12ce30c8e292de50896121802909660c4c44688970fa61e0c3f98d010a26112c5278d29196602dc318936f044a0d040ba8ae7145912ce12181e114e61d243d487ab0f661f4c41f88990c8a13246948cb3016e18c49b78225068205d45738a3681ef00a427886a1096603dc4f844b38d4200a427888eb0e76140c1f884b31b560324057944b0c4627dc26f8e288d4300a427888eb0d422a3427c84df0a1e20fc3d5874914dd1a860e9802909e21cec28482430a060fc42598dab016e032406280af004a4b1c026838909561a8427c925a8d4329d452d80f5089640ca30cca8b1c522a4a2f2ca8911ca29ba2dcc6430d01164e27c8a908a0f0fc44d286430a0e4dd463880c908721b7c46881e30cf113cea5186e718fa1ffc31c8e47027a170439444c993ce20ec52c44c189ba136453940b38162228c1f88f552b0e51a401283ad016512ce281873b09e2226c49944758a0655a2224c449049209044f84449948a090c4f242e9adfa0ba200fc9f90892413c29c8a0f09f2007c1118a0d1052280a224d04f1416007c23a8449141911d626f84f111c6283c27c850f107e1eac50189610e92027466b89de889355e450144458d323e5c76942b983920ae4b454443893e2e6a213c6b512b1104608786d308e90ffe08786d30f0e20f21f9c5092915055e1d68442828713e426f850f107e4964a8487370656055c3a381430fe106fe058861b2d4e06fa1b9c4df12cd088e278947c835f02c430d8969037d05e60bc82230aee06ba1b8c2f928d50db6b758f14864301e408b42f3823e40da14cc9ef12f2287207cc08f0116009204cc099164203e2110c2211066577a08ec0ad1bf903e608e8099066e1cec09d80f903aa2d241a4894a81f3026409d8321023a0db407c93a5197a231c3af82d7110a07fc08c966120f63d148398abd05e503e608e832102760a6404c836d298603e430c85e517fd0a6604c836d29860cdc3cd834b0f1a0ffc14c941d0eca38b4252892913a90db619b815d05aa0d94b8194df06061abc93b836d1ae503e65188a07150e2a0c4ea80f915010db606b94af2a3d0d0e2c9813c86430474182c86d02750bce60f8b73048e2b6214cc4c1099223f4182411d813204ec08e836d0421047604c813b023a5a0c108861907e5047609d811d12fa287404c8bff068658dc503955901320bcc190873716ea135c30c833706e2096c14c4371864612e425d8bcd2e3a041c6cb8da085e70bcc625434396ea12e419b86191c022ffc279879b0696109a08ec13b023a25f41a18a1d01322ffc30c83371c021a84b01830906e60dc4541437381320d1c19b83650d422dd426b84c109762ffc30c83730803041c11b43739c5e1a0c163856305510dc6079869501fe1294a05900520821b3c5748883184e0c8c3d68c870fc6069c13b4343950e047604c813b023a0842175c0cb10a608e214cc0f30646597c099814f0f52582c101422b8a060e8c24c84cb08ba2564a3840f9a70e091c42040f78162339a04cc0f7013203e40efc335256d02664f780f901ee077c09d82eb0131088627d844883bf29b407b80f902760c9c43681df06420cd449587a90f060dc4b8e8c8700fe11140ef83430fa61cdc50381d30fd60a6407b813b140e074c08381df068603e443683210e6e0dcc05b80c904560884318823f0d0227542e885b905aa12ac96091bc86e703dc53080f9066a39e406c8a5309561b94b6f83791c8244d21b8c0f9027621b451843218eae2f4408c9661094a1c0c85541df81f203dc0ef88f7150d077e07c813b10da598419381de85eb191c1b841f3864e07ca179ca0117b10966ac882f7029107d66d580ae829343c421181490ecd03e64f78a1d01ee03e409d825905ea07d4b7e80f304b60c841988a8705e624ac3d687e304e2281c0a8963f13a907d607f83312cb61474b3b95ed02320dcc19381f486e703cc4bc8fd685eb096407b813b2dfa287449587ad0fc633bc53686a315050bce12d832106861cdc0e982f50f0624aa12cc0f9146107d65d58c6f176503e607b813b13de287412c815106425bf4b3a80f312561ebc3d687d10fc609c413b82f30d2a377c2f881f5014a308407c8c1484b30cc435089d481ef03dc54041dd8592097cb4e85d7298216344644121970a2f640bb8aee81f31a8c07c961b252e557207bc9ef027609641a480f7192a03dc12c88ad150e04ec541812103ba28c41a186d1019629b419387492e3a1ea4b30925728263d520eec13b115a2a1c12c80f715060484278825f059226a44ea95fd049a169435b915b29823eac4644121864e29842ff8d7109d2029406587a90f5e495c3e8881d024228c4368834319f21d6c3ae8a770c6212cc2008411088e294a090c02706621cec4e3825f05923eec0e881dd135903de09d825906920cc450e812106e629b44ea967701fe03dc7f64121943a2a0c0908a31196e29b2090ca1d02760964198812109e21f544ea954928fd1f5609d8259143a) (q (ReplayFast.packedGroup 6 0x3a4c6ab466f95261e3c53a46559ae636a2258d04f0962195403944b18962319403944b1805212c4337851d1446286cb8b8a188cdf288c5109579143112c6337851d096259544b58a6a8cdf12c4b2a84dd2b3a1ecc44c8800896325ac258851d14f912c6ace87b31132137c258880086f70b4c1bd465b8b9a4cca324c0d50175164e1258d1502a20bc42c9463581961c62311c2f92dc518862f281be8a9315244dd4173ab660ae448c81730c33002c96042f58c8e0bd406596d284b30964399417d8cca05f2303c0b10c460cdc94144f792d613dc30c860712d603dc511461981ee183e4148a188c0f01ccb7e904e86832b3c5b183411781179670e81ae8b634c24ad045a58a0e23a2222c19908891036270840c83bb0cb40ee4593864e1e2a18cc4e3106d09ce18c827280fb031c03e457189ca538a289c1af0d85028e05680a288eb032423a450d803e2d42014c26d0051141e05488a2855b137c46c42a9855a0aa227ac4b91b89130627189b8896b181c3b140218e7e0082259c391220512c61888a8e894b12947b081e91ea512968838901230d11e619e8a0c88d729143228a3a88934ad458143ffaafa141a1fac0c112ee4f92194c24f13ed09f6224827c8623586c3d5883f1b622eea115c33b146d07be27a818d87e255120bdd3f90b2e51a2092cefd2c22439207bc0730a1209b401480f702760ccc0ea8349169202c4b7a8dbe81ef03dc0394111831a367a07bd04f02f609b40148803024a097c44582c9022203dc548411189ba0cb4b7884f902210496092826d00520d2440192e307fe55e42c9882882f70494b7e812504da00a41a4817b25c62a4a0bdc4df09f205ec28741258a1204ec136802910060494039413389be08aa092c26d0052142425a8509027609b40148655024a1424252826d00525a2419681330652032cab1865303de11e491d931d12ae0c442b2842301ae08620f7d6db09be143c41f925903dd0ca6136802909e21d4419486af0e21049613680290caa04921f9d1832206069c78f412584da00a4099850907ea12ac1f985dd247611ac29584df024a11e60d181ad2296506c794446b84da00a409984df08f20496092866d08d511e60d481ad221e52fc79443f584da104401441db83b6030c1fa80ab013511ae57a8ac115e111a62fe8c6c888702bc0034411819634a21ffc4df08f229d2194c52b0a5a22aa0f7c9db03de270a0c4cde10b6222d46f0407d8112062403e431387920efc90443119c4a34e406c429f8e420a4210cc219231509ee13d8e1f17ad09ee8c98e311dd909ae0209006846b5254711967f232508ae287883f0f5604c20b0c08d02c1089611c82350b160c42111d69d126d08662868f2883e316fc2e5813c828724e48a341258a2620fc3d584df024904ce1968ac6824b049407a8abf15c50496099832715462a5caca8aa6814707541998de68053413c4368073209e007c01480a304460b5c10c81f1028604941968c95060653a2092c4dd2df220fc92c84710232142472689e314725b9cb7b86950d8a04920f8ca3703e22a4a0a1c14309821864714971714e9086629c80a2828728cc0f88a8c814701cc19681432dfa1304b7c883f0432028c12f82c91a122a4c4c58a8e843353e40a1c32d0286028c12f82c904321374b2096f88433050c03984df2df2186410c883d107e495c3d5882b286e29d43a494e318e627da10cca891c522a42051c0a314ea07c451640a389ee224422d883d24ae20c40518a91082228e20a1c32d02861374b7c883f0cb611c428484a502325c5c516810f215907be18983290bc9050e2388509094a01cc1968143059231942608a8b151e29ccb7c883f105607bc09a81dd2a4e276a0f7c4c12df205ee41f87ab14e61d244fa414380e613dc63284c1151e29cc51b96f908b60ffa092c72b0e5a173425140f18ba6073a050c3bf277500a6014904f014253e4b6d82e901e229f2088cd09263103c64148a6a8143007c827802900e629e40508a7d01e227b4058832d14f215c426f811105ae359c44f88c30a7229fa088ca7913a6091c7148a7f069604441648a2f02ee5074891411193a629e453d85a5048e0cb48ad890903ba53047398a2e81e30cb40508a7d06561cd40e98243107617f44468895112e1f443c181ef2972053c07580f105ae358a078d05905160a7c51740a189e2137c71488e314fd00a601483fd022100a6827801f014203c401482230a3a0b5c22181250052528c0a186310982265a0a1c67f0d0216d40f141258052528c5498a5b024a1eb43d18a7501ea2ef44ee85cf2a86363c0f141259a0229d2078c51d0052088c07884c1024a13e4714882914dd04960148a8d14ea340407a88290f5a1ecc258882d113211a41898c6906ee27dc2f890d481e3130430c40a1a09e007c01480a12dfa53e40788a91151e03de27c882914e103c605094f901e25bc41a284f909be1964b7b89972b2a143c36686c70c6a20fc3d5925902860ca4b7388e50d2a313c51640f180525bf426f8a932b2a21b451b40a181ee132407b822509be12cc01483f1024a08644f98a710162340449f85710f52112c07889d90fa6295c0bd8a35048e05dc694863101410866281957913d602c410c844b149e32cc324860f0a5e22bc34a925f11261dfc2b8955f13a10866abc834b065a144c41f827b1ace) (ReplayFast.packedGroup 6 0x45a07bc4ed07e203da300c60112da2a9456f496d8bfa17ec54d460194c62a843008af292d71a8c36081450d4123e61a688f892d33a5c5ed49678b0650d225fd089235e46a47b590e51dfa019425f496381e6287a444c38d2ce6321242bc8491112215c784433b97862f74601833b09b9252e0e581cf0562313249fc93f129648a41db91f292970ef41dc91e2927f48148eb83c3242124e68cf91ab07763bca464d1b3210646b48d1912921be0edc46480ee926703d4381492b8806409200ec01d22450df618d837d06b1182e30e860a8ceb0ccc10286750401242627f849d09bd23f647e89058672340c7494901867a137247ecccf13a123ae41485dc91d342c4798811f208d06968db81a52392199c8e241a5a36e069433091c2834b19748db419d834a44ec0ce90f8834b06ac0d290c091cb0ef479048e386ea266a46cd1032d8e59e476c48c99bb21ed23acc3330eb1231e46d938e874f0ebc1d384a6918712041e78ca09153427c84c83b721211e6e7558eaf07863aca322d1a5236a10147b445afa8ba554a1fdc5af14bd0a2e14588a905c508266148319186d075e0929459135d02a619b860d0411026e0eb80a901360fec6e0434f863a360a18cc64514de326c683951d01ea213454688a10f5a0d3c50f882d10260c6454546458132191418e879b117f537434e8893105a15c209ac3330269229e367833f114d22d62778cda915f1274a5184db0dce1cbc396856312b122b60a98dfe8d1f465c34791929157091c12186c09147396c3fb489b82ca375244ad6731b5d224629595d8911b13b47d4488ba10a406408f8ef8909301fc424888891070f344f485fd14cd21be5578a62909b043c51947d98fb23472421c25b0d4a3912138c25b01e609c2420c291013a57ba41fc5651d0120f619983151762264c05686fc906f17ec3534833a95a4e2a418cdb91bb6199433692449053175c98e94b68dfb0be49f844578162108ca37962282430f1422b4111869a1bf4088400f801e048204cc00f0131207600789849003003c65f47dd801e1f7222bc00f08ad1ffe00795ec8fe7003cb304211801e08423f8c00f167d1f560078b428fa3003c62947cd801e281a3d7c00f1705113e007844e8f37003c6234455801e11523c7c00f18291e360078a6c8f17003c5e64787801e2f923bcc00f18651dae0078a768ebf003c529475d801e29823adc00f14611d1e0078a1c8e83003c521473f801e2a0a38cc00f15011c460078ba28e07003c5d546f7801e2e42378c00f13dd1bae0078b328dbf003c59c46cd801e2d02363c00f156d1b060078a9e8d6f003c4ea46a3801e2bb2350c00f15b1114e0078452889b003c226466f801e2e02322c00f185d18d60078c448c1f003c5424607801e2a1a2ddc5bb035206ac63345bb98fe069c6e1457da04640d41dc902c8a1f03fc4c884a683db0cfc10e413783da04da284c773009a357a27cc6f725d513de2b0926889bf13bc28d44b18e7e1d0409e446b8b9a171c2dd85d309421ba42358191281a1b0425d834b171613dc26f84b109f20464513817720d2043c52044f98962137c2e985c70b9a1284a0684bb09ee25ec37485bb08d6064412285c70d820ce426b8509146e0c7c1aa87f724b213e2284c2451ce513e6aa5961f279112c62e386c1069612844bd85cd0ba6276c4e584b113ad137e2e985c70b9a1284a0684bb09ee11ac37489c5171604642dd85d30322137c4fd44f78d820c046a887230efa1a4c4ac44df9716137c65380d509e2043c50244f1a0d241cc0d08eb889bf171c2be91be89bb0c74ad344b18b8e11ac374895d0ba612c45ad8ccf15a912c62e3846b0dd2174c2fd8b6511321e142d48aa906760012235c46b09611366277890489630d44876446b909a55d2225c56710dd10b617b8fa086e701bc1d9436d92c6079c0f48f4c868b10b4a2e43118ace070c2ec4283805e154414142e98ef2209a156c00f14ee2a1ca038a06853317fc51e41f786da07dc90c83c523cd07de1e496b682fb003c14c413382662b9434f8ab482671a743518aba81ef13fc26a4073867e53fa014c5fd0bf62c5200fc68908c5003e07b801f00e6003c31a802903ee13e40998829001e13dc5d44133803e01cc007904f2dfa13dc01486351769003e01481f709f2003c3078a22801f00a450f817d055a01cc014801f0a12032c20885030266286407f8a150d7a003c07a844b272e40ca156c029003e01cc30389e1064e286c448883f0f563bac50c41f7805207da0bec02903ee13e4174832b143e284c156817d12d90ba601481f709f201cc00f8a1f1426288c19f860713c2093c1b941f7896228920f7c6950ae100a645f802900e6007c30384df096256743d587f7107e143c0fb8a7513ee07bc18880cb082204cc54687cd1522003c23541f789625b6a0abc3f127b904ce3298156805312c4337401f896200a400f8a0f09f256743d5883f195e280a014c2e909f200a4099860f09ba13e40fb961c82670ba427c802900e6137c1a28a23143203d471481331986287a1a2c34509f256746ab87a90f56495c41f88c3195e29bc51f96fd14e50ba601484b1144a19bc2588a7500e613c439d83f1005212c451284d912d65674350831114fe1eac1748a9108ea140c6d5883f151a003c32296750dd6296c08a8da48d4300a42588a251496))) (q (ReplayFast.packedGroup 6 0x27fa141ca4d063a13e419e812f04920d6c3fb87ab0ebe32b47758c0484b304bc1a8837b16e209241ae87f70f560a0a0dfc317094d04be149812f037e0dec3af86e924c2137452741bf85260dec1a881be825f0a4c1bd8351025e06fe5b88901180d04be0df82930ebe0df44bd84a728ae0c741aa87f70f560bec2f788f7071e25c46b8812f062a027495b861704b10bee1a9833a837f06fc9398a5705260df417d84dd18090bee149837b0ebe13041ad8b2316ce1fdc6798cad17f506fe52b829306f60d4417d81bf16e23044603833d098106fe0df8383091630120dfc31d06f606fc2458bfb159230145b3878906ad122e26e837d867a13e217dca5705260dec5b58c0b067a1304601429386f6122c1498a5705f62dac605833d0482091418f8b2706fa2b3217dc2fb09f30dec4ff438386f61d7c1c184c324c10bee17d833d07062962261c5010fc90dae1b58626870700142f889be85f7295c1bd835116e2304419e8241048a0c7c5968ad30ca20e0c5cf429386a2296c3af829309160dec374831d14520bec5b78b67126a31bc5a584c316d10bee3af86e914520a4c18e870b0482233c17d8b23126a31bc5838b250987127427942938916302c18f8c030ebe0d4460686e914520dec5b58c6f18121274149448b94aa0dec1c7824113fd0e3e3af94ed13cd0df61be838386c605746bc8a2886fb302c3288b9c86f70d4495a8a5a86c70b2c48a4351867e333c5274331a48248ec3869242862f33a430543159732586c5fd42fb964e2ca403b8b2a85075474603426789765c120cbc38d2ce6065a0d4c79b0352408c1e4902683530f1c1e2903480ef1d0c4a784ef281a06a403b87270d0101de3a1894f09de06a403b87510e421a020c8d54101fd01de0d486810e8601dc4a7954101fe0cc417d82f70942242408c94ed035217042da85cf20d61c84399838d1c42064414196df04ce21f436d426787f641cc8298fdd04ce41a2141c743129e1c6c17c87210b6a3e6c29286930986132c0d4890911a210e2133c19b085101de14186110c0a14ec04c84ef056e0c542da87210e4e14943a8826705ee0afc160807712d90c560d4868085430a842be42b799be0262151cc5d05860afc03c80e5022d0a0e33f81a983520262138c0f3126506a6277940d035219dc3908f9a8353128448494ed05461ccc0348271050606a425094ed2a8229344e68a151476164c4f34283a8f201bcb6f8a9c835309c425082a30e663e6cb3989090a62231c13884a105461ccc7cd96730a625504a76955111ea184407f8069121219640d482f50e0221f406a897727ca1b8c16e41a9850621dc45c871f127e15f42148d41035211cc8ff42718c8e09c2150c2a1205e0edc81342a1877a0ada141c69f062909c61518f9b0c2218141bd84a10e6659ccaa080ff121253b413882a10a6225c452882832962165c96096df01b10a0e298819903960ae4b45871f02360c5c7ed8fe31fbe3f9c1418fd8862f3ab47518ea510c23ad2150cd2f28f2072c005968a84e30a8c7cd86110c0a0dec2778751062e1ccc2f8954100d22424a76863100fe148415c89b504e20a846438bbe8543321c5e48b1313822d72138c2710542321c5d08b0b13822d32150cb8f18de2e32138c25b190e09c45f682a117c509c664380f302521e843d187ab0fc21fe4097828104e20d740f28b2e862b427c84683b9212d0ade1e1902085471aac3588700853b3e6c04c42938526092452a429392f635b4374833d09ba0d4c19d8c0509ce2fea116c4fb114d065e3588f9a813f065c48392e52cb2027a0bdc66d248d05d619f837c813f05ec15780772582065c48392e5013e0c4c0fb9385090e4dfc6828175071e4f7c55941758706395a04fc10702ea0abc04f807702f64f3411692c1270a06cc95f92bd05262f1c14e82d905b62e7c48d8bde853b0a7416a8bdf1936301a14ecc0f178e2e7c12d8275180d0a4e3af829d14520a4c50a8a57196e293a149c2d51476295c368959f062e0c7c18d829314b2279c3578654853b335416c8a2905460adc14e42a384b62852116c2af00ee241c0ba8107045a1b14245875f14520a8c15bc7e70f56146c2778a591a02293a0bdc9070b3a166c0bd422d822a039c24784fd0ebd065e157807703725744a2689070f8e4fca04fc907055e01dc282819709f2265404f41978a0a01dc0cb80e70229027e04f82af00ee241c2828351045a4dfc08a80e7056e52c43b442b78e7a0d4482f812b003604ec39e80d901ee02d2116c505055e0d2c16a887f09f2527a04fc90711ba1414157834b10fe1cf403b83632ae61d9c116864b056e250418a937f013d237648382af05be141403b811501ce50840cb48a9a2c646e433691c6907b25bc41e489d86562cd2449c1c50bb90c4eb3d831311ca3c32352c1cf2a4a071a099c1330d4a2bda366d02b20760f0c823469f91520f0c1de908a835f04e40d7446f8a5e2a520d7c97908de06bc4368746835f25e446e894f10da0c9436681af0e7e05f434f927f11261f8cb3146cd8eba25e41a4889d0de205144a746358d9a17f431a48dd859e0d241b282fb11b9253e04c860e928b253c4a281a1129119768c6865d231d00762778098802f0074768819b002d25e643682108d4b1d0c0998ae30d4a2ae21b6c36d2bc925de8ad91550fba3ed24b6cd9b2b42) (q (ReplayFast.packedGroup 6 0x14f423082691cfa12d407f80e9020e0cdc00e87510d2a026409c81ff147e064461d88bd16f5064656d819083ff139464d82371425030604c80d501920e3c27f94ed03fe0302104c0d50b4a0084b7a838f013213fc00e83370e7610d4217827d09aa37fc2c584611b4507feaa0890909be128407f89630351030604c80d50b4a0084b7a838f09fe04e428394ed003a0cdc39d851b254e1d4430681ff03161d3c1a2812f018209f473e8261050e1634ab58d6906f603d461b418b96420264a768a6302720cdc2748209046e287c14282010606204c13b80f5045e062a13bcbe7185230e46838c3684130264a768a45013253b453c8a89109a341c0a68a8c83ff026459094ed14c600841c786ba8397026409c8b2129da072c3d5818b01ea07ee1048be6839753b43fb8a450323241498b418b94c60a04522407d909603ea029c40724cd008600e8337254e008430f860d071e026427f801d066e1d4406b80d301fe4c1c73e86af09f206443a683ad125e0e0a010c1ff00a607ec1c780d701a6008403e41318b162b5a066c2a7025d008600a8099066e00743a884ff0a36008406695410e421c9424e84a104fa073c0d48d2f1da610a2066c61f013204e419b9591019a129c20995f6819b098429b89910e9a5c8c145402181320cdc00e875109fe146c2f880270c3e1834a768d731cfa1364344868b004203a4066849b0a4a120c13e40cd8d121a2c07485f1004e0264a7683370e76129c08c8413029a062c15a82ab274e072c7698429081a3e3c80b900f1ffe3004809407d803a026406980d7066e1d4427f851b0c3e141ca7681530262033426c807c819b0ec421c843c80fb183419b801d0ea2033404c84ff0a36187c09c94ed074e564421e827d0bae01f49b6814d05be046446f407d998a046403e40cd813213fc00e851b2a8239f425383a709a5030609784a70a1e0d1416f831280a70de404e838f013213fc00e83370182054c28d875101ae014c26c8721076209f2029c0990a0e0e3c30f85a509fe007428d83370ea218340298e7d0d5e0e9c066843d04fa2564709413189160ebc292827c80a70264a768a1f066e00743a8869509fe146c0298b2114c6187c2f881e109d203cc1918d890f5a1e8c3f183a72b2210ec13e8d690bae0fb40cc812904ee338409840c186f20e3c06041a9825e06a49358d6888031d3421e938317d103062f8802703f607fc30f860d013213fca76801d066e146c3a880d701a6100409780c10a4a09f40d483ad1cfa258a292cdc92b59030600a809929da030493595ad0a43162c21e40c1825e005404c94ed04fa06a4a3c80c10a4209844b14521813253b419b80e9116e0464155905912c5100604c84ff003a146c19b8751164253b4531860d0e9e3464274841304fa0e946b98e7d0d121a2c50f840101d1104e30f860d013253b41ea882927ca10f40f8868b01d204640a6818b1c250de6306838f013200741bc80d701a6104c07f8e7d09f30e94269d4b70873162c13e441389fe064628d8191094d0de607581fb071e026427f8507003a1cec07f80fd275e20f46d5833907da026459094ed14c6027409c843908260de406b874f025d10e64698be68827026459094ed14c617c404e8130871f2c841c7861f072904c6274841302611036894912d0cc644621c7c33701322c84a488754817b026427f8b21001a002c056811726fe02f40a6818b112a013c021849b040a0a4c9fc8e13087102f604c8507001a002c1f4838f027253b400e870b066e4dfc0a6818b017a1d4430f86bf2b224e9c2ea843d01aa09f21f4c48b022d0e3e04c8337015a05941008303023a187c37e94ed020e1c2c09783e900fe09ac34a81270f4e221c99c809929da0cdc056816504020c0c005800d0272045c4098107081a0e3a1f4c12f0a620fa42ea448b81f21d3a206c099066e02b40b282010606002c00688fb09a604e4a7681070e160fa403f81270f4629143fc854687d304bc298937f0bba164416592da87cf007419a8b211112026409c850709fa0dec1c1cbeb0932117c2d2437b91f635cc097809929da55041bd8b9510ae041c0978335271e51dc9e981c5127e33a41c1838f97ea326c61c43838da228ca1bec37d151229942238e6886fb2e1c5bd840d16ed0dee0ae81650bba4e3c13e435d8ad64c9a000c44d1002208400087c286af58843d7435581e603d45854351a0223e3c3ee9016828b29cc0a289ea831b13fc0c6433b8c5e10a4099901c862b184c18a81e2862f3bc483e811f20210c56258967083d324740f48f5103ce3dd20f4c1e503d243ea189c9392b1e3bbc1df919c85f70b3442c8290810b0214097429387d20c4c09742838c8a3d942018f6684fb0f9c298812e84e70de4097425991464b6209bc7cf0f5604da0dfd2a901fd04be0df812f147506fe09c875e825f09cc1bd8353025e3a544b4412f837e0a0c590812f0cb20dec1a989ff149e09f450a833d0f6106fe12c82830ebe25ecaa08335116a1abc0df875284e704bc1398c2313cd09ce141833707fa1d7c12c8d030606342ca898695029a28a4274812f05261fdc3d587e12d5e0274100814f04e60bec12486fb22d90bee141875f066e544c097865906f62d2caa0815d050a295c2ee941715590a4e14182590ebe05344598a28850704bc1bd8a590506328c44c87850b52) (ReplayFast.packedGroup 6 0x11c0d9807b12be02bc20e816901c610c49ef40e381c6039c054416982d205864188ddb02de1972062c0030ae6013c4af8d05008e51bc0d9888502c206441e7849700f610cc062802501c602a20c8c4ed083210d433e81a50e3105864428003009e3414a3783cf008e06cc4af819101ce10d40b080f7083219f438c883122b10646027807b1d09062e243848912a505be6ed86610cce46520b4c67d1ade1c620b0c0e70865057e28c8344829b09f421a8680824f0d141d940c1ad42440a046c0670eed02260468089004900560068015012502a64b2908080a316742c8827c80973bec843811f203500860fb83eb025d007e00e8099066e13fc010804b02be023428d801f09b2317c2de81ce803f030439d801d00420034056800b000e02f4025808d01b2026427f815f040a146c00f8695066e187c0548b21027253b4093805106ee291c53880f508da2d1c41740c18e760074010800d015a002c00380bd0096023406c809909fe057c102851b003e187c0548b2129da0cdc3858127093601441ed81cf0316026419b8021015a012c0af82010606340c6c994ed015213fc00e8205017a146c590808d0c3e1c2c093873b001a002c00380d9003e01441ed894b009a126c46d81390182053452586cf1481053679c904d023e42e2028c05104fa03fc2df816e824f222435293e900a1030639d801d00420034056800b000e02f4025808d01b2026427f815f0a36007c19b82010606340c6c980a916422414060849b025e222442b40c18e16023446d84a70182049c0b785bf2e460584143948911d219b4387412781fe52241248b4f1a0e2d52060c8db04da5bec07f87f700a2522441583770492312450140bd866e02ee00e8750803f10cc1a2801e8097026405e80ff00960a1c45a404b8132008405680bd29da04e405d870b009603fc026803f01521bf4005800d0a0e243c0a683a507d246e40eb84be817b026401094ed027202ec385804b017a010c06082e5024d05564b18e6104a210a2093d01f21ca458c77e81a70851030601080ad017a010c06c809929da04e459080bb0e16012c19b8201024e002c003800d09fe007439d964911121abc28d83db0936236c0e58463291223a426a866d0cc610bc91840bd81320cdc01080ad29da04e405d870b009608041818d03040a187c05486fd024e002c00384ff003a0144047814d05ca0b8c135816f0a36035425383f505520eb471780bd1b3d012e28381650082012c0b4804f05ca03040aa80f9825e17740fb40c18016003446f8efd07d2236c2418849025d02ee19b8021024e2c8404c80ad09fe007405d80f902ca013c53884df18be030435d84ae81f30cdc0108127017603e4538415587d64cec2eb414d825e17748dc91a90786471a07cc337004203e4093c0ad01464a0c0ea9627156503e619b8021015a080418186fd0132002c27f801d2a82545448484df18be030439088db0bea1a6421440bb81320cdc27f8139003a03d405d80c1148d03a6223812e8183550426f8c5f2d2d008604c802119bd02ee4828cce8043008406080d90322024428380f9013204e4a76801d066e128424d83d7254e1d449f2843d0c1a24bc05d8d731cfa1a2c07f910d05ca03a4100811903aa0534a6b945281770cdc00e8099004203043a88695032203641eb843d27ca0f8424d84a10122141c07c808b00fe04e4ac88597178a05549f792f101d202ec08381270f4220ac46689d30ae227420aac337003a026401080c10ea20644250959104da03641eb843d0b2e15d427f843b07da24bc31892a70be20f8424d8091164201fc1c781e1041203ac144930704021a6405d81d1027e232409485530f3e055439c87b50ede274c0f886c92399082604c94ed0272008406080d90322128424d83e107ae10f4327820904ee03d41a890128413008406080d90322026425083d7164204e41c7809107c210f4329822f282e07c635d8a648323008406080d9013213fca76801d066e06446ff851b0ea21494ad694630a41064604c84ff09be07c400e83370132008406092a70c3e04bc06c96f5071e141c59094ed0e76129cac2826101fe082407f819084c3098401096f5003a1cec060809903e2129cac284cb07da0cdc3a88695254e187c30685f1025e2c8406c807f09fe53b473e86af075a1d34429892f054a126408381270f421e9c40d888726720df2130c0212dea007439d80c1013207c4253958509960cdc953861f0c1a1d4409780d9071e13fc28394ed04c239f435783ad0e9a24bc24c83e7260e30dc07a82a084c304bc07f896305420826037842b080200920f8c099004203040978b2101b20e3ca7684d92a8215d407f819100de1674049819903e2258c36641f183e2111c25786cc83e33dfc7e591472562460a0c8c2a1095e258c223843681830084b7a838f013213fc590801d066e1cec06485a501aa03040c895412a2a242426f84a118be03fc390812f035209f42578433088e039c69b419181aa169401096f5071e007419b873b032209f4219845f08c207c41d28d73254d07c609784a703ed064606a838f013206442c781f10e9e07fa0f8c337003a026415b87510322164429a853701aa032c09c84a703e20824117c8fd1395082600b89731c6907fe42b812e832300846ff85a10182082404c85a5019613fc00e83371b46))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c3e686b7010a50a20bcc1790d0205e431886ad051e1cac07586c510c652e43d492570c0e1d8427d876a82f31c8438d85b5051e57e42a2953904c5052629184a11aaa4c0c2f383430a2905160428c8681db126c489407381da27ac0398a19026e29bc3c6813901fe28fc079824f201903b60398a190f1a007c53984eb01da04e451f81450dd20da45164145803e29cc0398a192c4229c2076ca7503be1e32039c78d03a604dc0a28a7301da29bc0398a75124227ac0ae95290fbe23b450141458f1a04e451f83350f1a05245018bb9028905260a2801f13d604dc537824f0636064453883350f1a072c59b8695145a33643fc877f12f608c438986d304c2126c06240ed826e29bc3c689d101da27ac12681790a02052419a8bb9166e280c4798a2c829304dc53780ed13d629cc0a48921147d05e63c681d3028b29d4039c13700e503b609b878d003e03b45019529027229d41248a3e81db1e3400f8a7306561cd4275833313a209b409b8a6f1196091c0a48a3f03da0cf453a888f24f233ec3fa87f70ff617c42fd85f90be61f4c3d587c914ba02c422b962304b252e4103895d029e0b8c07681d114e205e414b87eb0d2e1d1209bc78d026e29d40a289eb03bf07b40e94145826e29d43c68139147e05141ad8a5c829304e43c641378f1a05244f5813703a704e451f41498f1a350c5018139147e05244e8824503be074c8b141df8f1a04e451f8d43140605244e88245067a53b453984eb17fa28620e9c78d027228fc6a18a0302922744122850103a61ba40148d85145a266c5358177021e419a0e9c78d29da29cc09c8a3f1a86280c19e814909d60dac17141498f1a04dc4f594ed14e613ac18e8353098628b40e98149145a286416f802914d6043c11b41d38f1a130c51694ed14e613ac6a181d31432588412d8a712cbe18fc2e7814f2b65074e3c684c3145a53b4539831d029305746bc4145826e2c7c53a41378f1a350c501833d04820e7409b85ef114a297439981df256e185cac88a1905ee0d3c04e8148826f0e743c68d431406090419e81e114e613ac0a28a5d1a4233ec3fb85f10f565834b6e81eb026e591ca3790d6826f29c469087f70f5652e407680eb067a09042758cfb2dba07ac3fd87c90636074c39a88050fd61f4c2fb92790d2e15544d18a1906a6078446589d1026e05e41718835052e09721cec78d1a86280c03b8a7319e60ffc52e435b8f1a13fc276818d14060e944f5824106b64adc399954705fa034c407407383da27ac19f878d14de092412787ef0e7613bc61187f50ff6297492b878100e629c40c88a1901fe1f6a039c3f10f1a13fc537875700e629ac23a8dab015e35ac2f8839f04c219c41ce863314050e7e2088cb31a52126c70980d52cb107b600f8a73067e0e7c1ad8a731cce226463485f103da02749b990ef13a20914501435b94e60d6c4f5814514ba0cfc3c68d772b8d0d6e124878d06b60e9627680b10c36512a1adca7309d60cfc52e88d519f6101c205889d110a459a124ca6f14e613ac19f951713d6092450181d506b609444e883a5136e29721d2c0b124ee0e7e6718a1886b70c7c19f878d073e0d6a124c33f0f1a09242d4839f89ce35dc52e439d819635bc6b586312c890e6e2ca96cc826f33ec1ad92790be21fdc34a8841026d0e3e5a986f086871a1c1a143838606589c21643818666081a1bec2450981021e1da808686f70ed42d64379876a113a1a8c3b508a90d061da838086470ed41cf4313876a0e7215ac3b507350aae1da844c825f0f2c0974083810604ba154c5a7025d0a9e1e3812e85430f14097428b878604ba040c081025d0a261e0812e850f0efc0974285877a04ba140c3bb025d09de1dc812e84d70edc0974269879204ba130c5a3025d090e191960e80030ef4000423d8e4620ca090c02f024108beab988e281c70b6c071405f80be259a104c67709ed07de2c8844a83e32d7c1a041d7803a39f20e5c8b5013106ce4098098834b0074b614191aa820262078c4b10d19038e04880f0818b007c4f6824f1afe29aa038c8db26b900a607184db093a1ba406285050dce03fc0e5851b19fe13b49bf957d034a5244a98802914c6258c819892b207d00a607184db0396141424e851b09da55f40d295310dce33fc3748071022a006c0d9812f26fe524426b80c501fe064411e830305ee508428e8029040e075c06b84af0042111c39191b883af081c06b89ab004100a631580b5161a56040eb8249048629247308b17160a2c44014884283af075c12784b3088e2d820ebcaff15fa112445d8afa8397038c24e897a8367038c373849d08d61ca443886e9018a147467f937f05ba524404892988323038c24e86e9018a147431d81911b6a39848214191834a240c071823d093a55f46b68339018a064450f8d7d14c50696071823d0602136c24e86e9018a1474373872d0e52366c4ac85c905b90646071823d0dce127431d81071ada0ce406285050d2a146c13384d726ee49e40978191088e460a0c8cc1711ce2e9a0b7d46f04f905a68ab915d0cce456a062c0c501c7147409d40c58dce127406286e90a0a13d428d40c58dce1274279823d06020bdc26d94a301c60314235858b0bb21ad435940e385b222ba062c4270e51011e441886e8007013c2b983950006013c682946f018a15cc24b80d9079e) (q (ReplayFast.packedGroup 6 0x8de0e280830aca172c2e491671b7645e46de81a527ce0b3c0418565038a172c8bc8dbb22ce06942e481990ace435c2b191810a9615840dd911b27ce36f411b83451f6e45f41dd821f22fe08e419a815316ed0b3e1c584a6846f15942e5808322f217242b093e71f51077e08f90a4834b3b9c140916e82a7054c16a82cb0ac615840d281df010648bc20585fb149208ac2b18561034a234c52441538106158c2e481530132207491941538ace020c88181df0b9609cc0e285650ac2158c0a983cd06ae17ec2ff82cf01fe08da167cbaf003e2c2a11bc3f504de0a0475741538ac60b3c04181df0b9609cc0dd81c50ac217142e4852b084e102420585fb0bfe054c21a80d306bd054e06c813901fe0b7c4c88153088e08e410f8f9b16f9054e083811302a608dc58544478a5a14acb56848111f233c432b4427872e071478c8305023e03fc81b42cf859e0bfe2b1856105390b3e04185610b9614ac16781c505fe0f3690082811e310bfe93596cd020242841798f18859f17240ef82cf05be102420585fb14920f3436c84792db90b3e04185cb0b920b3c08c813909521fcc84e41df8b8a172c1398a6e810715942b085c50b96077c2238a630106100c17f81c5084d0bfe201842701ae014a041c5cb0aca020c17f81c5077d112606b816685ff172c2b2808305fe06f41df42ff83be17142238a630ace15942b082ff038d020e0ef85c5088e298c2b2856101060bfe06b82fe8107172c2b085650ace077c7848083033211248b691f721ea3f044c6821307d206ec89b44498b8a15842b281df088e298c22480d311ad11262e5899d03be17142238a630e3200dc2b2856101a657040af44478ac215942e281df111a1c62213c2a11e65077e2e585670aca15842b185c50b92111c0ef84232c4602742138c6d0bfa19ac31a86df0d3a12ac8c444278ac2077c2b2888c83bf172c07485c914ca112422385cb01d215840ef844b13d203a43a19197049e109a225c1df088e167c6ff41df8892111c3a185cb01d2159c2fe866b13d2109c0ef889c8893111c2e580e90ace15842b185c5027211243f8832f0406588438882d51365112635380eb01e61c4416a8290888f253c2e580e90aca15842b1888d1f36299a21dc3a10b123b6414091328873093c6bf4437812257fa217c4dd00e510b61698118883b09a420e442b80aa021a213cbe11491107681e811f2151106671c82691ca9104e6308d228823479478f82a7245510368fb840723c9100675982851d590fd6816826f24050fae1fa83eb05420a2c77b43f5a33e3bcc15391b287d73bbc13491a287d33bf48d482a123710f9e84f82a121210aa604282a91e2d0f2e58d8ac317ce0c9c0a243c9a1460a8484943c7917e01ca1e2c4a107c90a7e393829e8787032c6b743c18d2a072a1dfc3bf04d60a1c78443bf9e260a848ec435786ae480c78d828123c10ef614582a71e350a664f2829914890eee88195e700763bfa1abc35723aa0a1c782435785420d5a1dccbf3076f2fc45f388bf17dd0a0e53180538c8a014c14143b5962e2c6445f8b1c866303cc07a8bae856712bc365838d0a560acc19886e512c50cc60748f1f023e0a2485392212dda481a182d21b24025bb485042b3a5d212bc372896301d248aa11ecf81246e101c90c41759e2a14fc7914167a3de48841508f2881f303e41828519238103e600e830509da14640ba82cd0596059c07c806f29d6505406b922123de443c8c58f8520860a2c0f2840524764e6411e875881f3008407c858f0cb2176c2b08f29244247bc090923c82eb0c14a2b8519027213b400e84b909764ba41c6857312461dcc365969f0ade0a4c16682cb02ea1b5c951950682eb05d419882b3118105d656e8af715f22a8c0ba8ac485ff47dc2038f6e858345a48bc82a11dd1059e25c84bb02cd09c69bb82b319e9059e9a6848e829b0ccc0b340318b9e58cc17f82fd05f2351c03b834700621bbc281954305820afcb48872f0e561a044cc82a5270611ec31686bd12a603540a6425b8132183c19587f30cb21d6c04b807301ea3baca208f9d0d4e1eac39f86950be217ec2fe87f70eba1bc44d080b1193a43bc3a086b70f9a063c16b8e5e8487167c30140978e8e09c404c80972caa183a04bc7190ef21e2c38184eb0d4e096c12185f10bf617f40a7878f2c461b7a02bc945012e015a0bdc66b02f50ec62508ce4874b02440104151847e05421cfc2f727e905460a890d6873b19ac090436b8b02199412e433b81fe0cea1a1c5cd0a46355439786f313320d0a1a2c34513390da66a98cb51f510d6ea3793b70c32071a1abcf1104d63c6a1a9c7c503950d3e354863906e905be0e681cf1a5e05ba1a6c66f06ae143219ec26709fa254cb394335827e160c02f85e30f821efc34d8f4a84bb0974189431b90460de215ac06104820ad2046c589011909862c6868729565a3c382425da65a0d4212cc1af0275092607d829b0db909069968378846355e403941df9d2a54a4288410384be0cccb7a81d5014643bc1a68103040106c66a281b11aca4ab20e8ce350d6d05e616b88031a8e325418090c50272253c0bc8acb0d6e077c652842d2606035c0e841df865618240ef81ed828a01ca0efc5cd0e621cbc1a1868082f30cbc64a8139129e0b5c18090c50672119c0bc93030946074ea51854283a3) (ReplayFast.packedGroup 6 0x1ada089c4eb1c6a1adca8f83348203004c08081130692253c0e881c7029e05b4a8f821082db004c38c838f0f9905460098978822704040098365065a0842080c01306c204040cc80170ace4c743b2811312f2003a089c0130332159c2eb8537263a0264112928d01a601c46a284230faa267a007c7cd0332004c38c824722464664319800e820303cc16a86b681e7004c10840a581321a8c00987190bf617f435096230d8101c600980992bb500c6036931e802704eca7c844d0062004c33f86810be216d403880f3294605e416b832d192a078c180894f04461a54052948481e71134009852302020214079894f021b08a43a340f3889a004c3408259006201c4083810d29a2253c080867f0be21d6c3e6817702261d1c19284eb01e6210c039411384b21f34226817905ae08fc378410180621ada038c0310d6e04040388013089a1a042e0844d00621d6c6a3886d02da1bc40a88746820309643e6407184b21f3422680130d020964018829729a204643ff86b702ee41a4393906c8027096401886310226004c35b87cd0c0e1dac3ad817726a2577a009c44d0226096401883471a8e58cc168886d02e6004c0c288db00e21064378817d0e3604020bec031088a1ada080d15900620404079817d1fdd040612c803106be1432009c3472c660b440b986ed10da351c98f8193289e0aec009800b020203640548549016905ce17c8623102e0afa089c259006211340b983472c660b4437782f90c460afc089931e82e711340e9867702e621cc15c82d7054a1caa0b9c1d30bce113404c817302f20b5c64a862d198215b4724417383a600c40b99551051d05ce018844d129e1adc19581d310c619dc0b98729093e07b20b9c94f065613ac0e985f102e5074e22680310d0617042da81d305b60cbc6f28309060617b42678365199a04f4391869285b700c4835828e83a7113434185c103a50ae601885130c420a3e12c80310d6e1bc43a381510f99096601882590a15038e2d5885b1046114a018cc8b0276113407182d90062253c22a85cf15c20cb44018c9512321a044cc83010c621ab4395828f199a03aca5c87ab113e181c3ad95df0ed50a96356844c81c700c44a784550be211342e7813b05b60cac27580e30e5605ce34a874b112e1e0cb0e874681c711340b9844d129e13ac2e782db12aa4d5c0a78334806311542f88099084e00c420d844d05a611542e78d4705721a0447082a5086e56ea018c427089a0b4c22a85f10b9e02642978457068e351c0188983068a236cb4580e288af026420dc41b1491109e213832d0275109e22684550be20264b198a49084e1a9a22ad543089908fe11f9118889f0b544d885f10485113604c860f04621cfa1accdeb0e01033e18f833f06b257a43fb84ad019d08ee4d9823a862b0fc4281831488970fc46e8844720f2140c23a8dab0229111e3f987e888773ccc917828724290bd632d82f4884f03d43c3441b8d4e03cc37b41738b9e0b6c34086830c8e19040b94419a9fa58a4341424184820c4a204c885040a15ac93443f588b62eb21e6c4a511ae261a1e4c4a511ae27a21ddc5dd00b2177a1cfc41918f10e1627683df07c2146c06b84c52559090e16a824282c706f40b141478bde051a052c6f1014a1d721afc23f0d8d0d5e0ec853b28a50d16251893c866b1d6c6358746861f333c0394227844e0082182ca99153500ce1798435131e035c211820511ae47a47c184a5220e3f3437580950abe04e40198b2f162a0c740a242f3a43647a4135920a84df35240d185b2849347c4496922283eb106c0fa4083805a069c043406380c6020c907826b2445020e14582772401018e8f891d3050a477a02fd13722da3f048fc806310ea017a02cc059010646e211bc40b03d707ac4f441a5834a459a0efc03b070905661cf960882a7161c12440638cbe178c10a85830c6d016611b81bb038a020c2b385650ac2172c2e4819922060eec18781df02b215643da931300b209bc0cc85c90b96159404181c5037608dc2b39103061e018c0ef856306ae0eec2b081590ab21ed498980590f762024140902d02a6153202cceff2266473c02c93d10875077e1878063010607142b2938103be3bfc811811f2119077e187839700c6020c2b085cb0a5609bc0ef81fd85e60c120efc08303760c3c9c0826f00c6159c0e285650776440c11b85630b9617242a581990ab2079c3dd880902a60e14253848103fa11940ef41fd9ff63f8c0fe903884df0c3c03185670106071488182370ac2158c78c8f1b1d5e079c137846502a621ea187c1c50aca172c0b34129a3b63c5414091fc80c7018c2b380832206066411b81c50aca0eec2e5856102b215643da93130b9204a42534159879a477a094c4710376071404185650b9604a47858ed900ce10ea094c4710b96020c0e285650376020421d920680c7172c2e493e70aca15847d485c90b9604bc01b812900c504be23e93da8253159c0419103046e15942b082fd061e009c6fc820303ce054c4f440638ace020c0e285650776440c11b81bb0ac2172c2e48199068a0b3c21f821f07f204bc9c0812923be018c846412fa286451432f898c82534e0409490a11d7e05641e44129872e03ac2d08335025e2064094433580c63f1c916895b0b061f0495892cb1ef603bc022933480c7018c0f397412461))) (q (ReplayFast.packedGroup 6 0x4592199c33320690d0e75f8ebb05163b0219ecf2d077a3c1219ad16f04ee459a093c075024d03a64b180e9095d0cce816827720450cbe20289bc864b0c94171432d998218b42f496c8864b1dd416f432380de03540a783b30646007c314853d1bc50c8e31292691b590c6e06a81dc8613054421084c502b90c0e06a825e825304a41818f0104d63c32181c129050e0a848e842e1840a0f2216dc2db00e2132c34842db82f201c41dd8e36839f05e40ca86e4839b073400181ce85af46c48d082a11de90b5690f8f27054247b2164d17122f209ac8b442bf857e476c8e8828523cd0afe15f91fd04ee486215fc26b0516482215dd10304d643da007c385001d0ae6446800e855b4aac00742a5878a003a147c33d001d09fe1a1800e836306c40074279869e003a076c0ed001d05260a4800e831b0634007415f82be003a133c9a7001d097e7cc800e84b7099c00742599226003a123d33d001d090e67f800e81ef03dc0074197832e003a11fc909001d08a6339800e844b11ac007421189be003a103c4d9001d080e284800e8403355400741f992ba003a0fbcd5f001d07b63be800e83c709fc00741dda5c2003a0edcd43001d075647f800e83a732c400741d1a81a003a0e3ccdd001d06de4bd800e80d301a400741af9ade003a0cacce5001d063e6b6800e830b35ac00741819a76003a0bed353001d05e627e800e82ef127400741738936003a0b6c4ff001d05ae250800e82cb1404007415d8a36003a0acc519001d0546276800e829f114400f8ddc829b003c1ba85e70d51050e347817b10ce48aa09dc517001d04e600784ff10a621e42d8411381ae0082086c3c3001d040600784ed07e2032c6b7933d0b160f541b480712b5a127439383b328c634bc00595051566071c9db886b01624a4c44640df8272003a063c5810481030e06180c71e3a0a2c79740c7854e0a8491440c3a3e63c1c13491e2814b003c27f83b109da19dc7d493a91ad5026e80c809980a612ba033c3a307c5009e51e85fb1489008e2b088b080274b24007c94f020204ec43680c30046253c033800f18d24a1c089400f929e004c38c825b001e031c052809900ce009c63686a7013a03ac04d867506c209e4859409b8046253c05280670486063c06f4067818e004c38c85fb0eb9003e0618023014a04344a7800f1cb6227c0898067018e026c05283330026026412f8b95029a580444d411380260ab438c40678046555406f400f8186008c08686b7018e019c009871901320b2466487cd001e091c0c0868e821b026c052833300ce057468b82d527a6022206fc0130e321f3435b8e5f0eb5030e061886d023214149bf810d0696031c0528067002602643b38485091a0a4c06b9477271e037c1f18cd10ae619d2061c86d00261c6412d90a720f219b4061410d8a72031c05280670026026468b82d501ae374c48f9372818f029419980b1018e49dc181813b05aa0d92063c13b002621b401193f7014a019c38c825b0f9a1adc12382350312112c83c844701aa05946f6938e8187019c858409b8a0e0292011c0a50666004c04c802303b6030c04d402382762d2416a80a5002604ec38c81af04b60d240ea80670046031ca7a95d71d8641e485881ad0d6d008e052813b069206bc05181d5066625bc5e295d3004607e42a040a580261c6405280990de217f430740a5929e025e35380f500e5019e00980670226025a033c13b00ce02940dd810d129e180c227809d12e9043608680eb00261c644a786a70bfa1bc2086c067014a06dc0dd880c82031d1cb2a8072814b004c09d8979014a04ec03394d10692053a052c0670b22004c7cf81f702760294197820303aa53440ee8210814b004c03385910bae15942a58f9f00e207dc04c80a521ae465c8b687d500760ff41a0918301e70c6c40340a580ce164409d801303ee3e7c079949f0bae159438c8099115604040ee84c7014a1f5412d90b2814b0264211809d014a31b430740a580261c64052866b07e5040604c82e1035e0d32079c0130e32458c8e5866b237101c62ee80590ba9019e09d8071002605b40338101065e035c079820106060d92079c10100e21e4c0798303192903ce080898f00ce035448b832f01ae081c1b2834b1c2610f2038c0670202035c6ff80d500e2004c475407180e204040e181c500b2019c03f80130e3203cc06b894f04b6180c08640f386ae04ec197816a80e3040404881c500b2004c03840678202004c079806700b2071404880718baa162c09d80d502b212543e64067820203cc69c80130bba01c41ec83df00ce054486b4067822604040798173023211c400985dd07b201c469c87191156004c38c80670cd6050c0524067a29e485488b819b0b12019c6b093ad064505ce08080f3002617741ef8071022634e40b996ff002602643ea817720de41740cd896a82ef004c12d871882e7040407980130bba0f841ef83d900e2044c38c809902e61f5412d907682e737ec6db84910fe641d20a8d16d2246465c8c1819522ed044e0a8813a81e704ec0808113038a34e407981730d2a5c0a0b9c94f01e63e74075880c8227044c009813b22c605b616882d7012d044e00987190d6e0934378410182760404089814f80263254108411386c20d241a38e35129e044c3e680130e32053c1c741139c6a044c0a7c14f038e) (q (ReplayFast.packedGroup 6 0x1a0c1ed8109026e048406f82e522ad04de8a980df05c904267738ee30137100c2ab803926bd01568cb80ff013605cc0b580df00aa0424b2388db05ca222a02ac05501be412491791cb02aa258c098836f02f5015604d80551e66412408f90b280ab472c0b98119052e034c06f809b02d60b941578f33033241247e9914f0056015421582131a4d0426084809b02d6591c20c82e52e020cea084c109003e06041a39647232e4124098ce6112c6093c1aa4109803e060400e809b02d60b941a394cf20325c04214409b82d60f7404880d701be108c17280ff013503e63368d7481d310ec79980e9054248ba074ce8701d2042407c81850572012408a93b7246d045615c83f102a2517407741099cda381c2b288b081f347dc61880f901d20eb408496ed0ee64ba4822811f215d0426974923681f303a47818f2b0aca0e342b296b1030903a60748f3280371c3400d40e984d203a4084811518623a1c07c411584d20e5c7438477022a390c07b41158ee60e3429581fc821309a490d40fd88ee03da07cce4301df061407b8049280614bc29587fc81d309a48ef40438086524a06ec0dd050a0a2c81040dda05e09ac81340b788023aba059c3dd0075027e9249217050a48d203ac33522f501b614482851d5d014690982691e2500fe1728d9f05c500ce18e8ba4801300cc004803b80861b2c06b81f68067002401980d9006e0124a4d9403276e07740d7852f073e03dc3f6841702da0ebc0fa4005867e0012019c00900660144149403380663ba478a80d3001210d47928665007e34bc4ce803a807f00cc7748f15086a3c9433280d30012027c01f818502f2002406980331dd23c5421a8f250cca027c01f8e9d18f631e406f895308ba117ca378ecb03ca17c406583ad0166182c58d8b451d1e001201fcc7b18f2298c147817480773b6ca37821506c100ce01d806d0066002403a803f00da027e0e7800880eb00240e78081001101b60198009007609a4036807501035b3446d852880eb034c03a80070012121c0408565116203dc974408181a601d400384350012461491c8e570cca10cc07b92d1047a298a036c03b01a60024101841d00a3063c974403f80ea26741d9841d0a560e4a01dc0850102034c0198435001245e47bc921d007644fc129921b0ad600fc1c996ac807f034c03a80070012486c71d83771a66546c0c588da8077080cb56809f236100ce9068287244100463328c54801300240b380d51f9d00261708011007601c40b3800928c608fc91080b7038e063c06b820911ae00ccb858a628013059c008803b06220024164803f21d247440cd8589256220e201fc2c902ce004401d83112442002413582bb03360384485403b816e04c2014c957035d006e3428152801300440778009227e34bc2ce801b00420504038401b8b3a01ec6978011036a0b8403881bd00da04dc2ec87d7002a00f401f88ad2be212941aa9032801303bc05b810905160a8400d8029229206d4882803b237606d4882813f0b3a01bc20f81b9289a40f40498193215200f410680dd00123e02014c011016e03bc08482a1003601bc2c78071131e518c0148051038a260438e81370bb200547fe81c7031e090c2969363022a0bec074405181de02dc08482a10036163c00882b7131e449c0de806d0bb21f5c01e803f00a103862af81e5065d01466ff95f108460f3200dc0110042036476d805118f631e40388d2f02da04dc00d8487276a03dc75880e9294657c43a6813d10a617ac07c92b2803702a402280fd01c203fca9c801b01ee124c05a89110e2a3602084c0ef002244d4697810900420b6c0a0c2d7026f4b9438e8242821316746979169002206d4874810923ce19b409b92b301ae004c7b68a631286235c10b832323d6515c9b14137a2d2479c33681b521d208344a18838821306d400881bd00da17643eb80151a7e00f46ff842311ae12949cc902481df004415f8129059204dc084913525ce16440de806d21d217643eb80df007a37fc21182f311ae12940778b1511de095a084c13702520b2415f801104d644e49738591037a01b42ec87d701be00f46ff842311ae07a4084413782520b2415f801123b644fc9738591037a01b415d85d90fae037c01e83911bfe108c46b8109860a23bc58a40ef9ef23db41358f70817302e408492fe817305043b88799017101b603684408023004406b8309070900460c7835905c2196409482c101b20da42c7801124d65b3469796df275e0784054838f05423a7c76d8eb1042603bc9c582d508ca04da077c19903823b2c3dc80ee871f4094780811f211d0e16181812886eb0c5415c436985c204a42c7801124d65b349d796ac86130b84184835901b20044a31435985c20354094801113390b8691d91ef05164882008c36902f2163c06f815d097a0dd417085c1070a1c7412180792a8a0d64160838f002221f21c7d5a11bd604521acc0d5002a4f841ac9476870b17040bc815d0e5a0b5c37080d51c950b861ba858f0bb615842b3844905c10dd68e081c502cd0da612c8d1b01be090c083836914920cacb8e813686d3090c0838c9b026d0d962c5807086c33a7476589431e410d7e169811a86af425413590a6869f01fc705826911d10d3603a892508650d2e81382691d550d2611c821f29b2459a1a3c01d037d0d168b3916b050a) (ReplayFast.packedGroup 6 0x5c605280290e4e05ac1ae80ba82c3116c07a896109ca1ef2052c0290e4e05ac0bb803700be02940b0922b1ca23c7c15391e501de30c20b0c0370282039461880ef191e09a473d41418542073a072cf0904d247d2052c0290e4e05ac0bb8c5100de050c09980d729d6298c10286ff13e219240f381e51f15017e014816b0e4e014405980ba8053017c0b8816b02ee039415c8141014a00a414a81011c2500a6072805f02e200a20a0c3f102da1be40f140298572004c11480d3005103960b5817101ca0faa099c06f28f203540d740e581ae05c4009805e817705ec0a0405f834a07ac0d2816b02e20fac0b58177017634bc02f82c30266069407281fd00de51e41b9814f02c107f64268a7883d702ec0b8816b02ee07aa099c1a502d605dc05d8171026507ae16283ea839f0a2c798413382660faa0d2c16b02ee02ec02f81ce82df02f4a04829c80bf02ec0b5817702b2017c18381a480bf05ac05d816d27064cfc9c0803102ee0e6c1bf843309aa0fb402f87cb02d602ec9c080310332507c0bb839b03da4e0cb768d2f02e214ac2ba82eb029e087c0b08b7917122dfc531845b04e6138439b84fb06923efc89992b1081d017e0b7816b01764e04018817707361f2cb76814f033234bc0b880d702c2298c0f582490806017a0f5c28b00be47da0b7c16b01764e04018817702dd03960b58177017603940e7d26b28c64ebc46f40e581ca05ac0a2d0a7051642c2072c17120f502ee0b8816b01ca067c0e7871b01ca05c40b58177017605140f581ff00fe07f4161831d234e4494643829b179507f60b5817102ee07fc0da84cd053e35040a541eb8e3605c40f5414582ee02ec0e7871b01ca05c40b581fd028a0b0a0fec3fb03eb09cc039414582d601cc139831d028a07fc0de89ce83d7469c239919c8177073c38d872101ca037c0b581f508b201cc31180f5017607ac52441f581be05dc52041cf82e205ac0e7814083d701cc51e845b09c6340413987bc839f05c40b5817a8297404c807826b2021039e0c880fe81cb05c40b581ff02ee05ac06a88c7291e04ac07380e502b204ec0b8816b039e052c0bd41cf82b204ec0b8816b0282052e0a585eb087905c60b58171039e1b2c974969f0ee60acc03641cf82e205ac0e7831b00a102de05b8ebc82ff05fc84c8269212d07a607f8963203d073e0b58171039e4edc024897f0e3604ec0f18185288a032c2c580a5196a195c72e835a839f07740b8c17102ee05ac61881cf0016546c01b80ee839f05dc0b58c3102a20ecca3c85370a5606bc3b68d3c82e305dc0b58c3102e251e449281ae82e305ac0b8800b24ba4edc395417182ee05ac6188d2f18a251bca0f88c30b32002ca01951b03ee14bcb1d80e9275e1c5c0e780ef06161c240588d1307fe05c20e7c30d060e34b20d4ceab05163aca0cfc357213505c64b183310bfa0d520abd0231d5e0a04816413782f205cc0ae411d88e602de76082851d7d01b605b806d205e0a1c81a4103859a0a42036c0b700da09a48164079882a59ca018c031288e01040284063806e055a020c483010100c6018827d0906507cb669383073601e4697837f0a564cfc175804100c64d9446d81a90206361416881711b1e05547628428820734bc76982a3060e03dc6c7814f02c2275a031c03107de09f2020c0312e6e09f2018c1cf118e05dc241847b02b205ec463801528ee4e3cb88804101aa03740cf842928ae05e412a803d087a17ac01888f102063eec0eb862b0c02018a018c43d0082440c03a803d006204dc9d3865726c6053c36a8063023a180209bc659026e48aa0e7c151271e00f4963417b82f609ac1459212828347940a0922a833f067c49d820e81bb037419941a586420464132956083270d0c1f382a704d242320bfc2870512427a028c19300a205fc1438f30832748ac90382891e3d062e36b8f311e3e34bc0bfc28500a105ee8f28169a3b20a148fa40c18182069203ac16900e9014e02989e882eb185471f4169868a09ac145917282cf101c0f5415388e63c2a099c06f0265050613b9206826f3dfc73489428267518c090d4790d01042602a83bf00b30154253848101fe056406f938100b24e0446f40598b1e01c417282df00b206ec1b892a70c5e37ac2a140c1818209ac1508ee481833b8c1439164810f01bc1c594788107129c02ac16b00aa020c04883e1010e03040c082e502d219a433591b2818318bc06081090cce19a48c04109a32219ac91340c181be04cc1728b9304a205a2043c08307ba0f84048816b01ae037c21182e50d060a0a041c05502e605ac04380df0106291404dca7906322a22041c0831dda19ac78f408381fe037c04186690cd648ac81d83d502aa481c0cc91b900b6070401691028107037c0b5967d23060664333919307b601648b1916d02fe155c2018cbb224500b601685590f6e020a043c09b021201540b580df01fe591c34182e507b60f540909013233e46ac015855700b604dc1a0880b0f22021c0608513095d04de07f901300a658ac060842882431a0cb2380ff0cb20484807919d1cc2016c09b80532c5610a40d390d8826f00ac32c82ab104e1e44043824b095e17941aa409b8cb201540b580df01fe591c34182e507b63aa4779809b1ddd042607f865900aa04247539003024240041ed86828213196402a816b2c8e)))) (q (q (ReplayFast.packedGroup 6 0x6c00480df0b9a08942e9858b040e082403e80670152195c1d181d900da02740568a49004e31b2056c31d015a283453e8a8b05ce2a4a056ce93043902a600d800901be171c2e980a90e461c7412d80ad05ba231442940ad803602a412d871d0e46162c10380090b9a01f403385c70ba60b34131888105d5009e0138a488153006c8e0407d8b16081c104801b0012173411285d3011e035c2c5820501ba1e4c061865680ef0324123402d843200b4887406d81b208141c084351f460a92033c01b054a369c056840880830f3c020404b82b20e2a008c01129f226fc0b280050b7216dc2e8867705ca07b43b4822f05ee01b4025861b0d86003c4d7833a809700140b2801129f216e42e185d105ca16dc4df867703da1da417b806d01fe012c25e815928e20bdc0b282790232019c05480d70705012e0b285b90ba226fc33b822f00220014a7c82e50b8609e407f8659026e057408c83e107aa012c69b83171d6e160412e406d803a051a033c16504f256e4660935b0e0a07b2008c0e702e653e40ed80050c864b8c9ba940106020bdc08c807700ce01f4171956f20fe16e403683e104460784008407d8ba216e203bc0e702e6500408c800526ea01f4971833905ee0c0432194f9137e076c2dc80cf2b9a16dca68806d07c20b8c1a9893703c201dc008907e819f4b8c19c94010c8653e44df81db0b7257342db8353019d039ea7c89bf02ca076c00281d5036e057425e864325c64dd4a008bf728e24f8419c807d25660464af580d52b9a18b417181e1236200440338077019d004683490871d7241cc2788010819f01cc4fd8a2713920df451b4077821e2904039927b14f9019e4a68a7a800b00142e685b8800b019c06782d300ce006c12d827101ce1a5403382cd260617c40778077000a03ec5248b970656364207dc00501ce1a5403382cd144a0c7498185f100ee3644549400580ce0b3498180e700ee03bc2f8869501f6001419f89db05ea2834122842e82070fd403940fb949213ac195874b112e1e0cb0e8a1281cf019c1668523260617344cc801b0e1619640e9853b056220fc2b6968701fe039c03940ef85a2033e98182010ad20522033c0cf0b9a006c98180ef0ad6019a077c5232606099c03b810326b5033e0b693030b9a006c0ca80ef019e035c11340cf80ee037c0ba85230c6203ec08180cf1492046c621831d18de30f208dc11d14f9033e0ba810301f6148c31893030be2037c08d80cf1482047611080728237037c525831f02ea040c07d8a7f18de01ca081c01b04fe1734b2989990a464c0c06f825b10c6074c7a782430b2a4dfc7238395074a0b7207dc5230c624c0c2f880df00ee28dc51c80cf144d03be03b93030a463304adc935b0e1215a40e940e78cf6039c494842881cf3ff481e826f1f21037610290ef2c5102de0ce80b6818707641c040818b2237fc2ed407d88de5004708406da6ea190c1304069a42e48d41438f3880bf0d4c156403180360842014d20724260a2c8ec401b80521c9c0348681003600a4393817702d601a402f80310736064c38586591a5e1c7c061806d086a1c9403e85510a9e0cf413491e080fb15e403e8081017a068c6e6828b1dc502f62bc85ab265e03ea040ced905163b5203ec269054e459c7df91330342217c432406d803600a439391f500d205dc014872702d6017c018814100521c9c915403180de048200dc02902d61c9c034803100a202f400d816b00521c9c03480310e4a1c7c0bb808100da30c403e82690276037420980a481bb5d1c6a7407d9a5e01f40b68c31191e029203ecc8918b6318c62b8949191a01f42ae40bd82d600a43938069006205dca378085031502de15e8ec8814b0544077809f92a6546c03c800d001616ba03ac287033901b60b581771a9a14ac9d783b2803705ac014872700d200c40bb801b009a546c33c817b275e51e2018c35d0d05006e014872702d605dc00d806d1a3e34740ac8c31017a03ba00dc06900521c9c341816b2a3600c403a801b0fb231d203acc77023e352a00dc16b2a3600c4005800d2ce64b4403c80290e3e1c9c0bb801b1a8201d42d780f6806300a4393816b02ee0d7c0184075813e02dc08f8152803705aca8d800b001a59cc968856b00f251bc01487250e3e1c9c0bb82d9020600c409d89530eda16bc29b809f016e4f3408f8ed91e363c5c785811d11b2006a034c0290e4a1c9c0b58177014a1cec00e8c5f03220a7407382fd00ea065ca8d856b264e02f44b18069055210a4169811b1c1502f6a8d800b001a15ac993807900da04ec2d7895280d300a439280e7017a0644034872702d60694134818311d101d60148725014a039c14e80bd032201a4393816b02ee05c40bf81a901ba04c403a41a986e604cc228417f82fe06a40d2c1311dd905fe03f82a104d20d2c098916a82e300a439280a501ce02f40c88069207604c48c140a5814a05c40d7802902ee05ac0bf951b034a1c9c20841af82d605dc052817102fe546c0d280290e4e06bc15080e4835f06bc0b58177014a05c40d280290e4e3cc20d7c16b02ee02940b8817f2a3606940148727051603920d2c373026637720c1c0290e4e05ac0bb842d006105fe0b58177001a002caa983b328f214ac29a88911bba06bc2f08151258e060c1a6417182e205ee0b580290e4e014205bc17f016d) (q (ReplayFast.packedGroup 6 0x6c2c7812f01520a8470a8037005e021408f902b07d2056409382cf087e3f048fc83f90cfe19642b0870722da44dc62a8583256207847b78031808a02d2017c58f02a20ae41f88677062a1be2010c287001200dc000856525d20084719802b8036078c07b836500fa1c02010d2e9023e006c09780a9277200dc69a8021004f006c05481510cee4ea4a25400d8542039400680138ee60d3a006c0090036129c73d8051006e03f2000d0a7001a000484a802b215900360068001212a004c8588269050a3b0c84d80432159004e0068001004e4252006c001212a004c0068565005e426c14390ad264e3b0a017c00d0026000484a8d591ab6163c856801b108a00bc33b8114805f00342c78001212a004c6ad8d59215a006c09788450043054404f867e801b004c0a883fd000242546ac8d5b216209a41428ec3213642b49ca92d7001a021c85b90b9033242d42a7870d0afe1984071401380024254015818e801f01841204001801e00040a8801306ee3564150819f215a3b0c2c7801b02660dd4038400f800205441fe801306ee35646ad800f1d8600bc01083d5213600c485a858b02da0ae41f880f70ac2511409e80f10d1242e485b85850ab636349d983408063016c00083fd018d00860c78000801f000400780138002004c018802080270ddc0094031815e42c2010c001004200f48588551028a35646ad83fd055620849528341007202647f44021828a42c47618021005e0ff498694990555000601090790002002406b8f4700620f6407c90b08063008400083028043000483c8ec3005e0a841bb802111824704a1f9065124e157c0d38f4701a63e54105842a804f00040b6815d1a621594026817c800300040138ec304d20a8485892e92129009e000802700de010c84a81450062263c83c90650142035c7a340a18abe10142298821254a4b2c0ef911301ea0664a0a8fe8804f426c0cf82851a6242c2000c02b212a009c1f083d72162426c0578001080a3d1c83c87d101a23e52013c02b212a009c1ea90b1014202be336907881431544761802f20f206b41a88827104a1e4442e839906f63e542bb84352169009e015801b20f209f4761909b00b642541ce836b216642d47f885d1004e0322018c03120f1013602688c0806305b432c866b0cca42cc85a85610412162ca04801d00620cdc49780710bae057485c83e1033200ac1ea8ec3212a426c01780a0805700ac1e783dd07b60ff4761909b00b602c2015c3dd1d8602bc7f4802b079e426c1ed90b10af6429c442906503562622057d0a7079e426c1ed90b1009a02bc1fe83cf2136016c1ed80b1a16215ec12090a6815f22141ca90650ad635ec33390b2815b059439e92d7010e1d8a046c01b001202442e9808c814b006c15b408d80420734149407b82f205cc0ca4077896e15c2036c08d2779018e031801100cd018e031806d00f629fc18e8077078e2a4a03bca7f063a01cc77588a10f5a289441681ef0395019e031806680eb0adc06f807700ea292203bc07700f70cfc18740778012004454980758462037c0318a4700120044036c79d061d018e00d8005001101260fd8c9b1489009600480238036129a00cc32b063a292200bc17907520eac2588850801b01bc9e1400387e205440c7801b000604b40958c2b0be2512c15c8049004a0e9c03b40038332063c00d8003001a078c01180631fe2005c1ae946f11b202dc03a82851d9a00640364063801a015e0ee81512dd1008e00681dd031e000c0a8802328960ae406883db0469008e0c7800d03c6006c00181991fe2005c1ee8234802f07740a892c701a209f2006c18f0332000c1f88023001a015c06b80b10362005a02bc013079e07da011c01b074e000c1f8816d02a202bca25801306ba0f3c02b80a50b5e018a001c19901ba01ec001812b0885000e0cc80dd01de01ec9e18c5d07e20544001810d156602bc004864d070e04e2001c19901ba01ec07793c30b3a008c060800318ba0fc40a883cf01ce517405640ef833203740a880230b3a03049638113033203742ce80230182000c077800d10aa09ea077c19902a24b1c06e807b015d039e2dd842521ae06b44a340c1831e4dec31e85610571008e0cc80dd0b3a054406080230aca03a40e840238332030406e82b900462cc407380f681d3006c9a740e7857215840a892c701ba31742ce807b031a043405785d90202118449840c18332000c092815101ba01ec9e192c7007a1e5c089400381ba000c06040dd83ba147c0f140cf838a0b92064c16d288a134413e40c387ca04a2060c2b91aca004a056cd2f03ba08cc0f140a98b1e01c204cd53901ed020e4348cce80fb006c22e84a680db51bc7624067894e0022023c205008d01660b38f6f04d63dda029d22f242a09ac8fb402780b2007ca04801d00a6162c02f80270106074202cc067003e502400e8053254e0bf42c5805f0e76009c09b8259068e01b4043805880db4ba40ff80d70132052a033c01f2812007402992a705ee0be42c5805f05fe060401382e505be17440e281c1037603a400492e90daa06fc25381090dea440c16393810182055c0f3835480a7007ca0480270b1601c415b82ad00a9011e1b68052804f009c00d800901be17342e9819102de03fc391901f02aa458a013c027003600242e68047004e502400d923c804f) (ReplayFast.packedGroup 6 0xa680680390fa20f4c818401381aa00a40098fd08053003c004802187b20c0a009c00f01aa3f2c06b80090b4200a41e9825e801f003c016802100c2004c1f0800f245615ec1ee91e51ca2023c045809101ae00cc7bf400f81ae00c4010801307ba05cc1f0808b01aa045c01480db00c200ac8fa8f89006a101404a800f005e0de2018c0d500610096341814314c600ec202802523e900ee7b784031f1500e6815904701f23d02018c0210002019400983dd07c2023c045809101ae001c018922b23ca3f2c7bf857b006700cc1fe840b245e00e440a8312807348ac8c187bf0ef635249909147220615b461285970d02053a019c095006a15448c18341100e202c3ca877b26c2029c99081e1245e556c881403180ca00a401591f51f1200d42028095056a003c1bc810b005f149c174402b8af61f4437f800e80533f447dc8f3d01f23f02010c01307ae0f741f0920722ee476490980f901ae3dda009c00d004200c4017802b04d60ddc009802880430034018802b06ee00bc1358029007a00847bb4013801a0ddc0359063002500ae017800d006200ac059816880570034018806b006e00cc299802b1a6100ce0068031005e00cc06a801b23b245b47e080610072114c40f93130076019c2388485074216148fd403b9126004a01cc6590cca0d948fc4033801a00bc01883fd1a62004c00d800d00620ff469891d9094e11c488890f522da01ac83192e5226e066c036829726fd00be01780b323c900be0068031240e460c00d802f04ee48ac888910301ae3dfc016920704ee48ac1bb81e50816213c02991470ac2058a018c01b07dd00be9039183001a01ac13b922b2222440c2af91b920c64b9401e91471efe066c0f289bd005b03547e54021813a0ddc18183e1001a004c135911125ca45dc89e91010336035401040278526030c2b280091e524884906918b00b60dac91f802f247a00b40278026805b462c794802d001100be33b81d1003a0544934402782fa074200ac25f001a0f641e980d7002900962118a63081a35d4205922e8047101407987a4802b48848f7923b231603e47c24013a35e09ac8d4400d801a035400680d7001a0054037800925ae004c03f8037000e056409d80df015a021c012945d00461a0433f858f0ac203a401783f90e9a06f40e2808917d208e416180eb01fe07c402f832d0c0600cc5244023801a00540378009003602a401194eb238e004c01391b880470054004801b0152004c01191b9238e009e14591a88047004c004800d002a01bc0118093003602a401b800702b20094a2e808701be04ec96b82e505c6009c051811127da0fdc0eb862b0286298c1e582ed0dfd009e62e8189092a00fc5588aab0672333a011c0150012006c01b800d00de001c0ac802528ba008c01382cb0a1e0fe40444027801a00540378007006e00240ac80870372125411c801b015202b406f801303e2009c21182050286298c5228d111601009e00a800902b200340378007006e021c0dc8239092a004c01392c70645009e01b806f000e00240ac802528ba17a42f880df015a07c400d82df010e04ec295856903ae4fb4315832501d61a9c7358a4880470054004801b01520034012806f000e00dc0ac80870276004c0e4859d27da008c29780272582011c2b48031115207a2018d6c10475009e0068037002a01bc003800902b2517400d80a903920fe4044859d25ae004c31182650a1e0a3408280468047003401b801500de001c00481590276021c9f680130646011a00ac015004900868ec920722ee3f140708f76802b004c0068001004200a48ec80d701aa037c7bb8fc5235e017404a803522ee002400d81c5019e00541368d3f2062008c8808567036a176c89e8575042602e2011c095006a04fc0f283670f6a056a010c0090036004c00680bb01ae0354010843d0cee108c0298027037a06d404080231efe479411b9102804f002400d867f0b16009c2b381c30bb5009e0298423040a008c7e591472206460c48691e4804709ac02c90f48043003406a8013001202ec00d83bb06ca510a009c03b001b002401b800d0b42014401080131e3e323c1458f0900460564093949b01b1008e64785a1004e0142009c01b0b4200dc153826923ca39440118012804f006c01b802381fa129a010c00d0b42014400480010a560084153826923ca35341a740218b4201442cc859d0b2a00dc78f8c8f1e6a3b7c79c828b0cc23c240108f370a9e1c3405e8003259a1b5a010c52b0a6e006cac886b9094e0e3400e82ad082a5172006c001001a3c7c79880230b1e008401840238012008c0068f31004e3c7c00480391e26323c01b815f0012006c0068f1f1e6201c401380430cee3cd47508eed25d23c2432c81f5042e114c05f881e8087003479880271e3e002401c8f13191e00dc0258009001a3cc400d867f00e100e61cb8031a5d20efa013c00d1e6200246478f1f006e009c1df802b8aca00aa013c009003600347988071191e00dc013812f005d00862c8858f0b1a000c76f8f1300d20a6c239806c801b0024006922b00424ee4705402782a2006c2c78027025e049c9f640218012006c0ff80a90cb2163c0978e51006e00bc0428e0b07d2056409382cf1f9610fc91883f9230619fc2b08707228e160c62a92b103c200c47bf400d80120004006802103fe))) (q (ReplayFast.packedGroup 5 0xa64b4c8a4704361ea43d689fd24ae1e8c95a80cb000629040b983a327f6041c09180268013002400d8073000254743d98899063a0054004801b0002002c5478a65003e0032005c073199e35fc19c82ef049e09d4005801f001e06cc4f0400b80e6333c17782752a3a1eac3fb88b315a2001c00481730f5a20b42728a7d0016276c51b813514450026039951d0f561fdc0088ad11166004c00489db146e333c36c84788013002403980012a3a1ecc44c831d002b375c64b8a6480270024008801900e5004600f81b7001f01cca8e87ab0fee35fc2a383288013003c15b8008801f01cca8e87b311321eac3fb8ad1001d002603980012a3a1eac3fb8a67087227d4568800913b6005c511400f80e600045b28d5d139e005c50b400d984627ca005c00114ce308c4fa400989d230fcb35822b08f2094436c89da8007037c0008a3d043627f40658a4b29fe5b8442382f10c6207cc11c824d030e272a000c00101be002452480030be2025a004c00d056e000406f801b148e000406f8a41003e000406f8a3f13ca22841938a13078201da000c0010016002400186170025002600186170c3a037c003816503f206dc0b9814d0011002e0008007001600440fc84c8801b01ec0034001800617c40398001001a03d46678d7f0d4e11e4127952913e90036000800b80e6000c2f880f509ca1a9c6768a92800305440038001026e0312000c0030c3a01cc00f80010036064421c80ff06aa410a000c01f0002002c4f9879d12a21d22005c31d045a0ca46bf400188e2007c0b2814d02320004087843913c5000e039800d002a006c003817300aa0ab4005809b0006003c1fa837721aa006621c8018801f29f418e8eeb0f6622643d587f7192e268441d8aeb17a60d8c59e400b802a001c02a82ad02e6006c00680df14920cac1db8015000e002c00a800700aa0ab40b9801b001a4354211809d001d005e16c808c802b0544a2582b9002a01cc04e84170156035c003838707120ddc0a880df003a0a4c00b81611481007615c8007082e034c1e88246802b075400a4019aa4627ca00ac2b906ee001c081807b010629aa009c073198e2a32007c0df003229241da84690771003615c8683000e0f4402b400b87b6050a004c1fd0091001e00780090016003400380cc801b4e04006400b801e07fc003c00b000e003c028400b801201040064007a7524ba40c293a9276e002c003800902b2006c2538079006e11fc006400f801e0024010800f2442003c91d800f0012023c06a8015260e004c06b802904be0f4c03a80230cda258c0e38431031e0574012801d0c5649a42b68674804700247b1802322d9) (q (ReplayFast.packedGroup 2 0x1c03a817300c50006000800309910006002800300e613940008007003e002404d8a63298e05cc40881b715190026002800701da018a002c00300e6037c0038a45000a01d452381732af2290452488a1003e284c4f281cb064e1a5403b400380e6000407a80df000e19640048a3d106e292400f80a513ca) (ReplayFast.packedGroup 1 0xe000403980052a3a1eac3fb800309ca03d44598ced146639645464007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38669 : (runProg 6 (evenMask 217) (s38669,get4 s38669 0) p38669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h88 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7228 u88 88),(R u1 Z3 1)⟩,⟨(R Z1142 u88 88),(R (R Z5226 u15 15) u79 79),(R Z7771 u104 104),(R Z1142 u88 88)⟩,⟨Z1931,(R Z5768 u106 106),Z1931,Z1931⟩,⟨Z2754,Z6546,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z150 12),Z3857,(R (R Z7346 u28 28) u44 44),(R u12 Z150 12)⟩,⟨Z1346,(R (R Z5303 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2223,Z6010,Z2223,Z2223⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6676,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4273,(R (R Z7538 u64 64) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1489 93),Z5427,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6162,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3047,(R Z6841 u44 44),Z3047,Z3047⟩⟩,⟨⟨Z959,Z4578,(R (R Z7664 u88 88) u104 104),Z959⟩,⟨Z1735,Z5578,Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z6402 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3335,(R Z7016 u44 44),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7248,(R u65 Z31 65)⟩,⟨Z1169,(R (R Z5244 u15 15) u79 79),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),Z1169⟩,⟨(R Z1972 u104 104),Z5808,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2779,Z6578,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z256 14),Z3883,(R Z7372 u104 104),(R u14 Z256 14)⟩,⟨(R Z1383 u28 28),Z5323,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2285,Z6050,Z2285,Z2285⟩,⟨Z2961,(R (R Z6747 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4318,(R Z7576 u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1505 29),Z5464,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R Z6206 u44 44),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3092,(R Z6863 u44 44),Z3092,Z3092⟩⟩,⟨⟨Z995,(R Z4660 u106 106),(R (R Z7690 u28 28) u44 44),Z995⟩,⟨(R Z1791 u39 39),(R Z5618 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,Z6434,Z2628,Z2628⟩,⟨Z3433,(R Z7088 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R Z7276 u44 44),(R u65 Z64 65)⟩,⟨Z1203,(R (R Z5262 u15 15) u79 79),(R (R (R Z7831 u44 44) u64 64) u128 128),Z1203⟩,⟨(R (R u103 Z2028 103) u104 104),Z5860,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z6610 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z4214 u15 15) u79 79),Z7492,(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1409,Z5359,Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2997 u106 106),Z6773,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4362,(R Z7606 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5500,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6254,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1030,Z4730,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z1030⟩,⟨Z1828,Z5662,Z1828,Z1828⟩,⟨Z2665,(R Z6470 u88 88),Z2665,Z2665⟩,⟨Z3500,(R (R Z7136 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3801,Z7317,(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5978,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,(R Z6644 u44 44),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4240 u15 15) u79 79),(R Z7517 u28 28),(R u65 Z440 65)⟩,⟨(R Z1463 u76 76),Z5389,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2334 45),(R Z6126 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3028,(R (R Z6818 u28 28) u88 88),Z3028,Z3028⟩⟩,⟨⟨Z923,Z4446,(R (R Z7641 u28 28) u88 88),Z923⟩,⟨(R u80 Z1638 80),Z5533,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2549 113),(R Z6354 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3237,(R (R Z6975 u44 44) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z1095,(R (R Z5209 u15 15) u79 79),(R Z7745 u104 104),Z1095⟩,⟨Z1864,(R Z5718 u106 106),Z1864,Z1864⟩,⟨Z2681,(R (R Z6508 u28 28) u44 44),Z2681,Z2681⟩,⟨Z3564,Z7179,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7233 u88 88),(R u1 Z18 1)⟩,⟨Z1146,(R (R Z5231 u15 15) u79 79),(R Z7776 u44 44),Z1146⟩,⟨Z1941,Z5775,Z1941,Z1941⟩,⟨Z2764,Z6554,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z173 72),Z3866,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u72 Z173 72)⟩,⟨Z1353,(R (R Z5307 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2233,Z6020,Z2233,Z2233⟩,⟨(R u113 Z2927 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z515 12),Z4278,(R Z7548 u44 44),(R u12 Z515 12)⟩,⟨(R u93 Z1493 93),Z5434,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z6170,Z2435,Z2435⟩,⟨Z3051,(R (R Z6847 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z968,(R Z4594 u106 106),(R (R Z7670 u44 44) u88 88),Z968⟩,⟨Z1751,Z5583,Z1751,Z1751⟩,⟨(R u49 Z2591 49),Z6410,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3351,(R (R Z7026 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7252,(R u1 Z36 1)⟩,⟨Z1173,(R (R Z5248 u15 15) u79 79),(R Z7806 u104 104),Z1173⟩,⟨(R Z1976 u104 104),(R Z5839 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2783,Z6586,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z276 72),Z3963,(R Z7377 u44 44),(R u72 Z276 72)⟩,⟨Z1390,Z5328,Z1390,Z1390⟩,⟨(R Z2293 u76 76),(R Z6058 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2970,(R Z6753 u28 28),Z2970,Z2970⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4332,(R Z7582 u28 28),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1509 29),Z5470,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z6216,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3099 u128 128),(R (R (R Z6868 u44 44) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1002,Z4676,(R (R (R Z7696 u28 28) u64 64) u128 128),Z1002⟩,⟨Z1799,(R Z5632 u106 106),Z1799,Z1799⟩,⟨Z2649,Z6442,Z2649,Z2649⟩,⟨Z3451,Z7092,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R (R Z7286 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1210,(R (R Z5266 u15 15) u79 79),(R (R Z7842 u64 64) u128 128),Z1210⟩,⟨Z2044,Z5866,Z2044,Z2044⟩,⟨(R u103 Z2827 103),(R Z6618 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4220 u15 15) u79 79),(R (R Z7500 u64 64) u128 128),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1440,(R Z5375 u106 106),Z1440,Z1440⟩,⟨(R u109 Z2321 109),Z6090,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3002,Z6797,Z3002,Z3002⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4374,(R Z7612 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5508,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z6262 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3182 u64 64),Z6946,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z5196 u15 15) u79 79),(R Z7723 u28 28),(R Z1037 u88 88)⟩,⟨Z1837,(R Z5673 u106 106),Z1837,Z1837⟩,⟨Z2669,(R Z6480 u88 88),Z2669,Z2669⟩,⟨Z3512,(R Z7148 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R Z7321 u28 28),(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2158 u44 44),(R Z5986 u28 28),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2853,(R (R (R Z6652 u44 44) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z455,(R (R Z4245 u15 15) u79 79),(R Z7524 u44 44),Z455⟩,⟨(R u29 Z1469 29),Z5403,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6134,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3032,(R (R Z6822 u44 44) u88 88),Z3032,Z3032⟩⟩,⟨⟨Z928,Z4466,(R (R Z7645 u44 44) u88 88),Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5545,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6364,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3261 u128 128),(R Z6987 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1111,(R (R Z5213 u15 15) u79 79),(R Z7749 u44 44),Z1111⟩,⟨(R Z1869 u104 104),(R Z5735 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6516 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3575,(R (R Z7187 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7239 u28 28),(R u65 Z23 65)⟩,⟨Z1151,(R (R Z5235 u15 15) u79 79),Z7785,Z1151⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨Z2771,Z6562,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z186 72),Z3875,Z7356,(R u72 Z186 72)⟩,⟨Z1357,(R (R Z5311 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2237,(R (R Z6028 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u113 Z2939 113),Z6696,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z554,Z4296,Z7553,Z554⟩,⟨(R u93 Z1497 93),Z5443,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6186 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6853,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z984,Z4604,(R Z7675 u88 88),Z984⟩,⟨Z1761,Z5603,Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R Z6418 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3359,(R Z7046 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R (R Z7264 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1192,(R (R Z5253 u15 15) u79 79),(R (R (R Z7814 u64 64) u104 104) u128 128),Z1192⟩,⟨(R u103 Z2020 103),(R Z5844 u106 106),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2787,Z6596,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4198 u15 15) u79 79),(R (R Z7387 u64 64) u128 128),(R u72 Z289 72)⟩,⟨Z1395,(R Z5333 u106 106),Z1395,Z1395⟩,⟨(R u45 Z2302 45),Z6066,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2983,(R Z6757 u44 44),Z2983,Z2983⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4346,(R (R (R Z7587 u28 28) u64 64) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5475,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z6226,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3104 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z1013 u28 28),Z4694,(R (R (R Z7705 u28 28) u44 44) u104 104),(R Z1013 u28 28)⟩,⟨(R u103 Z1810 103),(R Z5637 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2653,(R (R Z6452 u28 28) u88 88),Z2653,Z2653⟩,⟨Z3456,(R Z7099 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3771,(R Z7308 u88 88),Z87⟩,⟨Z1219,(R (R Z5271 u15 15) u79 79),Z1219,Z1219⟩,⟨(R (R Z2053 u8 8) u39 39),Z5956,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2831,(R (R (R Z6626 u64 64) u104 104) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4228 u15 15) u79 79) u106 106),(R (R Z7505 u44 44) u88 88),(R u72 Z380 72)⟩,⟨Z1446,Z5380,Z1446,Z1446⟩,⟨(R u109 Z2325 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3006,(R Z6806 u88 88),Z3006,Z3006⟩⟩,⟨⟨Z894,Z4388,(R (R Z7629 u64 64) u128 128),Z894⟩,⟨(R u93 Z1594 93),Z5516,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z6274,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3207 u128 128),Z6950,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1042,(R (R (R Z5201 u15 15) u79 79) u106 106),(R Z7734 u44 44),Z1042⟩,⟨Z1847,Z5693,Z1847,Z1847⟩,⟨Z2673,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2673,Z2673⟩,⟨Z3531,(R (R Z7162 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R (R Z7331 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1328 u28 28),(R (R (R Z5295 u15 15) u79 79) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨(R Z2862 u64 64),Z6660,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4250 u15 15) u79 79),Z7528,(R u14 Z466 14)⟩,⟨(R u29 Z1474 29),Z5412,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),(R Z6142 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3037,(R Z6830 u28 28),Z3037,Z3037⟩⟩,⟨⟨Z933,Z4506,(R (R Z7653 u44 44) u88 88),Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6378,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3319,(R Z7002 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z1118,(R (R Z5218 u15 15) u79 79),Z7754,Z1118⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5747,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R Z6528 u28 28),Z2734,Z2734⟩,⟨Z3595,Z7205,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3660,(R Z7243 u28 28),(R u65 Z27 65)⟩,⟨Z1160,(R (R (R Z5240 u15 15) u79 79) u106 106),(R (R Z7797 u44 44) u104 104),Z1160⟩,⟨Z1967,(R Z5801 u106 106),Z1967,Z1967⟩,⟨Z2775,(R (R Z6568 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),Z3879,Z7364,(R u65 Z232 65)⟩,⟨Z1374,Z5317,Z1374,Z1374⟩,⟨Z2241,Z6035,Z2241,Z2241⟩,⟨Z2949,(R (R Z6710 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4306,(R (R Z7567 u28 28) u88 88),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1501 29),Z5458,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2474 80),Z6198,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3082,(R Z6858 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z989,Z4614,(R (R (R Z7684 u64 64) u88 88) u128 128),Z989⟩,⟨(R Z1786 u39 39),Z5608,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2615 113),Z6426,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3384,(R Z7083 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R Z7270 u104 104),(R u1 Z44 1)⟩,⟨(R Z1197 u88 88),(R (R Z5257 u15 15) u79 79),(R Z7819 u44 44),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5849 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2815,(R (R Z6602 u44 44) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4208 u15 15) u79 79),(R (R Z7397 u64 64) u128 128),(R (R Z321 u8 8) u15 15)⟩,⟨Z1403,Z5349,Z1403,Z1403⟩,⟨(R u109 Z2313 109),(R Z6074 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2993 u106 106),(R Z6768 u28 28),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4354,(R Z7598 u44 44),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1553,(R Z5489 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6238,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6883 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1023,Z4712,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z1023⟩,⟨Z1821,Z5644,Z1821,Z1821⟩,⟨Z2661,(R Z6460 u88 88),Z2661,Z2661⟩,⟨Z3491,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7313 u44 44),(R u1 Z91 1)⟩,⟨Z1254,(R (R Z5275 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨Z2840,(R Z6634 u44 44),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4235 u15 15) u79 79),(R Z7512 u28 28),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1454,Z5385,Z1454,Z1454⟩,⟨(R u45 Z2330 45),Z6118,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3016,(R Z6810 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z907,Z4426,(R (R (R Z7636 u28 28) u44 44) u88 88),Z907⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5522,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6290 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3232 u64 64),(R Z6960 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5205 u15 15) u79 79),(R (R Z7740 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1854,Z5701,Z1854,Z1854⟩,⟨Z2677,(R Z6500 u28 28),Z2677,Z2677⟩,⟨Z3546,Z7175,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R (R (R Z7342 u64 64) u88 88) u128 128),(R u65 Z129 65)⟩,⟨Z1335,(R (R Z5299 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2218,(R Z6002 u44 44),Z2218,Z2218⟩,⟨(R (R Z2887 u104 104) u128 128),Z6668,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u14 Z478 14),Z4256,Z7533,(R u14 Z478 14)⟩,⟨(R u93 Z1485 93),Z5416,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6150,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3043,(R Z6834 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z943,Z4546,(R (R (R Z7660 u44 44) u88 88) u104 104),Z943⟩,⟨Z1723,(R Z5568 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z6390,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3327,(R (R Z7009 u44 44) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z1128,(R (R Z5222 u15 15) u79 79),(R (R Z7765 u64 64) u128 128),Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5752,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2745,(R Z6538 u104 104),Z2745,Z2745⟩,⟨Z3616,(R Z7216 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R (R Z7230 u88 88) u104 104),(R u1 Z4 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z5228 u15 15) u79 79) u106 106),(R Z7773 u104 104),(R Z1143 u88 88)⟩,⟨Z1936,(R Z5770 u106 106),Z1936,Z1936⟩,⟨Z2757,Z6548,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z156 12),Z3860,(R Z7347 u28 28),(R u12 Z156 12)⟩,⟨Z1347,(R (R Z5304 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2224,Z6012,Z2224,Z2224⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6678,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4274,(R (R (R Z7545 u64 64) u104 104) u128 128),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1490 93),Z5429,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6164,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3048,Z6843,Z3048,Z3048⟩⟩,⟨⟨Z960,Z4584,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),Z960⟩,⟨Z1736,Z5579,Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R Z6404 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3337,(R Z7017 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R Z7249 u104 104),(R u65 Z32 65)⟩,⟨Z1170,(R (R Z5245 u15 15) u79 79),(R Z7803 u104 104),Z1170⟩,⟨(R Z1973 u104 104),Z5809,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2780,Z6580,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z265 14),Z3884,(R Z7373 u104 104),(R u14 Z265 14)⟩,⟨(R Z1384 u28 28),Z5324,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6052,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2962,Z6748,Z2962,Z2962⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4322,(R (R (R Z7577 u64 64) u88 88) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5466 u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2495 49),Z6210,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3093,(R Z6864 u44 44),Z3093,Z3093⟩⟩,⟨⟨Z996,(R Z4662 u106 106),(R Z7691 u28 28),Z996⟩,⟨(R u103 Z1796 103),Z5620,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2645,Z6436,Z2645,Z2645⟩,⟨Z3434,Z7089,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1205,(R (R Z5263 u15 15) u79 79),(R (R (R Z7832 u44 44) u64 64) u128 128),Z1205⟩,⟨(R u103 Z2029 103),Z5862,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2821 103),(R Z6612 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4216 u15 15) u79 79),(R Z7494 u44 44),(R u72 Z329 72)⟩,⟨Z1410,Z5369,Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z6084,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2998 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4364,(R Z7607 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5501,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z6256,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3158,Z6918,Z3158,Z3158⟩⟩,⟨⟨Z1031,(R (R Z5193 u15 15) u79 79),(R Z7718 u28 28),Z1031⟩,⟨Z1830,Z5668,Z1830,Z1830⟩,⟨Z2666,(R Z6472 u88 88),Z2666,Z2666⟩,⟨Z3501,Z7139,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3803,Z7318,(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z5980,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2847,(R Z6648 u44 44),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4242 u15 15) u79 79),(R Z7519 u28 28),(R u65 Z441 65)⟩,⟨(R Z1464 u76 76),(R Z5400 u106 106),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2335 45),(R Z6128 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3029,(R Z6819 u88 88),Z3029,Z3029⟩⟩,⟨⟨Z925,Z4454,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),Z925⟩,⟨(R u80 Z1644 80),Z5541,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2550 113),(R Z6356 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3258 u128 128),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1096,(R (R Z5210 u15 15) u79 79),(R Z7746 u104 104),Z1096⟩,⟨(R Z1865 u104 104),(R Z5732 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2682 49),(R Z6510 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3566,(R Z7180 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7235 u88 88),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),(R (R Z5232 u15 15) u79 79),(R Z7777 u44 44),(R Z1147 u88 88)⟩,⟨Z1943,Z5784,Z1943,Z1943⟩,⟨Z2768,Z6556,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z174 72),Z3868,Z7353,(R u72 Z174 72)⟩,⟨Z1354,(R (R Z5308 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2234,Z6022,Z2234,Z2234⟩,⟨(R u113 Z2928 113),Z6690,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z516 12),Z4280,(R Z7549 u44 44),(R u12 Z516 12)⟩,⟨(R u93 Z1494 93),(R Z5436 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6178,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3052,(R Z6848 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z979,(R Z4596 u106 106),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),Z979⟩,⟨Z1757,(R Z5591 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2602 113),Z6412,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3352,(R (R Z7030 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R (R Z7256 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1174,(R (R Z5249 u15 15) u79 79),(R (R (R Z7807 u64 64) u104 104) u128 128),Z1174⟩,⟨(R u103 Z2015 103),(R Z5840 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2784,Z6588,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4190 u15 15) u79 79),(R Z7381 u44 44),(R u72 Z277 72)⟩,⟨Z1392,Z5329,Z1392,Z1392⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6060 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2973,Z6754,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,(R Z7583 u28 28),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5471,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2506 113),Z6218,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3100 u128 128),Z6869,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1005,Z4682,(R (R Z7697 u28 28) u104 104),Z1005⟩,⟨Z1800,(R Z5633 u106 106),Z1800,Z1800⟩,⟨Z2650,Z6444,Z2650,Z2650⟩,⟨Z3452,Z7093,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R (R Z7291 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1212,(R (R Z5267 u15 15) u79 79),(R (R Z7848 u64 64) u128 128),Z1212⟩,⟨Z2047,Z5867,Z2047,Z2047⟩,⟨Z2828,(R Z6620 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R (R Z4225 u15 15) u79 79) u106 106),(R (R Z7501 u28 28) u88 88),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1441,Z5376,Z1441,Z1441⟩,⟨(R u109 Z2322 109),Z6092,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3003,(R Z6799 u44 44),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4382,(R (R (R Z7617 u44 44) u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5511,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R Z6264 u104 104),Z2522,Z2522⟩,⟨Z3183,(R Z6947 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z5197 u15 15) u79 79),(R (R (R Z7726 u28 28) u64 64) u128 128),(R Z1038 u88 88)⟩,⟨(R Z1843 u44 44),(R Z5687 u106 106),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2670,(R Z6484 u88 88),Z2670,Z2670⟩,⟨Z3514,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,Z7323,(R u65 Z116 65)⟩,⟨Z1304,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1304,Z1304⟩,⟨(R Z2159 u44 44),(R Z5988 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2856,Z6654,Z2856,Z2856⟩⟩,⟨⟨Z459,(R (R Z4246 u15 15) u79 79),Z7525,Z459⟩,⟨(R u29 Z1470 29),Z5405,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6136,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3033,(R Z6823 u88 88),Z3033,Z3033⟩⟩,⟨⟨Z930,Z4478,(R Z7646 u88 88),Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5547,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6366,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3263,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1114,(R (R (R Z5215 u15 15) u79 79) u106 106),(R Z7750 u44 44),Z1114⟩,⟨(R Z1870 u104 104),(R Z5736 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2719 113),(R Z6518 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3589,Z7202,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R (R Z7240 u28 28) u104 104),(R u65 Z24 65)⟩,⟨Z1154,(R (R Z5236 u15 15) u79 79),(R (R Z7786 u64 64) u128 128),Z1154⟩,⟨Z1949,(R Z5796 u106 106),Z1949,Z1949⟩,⟨Z2772,Z6564,Z2772,Z2772⟩⟩,⟨⟨(R Z191 u76 76),Z3876,Z7358,(R Z191 u76 76)⟩,⟨Z1358,(R (R Z5312 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2238,Z6030,Z2238,Z2238⟩,⟨Z2942,(R (R Z6700 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z558,Z4300,Z7555,Z558⟩,⟨(R u93 Z1498 93),(R Z5447 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6190 u28 28),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z6855 u64 64) u128 128),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z985,Z4606,(R (R (R Z7677 u64 64) u88 88) u128 128),Z985⟩,⟨(R Z1762 u106 106),Z5605,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2612 113),(R Z6420 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3373,Z7054,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R (R Z7265 u44 44) u104 104),(R u1 Z41 1)⟩,⟨Z1193,(R (R Z5254 u15 15) u79 79),(R (R (R Z7816 u64 64) u104 104) u128 128),Z1193⟩,⟨(R u103 Z2021 103),(R Z5845 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2796,(R (R Z6598 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z292,(R (R Z4200 u15 15) u79 79),(R (R Z7391 u64 64) u128 128),Z292⟩,⟨Z1396,Z5343,Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z6068,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,Z6758,Z2985,Z2985⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4348,(R Z7589 u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5476,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6228,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3105,(R (R Z6877 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z1017,Z4696,(R (R Z7706 u28 28) u104 104),Z1017⟩,⟨Z1815,Z5638,Z1815,Z1815⟩,⟨Z2654,(R Z6454 u88 88),Z2654,Z2654⟩,⟨Z3458,(R (R Z7106 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7309 u28 28),Z88⟩,⟨(R Z1224 u8 8),(R (R Z5272 u15 15) u79 79),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5958,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2832 103),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4230 u15 15) u79 79),(R Z7506 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1448,Z5381,Z1448,Z1448⟩,⟨(R u109 Z2326 109),Z6102,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3009,(R Z6807 u28 28),Z3009,Z3009⟩⟩,⟨⟨Z904,Z4408,(R (R Z7633 u28 28) u88 88),Z904⟩,⟨Z1606,Z5517,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6278,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3208 u128 128),(R Z6952 u44 44),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5202 u15 15) u79 79),Z7736,(R u29 Z1044 29)⟩,⟨Z1848,Z5695,Z1848,Z1848⟩,⟨Z2674,(R Z6494 u28 28),Z2674,Z2674⟩,⟨Z3536,(R (R Z7166 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R Z7332 u28 28) u88 88),(R u65 Z126 65)⟩,⟨(R Z1329 u28 28),(R (R (R Z5296 u15 15) u79 79) u106 106),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨(R Z2864 u64 64),Z6662,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4251 u15 15) u79 79),Z7529,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1477 29),Z5413,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6144 u44 44),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3038,(R (R Z6831 u28 28) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z934,Z4510,(R Z7654 u88 88),Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6380,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3320,Z7003,Z3320,Z3320⟩⟩,⟨⟨Z1119,(R (R Z5219 u15 15) u79 79),Z7757,Z1119⟩,⟨(R u109 Z1905 109),Z5748,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2736,Z2736⟩,⟨Z3613,Z7206,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7244 u28 28),(R u65 Z28 65)⟩,⟨Z1161,(R (R Z5241 u15 15) u79 79),(R (R Z7798 u44 44) u104 104),Z1161⟩,⟨Z1968,Z5804,Z1968,Z1968⟩,⟨Z2776,(R Z6570 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z244,Z3880,(R (R Z7369 u64 64) u128 128),Z244⟩,⟨Z1380,Z5318,Z1380,Z1380⟩,⟨Z2273,Z6036,Z2273,Z2273⟩,⟨Z2950,(R (R Z6712 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R Z562 u76 76),Z4310,(R (R Z7570 u88 88) u104 104),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z5460,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6200,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3086,(R Z6860 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z990,Z4616,(R (R (R Z7687 u64 64) u88 88) u128 128),Z990⟩,⟨(R Z1787 u39 39),(R Z5610 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2616 113),Z6428,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3385,(R Z7084 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R (R (R Z7271 u64 64) u104 104) u128 128),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),(R (R Z5258 u15 15) u79 79),(R (R (R Z7822 u44 44) u64 64) u128 128),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5851 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z6604 u44 44) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z4210 u15 15) u79 79),(R Z7489 u88 88),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1406,Z5350,Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z6076 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2994,Z6769,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4355,Z7599,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u29 Z1554 29),(R Z5493 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6242,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6887,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1024,Z4716,(R (R Z7712 u28 28) u44 44),Z1024⟩,⟨Z1822,Z5645,Z1822,Z1822⟩,⟨Z2662,(R (R Z6462 u88 88) u104 104),Z2662,Z2662⟩,⟨Z3495,(R Z7124 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,Z7314,(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R (R Z5276 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5968,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,(R Z6636 u44 44),Z2841,Z2841⟩⟩,⟨⟨Z406,(R (R Z4236 u15 15) u79 79),(R Z7513 u28 28),Z406⟩,⟨Z1457,Z5386,Z1457,Z1457⟩,⟨(R u45 Z2331 45),Z6120,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3018,(R Z6811 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z908,Z4434,(R (R Z7637 u28 28) u88 88),Z908⟩,⟨(R (R Z1630 u16 16) u64 64),Z5523,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3233 u64 64),(R (R Z6971 u28 28) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5206 u15 15) u79 79),(R (R Z7741 u44 44) u104 104),(R u93 Z1082 93)⟩,⟨Z1858,Z5708,Z1858,Z1858⟩,⟨Z2678,(R (R Z6502 u28 28) u104 104),Z2678,Z2678⟩,⟨Z3547,(R Z7176 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R Z7343 u28 28),(R u65 Z130 65)⟩,⟨Z1336,(R (R Z5300 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2219,(R Z6004 u44 44),Z2219,Z2219⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6670 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4258,Z7534,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1486 93),Z5418,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z6152,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3044,(R Z6835 u28 28),Z3044,Z3044⟩⟩,⟨⟨Z953,Z4553,(R (R Z7661 u88 88) u104 104),Z953⟩,⟨Z1729,(R Z5569 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2578 49),Z6394,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3328,(R Z7011 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z1131,(R (R Z5223 u15 15) u79 79),(R (R Z7768 u64 64) u128 128),Z1131⟩,⟨(R u109 Z1917 109),(R Z5754 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,(R Z6540 u104 104),Z2748,Z2748⟩,⟨Z3617,(R Z7219 u104 104),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R (R Z7231 u44 44) u88 88),(R u1 Z6 1)⟩,⟨(R Z1144 u88 88),(R (R Z5229 u15 15) u79 79),(R Z7774 u104 104),(R Z1144 u88 88)⟩,⟨Z1937,(R Z5772 u106 106),Z1937,Z1937⟩,⟨Z2762,Z6550,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z161 12),Z3861,(R Z7348 u28 28),(R u12 Z161 12)⟩,⟨Z1348,(R (R Z5305 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2225,Z6014,Z2225,Z2225⟩,⟨(R u49 Z2895 49),Z6680,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4276,(R Z7546 u44 44),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3049,Z6845,Z3049,Z3049⟩⟩,⟨⟨Z962,Z4586,(R (R Z7667 u44 44) u88 88),Z962⟩,⟨Z1737,Z5580,Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z6406 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3339,(R (R (R Z7021 u44 44) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R Z7250 u44 44),(R u65 Z34 65)⟩,⟨Z1171,(R (R Z5246 u15 15) u79 79),(R Z7804 u104 104),Z1171⟩,⟨(R Z1974 u104 104),Z5812,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,Z6582,Z2781,Z2781⟩⟩,⟨⟨(R u14 Z267 14),Z3885,(R Z7374 u104 104),(R u14 Z267 14)⟩,⟨(R Z1385 u28 28),Z5325,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6054 u88 88),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2965,Z6751,Z2965,Z2965⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4330,(R Z7578 u28 28),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1507 29),Z5467,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z6212,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3094,(R Z6865 u44 44),Z3094,Z3094⟩⟩,⟨⟨Z999,(R Z4666 u106 106),(R Z7692 u28 28),Z999⟩,⟨(R u103 Z1797 103),Z5621,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2646,Z6438,Z2646,Z2646⟩,⟨Z3437,Z7090,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7278,(R u65 Z66 65)⟩,⟨Z1206,(R (R Z5264 u15 15) u79 79),Z7833,Z1206⟩,⟨Z2041,Z5863,Z2041,Z2041⟩,⟨Z2822,(R Z6614 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4218 u15 15) u79 79),Z7495,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1411,Z5370,Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6086,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,(R Z6794 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4366,(R Z7608 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z5504,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6258,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3179 u64 64),(R Z6921 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1035,(R (R Z5194 u15 15) u79 79),(R Z7719 u28 28),Z1035⟩,⟨Z1831,Z5670,Z1831,Z1831⟩,⟨Z2667,(R Z6474 u88 88),Z2667,Z2667⟩,⟨Z3505,(R (R Z7144 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3808,(R (R Z7319 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),(R (R Z5282 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R Z5982 u88 88),Z2156,Z2156⟩,⟨Z2850,(R (R (R Z6650 u44 44) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4243 u15 15) u79 79),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R Z1465 u76 76),(R Z5401 u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6130,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3030,(R Z6820 u88 88),Z3030,Z3030⟩⟩,⟨⟨Z926,Z4458,(R Z7643 u88 88),Z926⟩,⟨(R (R Z1654 u88 88) u128 128),Z5542,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2551 113),(R Z6358 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3259 u128 128),(R Z6982 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1107,(R (R Z5211 u15 15) u79 79),(R (R (R Z7747 u64 64) u104 104) u128 128),Z1107⟩,⟨(R Z1866 u104 104),(R Z5733 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2705,(R Z6512 u28 28),Z2705,Z2705⟩,⟨Z3572,(R Z7181 u44 44),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R (R Z7237 u64 64) u88 88) u128 128),(R u65 Z21 65)⟩,⟨Z1148,(R (R Z5233 u15 15) u79 79),(R (R (R Z7781 u44 44) u64 64) u128 128),Z1148⟩,⟨Z1945,Z5785,Z1945,Z1945⟩,⟨Z2769,Z6558,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z179 72),Z3873,(R Z7354 u104 104),(R u72 Z179 72)⟩,⟨Z1355,(R (R Z5309 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2235,Z6024,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4288 u106 106),(R Z7550 u44 44),(R u12 Z520 12)⟩,⟨(R u93 Z1495 93),Z5441,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6182,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3054,(R Z6849 u44 44),Z3054,Z3054⟩⟩,⟨⟨Z980,Z4598,(R Z7673 u88 88),Z980⟩,⟨(R Z1759 u106 106),(R Z5601 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2603 113),Z6414,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3353,Z7039,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7257 u104 104),(R u1 Z38 1)⟩,⟨Z1187,(R (R (R Z5251 u15 15) u79 79) u106 106),(R Z7808 u104 104),Z1187⟩,⟨(R u103 Z2016 103),(R Z5842 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2785,Z6592,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4194 u15 15) u79 79),(R (R (R Z7382 u44 44) u64 64) u128 128),(R u72 Z285 72)⟩,⟨Z1393,Z5330,Z1393,Z1393⟩,⟨(R u45 Z2297 45),Z6062,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,Z6755,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,(R Z7584 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5472,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z6220,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3101 u128 128),Z6871,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1008,Z4684,(R Z7699 u28 28),Z1008⟩,⟨(R u103 Z1808 103),(R Z5635 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2651,(R (R Z6446 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3454,(R (R Z7094 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R (R Z7292 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1214,(R (R Z5268 u15 15) u79 79),Z1214,Z1214⟩,⟨(R Z2051 u39 39),(R Z5907 u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2829 103),(R Z6622 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4226 u15 15) u79 79) u106 106),(R Z7502 u88 88),(R u103 Z342 103)⟩,⟨Z1443,Z5378,Z1443,Z1443⟩,⟨(R u109 Z2323 109),Z6094,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3004,Z6800,Z3004,Z3004⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4384,(R (R Z7622 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5514 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6270,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3205 u128 128),(R Z6948 u28 28),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z1040 u88 88),(R (R Z5198 u15 15) u79 79),(R (R (R Z7732 u28 28) u64 64) u128 128),(R Z1040 u88 88)⟩,⟨(R Z1844 u44 44),(R Z5688 u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2671,(R Z6488 u88 88),Z2671,Z2671⟩,⟨Z3527,(R Z7153 u44 44),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R Z7325 u44 44),(R u65 Z117 65)⟩,⟨Z1307,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1307,Z1307⟩,⟨(R Z2160 u44 44),Z5990,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2859,Z6656,Z2859,Z2859⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z4247 u15 15) u79 79),Z7526,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1472 29),Z5410,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),(R Z6138 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3034,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z931,Z4490,(R (R (R Z7651 u64 64) u88 88) u128 128),Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5548,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6368,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3317,(R Z6994 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z1116,(R (R Z5216 u15 15) u79 79),(R Z7751 u44 44),Z1116⟩,⟨Z1871,(R Z5737 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R Z6520 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3591,(R Z7203 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R (R Z7241 u28 28) u44 44),(R u65 Z25 65)⟩,⟨Z1155,(R (R Z5237 u15 15) u79 79),(R (R Z7790 u64 64) u128 128),Z1155⟩,⟨Z1956,(R Z5797 u106 106),Z1956,Z1956⟩,⟨Z2773,(R (R Z6566 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z195 1),Z3877,(R (R Z7361 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1359,Z5313,Z1359,Z1359⟩,⟨Z2239,Z6032,Z2239,Z2239⟩,⟨Z2946,(R (R Z6706 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4302,(R (R Z7556 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),Z5455,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6194,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3080,(R (R Z6856 u44 44) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z986,Z4608,(R Z7678 u88 88),Z986⟩,⟨(R Z1763 u106 106),Z5606,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2613 113),(R Z6422 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3375,(R (R Z7067 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7266 u104 104),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),(R (R Z5255 u15 15) u79 79),(R (R (R Z7817 u64 64) u104 104) u128 128),(R Z1195 u88 88)⟩,⟨(R u103 Z2022 103),(R Z5846 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2802,(R (R Z6599 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4202 u15 15) u79 79),(R (R Z7394 u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1400,(R Z5345 u106 106),Z1400,Z1400⟩,⟨(R u45 Z2306 45),(R Z6070 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,Z6762,Z2987,Z2987⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4350,(R Z7590 u44 44),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z5477,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6880 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1018,Z4700,(R (R Z7707 u28 28) u104 104),Z1018⟩,⟨Z1818,Z5641,Z1818,Z1818⟩,⟨Z2659,(R Z6456 u88 88),Z2659,Z2659⟩,⟨Z3488,(R (R Z7107 u28 28) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,Z7310,(R u1 Z89 1)⟩,⟨(R Z1225 u8 8),(R (R Z5273 u15 15) u79 79),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5962,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),(R Z6630 u44 44),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4231 u15 15) u79 79),(R Z7508 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1450,(R Z5383 u106 106),Z1450,Z1450⟩,⟨(R u109 Z2328 109),Z6106,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3011,Z6808,Z3011,Z3011⟩⟩,⟨⟨Z905,Z4414,(R (R Z7634 u28 28) u88 88),Z905⟩,⟨(R (R Z1627 u16 16) u28 28),Z5520,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2527 49),Z6280,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3209,Z6953,Z3209,Z3209⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5203 u15 15) u79 79),Z7738,(R u93 Z1070 93)⟩,⟨Z1852,Z5697,Z1852,Z1852⟩,⟨Z2675,(R Z6496 u28 28),Z2675,Z2675⟩,⟨Z3540,(R (R Z7169 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R (R Z7336 u44 44) u88 88),(R u65 Z127 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z5297 u15 15) u79 79) u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2212 u44 44),(R Z5998 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2865 u64 64),Z6664,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z4252 u15 15) u79 79),(R (R Z7530 u64 64) u128 128),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5414,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2382,Z6146,Z2382,Z2382⟩,⟨Z3041,(R (R Z6832 u28 28) u44 44),Z3041,Z3041⟩⟩,⟨⟨Z936,(R Z4526 u106 106),(R Z7655 u88 88),Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5555,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6382,Z2575,Z2575⟩,⟨Z3321,Z7004,Z3321,Z3321⟩⟩,⟨⟨Z1120,(R (R Z5220 u15 15) u79 79),(R (R Z7758 u64 64) u128 128),Z1120⟩,⟨(R u109 Z1906 109),Z5749,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6534,Z2742,Z2742⟩,⟨Z3614,(R Z7208 u44 44),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7245 u28 28),(R u65 Z29 65)⟩,⟨Z1165,(R (R Z5242 u15 15) u79 79),(R (R Z7799 u44 44) u104 104),Z1165⟩,⟨Z1969,Z5806,Z1969,Z1969⟩,⟨Z2777,(R Z6572 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z247,Z3881,(R (R Z7370 u44 44) u104 104),Z247⟩,⟨(R Z1381 u28 28),(R Z5320 u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2274,Z6038,Z2274,Z2274⟩,⟨Z2958,(R Z6724 u44 44),Z2958,Z2958⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4314,(R (R Z7571 u44 44) u88 88),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5461,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2490 49),(R Z6202 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3087,(R Z6861 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z992,Z4618,(R Z7688 u28 28),Z992⟩,⟨(R Z1788 u39 39),Z5613,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),Z6430,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3390,Z7085,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7272 u44 44),(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),(R (R Z5259 u15 15) u79 79),(R (R (R Z7826 u44 44) u64 64) u128 128),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5852 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2817,(R Z6606 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4211 u15 15) u79 79),(R Z7490 u28 28),(R (R Z323 u8 8) u39 39)⟩,⟨Z1407,Z5354,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2995 u106 106),Z6770,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z830,Z4356,(R (R Z7604 u64 64) u128 128),Z830⟩,⟨(R u29 Z1555 29),Z5496,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6244,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6900 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1025,Z4722,(R (R Z7714 u28 28) u44 44),Z1025⟩,⟨Z1824,Z5652,Z1824,Z1824⟩,⟨Z2663,(R (R Z6464 u88 88) u104 104),Z2663,Z2663⟩,⟨Z3496,(R Z7126 u28 28),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z7315,(R u1 Z99 1)⟩,⟨Z1278,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z5974,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,(R Z6638 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4238 u15 15) u79 79),(R (R Z7515 u28 28) u44 44),(R u1 Z408 1)⟩,⟨(R Z1460 u76 76),Z5387,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2332 45),(R Z6122 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3023,Z6812,Z3023,Z3023⟩⟩,⟨⟨Z920,Z4436,(R (R Z7638 u28 28) u88 88),Z920⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5525 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2531 49),Z6350,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3234 u64 64),(R Z6973 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5207 u15 15) u79 79),(R Z7742 u104 104),(R u93 Z1083 93)⟩,⟨Z1859,Z5713,Z1859,Z1859⟩,⟨Z2679,(R (R Z6504 u28 28) u104 104),Z2679,Z2679⟩,⟨Z3559,(R Z7177 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3847,(R Z7344 u28 28),Z139⟩,⟨Z1344,(R (R Z5301 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2220,Z6006,Z2220,Z2220⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6672 u64 64) u128 128),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4262,Z7536,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1487 93),Z5422,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z6154,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3045,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z954,Z4556,(R (R Z7662 u88 88) u104 104),Z954⟩,⟨Z1733,(R Z5570 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2579 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3331,(R Z7012 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z1139,(R (R Z5224 u15 15) u79 79),(R (R Z7769 u44 44) u104 104),Z1139⟩,⟨Z1924,Z5757,Z1924,Z1924⟩,⟨Z2749,(R Z6542 u44 44),Z2749,Z2749⟩,⟨Z3618,(R Z7220 u44 44),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7232 u88 88),(R u1 Z8 1)⟩,⟨(R Z1145 u88 88),(R (R Z5230 u15 15) u79 79),(R (R (R Z7775 u64 64) u104 104) u128 128),(R Z1145 u88 88)⟩,⟨Z1940,(R Z5773 u106 106),Z1940,Z1940⟩,⟨Z2763,Z6552,Z2763,Z2763⟩⟩,⟨⟨(R Z164 u8 8),Z3864,(R Z7349 u28 28),(R Z164 u8 8)⟩,⟨Z1349,(R (R Z5306 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2230,Z6016,Z2230,Z2230⟩,⟨(R u113 Z2921 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4277,(R Z7547 u44 44),Z512⟩,⟨(R u93 Z1492 93),Z5433,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6168 u64 64) u128 128),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3050,Z6846,Z3050,Z3050⟩⟩,⟨⟨Z967,(R Z4593 u106 106),(R (R Z7668 u44 44) u88 88),Z967⟩,⟨Z1750,Z5581,Z1750,Z1750⟩,⟨(R u49 Z2590 49),(R Z6408 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3341,Z7022,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z7251,Z35⟩,⟨Z1172,(R (R Z5247 u15 15) u79 79),(R Z7805 u104 104),Z1172⟩,⟨Z1975,(R Z5838 u106 106),Z1975,Z1975⟩,⟨Z2782,Z6584,Z2782,Z2782⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R (R (R Z7376 u64 64) u104 104) u128 128),(R Z270 u8 8)⟩,⟨Z1388,Z5326,Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6056 u88 88),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2967,(R Z6752 u88 88),Z2967,Z2967⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4331,(R (R Z7581 u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5469,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2498 49),Z6214,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3098,(R Z6866 u44 44),Z3098,Z3098⟩⟩,⟨⟨Z1001,(R Z4670 u106 106),(R Z7695 u28 28),Z1001⟩,⟨(R u103 Z1798 103),Z5623,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2647,Z6440,Z2647,Z2647⟩,⟨Z3439,Z7091,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R (R Z7282 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1208,(R (R Z5265 u15 15) u79 79),(R (R Z7836 u64 64) u128 128),Z1208⟩,⟨Z2042,Z5864,Z2042,Z2042⟩,⟨(R u103 Z2823 103),(R Z6616 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4219 u15 15) u79 79),Z7499,(R u72 Z332 72)⟩,⟨Z1412,Z5373,Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6088,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3000,(R Z6795 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4370,(R (R (R Z7611 u64 64) u104 104) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5507,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2520 113),Z6260,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3181 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5195 u15 15) u79 79),(R (R (R Z7722 u28 28) u64 64) u128 128),(R Z1036 u88 88)⟩,⟨Z1834,Z5671,Z1834,Z1834⟩,⟨Z2668,(R Z6476 u88 88),Z2668,Z2668⟩,⟨Z3506,(R Z7147 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R Z7320 u88 88),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2157 u44 44),(R Z5984 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2852,(R (R (R Z6651 u44 44) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4244 u15 15) u79 79),Z7522,(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),(R Z5402 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z6132,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3031,(R (R Z6821 u88 88) u104 104),Z3031,Z3031⟩⟩,⟨⟨Z927,Z4462,(R (R Z7644 u88 88) u104 104),Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5544 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3260 u128 128),(R (R Z6984 u28 28) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1108,(R (R Z5212 u15 15) u79 79),(R Z7748 u44 44),Z1108⟩,⟨(R Z1867 u104 104),(R Z5734 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6514 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3574,Z7182,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7238 u28 28),(R u65 Z22 65)⟩,⟨Z1149,(R (R Z5234 u15 15) u79 79),Z7782,Z1149⟩,⟨Z1946,Z5787,Z1946,Z1946⟩,⟨Z2770,Z6560,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z180 72),Z3874,(R Z7355 u44 44),(R u72 Z180 72)⟩,⟨Z1356,(R (R Z5310 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2236,(R (R Z6026 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z6694,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4294,(R (R (R Z7551 u44 44) u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),Z5442,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6184,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6850,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z983,Z4602,(R Z7674 u88 88),Z983⟩,⟨(R Z1760 u106 106),Z5602,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2604 113),Z6416,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3357,(R Z7042 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z7259,(R u1 Z39 1)⟩,⟨Z1190,(R (R Z5252 u15 15) u79 79),(R (R (R Z7811 u64 64) u104 104) u128 128),Z1190⟩,⟨(R u103 Z2019 103),(R Z5843 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,Z6594,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4196 u15 15) u79 79),Z7383,(R u72 Z286 72)⟩,⟨Z1394,Z5331,Z1394,Z1394⟩,⟨(R u45 Z2298 45),Z6064,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,(R Z6756 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4342 u106 106),(R Z7585 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5474 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z6222,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3103 u128 128),Z6872,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z1011 u28 28),Z4686,(R (R (R Z7704 u28 28) u64 64) u128 128),(R Z1011 u28 28)⟩,⟨(R u103 Z1809 103),(R Z5636 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2652,(R (R Z6448 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3455,(R Z7096 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,Z7307,(R u65 Z71 65)⟩,⟨Z1216,(R (R (R Z5270 u15 15) u79 79) u106 106),Z1216,Z1216⟩,⟨(R (R Z2052 u8 8) u39 39),Z5954,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2830 103),(R Z6624 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4227 u15 15) u79 79) u106 106),(R Z7503 u88 88),(R u103 Z345 103)⟩,⟨Z1444,Z5379,Z1444,Z1444⟩,⟨(R u109 Z2324 109),Z6096,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3005,(R (R Z6805 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z883,Z4386,(R (R Z7626 u64 64) u128 128),Z883⟩,⟨(R u93 Z1592 93),Z5515,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),Z6272,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3206 u128 128),Z6949,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5199 u15 15) u79 79),(R Z7733 u104 104),(R Z1041 u88 88)⟩,⟨Z1846,(R Z5692 u106 106),Z1846,Z1846⟩,⟨Z2672,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2672,Z2672⟩,⟨Z3528,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,Z7327,(R u65 Z118 65)⟩,⟨Z1327,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1327,Z1327⟩,⟨(R Z2162 u44 44),Z5992,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2861 u64 64),Z6658,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4248 u15 15) u79 79),Z7527,(R u14 Z465 14)⟩,⟨(R u29 Z1473 29),Z5411,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),(R Z6140 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3035,(R Z6829 u28 28),Z3035,Z3035⟩⟩,⟨⟨Z932,Z4502,(R (R Z7652 u88 88) u104 104),Z932⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5549,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6374 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,(R (R Z7000 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z1117,(R (R Z5217 u15 15) u79 79),(R (R (R Z7753 u44 44) u64 64) u128 128),Z1117⟩,⟨(R u45 Z1879 45),Z5739,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2731,(R Z6524 u28 28),Z2731,Z2731⟩,⟨Z3594,(R Z7204 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R Z7242 u28 28),(R u65 Z26 65)⟩,⟨Z1158,(R (R Z5238 u15 15) u79 79),(R (R Z7796 u64 64) u128 128),Z1158⟩,⟨Z1957,(R Z5800 u106 106),Z1957,Z1957⟩,⟨Z2774,(R (R Z6567 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R Z7362 u104 104),(R u65 Z221 65)⟩,⟨Z1360,Z5315,Z1360,Z1360⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨Z2947,(R (R Z6708 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4304,(R (R Z7560 u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨Z1500,(R Z5457 u106 106),Z1500,Z1500⟩,⟨(R u80 Z2468 80),Z6196,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3081,(R Z6857 u104 104),Z3081,Z3081⟩⟩,⟨⟨Z988,Z4612,(R (R (R Z7681 u64 64) u88 88) u128 128),Z988⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R Z6424 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3382,Z7082,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7267 u104 104),(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),(R (R Z5256 u15 15) u79 79),(R Z7818 u44 44),(R Z1196 u88 88)⟩,⟨(R u103 Z2023 103),(R Z5847 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2810 u39 39),(R (R Z6600 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,(R (R Z4206 u15 15) u79 79),(R (R Z7396 u64 64) u128 128),Z300⟩,⟨Z1402,Z5347,Z1402,Z1402⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6072 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2990,Z6766,Z2990,Z2990⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4352,(R (R Z7596 u64 64) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1535 93),Z5479,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6882 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1019,Z4702,(R (R Z7708 u28 28) u104 104),Z1019⟩,⟨Z1819,Z5642,Z1819,Z1819⟩,⟨Z2660,(R Z6458 u88 88),Z2660,Z2660⟩,⟨Z3489,(R (R Z7110 u88 88) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,Z7311,(R u1 Z90 1)⟩,⟨(R Z1226 u8 8),(R (R Z5274 u15 15) u79 79),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2056 u8 8),Z5964,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2835,(R Z6632 u44 44),Z2835,Z2835⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4232 u15 15) u79 79),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1452,Z5384,Z1452,Z1452⟩,⟨Z2329,Z6114,Z2329,Z2329⟩,⟨Z3012,Z6809,Z3012,Z3012⟩⟩,⟨⟨Z906,Z4418,(R (R (R Z7635 u28 28) u88 88) u104 104),Z906⟩,⟨(R (R Z1628 u28 28) u64 64),Z5521,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z6288,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3211,(R (R Z6958 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5204 u15 15) u79 79),Z7739,(R u93 Z1076 93)⟩,⟨Z1853,Z5699,Z1853,Z1853⟩,⟨Z2676,(R Z6498 u28 28),Z2676,Z2676⟩,⟨Z3545,Z7174,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R Z7338 u88 88),(R u65 Z128 65)⟩,⟨(R Z1333 u28 28),(R (R Z5298 u15 15) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2217,(R Z6000 u104 104),Z2217,Z2217⟩,⟨Z2867,Z6666,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z475 12),Z4254,(R Z7532 u44 44),(R u12 Z475 12)⟩,⟨(R u93 Z1484 93),Z5415,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6148,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3042,(R Z6833 u28 28),Z3042,Z3042⟩⟩,⟨⟨Z941,Z4542,(R (R (R Z7659 u64 64) u88 88) u128 128),Z941⟩,⟨Z1712,Z5556,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6386,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3325,(R (R Z7008 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z1121,(R (R Z5221 u15 15) u79 79),(R (R Z7762 u64 64) u128 128),Z1121⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5750,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2743,Z6536,Z2743,Z2743⟩,⟨Z3615,Z7213,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3689,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1167,(R (R Z5243 u15 15) u79 79),(R (R Z7800 u44 44) u104 104),Z1167⟩,⟨(R Z1971 u104 104),Z5807,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,(R Z6574 u44 44),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z255 14),Z3882,(R Z7371 u104 104),(R u14 Z255 14)⟩,⟨(R Z1382 u28 28),Z5322,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2276,Z6046,Z2276,Z2276⟩,⟨Z2959,(R Z6741 u44 44),Z2959,Z2959⟩⟩,⟨⟨(R u12 Z567 12),Z4316,(R Z7572 u88 88),(R u12 Z567 12)⟩,⟨(R u29 Z1504 29),Z5463,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),(R Z6204 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3088,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z993,(R Z4656 u106 106),(R (R Z7689 u28 28) u104 104),Z993⟩,⟨Z1789,Z5616,Z1789,Z1789⟩,⟨Z2626,Z6432,Z2626,Z2626⟩,⟨Z3432,Z7086,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R Z7273 u44 44),(R u65 Z63 65)⟩,⟨Z1202,(R (R (R Z5261 u15 15) u79 79) u106 106),(R (R (R Z7829 u44 44) u64 64) u128 128),Z1202⟩,⟨(R (R u103 Z2027 103) u104 104),Z5854,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2818,(R Z6608 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R (R Z4212 u15 15) u79 79),Z7491,(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1408,(R Z5356 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2996 u106 106),(R Z6771 u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4358,(R (R Z7605 u44 44) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5499,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R Z6250 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6907,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1029,Z4728,(R (R Z7716 u28 28) u44 44),Z1029⟩,⟨Z1825,(R Z5656 u106 106),Z1825,Z1825⟩,⟨Z2664,(R (R Z6468 u44 44) u88 88),Z2664,Z2664⟩,⟨Z3498,(R Z7129 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7316,(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5976,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2844,(R Z6640 u44 44),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4239 u15 15) u79 79),(R Z7516 u28 28),(R u65 Z434 65)⟩,⟨(R Z1462 u76 76),Z5388,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6124 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3026,(R (R Z6817 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z921,(R Z4442 u106 106),(R (R Z7640 u28 28) u88 88),Z921⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5531,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),Z6352,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3235 u64 64),(R (R Z6974 u88 88) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1091,(R (R Z5208 u15 15) u79 79),(R Z7743 u104 104),Z1091⟩,⟨Z1860,Z5716,Z1860,Z1860⟩,⟨Z2680,(R (R Z6506 u28 28) u44 44),Z2680,Z2680⟩,⟨Z3563,Z7178,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R (R Z7345 u28 28) u104 104),Z141⟩,⟨Z1345,(R (R Z5302 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2222,Z6008,Z2222,Z2222⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6674,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4266,Z7537,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1488 93),(R Z5424 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6156,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3046,(R Z6840 u104 104),Z3046,Z3046⟩⟩,⟨⟨Z957,Z4574,(R (R Z7663 u88 88) u104 104),Z957⟩,⟨Z1734,Z5573,Z1734,Z1734⟩,⟨(R u49 Z2586 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3333,(R (R (R Z7015 u64 64) u104 104) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z1140,(R (R Z5225 u15 15) u79 79),(R Z7770 u104 104),Z1140⟩,⟨Z1930,Z5759,Z1930,Z1930⟩,⟨Z2750,(R Z6544 u44 44),Z2750,Z2750⟩,⟨Z3619,(R (R Z7227 u28 28) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38669 ok38669)
