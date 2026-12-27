import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s41151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 90169885884436) (lf 57349)) (node (lf 121508719730829) (lf 1008913531800387648) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806208975238779568176) (lf 7896125284738862252062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214430691536) (lf 9932333076) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1122313) (lf 3211625) (lf 130855037943876) (lf 1122313)) (node (lf 57727112241189) (lf 864786795630952494) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053954476615417994) (lf 139649520484396) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1621353597059760168) (lf 1269864) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 3154370575) (lf 116557896908867) (lf 101162049536048) (lf 3154370575)) (node (lf 61026184060943) (lf 7895990173451506008088) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 123158187999296) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 138005084799024) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822122132367603810436) (lf 918826693899681832) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288703129) (lf 9371756723147742019612) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 1071941932593037320) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162371) (lf 138005084799080) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3293509) (lf 108861718052886) (lf 1597575)) (node (lf 999903581552459918) (lf 702645114417414168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 9371720700947792756776) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 137998642249748) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325701) (lf 3277173) (lf 130856380121176) (lf 92919001325701)) (node (lf 57728185999369) (lf 954868683783176256) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 7084360467899201519662) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 137999715532836) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114908697059465) (lf 10201096216) (lf 140750776762438) (lf 114908697059465)) (node (lf 35737416622121) (lf 7527136356769936703512) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308436063486623764) (lf 7896161332227578953792) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577880279) (lf 891820488761327684) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532435) (lf 918828892922937388) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 9371900838335818137628) (lf 1548459) (lf 1548459)) (node (lf 1843417) (lf 747682759690207244) (lf 1843417) (lf 1843417)) (node (lf 3211529) (lf 9127198728) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 11006246948) (lf 9463472261)) (node (lf 95119098552453) (lf 10470162460) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 117659019165736) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 891797948437413910) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888523) (lf 3506557) (lf 7305658340891777351716) (lf 24740957888523)) (node (lf 15772016811) (lf 9371648634557661675544) (lf 15772016811) (lf 15772016811)) (node (lf 7449747531) (lf 8265060175009817395246) (lf 7449747531) (lf 7449747531)) (node (lf 16040943791) (lf 891803996086911014) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412501) (lf 6641539521041959993372) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 137998775836694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248755897) (lf 936857584546742342) (lf 17248755897) (lf 17248755897))) (node (node (lf 48929945329673) (lf 13087703092) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575917) (lf 7527046288075924013086) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1130534357749841932) (lf 2056395) (lf 2056395)) (node (lf 3490077) (lf 74773770403848) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 12348489776) (lf 1543626759)) (node (lf 10847144907794660253730) (lf 810740301567524904) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14564335813) (lf 7822203208151649861676) (lf 14564335813) (lf 14564335813)) (node (lf 7986864231) (lf 1269808) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293082253) (lf 94567664025635) (lf 891802893152731172) (lf 95118293082253)) (node (lf 130303739125925) (lf 7822176175558769311768) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712333) (lf 7896071253637961613364) (lf 1712333) (lf 1712333)) (node (lf 17181802704) (lf 140754334040102) (lf 17181802704) (lf 17181802704))) (node (node (lf 99516071190675) (lf 10603749406) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 7527046286976412385308) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 747682759421771784) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 1130534362313244752) (lf 2089087) (lf 2089087))) (node (node (lf 7969822186296669536392) (lf 14227767363) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 7822230222052832739358) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 882790748645785614) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326247) (lf 936825693676109836) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 114359142055956) (lf 548875)) (node (lf 990895282651873420) (lf 954875284275494988) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187618913452080) (lf 8265096195010743402526) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942183) (lf 1130494775867523092) (lf 942183) (lf 942183))) (node (node (lf 9740061028098481635332) (lf 3342697) (lf 114362497499206) (lf 9740061028098481635332)) (node (lf 31338833174537) (lf 12080775220) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 9371810775139363586092) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535279146) (lf 15973179502) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 96216999387271) (lf 123158389719136) (lf 972891874627551280) (lf 96216999387271)) (node (lf 131403384971431) (lf 7084360455804573614104) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 123158993305676) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 891813891691561016) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7822230220957885309060) (lf 954870334661230632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 117658213859356) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509781) (lf 1107970729612066824) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260675) (lf 1071986464089030764) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 130851950936086) (lf 7158066364012550996100)) (node (lf 352291) (lf 783709907710230552) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 7822203205952626606120) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 1130537656821645332) (lf 1925315) (lf 1925315))) (node (node (lf 10268844169) (lf 3252619) (lf 15972810856) (lf 10268844169)) (node (lf 101716168319113) (lf 1144030863249358932) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323533) (lf 112161863598126) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 972867689868099620) (lf 15906676941) (lf 15906676941))) (node (node (lf 936828446616682632) (lf 878307490654584856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1369129474381430828) (lf 9371810764144247308312) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 117112149942421) (lf 9371909865326282195008) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310421719) (lf 1130522266879852612) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963857191877664914) (lf 810743593928343587) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564843) (lf 6346436652957855711262) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 828747552983023628) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 9127657480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 118758262374436) (lf 10000375941)) (node (lf 125905424130181) (lf 1144000076923781148) (lf 125905424130181) (lf 125905424130181)) (node (lf 5839052807) (lf 7822338313941447966760) (lf 5839052807) (lf 5839052807)) (node (lf 16443613413) (lf 1130522263792844822) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3408255) (lf 828752495148138532) (lf 42334217805837)) (node (lf 26941055131661) (lf 6641539518842936737816) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747471) (lf 9371900848231422787630) (lf 7449747471) (lf 7449747471)) (node (lf 140203773485231) (lf 972868789379727398) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944596496403) (lf 13087506460) (lf 15944596496403) (lf 15944596496403)) (node (lf 93089501971846011145191444) (lf 7822131141761518780444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254355) (lf 138005084799003) (lf 65426915254355) (lf 65426915254355)) (node (lf 135256306548920) (lf 138001997692998) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10330573028832560988180) (lf 918833285130780707) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 9371720695450234617886) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 140754333827084) (lf 15101305037) (lf 15101305037)) (node (lf 3440927) (lf 972852293282758664) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 852016) (lf 4764917767)) (node (lf 127005338443943) (lf 954855489643642920) (lf 127005338443943) (lf 127005338443943)) (node (lf 118761216065732) (lf 98967589650476) (lf 118761216065732) (lf 118761216065732)) (node (lf 7986798631) (lf 13153894427) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 107214061830190) (lf 9076870031144286797860) (lf 112710479093893)) (node (lf 846771849111306380) (lf 6420241640352802766872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843409) (lf 7896125296833490157620) (lf 1843409) (lf 1843409)) (node (lf 7986896979) (lf 108862053597232) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136283283) (lf 918821190502998046) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 95667980976156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 828747552714588168) (lf 135804116164759) (lf 135804116164759)) (node (lf 210015244632126) (lf 118757658525784) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 237595) (lf 15033172003) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 105563719991326) (lf 4228243487) (lf 4228243487)) (node (lf 193520556769360) (lf 936833944174329870) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457327) (lf 82472901722126) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 135249863294996) (lf 1106053)) (node (lf 1288046537603203086) (lf 1008918479804039244) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 140750441922748) (lf 9371954882630858309662) (lf 140750441922748) (lf 140750441922748)) (node (lf 942147) (lf 882790749048438804) (lf 942147) (lf 942147))) (node (node (lf 92918464454791) (lf 3244397) (lf 17181491270) (lf 92918464454791)) (node (lf 26940786647049) (lf 1144013271063314484) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 9371864818334892130348) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 16509747227) (lf 16040943787) (lf 16040943787))) (node (node (lf 6420178585566483398790) (lf 711652306357305368) (lf 134148204068912) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 8264952076524132401176) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135158341) (lf 139652204838996) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 1130522266074546232) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830836387863) (lf 1144006672785104936) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845361676440) (lf 7822284264148849655836) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101272279) (lf 1130481581190922252) (lf 15101272279) (lf 15101272279)) (node (lf 3326211) (lf 1130537662861443182) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 738672805482364950) (lf 2483101701)) (node (lf 1400995) (lf 918817896531591192) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 98967321215016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 738675561106538518) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3449251) (lf 135255768875116) (lf 1006739467)) (node (lf 101166412497032) (lf 6420169582758764707864) (lf 101166412497032) (lf 101166412497032)) (node (lf 130306960629901) (lf 139649654702126) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 1071946881670430756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1543675923) (lf 963853888912908312) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 7896161310237346398232) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 8265105227498765598796) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896665) (lf 1130533261996294212) (lf 16577896665) (lf 16577896665))) (node (node (lf 1253401) (lf 864786790262095907) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 7527028273677414498334) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 936833944040112140) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 738665108900970504) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 17181212708) (lf 13221666949)) (node (lf 125906229436549) (lf 810734804009386014) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430036103) (lf 7896161319033439420456) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 1130534358420930582) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3539327) (lf 90166933192740) (lf 95117487743115)) (node (lf 26941055082509) (lf 7822131139562495524888) (lf 26941055082509) (lf 26941055082509)) (node (lf 1504262754050588742) (lf 105565196386356) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16040960209) (lf 1062940781927301158) (lf 16040960209) (lf 16040960209))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 6346436651858344083484) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 1130481580922486792) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 1130534361642156102) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 1008913530995081268) (lf 101715094462601) (lf 101715094462601)) (node (lf 499741) (lf 7527055295275178770462) (lf 499741) (lf 499741)) (node (lf 14832738461) (lf 10403037198) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 101164465455116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 2097200) (lf 11208302727)) (node (lf 1035923583082487970) (lf 810742500590780460) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 118761216065672) (lf 7896017206044386557996) (lf 118761216065672) (lf 118761216065672)) (node (lf 16040911015) (lf 13288824902) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 1335440) (lf 140748628820006) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 7527046284777389129752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 8265096207105371308084) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 118757658394672) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 963857187447791646) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 7895990175650529263644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 891797947497889800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099733975230) (lf 1130534362850115672) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286299) (lf 17047249022) (lf 1286299) (lf 1286299)) (node (lf 12953575583) (lf 123155906297886) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 137998239596558) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211569) (lf 130851414065166) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1153055654958497812) (lf 1597573)) (node (lf 105014031999119) (lf 1144030862041055299) (lf 105014031999119) (lf 105014031999119)) (node (lf 581699) (lf 7084324435803647606824) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 936833944576983060) (lf 1925349) (lf 1925349))) (node (node (lf 11342520455) (lf 3482023) (lf 130855843250256) (lf 11342520455)) (node (lf 57727112224777) (lf 14362476630) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531386380) (lf 8265105209906579554348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742765) (lf 2097307) (lf 7315742765) (lf 7315742765))) (node (node (lf 783713206245908614) (lf 783709901133471768) (lf 8781623064364780814404) (lf 783713206245908614)) (node (lf 1071961176664260750) (lf 116558433779736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 7822338327135587500096) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975162455) (lf 1130534360702631992) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118207768879251) (lf 810742495423397932) (lf 118207768879251) (lf 118207768879251)) (node (lf 516123) (lf 8265060165114212745244) (lf 516123) (lf 516123)) (node (lf 15101272277) (lf 1130485979237498892) (lf 15101272277) (lf 15101272277)) (node (lf 3482023) (lf 81372987424776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 140747555078166) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 756690508969213980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931077) (lf 8264952085320225423400) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 137998776008726) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3391869) (lf 135256305746036) (lf 11476787339)) (node (lf 11745468587) (lf 7526974227183351070744) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 8265006131814288850990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 137999849750566) (lf 8523735143) (lf 8523735143))) (node (node (lf 5570224147) (lf 1144021517937393688) (lf 5570224147) (lf 5570224147)) (node (lf 1482805) (lf 9371954879332323426328) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 9371954912317672259668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577667257) (lf 1130537660042870852) (lf 16577667257) (lf 16577667257))) (node (node (lf 31337759301641) (lf 918841538044854318) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 6420241643651337650206) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 137998105378828) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 7969741112153366380552) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3293529) (lf 118758396592166) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 954849992085504030) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13356277897) (lf 9371954888128416448552) (lf 13356277897) (lf 13356277897)) (node (lf 7449944167) (lf 11007123492) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835723) (lf 86871082819614) (lf 140748494602276) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 6420223625954293252120) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712209) (lf 123157382692916) (lf 1712209) (lf 1712209)) (node (lf 17181819116) (lf 1098969578946330662) (lf 17181819116) (lf 17181819116))) (node (node (lf 46731190509573) (lf 774706001822973982) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916265447573) (lf 9371702679952213475356) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 9127026696) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 208914994790460) (lf 1130522267685158992) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 119309428007049) (lf 13087801408) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 9371729702649489375262) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1130494775464869902) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 129751768203276) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 17181376568) (lf 13355835527)) (node (lf 1384489) (lf 954857688666898476) (lf 1384489) (lf 1384489)) (node (lf 614411) (lf 112161729380396) (lf 614411) (lf 614411)) (node (lf 1108016365720617126) (lf 14496235547) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7527046286980976582788) (lf 107215269789760) (lf 972868785957175334) (lf 7527046286980976582788)) (node (lf 26941189349391) (lf 95667712540696) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438002440724053245970) (lf 9371954894725486215220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679253) (lf 129752774836272) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108525670533) (lf 783718705078321192) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638497305) (lf 7527082315773431414812) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061472918) (lf 85221278810120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249067201) (lf 129752774836328) (lf 17249067201) (lf 17249067201))) (node (node (lf 1286173) (lf 954870336271843392) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 7896071241543333707806) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 1130534357884059662) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195187) (lf 1153040261392826382) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 9932505108) (lf 286725)) (node (lf 846763051944411276) (lf 1144019866924638272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047702584) (lf 8265060166213724373022) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 10403086356) (lf 843877) (lf 843877))) (node (node (lf 9740061028098481635332) (lf 3228009) (lf 134153572876356) (lf 9740061028098481635332)) (node (lf 31339370061863) (lf 918829991159496750) (lf 31339370061863) (lf 31339370061863)) (node (lf 1679437) (lf 7822284272944942678060) (lf 1679437) (lf 1679437)) (node (lf 197919140266024) (lf 2056296) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 87420906365067) (lf 116561319952468) (lf 1071957873766367280) (lf 87420906365067)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 139650862661696) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 138005219033136) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957885309074) (lf 918841537642201128) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 105563585773596) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 1130534357481406472) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 135250333057128) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3342661) (lf 114359276273686) (lf 1204363)) (node (lf 8191210140077751713934) (lf 711652313672171544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 6641611585233067819048) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1130533258775068692) (lf 1892547) (lf 1892547))) (node (node (lf 10268778629) (lf 3309941) (lf 134154915053656) (lf 10268778629)) (node (lf 101716168335525) (lf 1144019868133081152) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510062301381) (lf 7527082325669036064814) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726093) (lf 882795697320525860) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697043081) (lf 13087473688) (lf 1153040265822011472) (lf 114908697043081)) (node (lf 35737416605737) (lf 7822284261949826400280) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308434414017740820) (lf 8265096213702441074752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 936856485035114564) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171532423) (lf 918841537910636588) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 8265105201110486532124) (lf 1548443) (lf 1548443)) (node (lf 15101272217) (lf 1130494775330652172) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 101164197019656) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 101166076067876) (lf 10000343173)) (node (lf 125905692598437) (lf 864776900026302492) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 123156577386536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1130512368188047382) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 3539325) (lf 7969741127546529169444) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 6198817661073102192664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436432399) (lf 9371864819434403758126) (lf 5436432399) (lf 5436432399)) (node (lf 17114718439) (lf 1130512369261789222) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 878297595318222876) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 86871887822876) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 137999849668635) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753999134936) (lf 1130517868967493702) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 48932092846101) (lf 864790088797028387) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575901) (lf 7822194193255813709854) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 1098963530625744908) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 1098953083654111240) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 13153894448) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 11275468840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027366537) (lf 7895990184446622285868) (lf 14027366537) (lf 14027366537)) (node (lf 7449927751) (lf 2056240) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479126669) (lf 94568939913260) (lf 972867686445547556) (lf 112710479126669)) (node (lf 130304812884133) (lf 7895963151853741735960) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432081) (lf 8265006135112823734324) (lf 14027432081) (lf 14027432081)) (node (lf 7986913395) (lf 138001057775664) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235091) (lf 13087522846) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460773) (lf 7822194192156302082076) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415255) (lf 1130494775062216712) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975227967) (lf 1130537660848177232) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 972878684850667656) (lf 14228676692) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592303) (lf 7896017198347805163550) (lf 4362592303) (lf 4362592303)) (node (lf 193520556769360) (lf 1130511268139532302) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326251) (lf 7969930265536739541004) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 118757188632596) (lf 286739)) (node (lf 8117414155484147122316) (lf 963882476215304227) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115624304824) (lf 9371900839435329765406) (lf 106115624304824) (lf 106115624304824)) (node (lf 843843) (lf 85222083657748) (lf 843843) (lf 843843))) (node (node (lf 1188972293469052934) (lf 3457387) (lf 118760544075846) (lf 1188972293469052934)) (node (lf 57728185999399) (lf 864790094165835828) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 7822338316140471222316) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 16846274670) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938927759) (lf 139647641436227) (lf 1062963868517138480) (lf 96217938927759)) (node (lf 131403384971407) (lf 7527082313574408159256) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369477) (lf 139651667968076) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547861) (lf 1130512370469748792) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 963862685005930536) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 123155772080156) (lf 12953526441) (lf 12953526441)) (node (lf 14564384981) (lf 1130538755527983112) (lf 14564384981) (lf 14564384981)) (node (lf 3285391) (lf 1130534364192292972) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3293511) (lf 134150485868566) (lf 1089541)) (node (lf 417827) (lf 810731505474502680) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 7895990182247599030312) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 140754333892628) (lf 1925283) (lf 1925283))) (node (node (lf 11342585993) (lf 3277175) (lf 16375513192) (lf 11342585993)) (node (lf 101166412513444) (lf 5829873772398985314328) (lf 101166412513444) (lf 101166412513444)) (node (lf 130306960629957) (lf 116559910174766) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 90170356203556) (lf 15906676909) (lf 15906676909))) (node (node (lf 114358941237388) (lf 918841536568459288) (lf 114358941237388) (lf 114358941237388)) (node (lf 1369129474381414440) (lf 7822338305145354944536) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510599237781) (lf 9371954901322555981888) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310323415) (lf 107762542248004) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963853893275631750) (lf 11677319203) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564827) (lf 6420223629252828135454) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1130504670935449612) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 134149546344456) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11006705700) (lf 11074117765)) (node (lf 99517413499013) (lf 756691608480841758) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912794631) (lf 7896125290236420390952) (lf 6912794631) (lf 6912794631)) (node (lf 15906676933) (lf 85222218334230) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652997285959254020) (lf 3441023) (lf 882795691481890852) (lf 9887652997285959254020)) (node (lf 59926672416811) (lf 86871619387416) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449698375) (lf 8265105211006091182126) (lf 7449698375) (lf 7449698375)) (node (lf 140203773452463) (lf 1130522264866586662) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465171) (lf 878307490923020316) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 138005219033115) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753998905528) (lf 1062958374113345606) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 84122774184073) (lf 963869282075574307) (lf 84122774184073) (lf 84122774184073)) (node (lf 499765) (lf 6641611579735509680158) (lf 499765) (lf 499765)) (node (lf 15101304989) (lf 698140415144149006) (lf 15101304989) (lf 15101304989)) (node (lf 3473695) (lf 140746616012808) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 15838576688) (lf 4765048839)) (node (lf 127004935774343) (lf 963862688898400296) (lf 127004935774343) (lf 127004935774343)) (node (lf 972891882010476680) (lf 7084360466799689891884) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 6912794663) (lf 13154607172) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 98965710602275) (lf 828753594659766310) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 6641602569237720039448) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206673) (lf 8265060178308352278580) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 138001997414448) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 918841536971112478) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7084333436405832597532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1130504670667014152) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563640382) (lf 138003205652568) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 112160789856286) (lf 8523341871) (lf 8523341871)) (node (lf 123710025179345) (lf 972862741193359374) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506479) (lf 90169483231246) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 17181081620) (lf 1138821)) (node (lf 1288063580369010710) (lf 1144026463994478659) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 140750441922744) (lf 6420241649148895789096) (lf 140750441922744) (lf 140750441922744)) (node (lf 548899) (lf 1130511268542185492) (lf 548899) (lf 548899))) (node (node (lf 9731907719) (lf 3309933) (lf 118761215164496) (lf 9731907719)) (node (lf 57727649128485) (lf 12886081600) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 7896161321232462676012) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 16510050422) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 711652308504789016) (lf 17180721200) (lf 711647915559436422)) (node (lf 855780147877691534) (lf 9371756720948718764056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 123159664394326) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 138001058168888) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47830836371475) (lf 783720896249823267) (lf 47830836371475) (lf 47830836371475)) (node (lf 516157) (lf 7896071240443822080028) (lf 516157) (lf 516157)) (node (lf 1777879) (lf 698139315498287116) (lf 1777879) (lf 1777879)) (node (lf 3350935) (lf 1108016360619688046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 1153012774138593302) (lf 4630585349)) (node (lf 1466531) (lf 954846693550620696) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 7527082322370501181480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 747682760361295894) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3187075) (lf 17181802604) (lf 5033271307)) (node (lf 1400875) (lf 6641530511643681980440) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 7527136368864564609070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1098968479434702884) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 1008913529116033048) (lf 3422724115) (lf 3422724115)) (node (lf 16308936883) (lf 8265096191712208519192) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 9371954907919625748556) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896633) (lf 1071964473856475204) (lf 16577896633) (lf 16577896633))) (node (node (lf 13745439023113) (lf 864786790463569966) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 7895963155152276619294) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 972862741059141644) (lf 1827027) (lf 1827027)) (node (lf 3326231) (lf 7969732104954111623176) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3211609) (lf 11140464678) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 10604380190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 8265096200508301541416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1098963531296833558) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 83572547936280) (lf 1071946878650023972) (lf 112709673787531)) (node (lf 59926672416805) (lf 7895918115857467949080) (lf 59926672416805) (lf 59926672416805)) (node (lf 1504246260973486094) (lf 112162266251316) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 17248936145) (lf 1130533259983028262) (lf 17248936145) (lf 17248936145))) (node (node (lf 46731190542357) (lf 1008913529384468508) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 6420223628153316507676) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003847) (lf 698139315229851656) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056427) (lf 1098987171132375110) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 1144013269854871604) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 7822203200455068467230) (lf 12953559221) (lf 12953559221)) (node (lf 1008927826794610844) (lf 16845488142) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195173) (lf 114358605185036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 118759604551736) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 11543904300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118761216049288) (lf 8264952087519248678956) (lf 118761216049288) (lf 118761216049288)) (node (lf 16577781959) (lf 16845946950) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 1179715) (lf 828753597881057318) (lf 7527046280383705464964)) (node (lf 1062952877763625100) (lf 7822194189957278826520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 9371900851529957670964) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 138003205521456) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 1144001175226966046) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 9371729701549977747484) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1130512367248523272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099197104318) (lf 1130537661385048152) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302683) (lf 918839882200670272) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 139648580960286) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474265) (lf 1062934733740933134) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244337) (lf 135249460641806) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 90170020102166) (lf 1138823)) (node (lf 855771350710796430) (lf 1144030866671910996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 614467) (lf 7527046293573482151976) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1130517865612050452) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3178869) (lf 135253889826896) (lf 84122371432581)) (node (lf 31339370061833) (lf 15033565280) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249124496039062568972) (lf 9371909854331165917228) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 2097403) (lf 7315693645) (lf 7315693645))) (node (node (lf 783713206178758790) (lf 878297595049787416) (lf 1153040265016705092) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 117657945423896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 7896125303430559924288) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798732086116386390102) (lf 1130537659237564472) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 87421443301511) (lf 13087637548) (lf 87421443301511) (lf 87421443301511)) (node (lf 11584834534455200006170) (lf 9371864809538799108124) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1777877) (lf 10403020812) (lf 1777877) (lf 1777877)) (node (lf 3514795) (lf 82472499068936) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 1153040261929697302) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 774704907478728732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369674949) (lf 9371756729744811786280) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 1130504671606538262) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3416479) (lf 17181868148) (lf 13624270987)) (node (lf 11611234443) (lf 7822122132363240767512) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 9371810776238875213870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291503) (lf 1130504672680280102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 878288799225069596) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 6198817663272125448220) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 9371954913417183887446) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248985305) (lf 1107993270875504708) (lf 17248985305) (lf 17248985305))) (node (node (lf 48929945346057) (lf 954858784151855150) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 6641602572536254922782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 747672311913824264) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3342681) (lf 11140923430) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1144001176435408926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335815) (lf 95669054717996) (lf 14564335815) (lf 14564335815)) (node (lf 7986815079) (lf 11141341222) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720901) (lf 107212988088350) (lf 828752498369429540) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 6641584554839210524696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223437) (lf 139650057355316) (lf 6510223437) (lf 6510223437)) (node (lf 15973843152) (lf 1130537658029604902) (lf 15973843152) (lf 15973843152))) (node (node (lf 46732801187861) (lf 878296495940796446) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 6420241642551826022428) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617969311018801217558) (lf 10402988040) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 25502318652) (lf 114359612014672) (lf 25502318652) (lf 25502318652))) (node (node (lf 828746454143238280) (lf 13690830883) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 98966650126366) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 85221681004558) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 130851279847436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 114362363281476) (lf 11208417415)) (node (lf 26940786663461) (lf 1144008873016803372) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772262603) (lf 116559775957036) (lf 15772262603) (lf 15772262603)) (node (lf 197919140266084) (lf 14496784472) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1171471) (lf 112159850332195) (lf 140748629278758) (lf 1171471)) (node (lf 61026184060971) (lf 7084333434206809341976) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430150867) (lf 112163071557696) (lf 14430150867) (lf 14430150867)) (node (lf 7852679221) (lf 138004547862576) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136348821) (lf 878297596123529256) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953443865) (lf 7822230220953321111580) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 137997836943368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067201) (lf 138004547862632) (lf 17249067201) (lf 17249067201))) (node (node (lf 10478020865789331144716) (lf 963875879145439267) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1144019871287591070) (lf 8265006123018195828766) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1153045214564942040) (lf 1130538755930636302) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277107) (lf 82473304375316) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 101165002326036) (lf 548869)) (node (lf 990878240020267148) (lf 1144021520621748288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047702576) (lf 9371864810638310735902) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 827459) (lf 738675560972320788) (lf 827459) (lf 827459))) (node (node (lf 1188963496369373188) (lf 3260777) (lf 135253084520516) (lf 1188963496369373188)) (node (lf 26940786663433) (lf 954858788178526254) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 7896071249239915102252) (lf 44535388921925) (lf 44535388921925)) (node (lf 197919140249640) (lf 15838961772) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 96216999387275) (lf 117657408553027) (lf 936857579513495600) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 9371729699350954491928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309182611) (lf 116561923440716) (lf 16309182611) (lf 16309182611)) (node (lf 16443662549) (lf 882806692436803640) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230218758660702340) (lf 954855485616750627) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973658265) (lf 112160655638556) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287332377) (lf 1098963530357309448) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 138005219033192) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3162439) (lf 118757322850326) (lf 1597579)) (node (lf 303139) (lf 756688309945958424) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 95668786282536) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 1071941933398343700) (lf 1892515) (lf 1892515))) (node (node (lf 11342520453) (lf 3162487) (lf 135254426697816) (lf 11342520453)) (node (lf 92919941079177) (lf 954875280852942924) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 8264952088618760306734) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 891802896575283236) (lf 15906726061) (lf 15906726061))) (node (node (lf 79724123619464) (lf 864774695634100248) (lf 140751447851088) (lf 79724123619464)) (node (lf 11215908654132681343016) (lf 7896071238244798824472) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311307530389) (lf 9371900858127027437632) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783959) (lf 1130517868833275972) (lf 17114783959) (lf 17114783959))) (node (node (lf 711652314142883974) (lf 963864884029186092) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 2056381) (lf 9371909845535072895004) (lf 2056381) (lf 2056381)) (node (lf 1777817) (lf 85221546786828) (lf 1777817) (lf 1777817)) (node (lf 3293449) (lf 107761266884616) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3293523) (lf 108862657576996) (lf 11074084997)) (node (lf 99517145063557) (lf 918820095554846748) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 7822284270745919422504) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 936833944711200790) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888517) (lf 3359103) (lf 747687705076613156) (lf 24740957888517)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 7449747527) (lf 7896161322331974303790) (lf 7449747527) (lf 7449747527)) (node (lf 16040911023) (lf 936839992360697894) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 878300893853155356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 7084261378811794538524) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 138001057775643) (lf 1761367) (lf 1761367)) (node (lf 140753999134904) (lf 972886381565771846) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 48932092846089) (lf 864790088998453300) (lf 48932092846089) (lf 48932092846089)) (node (lf 532541) (lf 7895981169550786134046) (lf 532541) (lf 532541)) (node (lf 9224371956932425629850) (lf 1130537656284774412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 140746615554056) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 13959299120) (lf 4764852231)) (node (lf 10847144904496058220550) (lf 864783497096069160) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564237449) (lf 8264925065921484406828) (lf 14564237449) (lf 14564237449)) (node (lf 7449927719) (lf 12349300792) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 94567664214060) (lf 1071946878650482724) (lf 112711552868493)) (node (lf 130303739076749) (lf 8264898033328603856920) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206733) (lf 9371810779537410097204) (lf 15101206733) (lf 15101206733)) (node (lf 7852679251) (lf 107762541953072) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626131) (lf 864777994370547742) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 7895981168451274506268) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 85221278351368) (lf 135804116164807) (lf 135804116164807)) (node (lf 210015244697710) (lf 1130538760359821392) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 972878684850651272) (lf 14362001475) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592287) (lf 8264952079822667284510) (lf 4362592287) (lf 4362592287)) (node (lf 23623114840) (lf 891797947900542990) (lf 23623114840) (lf 23623114840)) (node (lf 3391789) (lf 8707800028486463782924) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 9932963860) (lf 548883)) (node (lf 1302559) (lf 963882476215304259) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 8265105202209998159902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942187) (lf 137998641790996) (lf 942187) (lf 942187))) (node (node (lf 1188972293469052932) (lf 3178861) (lf 130855172161606) (lf 1188972293469052932)) (node (lf 57727112241161) (lf 918833289694380084) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 7896125292435443646508) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 16375513115) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 139651064135806) (lf 140751447654448) (lf 96217938911371)) (node (lf 105015105872015) (lf 7822230218754297856024) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610195) (lf 117661971955796) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443547829) (lf 936849887965347896) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044108140563) (lf 1008898681950502947) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526425) (lf 139648446742556) (lf 12953526425) (lf 12953526425)) (node (lf 14564384981) (lf 140754333794312) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 1130537662727225452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3375437) (lf 135249997512726) (lf 872488965)) (node (lf 1351843) (lf 10201727000) (lf 1351843) (lf 1351843)) (node (lf 11953940565911115702338) (lf 8264925063722461151272) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990851) (lf 10403102742) (lf 1990851) (lf 1990851))) (node (node (lf 11342651529) (lf 3309943) (lf 16509747304) (lf 11342651529)) (node (lf 92919873962120) (lf 6198808653873847435288) (lf 92919873962120) (lf 92919873962120)) (node (lf 121509793800333) (lf 117659421818926) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 1062939682415673380) (lf 15906480301) (lf 15906480301))) (node (node (lf 114358941237384) (lf 954846689523949592) (lf 114358941237384) (lf 114358941237384)) (node (lf 1466419) (lf 7896125281440327368728) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 8265096220299510841420) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050111280365782) (lf 138001863475268) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963857191877664902) (lf 11677491246) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 2056383) (lf 6641584558137745408030) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 882790748511567884) (lf 1810635) (lf 1810635)) (node (lf 3277077) (lf 135249057988616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 134151425392676) (lf 13221601413)) (node (lf 125906229502117) (lf 774706006990356510) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 8265060171711282511912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 137998776467478) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 891802890870849572) (lf 9887797121270128132100)) (node (lf 59926403964941) (lf 7084261376612771282968) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449698319) (lf 9371909855430677545006) (lf 7449698319) (lf 7449698319)) (node (lf 1144045712696983726) (lf 91269867831334) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190509587) (lf 918841536836894748) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740197) (lf 8264852999531353325596) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 698134917183275016) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753864687800) (lf 1130533262130511942) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 101715094462613) (lf 963869282075697204) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1130485979371716622) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 81373255860236) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 16375513136) (lf 9597689991)) (node (lf 127005338427527) (lf 1144006673993547816) (lf 127005338427527) (lf 127005338427527)) (node (lf 114362498449544) (lf 7527082324569524437036) (lf 114362498449544) (lf 114362498449544)) (node (lf 16577847527) (lf 16845930564) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 98965710725172) (lf 91266444820518) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 94568200896536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712273) (lf 9371864822732938641460) (lf 1712273) (lf 1712273)) (node (lf 16443662547) (lf 114359611818032) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 954849988058832926) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 7527055294175667142684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 882790748243132424) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106334) (lf 1130533263338471512) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 221203) (lf 15033983072) (lf 221203) (lf 221203)) (node (lf 8523341855) (lf 116558836432926) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490649) (lf 1130522263255973902) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522863) (lf 108861181181966) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 738671705970737172) (lf 1204357)) (node (lf 1288063580369010702) (lf 963886874261880899) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 140750441906360) (lf 6641602578033813061672) (lf 140750441906360) (lf 140750441906360)) (node (lf 106994141370981130044981282) (lf 891797948303196180) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325703) (lf 3342701) (lf 13959495760) (lf 92919001325703)) (node (lf 31338833158153) (lf 13691387980) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124497688531386436) (lf 8265096202707324796972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 16846340214) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 878294296514854936) (lf 7969885260326791331908) (lf 783705509597364358)) (node (lf 1071961176664260774) (lf 105563317338136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 139652339056726) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 1130533261190987832) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 783720904101576748) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 499739) (lf 9371810766343270563868) (lf 499739) (lf 499739)) (node (lf 14564384921) (lf 1130484879725854732) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 1130538762373087342) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 891795194289455126) (lf 1409392645)) (node (lf 1351717) (lf 1143997877900525592) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 7822230227550390878248) (lf 14295867589) (lf 14295867589)) (node (lf 7315726437) (lf 1130494776001740822) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3219847) (lf 135255903092846) (lf 9597722763)) (node (lf 3154485291) (lf 85772107743256) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 7822284274044454305838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 1107975678689460260) (lf 8523735147) (lf 8523735147))) (node (node (lf 5570207763) (lf 1143997876691820568) (lf 5570207763) (lf 5570207763)) (node (lf 16308920467) (lf 9371900836136794882072) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 8265105231896812109908) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001689) (lf 1130534361507938372) (lf 17249001689) (lf 17249001689))) (node (node (lf 31337759301653) (lf 878307492130979886) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 8264898036627138740254) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1130522263121756172) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 1153011673687425032) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3227993) (lf 101166210285606) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 864777999537930270) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027382981) (lf 9371900844932887904296) (lf 14027382981) (lf 14027382981)) (node (lf 1099008066820014244) (lf 1130537656955863062) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95118293049483) (lf 107212585435160) (lf 1098968476816900132) (lf 95118293049483)) (node (lf 59926672416781) (lf 9371657641756916432920) (lf 59926672416781) (lf 59926672416781)) (node (lf 1504262754050588686) (lf 116560312827956) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 17248919761) (lf 1071947981182058534) (lf 17248919761) (lf 17248919761))) (node (node (lf 46732801155093) (lf 1144021518205829148) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 92369446043676) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003799) (lf 1130484879457419272) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852630077) (lf 1130537660177088582) (lf 7852630077) (lf 7852630077))) (node (node (lf 119307280490633) (lf 1144021519816441908) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559213) (lf 7895990176750040891422) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 738675560569667598) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 118756651761676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 12348883000) (lf 10134610055)) (node (lf 1035920284480454790) (lf 864785696119324716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 630859) (lf 9371756731943835041836) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 13959913552) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582794) (lf 1597584) (lf 1153030367398641702) (lf 7527046286980976582794)) (node (lf 1433647) (lf 7895981166252251250712) (lf 1433647) (lf 1433647)) (node (lf 7718232147) (lf 8265105214304626065460) (lf 7718232147) (lf 7718232147)) (node (lf 9224480056519836713138) (lf 10402725936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136316053) (lf 774711505823563816) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542185) (lf 98966515908636) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 1130517864806744072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9408965512754617893054) (lf 1130538760896692312) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269907) (lf 918841539252813888) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 7527136360068471586846) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474257) (lf 1130533258372415502) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309873) (lf 17181032462) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 10066722838) (lf 1204359)) (node (lf 999886538786652302) (lf 1008923977362178134) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 680003) (lf 7895981175048344272936) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1130522263658627092) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3195253) (lf 17181573200) (lf 92918464454789)) (node (lf 57728186064937) (lf 17046831230) (lf 57728186064937) (lf 57728186064937)) (node (lf 130305886871749) (lf 9371954890327439704108) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693613) (lf 747687708499165220) (lf 7315693613) (lf 7315693613))) (node (node (lf 79724190736521) (lf 810731499300347928) (lf 1153035867104346182) (lf 79724190736521)) (node (lf 26941189365801) (lf 123155503644696) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 8265060184905422045248) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684411689229664342) (lf 1130538758749208632) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 118208171548823) (lf 864785690951942188) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 7896161312436369653788) (lf 1564861) (lf 1564861)) (node (lf 14564368537) (lf 738675560435449868) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 90169080578056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 140747555536918) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 783712106733486108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14295801989) (lf 105564391079976) (lf 14295801989) (lf 14295801989)) (node (lf 7852630117) (lf 882790749182656534) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 747687701318516772) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 7895909108658213191704) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 7822338317239982850094) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 882796796832153638) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 756694358065217564) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 6346391615862070296604) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 137997836312584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248985273) (lf 1130538759554515012) (lf 17248985273) (lf 17248985273))) (node (node (lf 48932092846103) (lf 963865983540813870) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 94568603549726) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 3440925) (lf 1153012773199069192) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 135251071254566) (lf 2617319431)) (node (lf 1368103) (lf 774711504548495400) (lf 1368103) (lf 1368103)) (node (lf 14027382921) (lf 7084333445201925619756) (lf 14027382921) (lf 14027382921)) (node (lf 7047274567) (lf 16845684774) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743109) (lf 92369916657704) (lf 8781478931584518651940) (lf 95117487743109)) (node (lf 90673421238057828838834188) (lf 92369177608216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 184724396580940) (lf 7527136372163099492404) (lf 184724396580940) (lf 184724396580940)) (node (lf 140753462198480) (lf 1107976778201088038) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 83418980840614172431630340) (lf 783713201077731358) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 94568469331996) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788950) (lf 16845438984) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 25502253116) (lf 138002668781648) (lf 25502253116) (lf 25502253116))) (node (node (lf 972861642219094152) (lf 13690830915) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 7084360459103108497438) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 137998239137806) (lf 17114587295) (lf 17114587295)) (node (lf 3211559) (lf 135249326424076) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 118760409858116) (lf 13355901063)) (node (lf 31338833174565) (lf 810743600102408238) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980235) (lf 117659287601196) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760168) (lf 16846094424) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2080497675) (lf 112159850332227) (lf 891813885987192880) (lf 2080497675)) (node (lf 26941189316623) (lf 7527055291976643887128) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309199059) (lf 116561118134336) (lf 16309199059) (lf 16309199059)) (node (lf 7852564565) (lf 130852286480432) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136283269) (lf 11275624488) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405154423310975000) (lf 7896017197248293535772) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777753) (lf 1062934733338279944) (lf 1777753) (lf 1777753)) (node (lf 2105569) (lf 130852286480488) (lf 2105569) (lf 2105569))) (node (node (lf 1279055281468424212) (lf 963875879145463872) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1581121) (lf 9371810767442782191646) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 698140415546802196) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 6124994653782087483412) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 107762072190996) (lf 548871)) (node (lf 990895282651873428) (lf 954875276826345539) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047669808) (lf 7896161313535881281566) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876647) (lf 747682760227078164) (lf 876647) (lf 876647))) (node (node (lf 1188972292462395396) (lf 3309929) (lf 17181474884) (lf 1188972292462395396)) (node (lf 57727649128487) (lf 1144009972528431150) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162635) (lf 8265006130714777223212) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 16846258284) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 117660831580246) (lf 140750776483888) (lf 87420906365063)) (node (lf 96218744414351) (lf 98966247473176) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 117661435084876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662517) (lf 1130511270958104632) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957683957892) (lf 954855485616971816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 116558702215196) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205854937112) (lf 1130537656016338952) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3219847) (lf 17181925480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3211591) (lf 10067181590) (lf 1597587)) (node (lf 319523) (lf 774702708455473176) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 7527055300772736909352) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1130534358286712852) (lf 1990891) (lf 1990891))) (node (node (lf 92919001391241) (lf 3211639) (lf 17181638744) (lf 92919001391241)) (node (lf 101716168335497) (lf 1144026465202847820) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724033677) (lf 105564793733166) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 1130512369127571492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936828446616682632) (lf 864774695835664408) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1369121227842879528) (lf 8265006119719660945432) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134704470319301) (lf 8265105220901695832128) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 972885282054144068) (lf 16577781975) (lf 16577781975))) (node (node (lf 7895918115861830975622) (lf 1144008871808360492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 9371954881531346681884) (lf 1564851) (lf 1564851)) (node (lf 190221015138330) (lf 137998104920076) (lf 190221015138330) (lf 190221015138330)) (node (lf 3326217) (lf 118756383326216) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 114360215797796) (lf 13221568645)) (node (lf 125906229469349) (lf 954848892573876252) (lf 125906229469349) (lf 125906229469349)) (node (lf 6912925767) (lf 8265006128515753967656) (lf 6912925767) (lf 6912925767)) (node (lf 6778560549) (lf 1130517865746268182) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932933) (lf 3383707) (lf 8781397866791225835556) (lf 42333143932933)) (node (lf 26941055131685) (lf 6420178589958019465240) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436399631) (lf 8265096203806836424750) (lf 5436399631) (lf 5436399631)) (node (lf 17114718383) (lf 1130517866820010022) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 7526983236581629083676) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 138001863180315) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153056760913395896) (lf 108862053875782) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10330428896601853558792) (lf 878307492533633076) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074925) (lf 8264916051025648255006) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1107970729880502284) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 1153035862943596552) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 14496235568) (lf 2617434119)) (node (lf 96218610196615) (lf 918826692624613416) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564335753) (lf 9371729710346070769708) (lf 14564335753) (lf 14564335753)) (node (lf 7986798663) (lf 16845832248) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 107213927612460) (lf 140748495061028) (lf 95118293049477)) (node (lf 130304812884109) (lf 9371702677753190219800) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432081) (lf 7822338320538517733428) (lf 14027432081) (lf 14027432081)) (node (lf 7852679219) (lf 138001863180336) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670547) (lf 878307491057238046) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 9371720694350722990108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 137997836484616) (lf 118211661586583) (lf 118211661586583)) (node (lf 210015244697662) (lf 140754334384208) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 9371756724247253647390) (lf 8523358271) (lf 8523358271)) (node (lf 23623114832) (lf 1130512367651176462) (lf 23623114832) (lf 23623114832)) (node (lf 3457325) (lf 1153040261258608652) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 134150351650836) (lf 77978150488493595035746308)) (node (lf 34636696838159) (lf 963882483530252364) (lf 34636696838159) (lf 34636696838159)) (node (lf 1153027620231151800) (lf 9371909846634584522782) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876611) (lf 1130504671472320532) (lf 876611) (lf 876611))) (node (node (lf 84122371432583) (lf 3195245) (lf 135253218738246) (lf 84122371432583)) (node (lf 31339370061861) (lf 954862086713409588) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 8265060173910305767468) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 16846323828) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 878287699444989976) (lf 140751984590896) (lf 96217938911367)) (node (lf 131403384938639) (lf 7896017195049270280216) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369429) (lf 123159530176596) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443416757) (lf 1130517868027969592) (lf 16443416757) (lf 16443416757))) (node (node (lf 17044108140551) (lf 1144006672784883747) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416524441) (lf 7527136358968959959068) (lf 12416524441) (lf 12416524441)) (node (lf 119311441764505) (lf 698136016963354636) (lf 119311441764505) (lf 119311441764505)) (node (lf 3318163) (lf 140754334613612) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 17181098006) (lf 1409359877)) (node (lf 1368227) (lf 864774701003046936) (lf 1368227) (lf 1368227)) (node (lf 11953940561512599404548) (lf 9371729708147047514152) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 16845553686) (lf 1990819) (lf 1990819))) (node (node (lf 6198790635083801870468) (lf 3342711) (lf 2097256) (lf 6198790635083801870468)) (node (lf 101166412513416) (lf 6346382606463792283672) (lf 101166412513416) (lf 101166412513416)) (node (lf 130305886822541) (lf 123156980039726) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 1130533259848810532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114358941221000) (lf 954870333587488792) (lf 114358941221000) (lf 114358941221000)) (node (lf 11289920812058490978322) (lf 9371864807339775852568) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 119311307415701) (lf 9371900864724097204300) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001717) (lf 1062957274601717828) (lf 17249001717) (lf 17249001717))) (node (node (lf 963857191810515078) (lf 13087653934) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 92369580261406) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 891797947766325260) (lf 2056413) (lf 2056413)) (node (lf 3211543) (lf 17180983304) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 135250937036836) (lf 11074183301)) (node (lf 125905692565637) (lf 783713206245113886) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909063) (lf 9371864816135868874792) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 1130533258909286422) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720907) (lf 3506559) (lf 972867685371478052) (lf 86321394720907)) (node (lf 33538393350181) (lf 7526983234382605828120) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449665551) (lf 9371954891426951331886) (lf 7449665551) (lf 7449665551)) (node (lf 17248936173) (lf 137999850209318) (lf 17248936173) (lf 17248936173))) (node (node (lf 15944596496389) (lf 954870333855924252) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740181) (lf 9371657643955939688476) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 1130480481410842632) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 1071965573368102982) (lf 2089211) (lf 2089211))) (node (node (lf 119307280507029) (lf 1008905279020367907) (lf 119307280507029) (lf 119307280507029)) (node (lf 499757) (lf 7084333437505344225310) (lf 499757) (lf 499757)) (node (lf 14832803997) (lf 9529679886) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 9395634188) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 16509747248) (lf 10134560903)) (node (lf 783718705347707014) (lf 783720902826508332) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118760544960648) (lf 7822230229749414133804) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040911047) (lf 13288128539) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 107214464483380) (lf 1098969576328527910) (lf 6346382602072256233604)) (node (lf 1062952877763674252) (lf 7084324427007554584600) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206673) (lf 7896161325630509187124) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 138002668585008) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 954870333990141982) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 7822203199355556839452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1130511267736879112) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106302) (lf 1071975468972752984) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 221195) (lf 17046683715) (lf 221195) (lf 221195)) (node (lf 12953575599) (lf 117658348077086) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 85221681463310) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 114358739402766) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 7969930269934786052116) (lf 1335429)) (node (lf 10551816850382935736334) (lf 1008922877850550356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 94569274638376) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1130512368053829652) (lf 1892581) (lf 1892581))) (node (node (lf 10268778631) (lf 3285391) (lf 129756331606096) (lf 10268778631)) (node (lf 57728185999397) (lf 14228258900) (lf 57728185999397) (lf 57728185999397)) (node (lf 12248998395249496195084) (lf 9371900847131911159852) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315742797) (lf 2097179) (lf 7315742797) (lf 7315742797))) (node (node (lf 783713206245908618) (lf 878296495538143256) (lf 1153035866970128452) (lf 783713206245908618)) (node (lf 1071952929991475342) (lf 112160387203096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 139653010145376) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975260759) (lf 1071957876786708536) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 87421443301523) (lf 878297596391964716) (lf 87421443301523) (lf 87421443301523)) (node (lf 516147) (lf 7896125283639350624284) (lf 516147) (lf 516147)) (node (lf 14564384921) (lf 698140415009931276) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 140754334629998) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 936831191234248726) (lf 2483134469)) (node (lf 29140078370853) (lf 711654512695427100) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369609413) (lf 7896017203845363302440) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 85222217875478) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3375485) (lf 17181818990) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 7084252369413516525592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 7896071250339426730030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 91269867372582) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422740499) (lf 1143997876692082712) (lf 3422740499) (lf 3422740499)) (node (lf 1089970077883973778) (lf 9371909843336049639448) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704470204565) (lf 9371909876321398472788) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001657) (lf 1098986071620747332) (lf 17249001657) (lf 17249001657))) (node (node (lf 48929945346069) (lf 918829986595848227) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 9371702681051725103134) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 85221547245580) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 747672308155727880) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3277145) (lf 114360350015526) (lf 1105927)) (node (lf 8412490009117514285188) (lf 918821195066474526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564253893) (lf 8265105207707556298792) (lf 14564253893) (lf 14564253893)) (node (lf 1892455) (lf 1130538756467507222) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093899) (lf 107212853870620) (lf 1107975676205858852) (lf 112710479093899)) (node (lf 59926403915789) (lf 6346436649659320827928) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504262754050555918) (lf 117659824472116) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 140753462198480) (lf 1130534359494672422) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 29139004465157) (lf 774708756708950046) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 7527028272577902870556) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 1130485978969063432) (lf 65426780905495) (lf 65426780905495)) (node (lf 25502318700) (lf 140754334302278) (lf 25502318700) (lf 25502318700))) (node (node (lf 119309428007061) (lf 12885426211) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559197) (lf 8264925058224903012382) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 747682759824424974) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 9396092940) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 135252279214136) (lf 11208351879)) (node (lf 1035923583015338118) (lf 918828891647868972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 876619) (lf 105564659515436) (lf 876619) (lf 876619)) (node (lf 15503777959) (lf 16846028880) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 105562780467235) (lf 1153035864956862502) (lf 7527046286980775231620)) (node (lf 26941189349415) (lf 9371720692151699734552) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839151123) (lf 9371909858729212428340) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 16845176880) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 878296496611885096) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 7084360458003596869660) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076770979996205891734) (lf 1130522262853320712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105599) (lf 140754334449752) (lf 2105599) (lf 2105599))) (node (node (lf 1269899) (lf 954868679756505152) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 7822284265248361283614) (lf 17114325167) (lf 17114325167)) (node (lf 141302345441489) (lf 1071941932995690510) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326257) (lf 828740400520232974) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 101165136543766) (lf 1335431)) (node (lf 999903581552459926) (lf 1144031961552699459) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 8264916056523206393896) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 85222084116500) (lf 1925351) (lf 1925351))) (node (node (lf 9731907717) (lf 3228021) (lf 14496366680) (lf 9731907717)) (node (lf 57727649128457) (lf 918839886764146752) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 98967723868206) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 90170355744804) (lf 7315497005) (lf 7315497005))) (node (node (lf 114908697059469) (lf 10200834072) (lf 1153040265150922822) (lf 114908697059469)) (node (lf 35737416622125) (lf 139648178307096) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544182333624451366932) (lf 9371864829330008408128) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114783987) (lf 140754334187576) (lf 17114783987) (lf 17114783987))) (node (node (lf 118207768879239) (lf 878307491996762156) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 8265096193911231774748) (lf 1548467) (lf 1548467)) (node (lf 14564368537) (lf 1130493675819008012) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 91268592222216) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 91270471270436) (lf 4630814725)) (node (lf 99517413531813) (lf 810733704497758236) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369543813) (lf 112161460944936) (lf 15369543813) (lf 15369543813)) (node (lf 7315693637) (lf 1130511268676403222) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3473789) (lf 6789149506826970382372) (lf 1155085)) (node (lf 11745452171) (lf 8264843990133075312664) (lf 11745452171) (lf 11745452171)) (node (lf 5436432455) (lf 7896125293534955274286) (lf 5436432455) (lf 5436432455)) (node (lf 17114718443) (lf 1130511269750145062) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161191059) (lf 878294296783290396) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864371) (lf 6420178592157042720796) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 137998641618964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443449529) (lf 140754334285892) (lf 16443449529) (lf 16443449529))) (node (node (lf 31337759285257) (lf 963877534318641198) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 7084324430306089467934) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 1071941932861472780) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 936823494652854280) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 17181229094) (lf 4764803079)) (node (lf 10846892702916925472774) (lf 783718703803252776) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564253833) (lf 7527055302971760164908) (lf 14564253833) (lf 14564253833)) (node (lf 7047274535) (lf 393243) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787525) (lf 107213659177000) (lf 8781532974780047196196) (lf 112709673787525)) (node (lf 95119232770189) (lf 7527028270378879615000) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 7822284277342989189172) (lf 15101206733) (lf 15101206733)) (node (lf 17181819088) (lf 1130538757541249062) (lf 17181819088) (lf 17181819088))) (node (node (lf 86321931657363) (lf 810734798842003486) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 7084324429206577840156) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 738675560167014408) (lf 135804250415303) (lf 135804250415303)) (node (lf 208914994790460) (lf 1071971070926241872) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 972878684850667668) (lf 13691805772) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864795044384964764) (lf 7527082316872943042590) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843297) (lf 1130504671069667342) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 17181016076) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13154189380) (lf 13356032135)) (node (lf 22542605918217) (lf 11678122030) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772246155) (lf 123156845821996) (lf 15772246155) (lf 15772246155)) (node (lf 1621353597059760168) (lf 851995) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2080497671) (lf 112163273441356) (lf 936849882931986480) (lf 2080497671)) (node (lf 61026184060967) (lf 7822203197156533583896) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 117660629778496) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 138004682096688) (lf 7852564533) (lf 7852564533))) (node (node (lf 6641530511650192507012) (lf 13087604776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703145) (lf 8264952078723155656732) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348821) (lf 1130533257969762312) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105537) (lf 138004682096744) (lf 2105537) (lf 2105537))) (node (node (lf 1279055281468424204) (lf 963877535526600768) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 11806208975238779568176) (lf 7822338308443889827870) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564909264) (lf 1130485979774369812) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178809) (lf 675621311187435540) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p41151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b439686270d994a6e4348886a533480443f529785fe098a2bcc4170c86145c21845778aee16cc2bc52958b1e4a4e27d8574a52314642184889901a222433e528f8cce155c226528da4ce017c44380890f4b21a43d2528b8082047492351f9844a47e2941c22725054a26113828b04ca484c34152878d9a1ddc3b85285802a00440d252838cbe019c13247b1912e1ec21b8c24502fa0db61b8839f06d94a060f583ed0ece44e4109527f8b8e17542fc518f80fe463a93ec19d0bb615d293dc16f0b9e14f293cc3c5079e31aa0d6c1ad200a070483941ad837e071480541a9835a00740d45043a4f2410c825829520e9410e14c82a1208549e67d48fa3052e3e7293bd0bb20a20d1c8095275845a012c129527387ca4792938c37906ea2c52937d26f201641cc0da9024a4df49bc80281bd1ff549be0e181b7203d49b609d817ea4d713a42d0925ca4d3008c06b88748fcf22643f352678cba1a02932c2b50609498e329825aa4c302d4077422187460e742eb822084ef0fd413b525f8276069a92ec77d0bfd496e41788bb106d45268a48304a4b320344444239844a00dc16b8238a4af04ec0c252558efe1b82929c38b24a31dfc209524f82f60daa926c6170c321b3436d524b816a0452924c0b50221491e05a80f2a48b04ec05a8028a487459c1dd86f3066d48ee0b3923aa48308bc33a8276a47f0fbc8d1523d883e171c2e484428c030e2c20945ff8c0216a42ff480b87362064405523b8b9e102291cc2eb05e60aec078420983e2082291bc38b081548d605a80f0a46707dc0f880f0a46313f437a522f913a209a916c881113b22d444e522b816a044a914c231057600a2913c3ef0815489620c806b0899228644b88a0a44708bc3388630a443099490fc1190f3d487604387d38fa6486e45a87a0a433220c3f9c8a90fe5485e33f921584c6484e08c887e908321a4420521191661fba907c01d0046044a906c2b90625482e45e884991622122904c6310ea21bc42e25207844a460411e48b987c610023cac8b90f2a481643685e4a4070f0c201442f882e10ba900c8b3104947fe8ff920120b609ec825520185260a1c81f51ffa08241a41409052a3fb089411c46ed8ea21bb28fdc4170c7210ba376c6ed0b8947e61a1863b007608ea8fbc6390d011ffe1be87db11661ffa8fac2b9017204428f9c13b0301125e23a849681f317741fc877281eb03d400980f8a3cb47942f251f18b9a10d425a51ef83d60fa40808214a3db138437051eb87e61d3c38f87790ee1473e1f191cea3d30f3c34f875ca3cf179c8f2c4050f0f21bc4388814843f07cc10f41fd87e61dca0c4c1e90bca146c0fe4183830600540c44415845a0114328835d05520962209c415073a104a3c2c00f0f0e1e128f1c68f0901114e03e8452a3c31d3c38f87710b661bd28efc5e723bb1da48edc8c510d51ede45887b690a7001c000885288a710842b7867308a547661fb8774a3af18ec11c453395b21af457345278a4e14cc2e251d58cb21a0a8e9c5cd097147463878748a39f0f142024857916621fa3c5c78b10ae161a8c3c1f1230d473609d81aa8eeb1d3c3ba4803912e200a8e5c41f045a014c01451c989f617128e3c35306c60eea8e2c5090b0d470e8e0868091470ae4174478f8f1e228a6fbcdf91bee17128e0d1bd110146fe4348820a37b22d43e951bb82761f66027836503091e4e3c987d8817b07dc05e48538b0e214c21851b9912e215a8c3c5c5074a082a3e2d1870f8946de3378677062946a68d487c4a2971acc18c47cb8f321f2a41cd14b107146d63a782770ce219d43ba51b38cea09d28d8c22f04ed46be0a081a4a35b04ec0d251ab87ba081a8d4c8c710d5469e0bc8167005146960b181730051468e15c8318840f173c10351a18b9a14ea8cfc42108a54676210867708a546160f89184a33708bc33b8276a3330f5c208519789f615028cac81f0f5322a43d451938b4a449a8c1c1f1230520d646388348f5b225c3d64891915222428c8c8b51039463e33b8274a31b001c000863f0d4210bc44888a9103d2136463884ca3171eec43647998f3220e23f2c8bb0fc9462689f886ca30f231c45b47978f2e213a8c2c5d123070f5c1045181904221a43eb517f87aa4592429c81d116a214a3e0c5d10f811dbe3a7876ea2fb1a048bdc81d116a22028bcc1f303ee044a8bbc7fd116222f28bac2b9062945ce3cd88c0a2e302fc34a9164a2df231445b516d87aa102a8b5c381226545a60748208a2cf08c411983baa2cb0ae41775163a29e100a8b0c8110f7722ec3dd515fa29e10028aec23f07b20ba28adc10f0441456621184250b89455e279855ca2ab051c37b853ca2a70ae41ec83baa2a307a40fe514fa27e20428a6c3db02da102243ac209040a0f6c0c2481782ea079208cc8b30fb5045e08b801b02311e763ce88168fdb1e743f647838f0621d430a5149a2921da28a5c8991199452646687e991321fa28a3c13b0051451607582eea28707cc110514189f614f289fc8bb117144f6407913b918e1f1289cc8cf0f9b21c43e648c5918e231289bc0bf05dd44d61bf913387a6102a898c3d905d544be202912d918a231c40747c183e203b41ee82088f371e6c3e0420783e205bc103440983e2081a203c4090726101a895c1e9078607f2894c1eb07ca084a893c0ad03c9) (q (ReplayFast.packedGroup 6 0xe8410453398c6a19ea99bc82123694cd61af8538a667220433d50e990861ee286fc3ef081d4376337919e8d0b018c26490e5233e19cc33790e921be1a1486e50cb80c21a0c865863904c9485690a91cca6631a0c867933121951a0e34191cca663197c8fb884f10fe04648e6903125724052997c1bd0aa22c6a996d19126572204301532987f24c9e2ee9142a18f13248cf866f218d4c9644386028d07046434150e58992467c33790e4a64705a40a253218c6e1a028dac03923694c7e2639046a63b190c218531ba2f610b286bd0cf0aa2435a98cc63910ad4c5e17e8262a6230f5c204529987e2086a86dd2990c05406e80d9044a17f0cc40a248b39166436c85f828721914be62e88204a5e71734967c53b255f16ec25a483f907e207a342c63910f91a0e43f86038d0a180c34152a18bae087280dd0490a9e406a94dc5dd04454a3e23e80bc9d4f3a9475385c4a45b43848608287219948868bd91f6a42b484c8fb51d7a3ee18e401e8881232210c28e6c06305fa197c13142c985920cf43f151b5891e47ea8b4c74d0dd61d2a8adc6370d0943169168702918f033c01448bb8bae450a45ac5cb040922ce45990d105064312459c28b053a42f2458c67104e522ae31c92668f5b1eb400748a980f64c4244cc289244121d60f8887490af197c42b48978c6a4a6a445c65f242921f632f92f890f707cc97947ff80ba1ffa43cc22f236921c603d91cc90df0164957486980d64a82433c419251d219611291d6892f136c24b421583d60852431c5d122d108f6112823c8477089411d41ff83d207fa0fdc1e903f510b620b842c8867105c219421783d6085a109c1eb042508460f5821084bf089c12f444d88321132131c22704c50986113826090330fd48ad47cf90321f3a3e1c8190f8520264388808906721c4437480d90e220ca15bc80d056d1e4640687908fef20343fb47a7901a1e9a3fcc8690ff11e36434878c90b321a442c482b90d220aa3d5c8690f551a2644c86889063226441847fd91621ff2403c8bb100d1f8e45d87e2905f22ec4174843918e210a3c4c8970f11218644b88aa907f22a441f432f916a0cba3fdc8b30ff51e0645987808d13222c344461590fa185242fc87b0c29217643c86148b4f219c2d3484790c2169a422c8630b4d210e42e85a6901321942d3480790be169a27cc84709f11fee42184f88ff3211427c439b90120e6a3f1c80707350cbe3fc832e8f131fec19742b78fc60ada007c789001d1e063c0800e8f1b1e3400747918f22003a93fc1f1259d16262c4927ea56301ac9584277845e09da931c22d24c548c63a892308473190411c51e38846478a8fcc29723f145b61f7916c83fb1d3c0fe414583ea051237ac7510de90b0e11882c28edb1d3c3b647718e9e1dc23b9c74f0ee509ce117827284e308bc138448188461202101c1f1040508160f88204841707c4105425b845a096a12cc22d04b10956116825484af08b412b426f845e09ba221c41f08851a4e3a98692866f08cc19b4507884a141a129c22d04a508760f9821c844707cc111421b83e6086a98ac3d10eb54c4e03d91b281f31d3c07c519b80fe466a988c22f0352042c137530f832e00a2986c10300514c2e153854284cb197c11387e104c90bce31c8821242d0bb617683a105e54c26039919ea60f169c1cd930710c9485e01e929090af0a1c90b48258cba209442b9266a60f21c44045305854e4c0e0388275845e19c413a53018672061297fc071054e46ca94dc29d0cfd209620c8825089a15140d55215850e089c8ea82ff2429485e11382ff242d208694d8820a5fb06ac97dc02302294afe31b867aa3b317648ec484f807a47dc8bd92908f674afc3d9455d8b4e213c2ae52f985161f8433452f7815e4bd60098114a5e708bc13b821a8f0b1e1441352f1845e19d413852698ba249a28d9c22f23654a4620b863925214bbe8b083fea5c7106497152898cbe4a22976c07d23394bae03f919c8863105c21852e9844e0992973c07b24814b9601781c101114b8e2a7844ca52f089c94b484f909e22c443052af8cbe4aba970c0b70b894b7e03c919ea5bb18e496dc6590cfd496631b9266911322243d3456ba4b21e9a2b2c56b0ac9149629285c490ef173429e400b8cc21a1c38e88a7115e22d440688770f6618540058194911f22d444752d98c86147438147ff85121ffc33452d785aa18fc24992caa5ab0d6419352d38046046a402c8c7100a0e6a968c3f30ef61042957c227050a4aba8c7c80d0f65150e117918e8a7f14fc2d58542a59b01ac96652cf8b9e0812908c5bb0b6a15c23edc3af06250d6690887da869f0d641a783baa59b4aac2568668a5971a1c35052c986be060a963c6230c4a00a2962c2f502294a8620c928f256212b6950882a893f12b424f85c48acb15942e252c38e3e18c2960c05f25554afe40688aea57b22d443b8614914b08bc13a478f8f1e2082046c8b31149022e045800101194aee20b803308614ae60e691cca56f02fc09752b58f761f1a90dc2c10775207690d881ca56700cc2bc4669844e19a413252b1844e19ac1325221844e06e4910808aa55f0bf413152ad85ea046a955c4190cce153422652a9910e19ea953c87f0cfd4a961fc92a38bba087a3f0c8890fc14a8643487dea53f20ac94dd29b0cf54a762da84b28c4f) (ReplayFast.packedGroup 6 0x533e06481fea99b05d41c281e0a9970ab41168029049218c2a64c6a30d5218c2a63c64b0c9214e2a62d1630eb9530e393844f0d8a53061348678a97f08c41178312a97b173c05d80b50b8a0e94104535b82fa4d6a21cc4e1087211caa5dc1a1034600a2a5cc1e9100d52de1b29492a96b0afc18c54b3883e108c25954b18bb6067410e54af8bb6067410f54ad87d61af48a454aba316179aa54c44f08d1529e074820aa94b16ec2da8574a9470854a50d1a90bc9527e2c79488a93b185c30f86b10db5526e05f80fb02555266380875f241652622c8c5d50b2217e2a4cc4f30b021482a4bc16d06d95256053812ea927194412d54918e4a1d2a18dc7250bb21dc218bc31b07520c5aa47c16f24fd51ee1ed947aa91b502c8f4548b89e6210a3b9c6c70ee552260b7853aa90f067c0f1477387ee1dcaa42d12d0ecd520e0718204a903140c0a25471871a51c2207c3d30702103aa3fc07704dd5196a3288bca8fb0fb43b4547b82da080a3dac64d04ad0c1618287b509a9507e0a3941ea8f30fbc8b553f7879a4fdc38087c3118651b2a3bc07b2359452e07d914a8fd71fac18254758706103aa39c64d04a91fae3e687eaa8e30f5c207546f81c64612a36c69f0ebd51ae3288748a8d3029c1c782b0893311d424c54678d661da2a32c8490a41518e35586a50c61518604d812ea8bf1bdc98a545d87ce1d9aa2dc37511714ff63bf93fca8b30f2c380875aa8af08fc1988366a85f0f74070820302be05ac04780a7245250baa2ac4450ae1514e06e9452a833168ca0c545381a200a2a28c5b50971513e277812ea89b2024460544ba2be1d6aa24c401288f453c3ae54458a7a16ec25c5443901a1252a0cc77d28315106072812ea87f11d424a543d82ea14f21a5c3cb06961d6aa1dc67104e150e636383f7062a01dc18c543789fe0512a1ac27f21d950ce084831290971f0c4255431871a102aa17c0e104060bbc174816b285550b617782e92857193412c542987a2509e34a875ca84b08fc1b4542387aa4fe2a10c4fb0ae5507e37b836aa83b0384101541b8efe5042a0cc4ef0bfd505e23a84d4a82b05d41b5541380ee00a2a08c38d0825503e036811aa81b1dfc208540b918220cc2f054098d5a039417742178202085a3e5c7cb09a94fce1fa93f2a80f0fb43b39139042920e623a8838a80b1af43b4517782a245421a5d177069520e63b4883909a9500e1b79401875e0baa9ffc17b08114ff61c18412a7f7202446753f987de10429fbc3c701924fd60ad81faa7e7042c45d47ed82160c623dac7ed1075071e3da81c6901b203446053f18ca209529f7c0e104111ed63dd87b4a7db013c12953eb84aa094c30b801104e54fa62e58208a6e3191c9b853e79452040451153e5808a095a9f1c28f26e14f8602c8082a6df06fc9b793df8fa6022a9eec1192561451e03a9146a7b719ac13153d9827a0cda9ebc25b01da060a9eac07724594b4e03a92d3035d4f4e018921d27454f462ed821ea79f197c99853cd810e1e944439266a79700bc972881d25214c7628e931ca79300cc94653c7910e19fa458c07711614f1632f8680a787197c8fb53c187ae102a9dfc65f00b24ef63cf93bb82324ba29dcc02f26b94ede0258256a76b15848cf53018c8e4c029d9c5db22854ec60258128a75f04b407a46ef8dde0cda9d6c80306f94eae03d88a4a753013c328836504b14e9e2b6919ea74b00b49ce53a38c764dc29d0c65300a6110a8f1c0b723c54e7e992808aa73b4c94043539b8cba00c49ccc63b27094e5e34882c2a72b00cc04453258f4a4c929c9c63b0cb2470c9b853918c764b6a444c889271f00b49c6c059010d4e2e09d835b03094e261518542a70f00b432c93859112021a9c1c7a5110e47529c0c1c501154dfe1688326a52f199494b537d86b609629bdc647085d1a4e23d8692a6f3021c9bbd21f04c54dd633b8272a2fb45f4217537380da047405a92e2a6e300dc16891fca6df00f41a1823aa6db019c97448479092211a9b5c65104b147068e08602a4330c9c90c8602a6d316a42ba53678c2e095a9b2c3d922c94d8e07284b6a6c306640a2535f8b6617e29aec51908614d6e387853ea6b3197c99b5357a38621929aac65304b14d4e1ea840b26a30ea4177534f8ca6095a9a6d0e10a9e1e2e3c588288f0b04c405880350f094d2e03781d1015d1e1620c878521c14d260228252a68f18ec8e1534582da4d0e1ed85d108114cde01f863b0cfe22048c891bd085e47f424182c525154cc631d8680a60300fc218823b0a124c0290ac65f242912f632f828d04c512de25b85ad09794c7e971930d804606aa971c66b00d604649628262a4bf1ab436d522d861e467633891b0a32b04ec986925e91630c3c458452ba44246d2292c52b0a49439631c9336a1c301a49714feb853a2b8a342c6851fd5434e2f290cf900e21b2866c2c10c611a1698f8684a08b14dc2214685a08a1a14038919ca18f0fc420846859fd64c7c34250c18c7e02c401c82d5019a46542174685a08e1a148608073218d432e29c81848d0b1a14867845f21c11a16342904721c201cc22c90cd0afa412c8659330a19b1324872919f050e19bc86946859166411c866807308b21a12870d22d2199433e86790e30d070a1c34150cda19a1a0c8705341891a47ea99fc635253d4cf63dd912aa677))) (q (ReplayFast.packedGroup 6 0xc0c1ac8dad1a9a364c31f80891b4209cc32b8db7053e5362044c28501110d660fb81f305aa0d642498c5f0cc6046c6b2466398be16e41d582730cea1dd435e8c9086b30b546b683591d7a09cc33b8f211e56017c31a829f270d0d6617f828518250c0e027804503ee07d48e5802b04f20c0c16a86631ada38444d08ebd05fe199402e832706b2098a4d0c27903ee07d48e582a31e0a3cac0df8659132b225c4a1c56b0115198e249863f0c4b4b5c44991bf085d0c0e13c804f008a07dc0fa91cb1b5a35346c9863f011236846db865929b102260fb81f305fe199402e82630fba46449dc8db30236363c26784c91b5e116c6d8403787460ed417785c303ea16c40fb8625006e08b411a91cb12b64de401484bb0606198c16a808929c636da331c4210b62170c25d83b503e20eac6dd8f891e5e3d2c33183151da20bfc4dc80c91285198e331803904f20a946be8f7900be53aa181ce8507460ed417785b10b8607dc0fa8037239612ec116802926f208d431283ab01120c54a6f40378c4a0e8c1da82ef03ea0eac0fb8303262e3be44d08037062a08bc01489951d5a535c6db4ead883e124c73549959df207c44a08dbb1d5a031ca7340379df207d40fb899526ae537c7c48ead05fe00dc768822f29ce00a2a6fc99503ee07cc08d81f503ee35941178029083e53ca9abc99503ee07cc6df83010236363a77ccef929be36ea98bc3030c4a0e8c1da82ef0b8607d41d585b103ee12ec20f8029045e0c544ab8d65132a3be49ab8dba9df30b4416a8eac9acb359418082fd1da935962e185b90b6216fc6eb82ff1bed255e0fb81f302350c0e31283a3076a0bbc2e181f5075616c40fb81f31df2369477e8e9f1aca0b5c25d841f005208bc18a8eb7132a0c0c08d8dda8c4b0e8c1da82ef0b8607d42d881f703e6189477c8da526f23a7c16b8d650976107c014822f12ae3adca728279262e08e477487d10cd601ac08c826305ea046c0808ddaa9cb08bc75b897505023bd26b2ce9f05ae07d40fb89a10922124c7768ee5083e00a41178eb708c63594156827f12e94de66d28ef907460ed417785c303ea16c40fb822d2396256c01484bb1dca09e421084930c7e00e477488ff085e02ac4118d650f4e53929abcda11b1e367417e82d31329256e0fa81f712b5265e6d082871b6d18964cb83a3076a0bbc9ab81f503ee189416982d51b3a08b48e58029084218746d7825704f24de46d884c71b1e45e4a65c0ab08d94de616a84211b5e07dc0fa82d31b3a472c6d685b10b8612ec6d083b507564de41898d8f05fa1a7c4dc537980d619ac9e38d4d006644d60fb81f302360bd49bc483ba43e021a312c99707460ed417793570b8607d42d881f70c4a12eca6589a129ea20ec9e3827929e2256e12b822d0c3a00a241dc3a3076a0bbc9ab89970c4a16c42e184bb29962684a7a84d901f61acc0fa83ab03ee07cc31794f7045a00a430e895b12ee096c23a913509aa267c41d83e50f9e0852a7bc1f503ee53dc01482ad12ed53de156897493470f9420149a183ea07dc4d089a3005153d6a7a8491091a36b2a7acdb109263c8aa65c3b503ea0eac0fb81f306262654a79802912ae532c4d054f383e6268c4ad94cb820237842498d8e8c5f07d40fb862f005225dc05588e68c5f18ac4ba462587460ed4177935703ea07dc20f91cb005253bc4ba86250c5702ac471462592ea18ac312862f03ea07dca6554f1a9e209ec1488d60a9e33a741428d5ea9df53bc14982871d3953be755827b1d994f1e0909178932f0e8c1da82ef26ae07d40fb8dbb1da2265c014822d1d5a0b4413d897507460ed4177862b0c4a18bc0fa81f711c602aca65531788b20ab26f9c0ab0559265e1d183b505de4d5c7688dbb0d6607dc0f9841f08423cbc7a580390cd601ac4cb8ead05a2191c13d91fd1be61f424cbc61d04ae265c7bc4df382324c5c13192ad1be5265e13c8ed108423d2c035866b083e3cbc01c83b503ce07c41d58639278e46fc4158431085e46d4226848909e6201c41b84d501f60bf418989430192265a9e3c66b278d53a60908110a6af07d40fb822f0052107c210861d26ae36ec7978f4b007253a4756825704f20a946be8f7929db017c32e94eb8c724e12a74c41f1e5e00e416894e79ef2239c2108f4b052621944bb87d701561e946be94e580be021a9abc5b10b86107c25d842101120b4c32089a329ca36b46d7803f26ae36daa72c41f006e124c79582d30842107c790864126af1974149935681131874210841f01120b544d1849309223c8c27688e6811307d40f88dad1b5e367431f825704f20a8c1528da91a9a36dc019805f0cba19fc440888723221e9421880890a1206c40df81811b25535e6df86db29ae538e6df8dbb0c6a0e8c1da82ef1b4a07d41d581f71b420c5417f899505a636741168029084236bca70c06b10ad26560fa81f7132e265401454d783ea07dc11794d70051537e1698d9ca9bb08bc0fa81f729ba09e414f8d4d008a00a430e8256a9bb07dc0fa91cb1b5a196411794d90052108430e8daf04ae0a9433f8d4d29b7221c019805f0f4a021aa6cc1f703ea472c6d68045009e35346c991d70cfe14744438dc30f4a194404581bf1b520a8c12a54d7884236bc2678d8f29ab13b48bc54d3832208423c5c54d0f164aaa12ac35d04a953461338269233d) (q (ReplayFast.packedGroup 6 0x35a60fa81f71b5e35c432e805f239636b401994ea9aa7356c6a980370da2398414f85c30b7216c42df8d691ae2360475393931e9d3606016829f00be35b404393831d6135c66ce8daf1adb017c9cd4d69806e1b44730829f03ea07dc8e58d691b5a36fc6d7803325ba017c1394d6983ee07d48e5829f1ada3ccc7a7865d1ad135b60fb81f523960a7c32c8e6b1ad300b48fb88870f4a357e043805f1ce1354e088845b1cf5157e2af919e9a9b0a4c9d141119cc207d40fb8d53022235346b691cb1abe0a4c9d191bd110207dc0fa91cb1abe0a4c30141119cc20a7c0888dad0c0600b414f8881110e46f43d293a30116021c75181c500be01747828f2127123af2088ce61053e07d40f881f7239604446ce863b0062180c4408887237a1e9411d808b067206c40dd81c11b2e364c028926c822335a40fb81f523960a7c99281f503e6022c0d881bb022135a614f91c12745354e6a98e609ac3017c2264d539aa60a7c9928d53053e35c4996829f006618e42139217086215e42848e650116021c0d88d6100ba07c476c92c91c0d3586043805f011606ec0d881f503ee08bc6b082a31ad2385402a8d809ad307c40f98d689ac307c40f9808b010e06c40dd805f1ac235a6a3b818306be394a6b0c5431c29354e6b886391a9a35a401c8dbb04f20a4c1438d5f1ac2362490b85791aa64ea46c24d89a366362432d88209b7736ec32b865b0cbe36246b091b323620a8c17a8d5f1d5b0b4490c4dbb807218e40fa81f10d02213c4408d53232246f4218857926e214246c28d5f06be013c0c34d718c7207d40f8829d1ae21a044278881110e46448de87a5270235346a9803926e210c42bc8d5f0a1236140278365030d35c614e932b0cbe197414e81f503ee46448de92170c06221c3d293811a9a35c46b08d5326e208bc6af804f1b0310840144c5f8d16488a60dc2811d3d304e0fa81f10b6216fc0c0933502fd22560fa81f30ac2069a444c6390c763b940298e9e8fef196c34047f584960ba23f8c1f503ee4b1a219c4331dd11f4630f86b08cc73ba42628eec88673bb42638dda86534f7c11c4037806e3982065c4270652481c2174089891e29da01bc0371d09020e02d81b3010500de1d183b505de00dc0448d5b0196011c73585b10b86011c25d82d50926027c53b40cb805635340238045008636b477c8d9d1b2636dc14988650fae46fc9a092911b62119c6d940899b36022401b802b07460ed417784330cc6017c06582251bde255c1878ecd050a19ac89a422580be18d414f93cc8197017c20c82d5005602c43f880b31e56014c0288eab1c3e089414882390fa21f543eb87810f521e94065814901051fc631a829f0cba2222331c02b0cc60b547a3829f0fea1f743f8832705ea255c6f291cd233a3b023fac6350b8607d42dc85b10b7e07dc8c891bd04723a9c8e58f210f47124c21746638b8616c422a84bb0cc6535416a8de1092613b453b466381663cac14f9325271d10ce16a8081006e00ac1d183b505de170c2d884b90cc61244a7a8f5b00a60a7c823822527461f443ea87d70fe61e9419382f512ae04a46f4805908664f82331c5c30b6212e416a808107460ed4177812f14ed10ce01581f114ee28ec472849129ea030c028878102923862194c1f116c216c42df815b02a2322c578859d0a75079e0fb81f3061e046a059c493218102263d18089053e3a02044c7a3006e1fd404484270cc6306a044c7f51a9a0b541d183b505de00dc1d5808906323a2401585c303ce07c42d881f3097635b431f92d70926224c44a8b6117821eac8df87f7086603ec17a80cd065202cc1f283c3042a1f1c3dd88070a2645423fac037013e07dc0f983b50756022408983188f470ed404482f5006e0e8c17787a300561fd462f8d4d008e01146d68ef91b3a18fc6094d7da37a1fc262fc2d5064e1fc444791bd25ae08e460dcc1b00a6011c6af4c1b9ada011475147f58b8616c46df8d8105aa011c25d8f330926306c04e8a768f47022417a803700561e8c77c87f50c82304e8fe87d50fe60c9a3d1c3b50756022418a803707460bbc02782f50056304c3d18c5e9af34a1471e47a383ee07d48e580870f461fcc19382d51b5a18fca6e8db698bf0bd46df82d524323df2609c1f703ea472c609808b0f421e8c8c887f300be0c9c16a8dad1b2636bc31f93b9085e36cc22d94f49827016c0fb81f5239607cc0d88c13034a1a1c6cb8e3d05aa124c8c64c1380be38947a781bf27123c5a3facef91b3a3ac419387f10fea223c3d292d71d460144702808b134307d40f981b1036604460d28e30811302240888e5884e715ac0434111822209cc1488663852635e2139c27301123a2477c82390faa1fcc18181f703e6046c6e84273822200dc0448e891df209cc6a6435980ba4a5a139cd9d0c8200ac14891fd237a220496d8db68223366c2d885c3006e011c25d83a3076a0bbc0448e890d0e3be40fb81f304e6044432082390faa22443f992d70d4253d418194e91bc10c0e18083268223011c0fb81f31d46124c62f8c1b060202740888dd484e7011c13c82731d46124c62f82ff0cc63a72139c047052609cc2498f2a84e709ec320827900861a1c01581f116c21a8444a8a770f26026c331823d15e2054470340899d1216c42e181f703ea472c25d8037009e01141d183b505de) (ReplayFast.packedGroup 6 0xe8c0f888d71b3639ac7408e710c720ec417483430192239a1d8c279054a396c0358264868739646c98e6a819700dc0888e61076a0e8c065822d045e0ba4a77897506860b449e3822f1b420eaca5f8d8f05fa25e21a1c1f1127a08b46ce80c91302138c46e40cb8222032c021802b1d0200dc73083431b3639ac7018d4d0fae46fc94884671cf50d0e0228e5881973a0473081f703ea00a406582870fe2229472d40cb806e13b446f403781963d6c31580370ce22294088862b045e265c0658f230c7236c473083b503ea0e8c0fb8279054e0a9478682e91ede411c9f191bd11020d0c014842111563d021a1d0471e1a0e8c1d88043013a38641b3834314e1032e088862b045e265c73081f503ee366c0658279054a36043c98f2b1d5636b62478d9380720b443238d7da3fa460421747938b8616e42d885bf1afa46d429588230cba1e4c6a68ea69afb3c84751865d14034d1c6a640cb9afa18ac01b86b3022208bc4cb825d01963c842638dba819707dc0fa862b045e032c01480371162366c2e185b10222265c25a848f025623fa065cd7d1cc2032c31585c30b6204441178997096a00dc4588d9b076a0e8c02282e9140246d441187931a9a37542638ea49afb3984065862b0b8616c4088822f132e12d46cd83b503ea0e8c0fb8421005201141748a01236a208c3c98d4d1cb1280602281f1231a2802065c62b0b8616c4088822f132e12d401b88b11cc2366c1da81f5074607dc795848f007235f42108029008a010c1748eab1c3e0b4432380ca9afb37bc044c4c71e8d00de088862b045e265c0fa81f1011209e415382a5006e36746db8dbf1b5a36a401f863b25ba22048c891bd086208ec8fc85090672364c0218186806f3984088862b045e265c0448279054a35f472980371ef23d2a01bc5c31cc2044431585b1045e265c25a808907460ed415282e904f235f472980371bd64302729c22f03ea07dc6c0c421014a00a26becdb11e463d7c7ad904726e2196431c91c2811339d4088862b045e07d40fb8089008a00a42108e5281133984088862b1f12170c2d8822f132e12d401b83b507460ba4860804323824dd417a8f9301123cac751918d1b0235f46a64f939f2636b28e0c5c30b6212d46f5518d9e560a4c7514deb9bd63624044c09f011136266c48f20a18307d40fb80290c3a18a43584f89858a256c7c48f6e92b701144ad4f899f12150c7a54f939b3a36dc6df8d93052619648eb851908be36ca7c4c4451bd63de616884c51d613dbe6d882d1208d394e73a8e71098a3a2271ec155293126e672c828f1cc918be4dc8d9a8c5718bc088862b08b239c2315ce610222394c1d183b505d218bc2e185b1096a38f43158d9a9e97170c2dc85b10b7e36bc1688ea69e5f37bc17e8ecc9e0b3a7417e8dd49da33a74a7791cd1d55265e0fa81f7083e011c014462f8c5e39d44bbc4c71ba118be31783a3076a394c17481111cc2170c2d8899712ee12d4315d4ef03e218ac500c0a5013e28e453380c914b918aea7781f503ee18aa4bbd4ef03ea07dc023862b80523964168862b12ed26e61688e58932f36846ce8db704f619ac03581f703e64f3c43f8119255a098a317c3a31ca639d473080370b720eac2d8841f0c5e36b46d08d9d132e01ac335803f098a36fc3678db723ee220443f9191237a04648fd886504c60c7c26d84110bfa2802317c9b907460ed472982e90b8616c420f84b5003239d40888e6103ee07cca7781130c5e3b441688ea29da3123c055898293730ed472985c30b62107c25a8e751cc20eac1898ed1137253bc7828ecd1d7a3c5e32e852a9e0b19ac17e8de11bde3be6143852a937326e424784c71bc13b462638d8e9ca739d40fb81f52396170c2d884b5022239846cd81f703ea08b40228029239639ac24788ff0156260c722ce5b050e3a0271ec4211ce125de0fa81f712ea25dc0144deb9b5e13146df4dbb9e6637844588ebc9b1313147994d85810e487c94b4d81a6fe3a8a088c1111d0135a614893709aa7013ca5b47d58a8a35822afc05908b637aa088ce611ab60a7c088803703ee07cc6a98d69005a157c3ea8d810cba017c6b69047098a131c7588dd5226a046c1878e9c9b030a7c2e185b90b6216fc75393d32726017402c8f4f1d8248b46f24d719e4235b475147d583ea07dc8e5846c8abf356c01b8e610222354c6b481f503ee157c3ea8ea9239611ca3eac29f27a64e4c02e80591ede3b240f38dea8abf00dc73081111ab635a43ea8e591aa600dc7308d5b022235a46b887d508420a7c0fa81f7045a472c014804f0abe3ccc70891d5005a220444391910f4a022c04181b1112a36022afc421005a0a7c2af8881110e46443d28d85236a022c04181b1112a39122afd2dd23ee195c32d855f1f2535c614f93251ae136160fa81f7045a472c014804f1c3246d47084d8183ea07dc7188e45239646d471e4d71805a022c9c780870362017402d88951c66079c6e547d5853e0b449d193d30faa1f5c02c805b0fe61e94193808b05ea06c444a89571b9535a614f8db31ad235c46ce80311b021e94443829f0c05360604580870362016c6c04d71853e35a421081f503ee08b432691cb005236b4015804f1b2635c404580830362360644a8d969ae31e843d29191110e4c7496e91f71b8636fc32d865f0d16371c6d086eb2445)))) (q (q (ReplayFast.packedGroup 6 0x357a296c0371d0a170c0f885b90b6216fc0fb9191237a14b473591fb090603dc16282e510ca363c753452d89b2020401b8e850b8607c42dc85b10b7e07dc32584af088603dc238852d058a0b944328ea71d66017c6d4c65d0c6e4e126b8c04b0092013401b81f31ae21e84043808b00be016c0d892851c8135c601b8d71232200dc31c8d8f1c2a3a949b7931d242e3c247a9873f1e89363e01b94ec911300dc74281f103ee3ba402f8c13010e1e843d29191237a221c6c78d9701ee22249334d97890612bc8fd8ee49b1f00dc74282c505ca219474f4c1383e207dc6094663803e00dc0fa81f30cc608bc6cb8d8f1e9e19646d492dd110e1e94043808b00ae016c0d881a51c8136a601b8e8503ea07dc790841f009a00a444c80572731363e01b8e8503e207dc02f80870f421e948de88871b5236bc4558f331b1e12bc43282c501ed36be32e8037009a47dc7994da9806e3a1426784c525ba35b46d2804d009635c26d2cd9b03e207dc6c480f101ee047c6d0c2e5208d366e25484af1e45365e11780371d0a07d40f881f7005600cc0188d8f1132133c6c480770052107c6b882e501ee12a42628f229133170c0f885b90b6216fc0fb8ea711323c826c7c1f103ee3ccc44c8eb09b1307c40fb8de111323752609c02b182521a608f91788cc7007c1da83ab062a21a47748efd099e198c6ed4c13806600c47728e9f113312bc17280f68cc707cc331811f022d21a6434801f11323a2249ec4af08d9226602e80371d0a07c40fb929710ae18ac3ef8639058a1e94043802b01ee12a42578d891e4521a600f80371d0a07c40fb8ec11daa35b474e82e5009603dc25484c51d89007e01b80cb00ae366c6c7807700ea007c43488991b423b047198ed5005a197426280871d8a1e7c3d29201110e438471884611d91226601b80cb1b1e01dc00f8d9b10d201d402b865f127a00b46d28daf1b2e371c6df94e1113218dc6d487331b8524f60658057006e197c9de808690d3032c02b8ef51b6e3b347be802d1b09007e742868b0196363c03a80771b36015c3688869003e24f417a80370196015c6cd8d8f00ee01d46d88c131b6e36846e3865d097a1bac08c8dc310fe4c82609c0cb00ae00dc01680870f3e04640658d8f00ee015c74084bd1cb5007e0658d9b003e00840408e850c62192c2364869806e19b44348f471b5e3b046098e4090d300dc6e3802d273a3b3472588691f05371e6cb8da110d2371a49ecd8f1d0a1b4404081f3127936c67a393a51b5d363e6cd8d8f1e8e379401b8daf271e1e9444380370c05363e6f78e851cb200b46c784cf098e36fc3688db09cb3032c02b8037273937be6f78e651d091e4e3688e848c5f1e4c3174e319d9a3b5496e8ebc9b37032c718807900fe015c01b8d9b1b6e37bc7668f2f1cb1366e03c807d00fe015c01b8d9b1bae372c6c78c13805a304c0434d9b80fe00dc6cd879f0232473472d4d9ba71e366a718c0cb00f201fc03e80371d6e376c77a8da51c6e4e3c609c79f02324a0a3d6cec505fa37a201bce8504f200dc3d68c130bf2032c03f8279006e304c2fc80cb0f5a01dc718829f1bde3d1c732c4cf098e3df43688f5a9c6300dc3d68279182617e406580771dd2376c26784c71dfa387e3688eec9827304c77a82991d3d304e14f82911d5500de01b8d5a93730e240d445f9809617e246ec64b083e3aa411785c303ea16e42d885bf03ee014472280291d4e01ec32e8e310376153c87088292372471422184a508e11e3e3c792d88fe3072c05745f98c9a0b9412b40378fe2396c038803704f2398406585f913711fc601b8e650506398201bc279006e304c46e80a30fe2229260dc4a92465256e08e80ca8f0b07c40fb80cb24661ab40774037806e1e14038806f1c6638dc1438e4a8f0b00dc0fa81f3034a38b22fcc2e512b510ce2d085f8806f00dc044c0110082032a01bce1f1e1a387c3c28279015e00dc08e8c1b031609e40fa85b90b7e07dc11791b3005210842bd868508660a4c0444f0d80e2306ea778ef518363ada70fc2790c9a095c1728e1e8f0b1e140918e1f8196304e03888dc8f0b118c0c582790b7216c42df80af08ce117402b806d00e215cc609853b1e963dbc326825705ca1e147958e1f1e8e3c347b44785844e197c1438ddb1b4a3bc477487851c153dbe2df85b10a7616e40c585731ede3de47c48f0d1d520a047b44f899e8e0a047524f799d460a047954f6f9c3e0a047024f4b8b7e16c429d85b9031615cc7648ec11d7a381c786c54f0a3206dc5984e7b83a24a149a5420f841e4c1a72cd38f243e097a729c3b5074607c40fb80f101ea012c1754e4583ea07dc117807f0051380e323803f243a47f26f5c2a10372022a6ddc59b08e1367613f865f2731255e03c8956907f20fc2174d938c6a0a3433f4d81a9d63c8a4cbc3d10eb926068f78975a27a100a49ec12f022d238e03f937490271f9c40940899bde02247ad48dd9c8a39823d6c7ad1d6e0a7c76647ad850a0a3477a47938d9e3a62317c1f31496170c1da85b9075616c42df831914be04046ed8de91bee3594262807f1bc918ae17f92d5252d0ec61418c2482bb1eb40ae4343900a21aa088c7250ae1032e088803708c6032c05580a51cc20ed40fa83a303ee0d0c014822d05d218bc4714343806e044422e8463019602ac13c8e61076a) (q (ReplayFast.packedGroup 6 0x3e24bdcdb51b6617120aec0b1006a05724bcc191042525de2f2895ba3b61d9a4abc57f22ad23762ee83f90ee1226623a85a6912b1c3ca1e4889875e0e7c11f82ea90df0c5418c80b5282521a61ec940106d120ee1ec8387047e5004a1247478e4a1d1a3e9c5d104111eb61fb86c70edd1e4e2a988068f0b1c8c96146ef87f2177407c87710d864b0a048c0e107ba08fc1c3915d05620ebc048809d06ce05949144683847e0ac2331c3f92535191e02582e504b5127624e84ab0b8918be0198639251a197431c92670066220443f9191240210c42c08d608b7f00c431d928c8b6304f437744bd80ba12f22afc63910424aca256d191237a4c02254c0512089032e037813b039606aa044d0e1095a4db202bc43508e500de3f08262802f005c6ad8057006e01b44ad403780ae022401b8e850126032c254808903ea07dc05585b1005210842af45b1875608bca5f89791cb6374417e8e6080af3a14044878500ae00dc2dc85bf00e601c404c809700da01bc2b983ab076a0c4c0f98a5f144a292c53581911c6e38cc17e8dca8a5b191c2d840578a5a117c02b45b1807e35f202bc01700ae356a041c64b009a12bc2cd844280af16c401b8e8508ca119c31780410106015c7a38ee91d823c8408e92151bc918be01b8e850196024c04c806d0c5d020e01b8e85076a0eac0208057015604740498313010625dc3d68eec8b633a14296807108ce032c020805712b6157e73a89771ce114b600b8d5a8953048c60d41e7807e191c8fe408383ea07dc4bc897b0051015e0f881f701de1ab4078402b805628ac0a98a3e8057056c0aa8a20803f208c3d3808a802f3a0400f80811d0a07c40fb852d0842005c02b802b006600c40178e451b36198c07b84551b41015e00b852d003e3a140f3805701061e4c74284211c8a01343688f228107007c29681e7084200dc2548e45009a012402580828953007c296801703ce015c01b81f503ee12a48e58455208e3d7c7768ec50c76170a254cebd0abe01740438ee51aca1a0a02bc03700ae01fc03c87d308aa021c75e93bf1bc1079e00b852d003e00dc74281f103ee109c0f385b10022015c03c87d309521b4407b82c505ca021c7018e9f1e0a1a0a3e9ceed10763b122d8c1e7002e3a142d887938da23b1402e87d3006e197c3c99135107737a441d886e8fa7387c74245b183ce18e421380170a5a108400f80370b623adc776805d0fa6012470593cb08b63bc23e9ce85095200dc0fa81f103ee00a407b822d058a380c74f45b18abe35942d88059010e1a0e3cf87a50232221c25e8e308b63375c2d885c380ba215a2afc0fb22f216c408f86591d8a01746c041e7803e14b42108e450096012431c8017006e3a1444a81e71c324b743688e2483cf00dc29684211c8a007c024804b0c72225403f801701023a140f8855f0f4246448de8d8f0b86079c3c9904710ca0b149d745c380fe0ed41d585c30632466a2e1c0fb0b85157e2108e450092012c31c889500fe021c04580590382157c0f385c3a5ba16c22afc0590abe37a22d8c5c30b7216c42df8df710d23d7a00bc52d003e00dc34187d300220134024804b002e22240f380830c72180c44ac01103e622044439191237a1e9421880870116016c0d88895250a37f244ac8991341020e0f98ea31c2218ec79986590cfe221c3d2808b010606c46bc4889809a012c0248421006e3a1444a8ea31c22378431d8059010e1e843d291bd110e08ec33f83470cb6196479b8f3b11123cca44ac04b009213642108081006e3a140f888dd23f6120c09680f5058a255c3d087a5237a221c43292dd23ee381432d931d1129255e04380591ba123760f988230f4e021c045805900b606c49428dca9133055411d48959d623ad475988898d161bac3249222802f007c3e9804900221a0c2968037002e021c045805d00b606c47038e33112a07047644017803e1f4c0258049009a005c341852d006e1e944438889113201746ce48998f4a221c3d09191084200dc7428ebd1c62381c345866f263a47dc76c865b0c923b74375863091133a8c9e18e9c8fa71a0c2968421003e00dc74281f503ee39143e98483095e222444c80870f421e7c8c881191b2e47ec7518ebd045a21bc01480791b1122660fa81f700ae0174014822d1d39222600f86830fa614b42108e45006e222474284af090600dc3d087a52322221c8fd93cf1d791f4e29684211c8a1a0c00f803703e207dc07b82c50fa621943eb87a51113021c02e8e5a8fa73a140fb81f101ee0b942108e45006e3a7c74e805d0cbe021c3cf87a50232221c43784bd23ee1f4a341c52d0842007c04080371d0a07c40fb802b006600c40178c131c8a198c25780f7058a0b9474e868324321f4e6c482f512ad198e7518e110c9a17e4172825b06b60aba296c01f01023a1433188890a5a00ac0198031005e22643e984d911ba12bc73548dd83e207dc07b82e51d46381432584430a5e11c23e9c081006e3a140f881f71b36369407b82e5208e3a8c702864b0886118429b88dd1d663b4490992588a5b14b46b880371d0a1f4c02f80870f4246446af8d8f890647ec6cd4d5f806e017c04387a1237a3a140f881f701ee0b1417288650da2411a3e9c0371d0a07c40fb8f410952306c08f80f71bca0b1417280591d4a021c3e988648a5b35c401b852d0f42) (ReplayFast.packedGroup 6 0x43b61f8916a852f0a5c87654c58f865312a1ac6c30edd4ebe35f93aea1a316f42d7853aa0ab0a247d19055051a41d285ed16108053ec67d890d1286a3f027d8cfb1051a0a6485e54e7878653960a99150a9c701b40388312a97f0ebc1a982ea9f6f0f641a694be9f633ec41408fb6a9bf110c9d0804d05d1507e1ec824b283d537600c8027030153662da80d501793f2e28087210e0e43327dacfcb05263ed2a6bd3ab1e6e086aa6ac5970aed533e46487669f7b3ef47e282871f954cd61e89334a85f02fca1754c591861d7aa5fc2e1077552f610f8075228552de1ec817701ce080aa53c0af2932010c101549f8b66087a925d24b0435526602080aea91349246b5829d1af549266b38ee305423bda8fad1f524920bbaa3bc3af05d151b6942806f015d514628385c48513514414582891f51514682d82a11f3d071e1e881c722a151161a883baa5ef01b497b543d8b2e4f6aa1bc14703c150be3cd8ddaa84b01bc0d5541f80820ba2a09c24d10d1102e1f8840aa6070c649818312a80301c445253ff85620aac9f7c07124814676038919ca7c7010c1b6539b87ee4e6a9f0c51b0eb5454e1fa91529c7b1aac71e4ec18b9e3b029efc4910eb94f6e978919b04de01ec2bb53d78b9a51129e9cb1d06f6310a43cc5dd07f221e29e6c33102760d9a9e5c3c50eb54f1e38a8d88a77f1acc92f53bd86ce0e9c90953b98b2e06740ef53af8d461a4a9d3c70f02ea0db29d2c23f05d94e8e2d2874ca7371b2c3648f6ea7331c34123836ca7271ab417646ef81f21afc377538f8d661c547625387809a14ea9c1c06d00ea07729bfceb311a14dee0509379848a0ac29bac5430aed4dc60cf84510aed4dbe2d585bb09754d762d281e0a6af2044202423384663df29a7c2b907ee1b1c3d68f4f0cea45d28a5d47d229608529a3d1731bb54cd689f87bb1bb61d7405f869526c94cae2d49450a64f0f64126870d06d14c7635986daa61f066c987531787f203ec9935309849a4bf6386836ca5b31bdc6f752d7832e50da3acc6f70d2a1d6296ad13d04254b2611f82aaa58f163c27d927aa58744fc3ae52ad83ea0cc48a9523387a248cc8a8529b8e1a1d228bbc10f22ed4a46125817106d949b68109023098a40a2934c177294d498e11a8366a49f0fa410a5233a2e64c523dfc7e70f7d48b6270925ea43f092c91a521d8dc61e3a909d143016a3bf2903c3d90d56093417851f98ba617128f0c16502ee00a28edd1610809476621a84b6a39b0f6c92751c58a3a475a8e1c3e307ca2f5a43cc87900ee4c9a8e0d1cf101e46fe89d91eea37302fc6ed518d886e3ba28c0c3af07420ed47a25179875e0e841b45177821a00a28abc161005144d658e8d1303222fc2866c3330de91e3e3c78dd0a18300bc0df82a12519415e1b4836b208b013c12b4f9386661c1c8f04f898b4a1d227c1c72523b13df619880289ef31c343a24f6f87b2454c8b383330c613da684e8ff5098e4242744c5cd086a3a2429c47eba3de0fa43f54f5f8d8e3caa76cc1751db13d6e133810f062d3d4e0b280289e9f0c5479b83189e974254823828120ad3d1e02684729e67102479982089e8b459c86683ba9e830f945f84f3b87c632ba79bc07711493cce02480f29e5f08242048049248d3cae3bb86de9e470fdc8d14f2186660eea786c41f084211a2388c43b0e221952732ce6506dd3b461ec8ed09e130fe48a18efd017202d41774f05849a0bb277ec21f228601d408a4ef5a27a0ffa778c04d08853bb62ee83f911ba087c8a1872500ea4bf2774c473261211a2772c07104dd3b7612582ec9db310d476ac59d0a7d3b461758ecd869a0eea764c89b0e053b162ee83f90ee93b060bd820a9d7b0f642e880ed04160d6c1764eb78d9618c26cdc5cf1b353ad63bb8ea29cf7166c73d4eb38f3a100a758d315028e1bdc29f4eab8b3a5222754c3e504293a9e1ee80ed05dd3a9607d91429d471b1c36c4e9f8316077a74ec7cf113136de1ed8db69d1316ec2594e8582ea14fa740c247056139ee21a853e9ce30dec2034e65875e0bc272dc6f92579396630b872c9c9719b43964e4587b61022720c0ad0d0538f61ec824d1c6f0ae41754e338d821b143184e3180924f5a712cd5b285d022633580889b27197c6c94e1f83e252f270cc3c52989385614993d29c23004c9344d658b9e3592705c65926711fde31b87f69c0f0a9c73d4e05879638f2701c4fb293d126626d84989bfb0f248bb4df785164f0a6f7c3d9284937a614993929adb0a646b64de5807a4d723fcc41d0ff11fee20e87fa89f3107427c478984561e22197c22b065d0ade11482b69bc30f34a674ddb87a207fa6ebc03f26f5375603593da84ab194412a4dd1807a4c726e5c66f274d371e0e694769b870f3ca364dbf87ba4fba6dbc5cf27fd36d614391cc90cf01a4433486383e2218a40cc1f31031191e1eb82068b631934323435586aa16c2254c64f095136ce2108e449b63014c9a74daf80a6498a6d2c3f1295d36861fb86cb04d245d26ced2ef299d366e2048209016a469a6cbc1790415363e45b88c3227623143ce821528fa0c048e74d8987da1d9a6c0c3d10f7644fc8a8941f262935f60a98d7987a245426b8c4b3096e16ec05f8541028e07ea6b2c17b1abf1c3c29e4d5b81c251ea60dc2690d8a45d2609c77b03f929ae36389a18eee))) (q (ReplayFast.packedGroup 6 0x48d205cc0b9077558be8cd82ae9d830f6c760532389fe4c8a7d0cfa120d20a34829470986661c22a44d48905360a7c789562da3c21022b15c3d904964a44a5f8366ac530f0c0ff54f5878a53d2b13c64d0d615896a8b9246ac4728bc2c28aa0a6c3140c9b056218cee53227f2c2d305a23f92b0fd1e9149958765d085851581586eb0d8b230b063482b0dc5850afe2c92b02c0532c0952fe1ec94be9b3b0f341918d9cac33288c2c28a58ac2f0f6c0bb804d0405585639e836eac270f6c119836b06d208b48f056118ba212cab07c3c5134558360c58eccac17293451b8de114ad582634a86daaa8f551c07b5607977e37845a240df81be00a2991c3312645528632693e4a6c30cc49b047d18c2e1f42a01c3e5080948c66d885408e131c249185157873a1dd287cc0f70255438e0249156a18703dc09750a18f7637827e4c3d928053bc63258ef09f730dcc2014de9a1423f5484f8de920cd3b36a50821286af0d5c7664fb39f923ecc14082991f713ece7d9828d21853f268718fc904fe43e2b02c3d9009a01447325603abf62952b00c3af07420dbaaffc37303c557c67e98de9208d3066541831f14ed297652e8c18a2cf0f6c0f88f7da2ce3df41dd55e79066179a60cca812bce57c460c55fd80ea01b40f054ed878a53b49e54a4f949e29541908a4a8fa7038c3e955fb949a0c7c52755f987ca57de2f391a9042957d64ba8214abe70fa4a5155f1863a2992af7c5ab02892b66191831f15b157b6af68bab063e2ea2af6c32106462ee2af5c3e5294557a61bd8a6294bb2974537832314bd4c3600d930c94bb0c7c1908a5cabcf0c7453a55e58b9e36faaf1c01d0022061aaa7c7052a9d57866f091610f91577e053812c98230f9c1f28c10abbb0bbc027942aabb736c4a399275096d57662cf91a503c956461e887bb227e376c3ae80bf2b21435e8b7875ca063435c81855d7a4ea4fb410155d582de082a701c5cf1c050dfe2e78208866f0dfc19b55d38c9a096aae8cdaf04b6193425955cfab7e0eea921d3972485554eaa98c42a7330e1c9cc55cd81ce572e0b58202ab930fe418d81aaaa23004ca8855c783a2087aae2c0130022044aae1d5512849570602280aeab7f0504adec6f3066d4fd61e493f4ab770e3c0f155b9846e311aadbc26f1dca01ec0ed4b4d83d207ac5a655ab8ba205acad555b5a29e22e2a0ac70f282956ce0cf806d03c556c60ad9014aad30f541f79568a1e30a348784d978b9e0f740738d96ab170544ac555af846e4102ad6c04f05d156ae0748204ab530f143ae55a78e2a1d0aad2c6f70e85568e390872728c548263399208ab430fb468b559f856a0f1c3f150c787ae431a753c6ad1d4d56761e5875eab37185c32694faab3355843e3555daaba4542acbc243055556561c782aeab27008c00e8114ab031c94ac0440d87aa1032ac8c69505d910361f9877908191bd61f3937e8a0b141437a558fab0a1da2ac6c751066a0eea8a5d13b118a452a1a5c70102aa0d2a02bc59b00ad55ce8a89315028e55caac5c155173d5626aac917328b156161e89584ab0f0ddc85e8dfcab0b23244688eb3aac23acaa18c3f12861560e08a8222ab031634949557f916e1ee41e4915106824c52abec3f12af70f54208557987ce345aabbc2cd1009524e1559493055d55d62cf81de881b0e2c20655738dee4502ab8c77b082507260e487bcaac30f44ab0539786164e5aa49c045292555be0a581570f2155ae174864d2ad555b63829230aad7011412c55698572555c46487c72295559e34a86e0aacb44ec46282130aa21d9a8ecc4e123b1558ea9585bb23e155863dd913f22a2557e1a29314aabb0d1c98a555b8e161d32aacc3c902b64542aabc3d10f7644fcaab514b87da452aaabcddb22e21d729aac7bb22a11ff6029935486931ef43fe8348aaab01b408a555399b20dd46805551802a0074057554f8e1618c2aa6c3d1298a376aaa5c2ef05d64dae025936aaa93109420f8538aa8f012c0248366a9ef16d48a14eb7a9ee203a364c6c91d6d55168f99528aa870dac0278368aa830c6418a8077245554fe1f68212aa7b0fb410a51a1888205f48d0553987ea54e2a9dc5a508e554e6a53810f00de086aa9bd529008a0d9a9e9d3d31a0154d62d98222aa67113c2385531857e035c947552f8d6603ec18b552d8b1613eca95c43523414dfe9bf8768846308c41178314a76f0f6c760817b276d54a61b3950704ad549e1348316aa4b16942385523a2d61da290dc7532435548627d858b2a3f173421a8538aa3b136436d551baa2a01ec18955198b9a4502790c7511e41545e024804b06d9545618c8275062547262e691c89f3b3ea47cf82811f39544e1fc9212aa23004408a539781724e5aa87d4990082006c07752698ba20f6c934550d8d2a47b2a85c5030b891f261e084048f6f1f240e4c7b703913d4e6db83db03e217449a288631c223d4c72255098e1e4732a80c70f0b9e54029dbd507276e0d9aa83c3670ca20daaa82c7150af5540e1e291cf102244fc3ad550182f64502a7fc2cd0fc553f61b4864d20ad53ee15582b100e246c2a7cc4e10dad53de4628d888f7f1efc16d54f587ce1012a79c2b505b145062c69140a9e301b405754ef8bb6088a207c3f30ef6103aa76d14f080953ae8a79314a9d31734259513387e244ca8b5c79b119d) (q (ReplayFast.packedGroup 6 0xa8c13c844d1e0e22ac139c03304e511366d4865d04f214c4019862f1a7e352422681bf108d34fe31c803304f246ec1b2928d0c5e00cc32e81bf1a7e211e455888110fe464490092e323f63584279852108ea211a8ddc6510ea21c4c28488ab22f64b8a298cda91e724f740d881c5037e06e47948e131c7e14c48dd546b86ca16c29eec279273d4f263a8874f275b19d43964da99cda09e402f80331b514e2e027938a9c9b397412f8e4d1ab94db634b842c9c9b393408c96b4a5c718e495d52458ea61d3cb5d4e518c721d441ae86510e261424218917b278915ae33f856b2d11393674182790cbe01749744d85a40237e46e0846108aa047c05a8f711ea24b8c87080751ca11996767805d1dee3dfc94b87df0f4a5a1c6dc804b10561994116841f08c211547b58f49099e43846f88e4d1b0a01d4016802f1b72491471052b18ea60edc1d6874f062637c436684c70cde3d226c2cecf00ba3bdc6c28f7e9a871d0437041ef858a5ac402e8ef70cde18ac7bf41ed83da07bc6a182270f194a0e09d81cf0355432e0e281bf1c393b7e016802f1b29390e9d688849bab4f7443f46698cbe4c82313cf6b23224aca226c6392791098e75d8f192d7a4a5a130c3270fde1fcc08c88831baa19f431b8eda84bf098c130825f1e91098613182792d6a04641528ecf1dee48043a7806b1baa489494b82f50cd215143138f7e84bf0a941318ef704f25ad408c8ecf04be39342268f7f0cca0bfc130444d88a651aa12fc7530e9e019c9b692970cae097c9e18f7e84c75ad408c82791cc6180c440919104c65b0432f8db5089a4a0c3a885b70e9e16f46e68e4900da3b7c72b90cb1c8615cc035872d252e19b472850cb8ea617041dc85b70b5e08b4210867324125ac432686511c7e393c72a96af08ba391a76fce490b6e16f438a92cd0aea098472182ff21ba3942226d2832562117c721426384f20a9430188812322098c32b865f21965aaa131d6b51cc61d443a78edf2d8219a413186730ade1cb2131d20104f2046494b826305ea1d443a7844d0e5a19b4745444d8ea61d3c2a2844d2d8519a613c96b5023219a474a56c1854a3972865c2a5084201143a987510b5e16f411696b10c623afc32882471db6374470480cb039604ec2b090ca9dbf3b7c22996c0ad875acc7a856c1854a5afa76fc2a51dbe5afe739806b1cb95af6785806b1d755ae6763806b1e8551ae154845f08421d4c3a8822d0cde51ac3184edf875a0a94b5a8e6302321d4c1db874f1dbe0c4cb5c96bd1b6a0bfcb5d8df8ad7b1d4c3a78dd906025aec76b56b9815629fa76fc2a504f25ad408c8edf04c2397276fc2a51cc61d4c3a782f52d723b7c17f8f952d7719bc36656b9854a3974b5a8e6305fe0bd4037808d015a02ac21087530ea21d3c1168115261a1514227871d0c621b3437186511f215ade0e59256ad6b09e443f86031d055ace33686ccad631d4c3a8822d083e194c31856af8c7a145c246842ca7870bd4366515ba2b63aec9e18f06a2b710843a98751045a456c31886570cde47dc8ea8f34ad5b3e2c96e8f30a2b7193432896ad0cbe456c76d56ad912e4c847c656ab8cba197c76156a9823236d476b84cf1d85374e72e8e631b6a374ab53cecb1de636d46f656a58c7218dc79c483f891a18fc41f84dca3fb0a1c035803685fb0b4c8fe406380c60a1c17e8036ad474a7c87056a18efe0e0c86f569f87ae080ab4ec67105595a6e2a686670e394abe2e692af0a8100de32f8036a07f3e7414c828d207d5a660a981c929c95a5e1f291e6a7371d3c9cd569590222054b49c7bb227e20ccb48c18926295a3e0a98d7923165a02b46c0330c7e10c2322c03b0c8a08f29b5c35d26d55a2e07184b6ad0f00b4b43568980ba5a1e1428086a44b19ac9124625892600e4312568587f2087ab41d1db22555a062bf85e4acff1e6c895548587ce5214a7a563dac7a5172b3ec5c70a7159ee0a3853eacf30f5c1bf56778b7616b429c56758b9a14e2732c3d9047e3992b39c5e123124c52b38c38d0efe4e8a95acd79256a084ab37c3c507ce179c435886d10e6231489f879d28ba1d6c20187150dee0dcc3a4566d87ee1dbaa32d4590e025192b35c3c922a159a61f58976a80b229c38e52d7871e4e8a964c38725913aae2e78eaa8b7f0a642df5215850e4852708c1f11c21372e0b192d68a0b0faca024335866a14121dac07d1b950e8e1da80170d2a0e8c177482580d62092107c1eb041d4c7e03a931e90df08c4437519580ea4652b33c3db23c208cc1b756578786595aac6c1f52b19363e1f18d8ea3bb47742f2566587ce0f8c6585621884208bcb105663879e1d6ab30c3cd03fd597e8b5912aacbb47a45af52c3878a4b0a9d3c389274d596e00d801101ed59666f08c76acaf42f40ff536182c24d82b2ac64f0885594e8b991e8aca30f944bc4d818f76376c05f83d905de0ebc6c0564f8642473a89bcd811bb60ebc89b520387ca480ab26c3fb0775592e43685e6ac9319dc318564787da477a778c4af1de1591698985708cab1c341268654ac870f0c8f356418b7616b429e563f879a4542b1ed5e7119d256e4ad85e6ac7705b40f2563980ba4a22b1bc023002a03cab1ac4931fa5487e1ec82eb243e0bbab19c59d08e13ec67d883571dee359cb18c28d1d7152261f391dea49352249245517aa2e) (ReplayFast.packedGroup 6 0x48048708e3f0242146c709882708dd048679c857d0b7a16bc29c801f074a0ecc2378045104e384c090898d1e0d04861db83ad1a8a4d2c0908dd28a8f07b42be85bd0b5e14e4741865d0aba111400f854708de0114429898524b2220443f884f232248042bc90e1007237fc6ca81232695261632e8d4a8a8f3a0c2ae81ed0c5e15f42de85af0a7219742a385170a32361c714882723ee395443f920121c1151e74196a503da15f42de85af0a7219742ae8445003e0e941d9898508de01142a3882706d6096461a864d1a82352e4278e289a83197420c92590df6220443f884f0f0646449b68e228a8f1d3c62a865d0afa11142db85bd0ae631442a6854f0a8e39546a0932111021d348c8842d08ea201c464945d0efe31124c6c36b068a30d22aec1ed0afa11142ae846e913f0d7486887128c6735fc14f8efa8abb007c31993a9082a3a0c2ae889f1c1e0a74706455d8c6610542ae8e82913f07b4741865d05e518ce3198e82904f01bc022801f074a16bc0e595c123e6048c104463383da15f42de85af0a72011400f83b7075a1974b5286331e72209c8708e55113e351476d82871e01227e319889e904f209c8c88de51c52214c44fc98d1e35214e00f875506b61134326889f27d918ceb52865d03da5a8c3198853131f263c75d829d1d71263e14582871dc5214e4298e35050e38e2429c045003e13b49a548299d7e0a1c773463383da5a9432e80710c66214c870882910c2263c28b8f3d0dc65a6a4c7c045003e352c9a6485383da5a943198071008a007c1db83ad131e351472b8e3f0a2e214c6a5c1b109da02ba429c54d10a61e2a6a2c07126960484a8a8ee4931f07b42be96a50e9218ce32e81ed003e4bfc989863321c238ec14e8e388c67197494f455d931e3c1a1a1c1bd269907b673e84670c6649246a286331aae1bdc3a28e830c6e0d0c2ae81ed1e3d15766a284671b1907b632e868110fe48044409191110e3cfc02f87a5083209242ae80331a8214c40f64d4588ce355c74186370c660d0c39a8d4b1e7a3c746a28d8b1156220443f8887232248043d2855c9a8b351478e4d578686355c6f68e8e8abb197401992bb0492358421784f308ea15726f6c3430e623a526abcf751ee61cbc7bb4d45853a398a4c6c29d1e0118ce1a18e950e7211147b5865d1e523dac31c801f0b5e16f4276846f082a14e47b9844d131a3872226c04506b6074caa88184868711141a1844d1ed6389c237444d8686199c20c801f0e7e119c6a286331af6361c31c867b110221fc8c892011ba2219c6aa8d570eaa075c9c58509089918ce1a18d450cce007c6f6875503ae18cc741867b110221fc8c892012576219c284938b1c5d37b61a18d451bda1d047c34e49802a00440d54ded8066017c39f86670c7219ec440888723221e94043829f1bda37447804ded853e38326a2c7411e7d26364108dd0889b18e400f86170c9a4eac2268d871f1a3b6c95d917b1b25113631c86e30cf622048c892e3086210b42268d7e90fb4a7c43343439cfa0d0c74147638996210a1a1c7630686119c92443438c72199c26c8419003e1d3c8fb888110fe464490083431a8a119c6b580331ac247ec2a98475108621ac2f1887d0e2e3c7c36a86d30bee3c5478c898d0d0e4af243ec4e918b10d0e74d866723ee221c3d2863910fa37b423384d908321b542fb8e4923ee220431c801f0e9e34f46bf83430e76361a724c66729b647da6a3c05f1a8d37b66f686d31d1537b600f8f971dc2119c4588d8d1bda351e01980868ec73c1c3b18f3e931f0a7477347639e5a3ca46a3866709b2106400f874f0daa1b4c2fb8f311dce3cd431a8897053a22041a1873b1e710d0e34386e3257a08a4115898f131a1d8c1a1487d80d621f2713c0451e5218e433385af0b7a105429c8f730cf6220443f9191240237444338e1d1c920d6cb5b4ded80be01946f684671aa11d56027937c86871d541a185e09bf33e449d48e26913f0edc1d2889e9abb007c2e085af096a17e4259489f82460bba44dc4c51bf10ec676783b11e251ea600f83b7074a094c12c864d05dd07be11686531a923b3c00f8db11dee0a140f740099136227c3c187a900120332423cd491d7109ce2a18ebe84d74eec43f425f9b06358c1db83ad062a359c14382ff1849007e00f91ba8493016c0dc9394803f08b47268d49048e0924328807f0cee357413588470546097c13c801f1d064a3471d805b04e6180a946c603110e1e946f58e2e803f007c94650cba2f6374200fc5af0b7a116c29c92c100663c4c7c08f6b2196007c2bc52c180664b0478d8f11265a15e2960d39f219706c492b90ca9abb39b4135c26b1c9a08b46ae528da76a11ca8ddc26b1ce536a601993409abb194c7398d498ea61d4421096489a7f3c548588f8d0c06220444391910f4a4acc6f58f6d0a62393a423c25f1ab909ae12f826b1ab9158e69486bd196d14c62b193c8889b1a5c00192bc84d73a0c13c86030a62393422696b10cea09ac3a987510ca6107c91182790cba21fc9008d610a8a221c3d28d3f108e4b0474a4d3f898a3a2a423c05f010e00bc423808b036206ac09d90cb08c2386a423c84710ce3dd42308f64908f39242308e468a63393422696b10cea1d4c3a88653083e488c15182791e323c74301887f24024b042628f1108c23c3a226c05f1c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x157431a801f064a150c76b865f051a01741358d9284e70a3413943258ea61d3c33786cd05ea1824192829f2c610c9672e827380ba00da12ac2551cc507b600f87510ca24ea40f642559cee207422e8e77103a19642ae8635003e09546b7829f0cfe21fc08c827305fe12f212ace77103a19642ae8635003e189419282551a9e4dac6c38821003e157c2bc800110ae150c6b1455f88b635da12ac6350c4a196434a801f053e4b74440919104aa4dac747855f08b639f212ac01f076e0e9417782551b8a37446ca835b27d90c9673b855d0c6a189440e801f24924b7443f8119064a209c6a7885305ea0bfc4718da290a7007c25e85431b450c9692492dd11061fcc44091911cee207432c855d0c6a007c2d7874f0b7a10b4b4691d7105235549d4832508b614e2192cc550d3e116c27483252cde314a413d24925ba22048c88e77103a007c413845b1aee485c28b8d552752361a414c2f505fe238c6b148278e9e007c73b855d25ba220c3f98881232200cc8fd86b3103a221c3d2882714da1a7c35e8326904f0edc1d6811f2d12021c18c805911c6376240ec0691ce51576034855d1e9a1b547ab481b903a5a222aec01f0ea61d4411684210aba3cb47bd85f90c9a36e46a486311dee00e476786570cde3dfc17f86810f1f11746bd4681850a01749bb96888abb10843a98751045a157433786310c9a1b4c7c74633a44215e22aec22d0aba1a046a4864d08ba18ca340ce63050e39722aec55d0d0109261248e4e8d0308b47988f351dce19346a48ebf1116017422e8d6e8abb108400f87530b820ee42db85af045a157434096ad25ba17e43268dc11a92482401c8ed722b63e5472887f71f211a0631c92db1dfd1576210801f0ea617041dc85b70b5e08b42ae8efb0bf219346d38d49241200e475c86d508b61d0c728874a8abb22048c8801f0aba3e2c2fc8dc10072116c7b892170af237e22aec87f02321574304c01f0a8515762ae86d51da6117417f84bd1afd157672e82ff097a11746c641ed8e7e227a0ecc7532c4d048631c8dd10f1e4644304933280d3048403481ed03b23d743408f630aba206a3d4c29d1ddd157600f85f90c9a3bbc14f829d050e35d47878ec7008a4bfc3aa87a91eca157470d481b82421b6c0ec812100d207b47ae86390cba007c777829f053a0a1c6ba8f0f1d8e4bfc3388f65275621f472346819dde0a7c14e8d75082a3c3a0ecc681003e206c0ec85f91b72131c4138d9083b3206c34080690242111400f88291dee36e42638df111623b3c14282831af6076478948298d02206c0348827098e197400f8df510063774338829f053a35446ef92ff275637ec6e6933f10cd209e0348121088a007c458882710523ae414f829d1ac6076475d482980d20484222801f051a0a1c1458d671dc60766036811d03b25702413cda7050e368a40dc1ed10361e8c77b481b903607b434080690242007c37084c7088a1e8c6f888b11d9e11a414187411e25206e0f686810d9e1e8c7c348039be237741438dd88d0307b400f84c50d023e2c2fc8dc11efe1e8e32e90e48d031a5409086da8abb0ce490e41ed83da3cb20ecc1d908d107b60908f2500d2007c26284c71e6a378c458882880d339b40f68069007a051c0908d5d003e16bc2de855d0ca21504340865d0f4647147b147a3a68245ec45546819eba3e04246851d189115760f6863f0d2a01a401e81210aba197433f91d71102146428e91910dc24d047ac873b1ec515760f6863f0d2a01a401e81211aba111400f8753076e1d441d28f5d091a260c217846d1036207c022889104ae0b149658f7f24460bbc95893731d9d07b6034812103da3d7432e91d70a3214747ac8f630e763d9a2a3cf6d0bf225ea0f6c547024207b22a3c1211aba151c2ae8f7b003e17e46dc455d891e15722a3c0690a8e3c5c45590cb0c85151e39d8f871e2e3e3c00f85f91b9101a600f8547275216f42d780690b3614e2321c01f1f1a17e46e2406980d2048473b444d80721e8a034c54700d21a020ebc4c51f1507562628dc080d3123424781d7003e4ea40278121088a11a423681d5089a200c8f981812aa2214c6e28db91b32190c0348265098a209c6d188b11b81214e00f85f9023a131c6fa4803891e123400f804f100602bc03688270bf23a1a413c4c71b21200e00f93a9009e16bc401861d1b7e095a226c04f003e16bc9f68183030a36fcaa841d7803e0484222875506b619349f68dbd08d211b40eb844d01c2060a401c3a50b5e024cb0980cf04111a060908d5d0abb007c61f454782423574222801f1c361a042ae85471892200c70e846b0a2e105471448038e8238aa2aec1211c3616bc2de85090a82434439f8e210aba383a340c01f091a123c317ce230bf236522aec65d0aba14ac6ca455d8c72007c2fc8e231c1a123498d88968a8f04846ae8e1b0aba151c70e801f0c5e1cec7108f171b2a17e4370462f8242111400f83a507660dac12c804508d9157600f83a50b5e0ecc2de864d0ca2541c7118e290a82123462487011865151e090857d03db11142344121803e1d440f6857d0aba3a0c32e81210ca24ea4868871306720d74736862f23ee213c43f88851c1e35549008803008a19748708dff00de13b405781b106f90486741865d0aba07b42be84450b5e16f429c96a50a8e3ce4340887f0232) (q (ReplayFast.packedGroup 6 0x7be0f78f4883af07540ec801f2492075c2fc82271e1658e4761422780d25ac432b801f1b620b14029822d0cde09241138ee31e320ec475d4227883e58e475c8ed70c064864441888706021fcc3d28dd90656022c6f581b1037e57a40e28e351c123b2c2b0919483af007c0348db1058a5ac47a68efb1da619bc02e862b1f15075622284d908e2089c02f806903ae1d4c20f87510ca6488c0ec801f04d649240ea81ec8b873bc436d426b89b21d4c034841f0ea2194c0eb92230e821b7a113c75300d2107c3a886530c5e075e03481d7088a076426c801f1b623dec356826a83af089c304806903b2007c3fe805f0a6207569928087005a07542fc81d6844f0764034801f0ffa089c02f85310b863b4c2fc82492739170e00f80690ffa14c402f81d904c3098473193252d1109860348653003e00bc12485f91c464a243aa8f14849301a4329801f005a3b7c3aa85c2844f01a4b58866d0d6610640ec8657003e1ff419c8db1058a194c69e8d671ac6362c113828700d64a246b5835d0eaa361c6aa86e30fee18dc130888105ee227495e87030a2a12fc344884483b3136403496b10d2a092431381d91ae601a4b5882490c4e35ec31a8d670cae190c6b182871baa19fa321c2490c4e01a4329841f0ea61d44317d2230c11189e00f80691b621a541db83a505de5ac432886270ce218bc3218de71e923bac761863500c5190e313801f00d236c434a83b7074a0bbc31796b10cda19c432b84c71bb237ec6f8880300d618d433f887f0232480423292ab2d4d189e00f80691b621a541db83a505de190c313862f803e01a43fe8053083e0ecc2de822d0c5d190e32886431ea1194622c80688c871a5400f80691b620edc1d282ef00d2116400f87fd00a6107c1d985bd045a13246f3862f80da047405a922b015e472c98790e30289189e263889a8c1313146c14607803e47443fe456b85164b32124c695049215aa2e1cdb91b4658e46d5456b89b201a4b5881d901021364238455fa2d614122a3c1c50ffd14e63aa853c8a6302041db83b9075a492414f8fb0849301a4b5882490ce2115c34a859b274247b43a08e672d7e39749448e8284d736ec9d0424989b258220f6c4c51efd076633786da80d301a426c81ed010220740ec867700fe467c2c9847283b3076440e81ed00d2092431a826b1dce3afc02e827310ae0bd49228f3484d701a40ec81ed049236a48c888811b263972124cf2d1dee3b3c019863f091a206c21741d983da07647988f7b006618e41248ed31df60956146865f0ad509260ec822d0ea21d4c40e842104923e2c33786310ca23e340f68f3100663dec00f88b104d637d402c80870f421e948c8888725661fdc7b690b10e7234fa124c25503b3092440e842103da01a426c8d5d003e1d4411685f90c9a0764a318d490cde14c42478db91b82369c6d186390b8514c6116881d0c9a35240f68f2d0a723b9c75f805d1115092640e806909b2357400f83b7075a08b41248f310a7219343598d491dce09ac18a8ebf05fe309a124c81d084207b403484d91aba1d44116803304923dec32681d928c6352477b86570cde3b3c7bf83b185fe1a02124c1ed0066020440e806909b211cc31c91fb104646443d3888104d6092496d8546849318e41358249278a3b4a124c26b103a07b41168d490ca23e343fb90b10e7214c41248f1484d709ac40e81ed045a3bdc77d828d0c9a211a135c81d084207b403484d91aba1d44116829f050a3dec76781d90cee518a0f6c81d00d2007c116826b03da0ec46bf8d6f0bf219342a38d4f1a92359c32c8ef91ac50ec61d885391d0e151e2108069003e1d4c3a8822d0bf219346a486310cae19bc6e08eff1df23b5a29cc4210ea61d441168f311e6a19343378630876301a426c8d5d045a0ec4798864d03b2352477382c51d7e0a1c17f921887631964034801f0c72117c33d8881232246d429c92170762190c9d4862e8a73007c2e085b70b5e16f42a343b18cb201a431c867b110246448da8073008a108426c8d5d003e08b42bc8001076217e43268d491b4e4c646d143b1874a16bc6de83b1099237d20f6c26b084201a426c8d5d003e1d4c1db8751075a16bc2de822d1ef63cb46bd85f90c9a36e46a486311dee123c767866f1efe0c5417f8a83184e117c22780a905063dac65f8afd1e2616040f68539197909ae1358e831cda007c2a18069091a18d434a842109b2357400f87530ea216bc2de822d0db619bc31886510abe3ae476d845f1d9614e4b578517064a207c624860711221b843bf86a1064634622afc65f0abe0a1c780832508be3bca192c3252d5d157e32f866f0c6a1d4c3a7867f110246449a08001278600da135c26b00d2007c6bd8d831ade18d42af9339110246449a080010a86358c6b38287006e0bd4922455f9af6197c32d8d631b1601fc8d943b1823a02d491a80af0052057c2044325a322220499c426b8d2a0956359951d00d301a473b825504d61e3c7a4426b84aa01a47a4825504d6007c19285431dee3dfc1db83ad1d9e0c5417f83b0864b39dc12a83251dee09ac7bf8f2d03da18247c08ecf00ba4a5c3ee845b0c4d0c9677b82850c123b3a135c2551cee1b4c7c3425584aa39dc13583248abb01bc3f8432580d239cc22e8d830da63632135c2551cee09ac0348f510da63d5a135c2551cee) (ReplayFast.packedGroup 6 0x1536210841f09da11a2088c421084a044228ec5190bce153428e841f10da1eec89f8ddb132e02fc34a84e1096d153618a854d10da1eec89f8ddb0926265a2a6c5190bcd147628c85e7062a107c436851d0b7a282218ac5eb0a320c5420f854d0b7a21b42f385f28a9b153431346098842107c056846e8a9b17ac27085090c56146418a81f903d2107c2e986090bce21ac43687bb227e35e46ed9315132e145428d8843091615347948f2722b118ae2f5851903d2108c20f85a90c12179c435886d0f7644fc6bc8ddb262a265c05f8695097618ac28a851b1086122c2a68421083e446c88a84cb0da64462315c41f0a3218242f3886d0b7a189e2f584ed120518262f58519062a17ce27689088b7b166c2de451f8842107ca6543158a3e0c5420f85ef0bea39b473591588bd7146428fc41f20f5137e26f85ea8a330f442b585190c1215f42c985a10b4a166c50e8933142e13cc28f45ed8be617b48ac451fa9ca054c3de88490a3d18262b5857d0c12171c90246098ad615f490284d9083e1eec6ed80bf227e265c34a84b70ad6153430445fb87f21dec2fbc3d3082115366be85a5125514662b5854d09b217dc2fd85190c0e21b489f8997083e1eec6ed80bf0d2a12dc304c59b1411181e2be85e48bf715ac26c85990bd6282228cca171422173428c45f78a9a15ac2be84d907a207e430e8421004e006420f85090a3a21b42fb85a50bca06045088909126653940a987c31186265c34a9363107e00fc23680ab04ae40022fbc5a10ad517c61f384028bd7172428c45c787a21eec89f93df1bb516f63dd913f1d6235e22b5c4d91e191536247848d0761151e8b989968a3b1eec89f8d790a3a4c52299c41f084a171c299853b0a731bdc0a392328a67107c212967c8a6317dc74c85f70bd617c474d91588a33108c20f94b3096a113634a83b9817e0ec69a3899686b3145c28c9232862b107c84343038b7653a2179c0411e8d09ae32d82f284c7048ca4c425f83a25092113d04920ce0a447d341ef87ae4fe20f6c5d70bf5076631f844c83af075c8108551211d075e2a7854d205907560ea90070a2e403a0eac51b0a32420a034c4c71fe5007e11687510ea6007c034841f1b62194c3fe96b1067207540eb81d91eb2089c78781ed0a124e847778f5d03de107c3a985c1077216dc2d78ec704be11649048d750a8e3d9212fcec7053a3d0cb5c92cd11163d943368f6083db07640ea8f5d03b207541138f0f03ae3d6403496b1003e07b49d48e1b0386097c7b0866f0ce219b47a196b90f163d9212fc1d9003e07b403487fd1b621acc387925f274107b60ec81d5044e3c3c03496b10cae3d8c0f687a9264107b60ea81d900d25ac400f87fd0672075c7ac8f630c6e07b47b08881113a1c0c3718f650ce619d47a18ec729c23bba113c1d703aa07647ac801f00d21ff419c96b10ca636c42d785bd06ba1d547b1853d1c364e8428d8f5d0c6e497c0f6c66f0ce219b47a196b903da3d920ecc01f00d21ff40ec870f044d076600f806903ae076432987550b5e16f429e822683b301a40ec822789c24e820ecc1d700d25ac400f87fd06721424231845503b235ac7898f111e363c2c31b805f03da3c7433686751e323aec4458ee283b301a4b5881d90cea19b42319249044e19946bd422780d2118c92496b103b219d43368455003e1ff41d283b306d605d4113860310fe046412f8ec31ea20d64775425f876e0eb418a8e6300d25ac432b887f00be221c3d2811903ae007cb54825f1dae5a1c6c2425f8e9e4a5c76581c50a65089e6b98d671b06358c035888a83b301a400f87fd23a2075e0eb81d51ced075e230806883ab01a40ea846503ae01a4b58822704be19d44c7822703ae076400f80690ffa097c387874d0b7a16bc44a96b10cea19b433984d91b62180c43f81191cc6098c92f877f0efa4f4c130c4db187d097e11381d90c0e01a2124c3d122c6265a113c1d903aa01a4329801f0b5e16f420a853883b3007c0348db10ca6107c3a98751274207640f7d2232459076603493a1003e36c491680692742075423281d9003e36c40f786ad1ed907be034865303aa1194b58866d2742076400f8db103de089c12493a90eaa1d220f7c06903aa1164b58866d2742075c0ec8657003e36c41db83a503de1054130825f281229a2113c06903aa11649d081d703b2007c6d8851b044e1054130825f0d5a3d3476992cd216109867758ee31d7215ac781425f850e0a7475d42498d5a388a0f7c1ef044f1ab47c641ef8c6e19ec356887f1e9a3b4c858920100d64aaa0f6c6e3255648bc38141d783aa0764034801f0ca636c42d785bd08ca3dec0eb84150eaa14f435693a083af07540348ef708ca3dac3288f492d62194c20f87530ea23c4c0eb8ecf244607b20ebc283259a13147c2866d1efd075603481d5044e07bc113801f00d2194c0eb87550ffa0d740ea96b10cae36c4162841f0ea61d441248f551c2e18dc0178eeb053e095433e8ec31106488c3f98f51064e0c0c17a947f1bcd092611680690ca6352472e8069003e1ff4113822d0ca6352429881d900ba0982113c01f00d207546d882c52d62194c1168d731a9219bc6b38d7b1ac6360c14388292431075e0ea80692d62194c00f822d03ae35cc6a4866f04be35ea0ebc1d500d25ac40eb86771ce5075e0ea806903ae))) (q (ReplayFast.packedGroup 6 0x147a212c94909b2107c21285cf0a821bdc1e5940b0eb5235e36984d902261acc30e8027003218b4389818511ae253c4fc90c712dd235e0aa87012031211e08986290c461b32332c11313e1147e314862303de1b32211c51f0906044c31486230842108c20f86650ba21384b0884b50d9e445c88e910d224a197431c8847208e17e413c917d00663f1c15286cd21ee0bd48fe452d85a614b2423c639007e0a4c8be451f8846107c26c88470966584446b9363062a25042d4811312aa136435986290c461b3428f893f121a252c1f7885323ba0fb446d893a921b0f9c1918769225a53d2298c10b0a61236e085914291af0c5446b48538afa3c32423c847062a1ab434a81130d66277c429890d11b6232489f875d079e239a46dc6b328fa236a4efc955128224ec1e7899fa1ae51f2423c3150d9e1ab434a84d902261acc31486230842009c20f899f108e25544a086cd079e042c1fa875d116e11b4462876907ce252c10d862713bd267e34a86ad062a235c36790c713c6267c3ae49e3862a235c36790c7022622dc462890d0d661da41f388f8933f0f141e7899e93bf097c20949d1817e04aa423c423083e211a4e0c0fb017e04a24dfd07b2c6a425a4c7d1dd28fa263a4d7c5f5260a45b24cdc3151275263e1f38966931b0f3416a81fe92df286cb23896e925f007c1db83a505d5211e2e888469257173caa4491b82164ca248bc3c523c9243eb28913d134523a61e1969890fb0f14b4b486787ba21f22dec3f30ef251c2089c1110b7a24bc4878963125e0094010811310ce009c0d388e90322248a474c42120423fa4267810120521b1c474490f90ce279a44fd0cf0bc516f633285bd113e219e3bb8866913f214c0138021121e06ac44f968512c5243e2ee885312c6227e44f892b09b6243cafc85e701f60404436891b227e1b1c79191e9122d243e26d889f121e57e42f380fb020221b44df913f0d8e3c8c8f48c7c921f160c487965092570f94507892b1313160c0c88ecc8a231444421482787ee209a4c2c7870805260e26d85e692f713b447ac0a90259227e47a84ed113d254e2d4854092a30fe418d489f93b2227c311861d004200644a883830716229412c8f4b12fd2546ab889d89267466400c80252af643e2497c777004e008401285dd14d60fe4ae49582922b178c8c58dfc921f46a42f14907871a55c2481c3d725a1227e210841f09b2227c499890f11f20fcc3bd831b120e11a42d2859b11aa240ca868e04921f227c49989d910a61364210841f07e61dec48a85bd121e0c6c8f6895108d21a542cd8e05129d24563bd83f309b2009c010831b282206ac48a8dfd0f7244ec9518f2b0d8e26bc8f78962922b1dec42983390c3a10840138019083e05fc28f91ed1e56096448a84690d5a1b1c2cd8917123624bc11b831d2b6124ce4ec89c112130f4c3bd83f328e9227e26d89de9137136c4fa4897834a15da445c70f0b3e3a12444c0e1025521f60709164909708dc19190c88a435564425852090cf0c6c1fc8421004e008421285d90e4a06942bd4857856a1fae08087ea90a7108c20f85d109ce211e07184b4907f038c76041118b4a0442414c1d52015209e363831888170f4c1c1840a904707ac2798e9d2ca120862e880e30415207e1fc94ae903b1744a41451f89da147a40dc3f91df9200e1e2944a8fff0f2c8af94588fef02a40f247f1911237ba3eed16122a11ef626d948c8f530fc4a3a478f870e08fc1b6478ba31617a2344c3eb23b91a067d7827f20bd182618a89548a9b062c38a857682230444a0d854c8223044430485bd11dd18263048665862a2522321c86d0c5744fca2c46098c8618ac20f84250c123aac332898928b246242b54665878a0dd44d186650b7a236a332c375078a100c1f1864114d626ba315c62b13d9190e088862b083e1094408913f0c8619944e88eab28b2285a332c815106615ae2b585e68c87205441983150c56108420f89530bce136423441118712044418a862b0c3a006420f842513da25244f386091d56278c2bf85e510da44fc9e586f7292e199412b4111878a0c54088894913e218241f3897f0c8619042028375064627044cd86659ab623d2321c425083e252475589e3101e2044321913f28b22702328c0a92c75190e462913b084204441c4894913e205b4a2e93b90e2a258c2bb818b2251190620183e713e118be23a94b88a9b153447c462b8efa13a42ff462787e24eca2fac3ef24190bf632082fc8be70b4c0f345ef87ea52ba2f6c5a9081117ae1ea92d08223176408845bd8842107c2d280a908dd16662f28547a3124f2a299c59724f914c61fa91428a3b131485a45198a8e35e2289d6531bc113ae37284df8ff63b22249c22904561f8a244c3d32d410d66a218996862b146418a851d0a66122450b83591212137c2498a1703f210840138019083e11ac05489330302054c80b44df8a661474244851903f2124c26f90090b4a537226fca1702a6169449944938a3a17cc244c519091214c473a8e770bda4272244c4890842107c2758468891314cc18a85190912124c1ac89028927424c2fa90a6891300640fc802509be03c418a85190b7a0d642cc88ff062a07a42498489132e22dc460879b1af2144c42145bd8a66240a2ccc423084a25ec7f185ef1fcd14ce2de85990a6516f628e89090b36) (q (ReplayFast.packedGroup 6 0xe240ef47dd87861f743144d5d8f7644fcab94d57828e1eec6bc4d558d7a477a49cc939101d354689d91289a9f17643b64d4b87ce35261df95869177175c45d8019043d1ede3db82129a8b1eec89f8d7922aa1d6a6a0c0a703c934fe1f389768a43056c2904d3da61611a2170c2e105c60eea65fc0a3012e00a262fc0b50092006261ac2a12701309e8a18ae3873a0822376c68b0d61149e37685270e251ebe09b832f0f5e0652570c4b71b5e411a50ec5a10e8505766bc815d1bb5156e279855a9437047c923468d8d1a02dc24040198032451a50bc0192c59284600c9612941f0064b334233803208ca504c0192bb1281600c8f7c93ff00648b349f98032438a4fac01923c127c600c954e93db006498749e78032568a364c0190d91278e00c8f5293bf00648bb49d980324e6a4eac0191edd271e00c8f44937f00648c046ef80321bba4dac0191b3521be00c886e8f0b00643c249af8032317a048c0190121266e00c9462931f0064719497f803252ea4bcc019234925be00c94c892d700648d349678032514a4b1c0191c49255600c91948fc300649144631803218c2014c01900510a5632f805d052a4ba432f863b052a1f824a7c5d90e4a1db2004c0090e0525362799464925724e445b44ad8276072c02184ac8b13010c037813b035616240c248f9803e23e47508da705ae3bea494c65b109d243e32e933091f3007c48788f91d5d243e16982d11b7923e616a8d9e91df0ddc48748df875e0e841b348d585263ab206fc01901a6037a463c01901b6231a429d01f1f4606cc8024847908e214c629858318a1214e2c2858118ad211e5708ae50afe2b8a3b1d61b1a46349c2c08b268ccb325c2c28af68ad73e842b58fa9050a416a2b5c29f050e3e7a210c375083f0c8c2034315828e44aa185c5a92299044e282913923dd044626690d2804b0cbc402401982220062010c4f30bc221ac462884d0ece1d942ac83990ec500661858315004a15f400c80210226107c4aa4021804a15f4010892b0cc9107e210841f0ad611a2332c025022624a400c857d10a615ae26c966e80431bdc00c93cb118220cc2b580248033008400c88f8804b00644ec8665004200941f388d5078a17944368873227e1e749e5875d08061bdc34a837706f623bc46f883b108e138436d494b87ce245a4a0c3e70d0117a62f4893b90d624e646285048f0f17943c386288ad715f42b549299272161450d48ffa67a21b246bc10b07ea468a3f6c3bf0fd9153689d88c522521534a2e47ed86ee100a3d1c4c923b91a0635e91dc8c130fd43f641a7abd649cc18091dc804f176c298402186160064210841f02261a04502802109da11b401386bd0c1226d2013c0250842107c8469081213242a449d87a31fb5008627688d70032259c49480250842009c01081a713fe0644936460982161822340c68110da44fc01283c50eba22ce34a84ed0db51a062f385e509b2214a314c3c30be1182647f80250c11188e262909a8c3b0fbc8ba4019a8360062209c0e105d100663bf802500320a3e27686de80331dfc300877f0826008400c80af0c461dfc14791b10c3a0e0c12c829712fd0a3ea118629051e187435880250c590cde1f68978852f1a04828428f89c2250213ec8b304fa0a3c149827b21e509f619b827d052d25263bf874a928b0fcc3b74941804a1dfc36f493b823a23fa304c6092132133c7f748ff804a182426284c71fe1239e3ca875c8c7f0b5c168910a8c4b18fc31248db8efe1b7244dc77f218d211e47f869f11cd18b63bf86d88c13009421090891fda1324846451f89e60554a324425a37204aa211c01f05d10cde875828122010096012830ba4d627b2012c51f0efe504408986290c461b3442383f10c12226c21284230c52187418580250d9e55ec3584025804a0064078841f137e0c544a6430b908e0fc40f986090846009c00c802507ae431c9e086cf066e03cc799969f0b5216bc2e79143030a0c2c1a7433787e207cc30e8027003218b449782b905d60eec768833704b1211e44d86650d66477c1f689628c13226c33284250d6624ec423894107ea236c4298608928352248ef83ed12cd24ee08986290c461b3449d893f8efe07ba49dc6b30cca226c211851f084a044c3148623003200948ef83ed13361b34085812b025a26bc07b451f9136147c33246099136199421186b30bc221ac30488c50bb6263a499c0a72b29248e1c693c09137108c21289231276214c311862902261b3408583f50cca1acc499889b07ce4772499c77f126524ee332842508461acc429893b07da477249dc4db12d5248e21184db11fd235e2c98f0c8f27061410546419dea5942212c113084a27c2304c6b310d621b446288350ed21d941cc83e713ea27fc23a879309a1109621284d90a3f1acca4489d8884b10941e986d3022618a431193f90d99109608884d902261acc212851f09b2044c35983c5291218244ea83770c82204440a913f10664f2ca2c85e90dee286c2be892a8a3f522449c4425924610942be86d309b2044c35986290c46147c50286cd27f20f5c304451fa3be179c1c9886b10da231489f87650eb61c54ad24425862a10944a2851f138d109636984d902261acc013801911ae10940bf851f140a0f2c2f0886b10da231489f87650eb61c5437b890d8b361d0a28fc6d30226) (ReplayFast.packedGroup 6 0x1184852402da0de0a7c044908f00be1974117802f0ca6070483b80591fba00b4112808721621e944439321217212a43568d5280b3423c32e808100b240b40dc82fd214a11c425383430a124e8217ec29f0cba00bc71f89952161016614f802f00a204ec01482f7214a14bc0e7805927410bde847865d010200bc2be81c508e2022c25387a5095209de4439321217106ce14f81b3214a07144a191d483830a8c3aa41b388c2188a044d06f0112115c8528677053e4e7c117802f00a207140dd9077205a04ec6e3802904ee46c44ef94b48113022405cc29f20dd022622b90a50cee00bc0449077273e06ec8168dc7076a09dc9ea91428113115c85281c5273d0176035904e80b338448f9403b8ca61d52017d06f215a01647f9803b209e00bc02e908f01121514231909b036602e482e88b10a3902e614380b8837f105483b41b384f20a9482e80b9a1b64892044c02f08ca0174847802f0076413c329805300b23fcc85690a503664e8405c8279054a41740448603205a06fc43f40b9a15a423c852865d202202e481681d721c206dc4158887257e42e420a907703be3faa05cc25904ae42b40368e931d2a07049a583d9045a1d243838353245a1ab44c791f5022a086405c41c1a14a02a40e09077053a391c42341c181521054454905d050e287442341b3a15a00bc231909b00ba423c852865d00b23fcc01d904f0ca6014c28481b30552105412b825921720b1419c86370cf6220443f8883113a48043f9870321c21b9c372902d26960744454905d050e3a4490c832b05ea0f8c1e28ee520ba0bdc25f93068367142485690a50cba41dc14e83430c0640b443f81b3037f02ac15280ad263e41720d9d1d104b1017622c802f9f5a06cc82e805d215a0a7c808802f273906ce01d904f00b23fcc8569011036642d445882a320ee06fc6d641b3a15a0a7c99290ad053e00ec82790110366426c22a8461211e429402f92e483670a7c262808b211e06fc9c49076807701647f990ad202200ec018863b052641740d98fad05fa42c4325866b110246f46a688651fba0b1402684af14361bb484d81c1216919ae018905d215a0a4c33542fd80624174856829300760bf48de88810cd74cc432c93d5216906ce8568293036646f44408459121e423a0d9c2931a9a219417e8fdd058a42c4257928a80b319ac0d9904f215a0a4c808803b00b24e3470a87d70f421e947ee90b1237a221c32584af10ca0b14376939121691f5e85681b3209e0a4c808803b05fa1f5c3d2938c8fbf00448d841b3a02206cc017866a836706cc335cfad08b2423c2638463213506ce85690111b5a06fc0d99077205a19ac82e8db50fbe1e94b44466b85464e2403d88a5211e19c43354dad853e4e7a335c4cf216901ae837803180623eb4035908f0cd61164842466b9b5a19ac84d4dad9bce3fcc0188fad04f636b485693591fb9379e90a90ac8cd700c47d6806b08ba423a018c0311bce42b2035d0ad0cd601ac13d93bb0c764a9a455c11926e636d47f941c18cb208bc26293850cfe423c02d8887205a1e9462f808b2022070497685612149213e32e88ab109e21fc80892010aba43848164e4d838206ec8088c5f2059391e272925c95c7087410d85a915c538fe2978ef09c7704c40da819494030a4c5004e3983ea259c1d14e3587ce0dec9bf4ddd9bba37f2719c3e72b1d38be3fe84b69c570f943f64e27828e59fc4604e2587864792414d497274220a2711c6f7116e4f2a710c3c3101e204489d87bb225206dc8a8463f8c7e3f82132c4e72d15019e0338264943b1df450e455b8afe156a170c01f05c123be1df88ee8f530f4c3d44e1d83e6454a6b7c05d2d0d1576021855c8eeb176c6b7472b87ee1dd2346c0150e5519160e6938a868f0d1c32243b787520eda250c4a10d19386e1e895729ae317346b84e1787925572132c28b04c9384e0b8962a942f0f6c50b4e0f803e3eda44ac59f11290d5e00f8356937f0e24a0a43b7876e26fa377c7770ddd38362ec87290ee1382640787ec9c0b0fcc3bc831a9ae74a8c6b993289bff484ca474dfb85723a9a6fcd3a71b62222a4c2c9850bc937d68df886a9be703949c94deb9bd6100a6f8c3f7077537b696188109bd75644408441387ba104a6cfcd9f13450c06a9e830128f9379e31d82549bc70f0cb414ddf87ce479a6eec7bb10da35aa6ecc77711b91cc639c873106d9367e407913b118a3742478c6952b510e5e478822f045a37ca1a5cd9f072e0d2a6ead4eb0805374e1e190bd29cd3746a9e952f28f937362019657101e205405f913b106608542f380fb1b9313640944dc58d2a38626e0c5850bc90bee462880505f61da26dec237063a43626dcc8c90a0936ae116822f23fd36a6273812e84ff40fc7ce905b04fe412a6a0c38f1a81369e49c88b89b470f9c6cfd459229e1fb26cdc5d92b01366616b82d520811dd63638774935f0c644d783129b2b136c52b4231863208c44ef4d93803600440784d91839235e24bac9750425363615294009b170f8c18f95e09b0f46fc3dc4d8587ea042c10d481b8bba206a6c1c3e51aff1a7c6b14d7b863e22e26bbc92b23d135d649594589ae7040c00c49b5a28652f44da4d6f8a0606842ba472b8046007450847298e561ca43184d6b8b0617926b3c4bf098a201c46487649ac70f14a2384049ac3)))) (q (q (ReplayFast.packedGroup 6 0x1a2c370402f849608ca016c2af008a0aaa001c13100c21e02000d06f0006417402c80011f5a00b48428033005e221c3d2938d1fe601dc01b846d08e619dc01840378006417402c80011f5a00b48428033005e221c3d2938d1fe601dc8568881232247ec24191bd045e3a4c74a803703b217cc7ee904f016a047c915804b022a0fd44ef923501e60c1c1ee83bb028204f401cc5ed043d00de02c80011f5a00b4842802f110e1e9444091912162351c847845b214a4acc85c8649005e22048c8802d210a42b431c8de5202201640008fad0066221c3d2938d1fe646f4001905d045e022c61a8e4d20ee3f740e08d69209d00c6043805b233e1584816402f80b2180c856400380023eb40169085006642b431c825480030164856802d210a41bc001905d0062413c000909b08ba423c01792591bee06fc85c402f8002426c22e908f215a000c82e865f20de0164016908510fe00f445580391fb9000600090b120de000c82e8031209e011411690ad0cbe016401690850a5600ec90a8fdd211e3fcc08e80b50b620b94039928b24c212c450b4001a15a000c82e865f20de016401690850c7219fc031888110fe3fcc8c8806d03b23f749b9811d016a423c22e909b268200049628036800741bc02c90ad005a421403880030cae1974847845d213600bc858848d0a5a413c15288a4805f42b4001865d211e117484d845f214a196485a8059005a42143458603110246448de91b51fba00bc827803f1bae079c2bc8483058a42e432486b0805f0a942fc4003800601640169085215a18e433f917d090600f484d848d0a5642c47ee802f08be423c2638ff3266e4a2c172904e805f00b48428059215a000c31c867f007a426c2958fdd22fa12144409191086246f4241807120de429423486330a16379433b90b9202200bc82781e7047612b499b82cf058e40b47f9887b00ba02a405681d3149641dc19d820e80bb079c1628041260258dc0558542807b00b484290ad0c7222048c884310a1221fc900805908ce1174852908f0c66379487090b9202240b40e584ad02761f64827400380b242b40169085007200fc7ee904f054a17e48588003091a426c233845d02464294427908e800701640169085215a18e401c8fdd007e413c15285f9216219fc4409191007a40449d490b90006105c21685171cb64294343845f08ce42d4847909b116201a202cc05d00b23eb202ec0b921590166856805f00b242c402e905d00e2019c85a8279215a3a4c3268045294241bc12c88a5053a19dc83b908f1c1e133c772830d1fe5017602e90ac80cf41bc856829f050e0a747d6905d260a41da02cc279215a00b4842906f053e0a1c149829d1f5a4174827907700b23f7405986251fe622c485a4059882a42e403890ad005a421498290b50cb2019c847845d08be016484d4067a15a19640169085098a426c2338263214a06c40e88517269a40b202fd04f052641ba02ec28720dd016619290a4807742b432f802d210a18e4933887f0a5622ac7ee402f805a42142178de5091a123c80890b128d63f72016d0ad00b2423c01d904f005a20ac443863b0cba19ea016c05d0076413c0168fad08c6426c23290a500b2423c32e802f21c2131c8168ff30aba047402f405d8076413c0168fad08c6426c23290a500b2423c32e802f00ba21fc90090e1098e40b47f9806b20ba08bc62f805fa0de28047ee405d84f200ec827863b00b2499c847403b805a3eb4017803b217214dc2548d5306ca4ea43e080ad030500ee02c908f0cba00b47d68465214a00ec81690e11056221c95f403b805a3eb4231909b00b2423c037803b20ba0a9445286710a3900ee0168fad005e04ec0e5805d217218dc0378059211e209413c828b007641da02ec5370fb1016601684591f5900b6856802f00b24174044908f0cba017425490b900be1184852802d209e0a642df9259038a06ec43f9077205a480403d87d5257100b6017805d00be1184852805920ba0224847865d0ca600b40e093a100f641dc28483432059017e02e805920ba0224040802f08e2017c29793a1209d017602c905d0112423c02e909b00be413c016807700d1017e02c905d011235b4847405d805e118425384a5214a3f74858805d209e0a6419481b10376019c816405d8946129c2308437086a016482e8081005e014401681c1003a01ec0f1887503010166017865f051a016402e87a10f3e46f4900805f086a04642308455094e1294852908f1fba42c48708239205a1914827411980be10d402e879f023212f417a8059010200bc02881b3209e0d6c6d7906f0f8251046da81872bc64bec7f941b380ba1e94443828d279d017e02e87a5110e0a3401784a90cd242e202ec05f00b9019e09d8051086a129c251887523e5017e02c828d005e194c1ad906f1ade3f7402f84351c6206c4045405f845a00bc02c835b0b6242c431a906f00c63fcc14693a10a5e4294726939e80b341bc83b82a1010200bc02c8fdd00be4174157865f052a35bc82787a5275209da02fc089211e017c70a904f005a01ec81681b91b590166017806700b2022603f808880cf020483b905d055e0a54827822d275242e431b806700c640b462f8ff280b3423c83b82a100b200b403d902d03720bdc17e90a480b3423c83b81b3216a0a8404082b111623fcc26382f72136) (q (ReplayFast.packedGroup 6 0x2142bf85370c4a17e43ec80850a6e18942bf857d09b6506cb3786308eab46ac103948f11ca1d544ac47d9940e25a447e87a5840e523c3aac39f073a036c06787548c6327dc4f991ab0c622672312c583124114de042857f0b06105c29b8625117622ac4968927086a1dfc8434625810a160c2bf85370f4a189420b87d91cd210d448047d9883a106c421880f1056220c233c4e108cd14de04285f90b061f6429b45f9883a106c0f593fb0bf122ee8c292f913ee05bc49348ab81ae03a42e8857d045a22ac2529311071a057c16781e29157081c0b7839d293e54aa3d2c7d3073a038c334892d0c46138ca7b91f08cd3207407185d10cd114de29b948f122519a6ad5815f0cd1021604289fd120a106420d946f141a136c4c1886b10da231441a913f0a0a134c26891e9137a03ec359923f1349021620b83e7120a02142c28a151b6e57943d289cd134a39a41bb84351c321a7c50640859262241405480850f4b0f141f3841d0836210c40388b711921d743b484ed00d1021600380050c1618146ac80851cfe1e9495445f987da17e2441c9050afe240229bc9710afe25b2252c9fd0afe27da0bcc4a5083a106c0bc82072356523c963839d077a02fc37b94af0eb622dc42181eb0a6e1f6607188d882f31294324857d13c205e40ce94af2962019c1ce83e107ea1e7c3ec8079022a02d410485ab24fa1c543b388c9227e22aa3ecc41d0832106c2bb87150ece232473788068a1702d40ee9383008200a20bcc57d110605e40b6850b0702077c0c588d907da145a285d14d0b5216ac9b087d90ec2107420d81eb07da201c46487c70ece1c542ba818b0a151f66a3d80bf268a05b429b838901aa0b3c0f241798fb20f5c0bc88b71157516447648838afa21eca0d87d882f3107420d88c5108607ac0bc47d98c7e107420d8843100e22dc4649459138a257c9e5945d0fb21bdc38a83731f1121ee0b6936128f60a040cf808f03b9019e03394b102d6057c37648758d7a1bd225ec41d083607ac40384bc8a4f065428b44a58c9215f4490858513c2107420d84a503d60fb4421880710d623243e386390bcd129605b896082f314144ae877f27f102de2ed8db709f6173c0f881792282102429d82050e160e741d2843d0a4e087c05b81b282f3176c27d816702f20eb470f81b30052114425243ad8bb613ec2e781f1043a450c61381b3075a4b8231cc6390ed118c634f863090cb0f74a0e4067833a52bca588067074e0e7408384092bde0a02427c4e7025120ae1f388ed0fda234a412c77f23311f660f5841d0836583c40388108faf0bdc10f47d58eee0c6a3d0c7251bb11e7e0ce859702da35823c5d1e9063e56d23c2c5030342059485f47818d86253a297c417083614bcad447559b961bb4116821a8e53105c24b8a128ddf1bb45714537882e106c4ac853712d119ae20b841b133a19ac4f9466984120e74376821b184e066c334822c8ddb041c08180288d9305bc10395ab291e0e7c06b8dcb045a00a41ce859f2706086a33fc3f503b2086a33ec41d083607ac86946498cba107420d864921a519ae34f849a852b177414a46698b6a116a311c1070c45197693589ea8cb3458c8f4429587ae0fc414a4649882e106473c8e6f08ae39a2322c45321210c1615a83048c7f07ac4b041ed8efa07b231dd47d0c731324a9e4635a1d235e2319c1b71af118c620b841b288647a2312d3451b6e24b2311c10301e620722fec13b0052110429d45f98a2e17ce2a88d888bdb1e743144561883a106c2b0451d8efa14722e4c3c306ee4bbc6fe45a38f7646e2231c43508c61bdc74496770d2a0ee48f84579817e558a2b0d3fb0a0914de8f4869f0a5f22fc418849a8a5b1bdc3ae86951d1100ee2e4803a8a3b175c2e585fc8a2f07ac20e841b0b4e1f3c10940578156015a285d53f04260f9450144ef8aa25212272c0a903b912f6308860b11921c746c444b181520782256c0ab0d0512962ed94208947090c15842df9d8205ec1ed93b705be0d9a180d13b118a0c02247c23f27fd12367e5870f038220ea242c41b083a201a0fdd0bd03f5119e21a859d0b9a05bc75592cf09fe035c167847288c717349199315028e2304a1792ce88c31384239445da8b223044198dc088b70a0499d80bc88673f9431f44318c6e4302217d1db03fd10566be85850f150ed6356917e86ff0f046ef417f805205fc0c280d506fd0e5e1ee82088687042c18b433b8ef225120f6c5a303d90cae08e949880bb18ec149867c806f017401b432980ba38e2192c05d1c190bf602e8d7285ef017462f42cf80ba32fa163c05d0e510a8602e88ba852b01744da428180ba231a06fc05d01bd006602e801884ef017450b426380ba283a12ac05d141108ee02e89f8847301744fa422f80ba27c2116c05d13d9089602e89e6841f017436441e780ba278a0ecc05d13bd074e02e86ee838b01743c241c180ba266a0dfc05d131d06ce02e897e827701744bc411980ba25ba079c05d12d502e602e8966816701744aa408980ba18c2014c05d0051021e170825680d72c54576831f15f101a634a931c80cf080c102839d0b52087a031c4ef025901766d5805c80bf0fac8a4405d872e25f202dd121050243d202cc3db0fa500fe1ba8d9c807b502ca2c403b8bae1394219403793e2173c4b591408067150cb2240318dbe) (ReplayFast.packedGroup 6 0x1974002867c890b029c09440058c7e197400681e9083a106c25e83d10b4e202424287cf0f86230443681ff262a1d742f380bf27be062434a800509b2281c4fb932b0ef61dcc31844bd801a07a420e841b101223042b0945f097918160c58d9a897b00341e8800d03d2106c20e8809118250a4006865d083610740f485a70f8607fc05f857d2c82121443685e709b2202446091d3132e003432e841b083a07a42d387c303fe121443685e709222772002c00d03d2106c20e865d1012230498a848510da179c2d387c303fe12448a8879d0c261844002860b0c0a183c1f28403097a500a31fc65d000e00340f4841d08360f4429785a71012121433e81470f862304436857d03fe4c543ae85e7017e4f7c37b81890d2a136450993d7143112c62ce84b08ac3051c2974007801a107420d81e910122304a2f80072ce2248432e800d083a106c0f490d30b0a15844f0800d0cba18fc3e1839303fe02fc8a88147083a106ca5c886d0bce13640f490d30afa558c006865d0c7e1f0c1c981ff083a106ca5c886d0bce07a440488c127be2772324c70f2a41158620e841b001a52e446487670e2a07a440488c128be15822fcc86d1305158632e800d083a106c0f490d3000e15f414ac77f0e85001e32e800d083a106ca5c886d0bce07a4869863f0f86001c2b08927052a35ac6fe89fd138a1c3ca9084db13e5158632e800d083a106ca5c886d0bce07a440488c10c7e1f0c40886130c22001430586050c1e0f0c1f38403225658a420293150eba4f7c0c484bd868a263400440078362158432489610cba107420d800d03d2434c2fc80070f6612f2324c65d001a107420d94b910da179c3e388c90c7625922b0c8f30cba003420e841b297221b42f384d903d215844d6810b11e918fe00681e9083a106c2d34635a33e114c03c86628c6347bc4dd45bd87121c3c9d145378e4e1c84044452f801a07a420e841b0c69149e28090cc8a4706746cd451787e2176c3eb8626894b138cab1449b8bb606cc11144219bda1fb2006c00d0cb9105e3878ed885fb10d4230400d801a251a14ac9f70b0a249a074c0d701d200a20eac43509c659dc25a4085840e0e74a57400d8c92021400681d5052a0bf42c285831432381450a42fd926e24b4702857f12610a560ea86110c160a5449b8927125a15fc49887250f42244c000871b0f66001a14ac5850b0628644fb8a150e4a0a546ec896c852b107420d81eb07ca210c28b880f037a583a0eacdb70b9e15f420e841b03aa460c05f89210b060a5417e897313a6287c0f583cb108620b445b875b0dee548439442fd9c0a279214ac29505f9075620b81d50936108449b449b8afa105c2c182fd08431ddc0e9843b210d0bf605b8a1e83ab36dc20e841b03aa25cc49b8a0313a607ac1f288431c1107566db81d5083a106c21081eb1086203c17e89208843244c2c1897085fb160c4fe8e2b139907566db85090c22182c2a2872500021c6c456886110b222142c38d9b0316075428b83e10fa9075620b860b0c0a257c4b281d5130625a433d843520fd075620e841b10d621cc421879d07321fb20bcc3f905f900360bc8649010a00346db89e0801b0034241857d082e075437b849b14321ddc84384a90841126e2418417083646ac323948f017e129429188bf1062126c34f87548a474f2c6e1899c894b107420d81eb108a202441888c1279619aa0eac00d090615f420e841b03aa46ac323816f291e14fc05f8daf094a19ac501882d108610ec0f581d312c91296297869f1332269c3bb927683ab120c20b841914321ddc843909127424b5c22c89870a860a5a0bcc649010a14240bc84a513de107420d85d9103e16f4392896503d6201c3e3872b23de26ca0bcc6490afe021400684830afa105c0bc81d5028e05b429189cd0e4a1ddc84384a90e85148e20b841d0e0251649058522847b1ddc3a141d58c9202140bc800d078a1424241857d083a106c0ea88b7047a108474688428843149c327842108861bac051804d03ca080c102873d073a16a43b84527882e1ddc84344218c9e110cb0b8712847b107420d851b1c02210a0eac50909060014305860523d21d6ca2c86f70a3607549d09001047a46f4440867b201905e61e28509001a120c2be81790eb6516437b851b13a605b41c4882882f322dc2bf8a1f083a106c485884300ce18fa006c57d082e10740bc8537001a284c50c87c1268a269c4e9870128b222f446188490f3a148c21081470a4e2642006c1790a6e15f420e841b001a281c31888b710861ddc74b4631878a105cad4875b0d2a1bdc3bb84e1210e1b5c3a184370c4b1afc0e2400d82f214dc2be8417083a15fc0068a0d0f824d144d289cd0e02516445e88c310921e742918421028e262c293c38f224d00360bc85370afe1844305881f0e4a000438d88af231e06c420e841b000e25a49a2895f28b222dc31f8842800f003400383e50a4d14de2528537103e107420d8e0513ee27cc4b287c1268a07ac4ce89c510860f3c38088b70eb514de252857d1426280c2e895ab230a4c4406b815f059e0e34a438028894b12942de8a1f0afe28620bcc64702f2119c4f94179840e0ef40b7857d083a106c0bc81eb07ca145c421818b101e3ee40ef417982de14242be8179086a1f620bcc417083a106c734853f1086388a042c64902f2))) (q (ReplayFast.packedGroup 6 0x1f1c1cbc373227e18c49e54355946a1614554435191a21e74464913f07ce0f149e584030dee0dcc3a642f185e21794435886d227644fc54e859306a21e4c1aa43518b26353438a8351031654fc52943518aee351c22889a5072d0bc654e89ef0b260f746a685e50e2a21b4439913f0f3a0bc41a88a0314020d541f394f5078a56a4201869513ee4594532837513391e4e1f383c52cde13643eb43559542516454543518eea176c1ee82230aee351c2ba83a908a21ec43c995ad04150bc62c989f905e20ea44d394b703650bc62c989f914061dd42ed83dd06a2082c2d585ad0ae20d541258a1305e127e63ba85db07ba088c2bb94a51a8e0ea422887b1041602f411c49ef943e317c2c983dd1a9a1c543ba8d611406080c0c289ef13f1287e50f87151a9a2a7250fc7850bb6164c1ee94b713c635845018219143e080a6b0c5771a8e01e46acc7b1072d353669f8a9293eb0f740b6936113e9351e2d59368997f136cafc4c5f946a2aa422e8a908d5f09348bc92068d4f1abc3538088940f281c0144a6594da29845328a25186f0f9c3f64c3588fa03ca571c73b0e820daa525c72f0e6e0daa50fc3dd03e228761748a19803e511250bc3e7142b0fac65342f184960f747e5844f0e861c3404482bd0d4a0bc2509c2e9075e585446f4355834606cc3f080bc86a31e140d18a0307ba07c40bb82390fc202f42e0834f07760d441aa82f1044a1d22501c0d51405283e5048b1e941b516459a47938b56140c3c9424f849e0bb2504c37719b527e600e959313f1281e3f0928e9403068c0d087e11401280e07381b2940306841ee81b3030a035410589fd8b5a02f24fcd2f5030927de073824105d927160cf89c493eb082c3d8c0d50f6127ce4628d89227644a49e595a90dc618f400549f19a32516466e49ef809e228a4f6c3c51bbd27ae1bb89e78b0a26124f2c06d0439278e1d494bd0fc127862ed83f52286087c0d081d88b2b16549b8450ba95e0f84a58819d0bb625a43c2914d02da51ec2d580d50a1600a42be80792a0a25da4efc70117fd277627d85cd1129274e014859726e21cdc4dd49cd8d8e3e0a4e2c199005111ae228846a937b136c55349bb8b2a00a41679486936b136c01e49b38b2e35824d6c3eb1071269e06a80bd0b5a0e5a4d2c0d504ed267653e832114c1266e1ee942c93332a743b388d10f3a2a241df840106ea298a4caca81154620e454f40b58b2e25a4a58819d29aa1dd493e80790b5600a405a83969323165c0ce838f015a078a00ec01d002206124c7c1c50d860cea4c5cb370b0a34da0a0c141062510be1e1842e930f0714b36497f8b0a47923d8c0e7005106560ca800f8f62003a305c4ff0c151bc637881430a0d1dbe6d086c707ee1ddc751876f0e3e07024bec267012a5652434c69510d125e61e29561134525ce38a8f888c4b189436c485d8c7a21722f6c86d10e655842f6497187ea0ae41ee8969007219fc0ec822d29b2450a01cc19702be00e24b7c3c903fd25b634a936e92d71ddc9d1496987ba57324b3c4d90971217642e92ca92cb45bca2c495f87aa257a4b0c77b0ee5257e1c692268f1b1e3430a495d8d8e0fdc15c954126c925662f3918923d125562ce8462928f1eec89b49458c7a228638188a110bd250e37188918e3a218442f485d91222172002c5051a6d000e002800282bb00140ae4937800a396a498c0052add003e002800e8f2300143c8400b800a002a42ec00510b918560028614925b001495e485f800a217a3c1c0050f051e36002878c924f0f941f18bd492430f8c656491398c6141464d490fa2761842485c7012b39241635686e092030fd40f986ad07b20ae471e93651e4224bc07581bf255a08c247ec4690ce63ba247ad13f0dee1d5a479c4350b361182476c59b1d11239635691d891b30f9c68a48d386f60ddc61b46678d721d9433384d0918f0764a9848bd8d66268245dc3e31a9122b626c852d8a5a1d6a455c77f28452216aab886c91072e246fe8cd690fb51fc137807b2531212646293c6908b1a7c8f4880d901a126241cc6bd09b620e2253c48f0e9501261ec870d049a1aac1768fc90caa1b8402484a7247120b608c86e08f97136c23a91ef02021af43e5482b87124c220f6c5cb03d905060a087d490530f9c1e08505063e44ba3ecc77b218d1f5e473806923b91f5603d81aa8f6706fc18c477189b61d5635e94888e530ae41fb86c70f5a45d4aa086f30cea07048b2472182023fd238dd1e90dd746244c1467d863e4702335c3e923de1f1c89d865daafe567a322c101022e3fd231fc69524a918e63bf89490dc245a436f866d038118d638a86318dee1d22309c59f0a7e1ff41c78f888c231ee445b898d132d13261f683bf080a203c4628769227654f4264887c8c17059ca95452f918a18e220ec3d9057208fc8ae844d1c6d106e14095ca801b173406f8441259d001e3398634800b001c006865d03d2107420d80050a5e210c869886b0afa260c3058a128a5f00140038a19001a19740f4841d083614bc42190d3116e146c98a460f84a24bf220cc7b910d622dc6ed93df0bcd001600292a50eee106446e460b801a0f4432e81e9083a106c421852f0f7221ac45b81471bb6179c98a875d017e136437b869527ad001600289608ac308fca3445278a4e022220cc4190c8912f63bf957c800b) (q (ReplayFast.packedGroup 6 0x1d4c90f94bf29625932145c28b126109ce12687108303033419c82c503023a5c13985090e1e42ec11e83510e4e0894246966521664bc431e905f215e1d3432f92bf06e62204447889d0e060f1430686e508061a844078815108620cc24385e686a31c3c3a142738302429c13980b52c320f941a887430e960f1437b83731baa29021a8c7150e4a0d420c0c273016a03341ec887f0e4e1c94397873707f6060424692f1126241544498d9308a201bc35794210a6e16a42dc82bd143a45020c0c87f0e6e1c9413980cd07b202d424788f708de224caa8801100de06049378a351452044c511487f819a21fc3bb89f512624f6c2b5889308a201bc2bb49f5870e474243fc0b504e603343bb83d911ee15dc237928500de47cc0d28893070e515a3d5d13b23de2a12139c0cd0a8a176c3d587150e4e1c944fa90a7044a42cc1a8870f091a42ec9ed863d20be42bc32f92bf10fe480491290910ade114410e82732a2202bc7d7435186aa0d44a2e49f58f561c940668737091e4f6c4fa89e58bb6224c0d189e48f5702d40668a1312a2429cb3287430e961c3c1b987aa9427176c0668a1309f6196c2b8844f23361e8424688930ad624c2509c7750bb603341ec80b50f4223dc2bb81a308de224c1c3823f014a06049de8a1288df11c423786d527420bb4026923891ef599406680b508a2466c964889311ee27d682a893194ce29b43b88a5e91ef0dcc39e87ab2146416484f8fa70c6e09ca449c3d9015e5264ae08043142509ce139828d14ce1dc453647ab86aa1eac1e2966f0492595c31484912d2a2a9237fc3d9049603ac0b88a128dd702b4375411581b20452375c67308e1196e27d857100fa4a4a291c5db07b24ca41fc82c72b26544491a94bd0dd508f62c68725047910f621e935a8a170f9c5f941fb9f960f0c1ec87250eee0c6c6a78781074e0ea41f086bf011209343869207264e0dbc05f8373028e07ea225c6f71075033605a80cd1516290c1e495891542148c435886d0f7644fcb3581ff028e54b454f80c3153e136c23a8a8b029620d446281e911ee151428589970df61bfc42186970ff213e430a89310cce112c55184d30f4203fc52a45239306353454f40cd819a196c291889313ea21b4439879d12f2294a4fac5e513060efc28482c50a8a353452b88fb07ca35242c3885110aa1fcc4fa8979134610143e3837523de0c9a4fac3e5101e204489d87bb2252085489580fd02ae000a269c47509b6134a291c8930cb603344fa886d10e61eec3ce8dfd0a4527d64c18d4d1529224e05a8a408cb7033405a865b14a228fc44989831a9a2a32449c8730f3a224a32dc0b5147e03342c58d4d151a136c3d0966f1521033606680b51ab227d4520958907ca352450385451306179455285870d5a2164515888713f21c943bb8001215e42cc32d93389ab302d40668a410f4227e4515c5ed1306179c26c9589154a4efc71947ab947a18c63b88a4489870404afc40cd8b26033452883e5016a28fc1e18a8f2d2a224c4c185e70f562a3426c8a910986497c31886b32a4628aa449c86b10da44ec3dd8a2b22511eae4c18a8d0d5a11e63bb91ec819b02d451f81e9151e0b146ac886d0f7644fcb14912b279656a40ac86fd0a2a201c23a847708f203343d588930d4135661e189830bce2a3426c87a115220f9c92f86b30ed223243dd913f03124f2a6a6d5210a7254b2532c3e714c928ae0c58a3f078644ac4d181471a9a0dcc0da81df145535362c685970055148e51685232ac218a454e4a65aac2100a50fc5db043a450c0d081a3073a0ea48a289a6940f21b4439879d12f1280e1e2840293f327e45544a01887a11ba4fcca492b122a420fac1f52a1527d651b8a512b1229624d3ca0701b200a2015c02b148e28cc0a88a8e870b0e14720499586424702494d1ef150105fe3a782b91be102d605a817f0eee165c39283dd26e224a43a58199039a2652395ca6306ea2a220bfc0b502fe1caa4ceca9314fe294c4cdc1012bd515d62c9857493330bbc176804f0fc11cae05a85d90e4a1ddc3958951022e3fd49f389992c3216140808a849333164c853417f9b36163439285d909f615c403e85cf2a02365c1ee899902ce05fa4ccc3dd081126563d882029253165c39285d91a8e15d42818d589013424c83d900912524252347c68f01761202192c23f22610b1e1fc86a50d560b1c19286cf1d891bae3f082ee85e3044c54240b587ba0bc410380b48a172a2c54f83cb0dd61d6a05aca9d0f8202d42858a95152e2a24375945889871c546a6945d119e20cc2f388c9227e4f2c4c881eb280e130c404850d152d264652c945914a1142e17885930f822a4c285937113ea351c0c5863114ae20ae26d966e8a1705b441583890b261c5429b945d057a232489f936102da0f749e595a90dee1a5494882ef01aa271416781e0816b0bc43e094af12e252c44b4850b016a26441d483e101f61c544ca9593133651744cc80d511a226744dd879d077e3ee2178ca9d05e254046cb85cf0b261f041ee89f9247610240bf8451134e15dc0c58a930c62294a4d3d5010e2a269a4fcc2f113ef164c05b49ef953e285454084db1aa9269e54983e728ba233c46888330f3a179c3c987ed15110bc62c987c105e2588c1aa966f0f2616144d2c4db15491e4e26d8a308c630f9c1e2953f12ea) (ReplayFast.packedGroup 6 0x2dac23a81e90f4232ec4c1841510d621b4462883510861eec89f86671af24c544cb81490dca18f434b85e38ff21852178ccfb0a8a0bc42c287a109bf11d44c1886b10da23143dd913f0a0a2e540f48997262a35e46fe88430d361b940a484de85e311d42ed85450bc621ac46288350f420bc427d858d147e2e5428484751229294634a8a1e947f0fac35e876b09a21c54a2a4915922a07a42f1886d227e1eec6bc9673132e434c0a486e50c7a137a178c7a10bc621b43dd886b118a14141784a2b95f61e845948a2587d6355250fc4ed0dc128760d9821e942b0f046bd478b878a1e2a1d6c5cf0bb60eb406d8c26907328540bb8a1d0bb620e407d821d0342068c14084ed0255287665a8ca10b0a00f20bbc5db0f0a05dc06d80cf0dda06cc10e41778bb61e140bb86ef03661bb44f24a138d3618524fecb2115f62b343e58b2882ef0f6c0bb820293df136c54f49e5a2860ea44fe8c2693a701a437a49bb9f961c34044426ba006418c834826b20cd26461e5927892a31cdc3a085768dff0f144c2404b8036012c37f94228c73005c4a883a28097006ca0d801b27fa274c37f899100360f54702858d0c7226ec0254639803638141ea89910b1a48dc1c583e10c722a724e9c6ff2afa006a4a4c86d128f44fc4a346398c72252426c871512b526464c886ff2822006a4c8c01b27fa006c37f957b07e21bfc4e98c5f13ca27bc2f2886b10da44fc4c883010b26443a4f7c1132c3127965148a8508ba29f24e9c5eb003526ee2c693da85330a6486c49b3808e110a4a3d429128d269e22787270cf1228e14f828521f50a4614f829121cd1ec660d82b90546099c4518e370f6256340e0499da4b6125a4ccc2b907aa48fc2fa86cf05460baa4a8c6951ca524c61ab82e8925316a494e48f7a0aa238c238489d875e05143f045018a02127244bc2ef0db60af4b594893a7aa0aba447c047008614ea43fc45f2c5d096612c8d2e892b0ab4b4e91b084b333b422e8b2e809710441d4804b0e4e113c3a185770cf2552ca3686d10929012e43f86d905de0bac366804b0c32096243fc6a5044a08bc3a1472188d211c402396548e0706e47cc46ff8efe006a0d6c1ad1f323e8c0e18fa68c1b067c0f045b98f8e44ec2a3c7bb227e21acb484523847e45e48ae44a7a33649042bb44959b76113c246c6df00621b32243c45d195511fe6149459184511be177864d05d10d7eac686a686ab00a43d880bc851711d424b9171092903661c79596819b0e1c25340b5845e08f200dc0b500360a2c5218d4d0036033405a8a4307b22a7c06c8a55130621ac436913b2aae24a206cc01b153e033405a8a4307a20f6406c8983154621ac43688c50f7644fc2828ddb0eba45c454040d98bb6036406680b50ee6148a145c0d9019a3f2c1aa8e3d037e0a2c7e58e3d037e0ae41ec94df0db2164c8438225214e42bc3a180010e9609ac1af901286ab036400d80b514862a0455083510a0a0d54551435187a20d421aac9510c8a2952178cd25172a35f45944181aaae17e206cc0d9019a38f400d80b514860f647e581bf2aae21b42f3898309b2497c54f40d98302006c06687770b2e0bc45408aa30226036452a435191925a4c46742f18eee006c1784181819a060400d87770c920bc64f78aa2830302d400d80cd14862a045178aa12c460bc42f28a9f10d644ec46289290a0a29540c08aa285e3136c20a42939b82462c6be41fb8202528a078c469008e11c200dc0f1003607ec066428b8d5a1b620fdc2f51f9638f40df9071058a164c85786d924320894149874b0e860d7482840f18036033471e80b51f9606fc07886ad26ca02fc92f84d90bce21b43dd9629148103c62c980cd1f96006c71e82b907b203c41c481fb044a1b540e091d1051507ee0668389003638f47e581bf057202d49b28325243e364c18b88a50e4e1b6c3a484d90dee151c2f340f183f6006c0668e3d1f9606fc15c80b501e2089436a81c105e24744227857708e2381c33c42f187b20a2ea6f94a881e338f47e581bf05720f649b2832505d6487c6c9824b062e03c4452854300461c9c44b41fb816a033400d8e3d1f9606fc15c83d90bb60fd44f0914322ea092ca0f921f05d21b540e0804d0cee11b200dc593003506062ec86ad07b23c2200dc1810d5a006c8f641158e1a1d3200dc0cd0302045406c93610dfe045c4d3801b13a50366356838926c20f640ce94b1136656cc0b8802901b2266208ac181019a192408a80cd016a06040fd86ad133a0d5414582f107ce1bdc2c2851b107628845148a250642378a08ac0cd03021ab48f686ad1f960f64270835113ca1184238843708a2113c04482bd05de045450f4351870e4b24341919d24590bc61aa82f12c3107ee06680b50f421ddc0fd8117147a1c8451b428bac320f949e588b7118644ec3ce9129042a583c0de93e683ef0f8c53f4181830203341c481f720f20e14857874b27b61c94145905e83ef03340c0838926c202d43bb838527b60d4438a872f044a4a444dd893108fe07dc0ba89b3031606745299281153907de82a85df0ba607dc237447f89b258f454e446f88d24e8413e41f783ee116432a85370ea611fc2b24351830203341c293db0eee0e247e59361016a3e249b8929b23a224c482a80a3059e110c3f08351089e52a4369867886a307dc1ec81c10112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d025e5cb691bc2316a5dccb8d1bc232025d5d1ef169d2db65e48de1169d28661f58ac693a72c148f78ad4937b4c5c4c744eb86f60ddca739151036a3b345ff8bdf09d62ec247fc1b511fd0d563f0835483ab17340ea441b802a106a043c64d010d0d2e1bb834a931f136ca0b42738d5609ca1b0c3611431187e30f898e92eb0e3c8c945bd8eee16f216fc3af05bd147e2c0851e8a170f94285493780962a623c0c7770f010cae036832a92630a9c7724869a2da0ae41f783a307aa24c23b6c3d11ab91c8631e89368dcb0f0c6ea45a387ca25d2010c57f004116260e5858889870f44b4a423187ea08c212cc3e3195102de1f183e517a102d61f183e707ca2f62007c4c3016e096465485a3001e0f9426c91ef02261f1c89d913f101e21ac3f684151072370437280b51a5e33b46488c4f2b521c3c1c3823f10d11b960258a7684b302dc00784c309b228c405a8258816f003c2d180b7098636545678bd10dca0f1435e88290dea38d45e0837306ee2ec42568bde8dcb130c05b800f09b2365405a8c0484b3317c57e40b58b26176439287770eda1d0c3a587810d7e26ec05a83910e4202ac2288473274212520e0c37713a6108205bc4c3016e168c007804b0f421b9205bc4c30b46003c3d089fd0b2626f40e08177016e09645d58377077e261437a85850d7a32f20e0c3c503822db45cd86bd10521bd471a8b6106e60ddc5ab84ad16f10706654829313fa35246828cd313fa13646858829038231e24dec9fd0b26136457e8b2f078a1af428286f511a20dcc3ce840506422b7c05582af233611c2372ca830dca26f25d5cce7194633b453ec5850d0127f61f183e7198526a61e189848faf0f143eb492d8b8e204244bc3770d230efc4c241358eee04d44a745a3801e136c67d41c18b263f2c1ec8897089e070413986db01121acc348876905de168c464489789f61e842ed94210ae206840d182250172225a261c4db001d04d63c086bf0169006e6f08c88801f04d42a28c1b098629f400789fd00360f942f3886d10e644fc3ce87ed19625224b1e8661125a26a465189b7ab524f2c4a1c6970d36250a496d63d291219842f3886d227e1514a80892d136e32f4ad493cb0d0e1bf43718937280924b6b1e94890cc20f942f3886b2276084c0c688730f3a1fb4436913f03d615141e295a927961a5c34d86e30e3a229c197892d0452201200dcbd117b20f9c1e285e712b221b44398bb9227e1e7400d80e12b521fb4201869517960dec9d28baa93fb2c1456383e7291257e42f3886b10da44ec89f8213123301844f9400f801e24641f285e710d621b4439913b0f761e741098ca116d124665e88bd9167e0f9c4ac8d490bce2ee45e5886d10e61e744fe400f960a003c56340c386ee0efc37a400f87ca2bf448c8ab10bce57e4435886d10e644ec3dd879d042644acb1486290262018471d80350186003a509d3150dc61d566ed8997018e030c34b869b0f19130e5098755098527f61ec89150c51130e50989fd183604d42618c05068a2f241f183c50bce479c1908c2299430f0c89581b5134510ae0898d1e885310ac214878c93fb306c09a89fd09862b3c3b88ad498bf044c59749fd983604d44fe4c1b94fa306c1f28c5f0bce21b4439913f0f3a2be41e295a90eb6583c34a86f706f632a44ac85e38bc6316c41d8c2498bf306c2618a7c983704d45f58135179a29f409a83e31836179c439879d1072308c614c4151779308e1e2886d10e644fc3ce95a90eb61fb434a86f717b620ec5d74c1b87c60f141a28ac50eee253c18d878113061afc1d380b523ce21b45688321227e5164561875b15920e1c96c434587c60d1253eca13194d29b62f38a6799f6297e436913f145747a463b4a13826a179c435913b0ff1264e5a28dfd17b91fe68f78be88c2b2c844ac8aee85e359645c1413585e204d43d08ca90c2a1fe42f3886b10e623143ce8505082a32423fcc3e30036179c435886d10e623143ce850510721fb46278ced02ee08fcac88b9a8c2b1d54597413585e204d43d0861512b2316a1a2c31f1afd04d61788135003605dc3d09665068a2be42f195e71029178e3f68c9e868b05dc3b88983141e21cc3ce8a02826b15143d08135068a26c44c1886d227e178c8f48b5a8bc7260c436913f0f7621ac41a88c508ea378489594e718ce264c0a494892c7a52e433395a90d6a1ba43fc8a1289d716344fa434587c60f143b891e7063e320209ac7a10a8a0d1409a8b69130621b489f87bb10d611d42a281e92256539c6fe84ea826b2ac448c8b0503d211d4a44963d13061ad435c886b10da210c3dd913f0dd244acad493cb026a1a6c28a85e2868b0d141f184750ee2260c435886d10e644fc3ce88390fda28ac5ac8b812b524f2c51fc695089528ae3f6913f0f7615140f4912b29ce13ae0a495a92796210c34d84ea93ef0f644a3434587c61dc44c18ac110da21cc1e287bb227e1e748f3912b2c5256a49e584030642051c05f86950dee0d145738e65162526c65748513156124561b9894690730c8473846e5905229da30ac771130621cc3ce8c81082b0f8c18f87c885e31e84178861519650bc637282f112b229d2178c2f10f4228ac4fb84148dcb0bc4515801b2bca05dc3d084151a32117466e44159072340a178ca2b05e2105230aca251a3d10562a28cb31362) (q (ReplayFast.packedGroup 6 0x1c84a0248ff878a21a420186f51c3220543598695106654742f3486986ee334a393c3e707ca3012275c00f004e003c1288e1f05160ae407083dd05de1a5421e8e1908420dec669915d187d10f61f28bea84a30a2c5c2828b04a213ac1a18a57087a1e84553443d84a2003c14584eb0686295c4f0804b1ab21c441f38d490bca179c6e0857d151a10f44d244eb8ed609441458a9e86870f0c1f288690bca261447f8ecc84a3003c4e6828b0ed613ac6858cfb078a2e141f383f5021653bc0d181a11a920d0c38885e50bce37042be84d919a63f2c1fa810b29de068c1288d048e230f9c43688730f761e748958629080a070c63c898d11cd0d0e15c80b92a2a4574669425184a21c9c2b78dbb08d202ac21d83b72a2909467e5870f0b1a13ec1fa810b29de068c2ed89f50ae21d0c0199515089e0d0c15f83b70d9e126c128871089d7003c4e6828b1a160a2c70f83c5170a28941f385e512ee1c542754e1f85161dac67d44eb87ce21b443987bb0f3a44ac31481c309d528964348bea932728944c94d5987820f0c5b0476b85161dac58b4961916e265a3b5c76b127e003a3b5c00f12c20a2c685800f0ed6009c1458a948ed70a2c54a800f1ab21dfc244828b17d613643d1857d170a0fb41498cd31a0a37f414785110f7223143b547a387da1e8ca514d59801e0fbc3bf9199001e0a2c58b84890bce27ce43687bb1287334c6fe8b84904b2d1c6fe8bde8ed71acc360876b045e569a145c28b12861e4c4ac894300962bb4145c825001e0a2c7c186b3265203ec6ac8982904b136c4128943009622ba412c8250b2659ba412c4db12860a2c41289591136012c63b48259286012c4128959001e250c244804b0bce21b43dd8a3b1bfa29c24a1c28b0bb614c4007491998f6539c5ae482592b231da2fcc8250bf10a2e00789cd051524462768615815604ba145c28b0c2a246456a8acd0a8a136c1e289112c7a52242f3866110da44fc3ad89430eb92466007828b0c2a22ac562869f23d222fc418877f03de2aac06484988c2b003c4e6828b1c3e27cc51a804b0a8a1e4c1f685e723be57dc30a886b10da44ec89f89192a7d27ce70f828b001e27cc59484db0bce2564436887315ee44fc3ce95a92c1e1a541b98867158225e46c08b1293e70a2c26d85450bce0fb48ef95f710d644eca9f8061162a21b489f89f310d5387e145800f07de1dfc8cc8e1f03032b04289818115ed387e0078e1f1c431c6c5764e1f87de0ae470f4e098d8a549a700cd950bcd379e89f961e8517260c145804b175321b489f91e914e52db6462913b2a7e37440c59374915f256464048a79bae38023d8c4ed0a231b1436f428b8516260a136c26d062d0ade15c841285170a2c15b8b6d001e136c288895917791446436913f07ba03844789164872b1ef45de428b93061ec415b8b6d001e21b489f91e9177e0f7407091650d2a1d743ab839507962f74a808bf709b621b4417886b08ea14441454861820a042401446fd81560aba15bcb6d0f62003c37e8983139a21b489f82b723d256a45d48c80856f21ac89d9129031a0f94439879d0fda085443688c503d60bd42a2947d1b12198423a80fd0d6a210c374871d114e22bc197913f078a47a415b87e28dfb260c4e6854510d621b4462913f1a0628ac4eb947d1b12219c33086950eba1d5c1e586e319a21c74a80886119fa1bf435a885e994347a46444ba98d2a219a2b2d1e30ac92db600787b11bce32847048983139a21ac4368873118a1eec89f879d16da517438a8ba923d22cf25d4d4e71bc2388c3148bc306f616344fa8ba89c132efc2898b449943260c435886d10e644ec3dd913f0f3a0bc48948ca11be10bc643687bb05e121a61e188691c42268c3dc81bd1aa1379e00787b1139a379c4c1899390da21cc4c9879d0a16280c1bd8c2293271eec5a293351325379e4c18a25857221ac436887322761eec89f879d144a142c89487ed19422dd46f383a7078a1d6cb0786f706e60dec6f78b54944b0ae46818b8322960e74aab4869a2560f0c71081c3134520963dd8b951bfa555c1ec8ce48037006c5ca47b1801e0fbc4128e088c3b0ae44348a2507de4f048cc83d710ce1ec4367861c9c570f5cb3c923b050121a607088689baf21b48508dd6977321b43dd8bb89c4737f46f08bba9c3f452c435898288330f4420c4e159bfa378463a4e0d9bfa336a704c00f1bca22ac700c9831bef21b489f8df1a3d22d726f3d14b171937960c085130912260c6ebc86d0f7637f4634418187aa06024b0c5d912c13756095812d008203da02fc10100bd372e07d89ac9b8f02ac56b480da3d21a7c064880c9b6b1ef45b34daba3320ea49fe8d928f7f378406487be9b430c74ad74d9d8d660a3a6c9c601144935ee3dc955894df29bc3704a2587ae038420995dd2d3d003e512800f1529339e1f5868091eb575c8ff400f944a32a40078a2511ea381468548f587d61d84007877f0b260a3c2768a1f091a1acc34a87270ed21d0c47a88c8944b136c5124a6f8fa21232512cce7009628944ac8a6e944b339c0078e05144935ce92b8202944b012c512895914f535bea468a729adb47a453d4d69a3d22f226b0d18b130535762c28c0a9ab321ac41a898e99cf003c2768ce69a9f16c436d4ce78efe427265ec3d319470e0c4a34c5f8d563c1260dc3d10796) (ReplayFast.packedGroup 6 0x11242238754883b229c20e800f19fe160c52f85e4915f291c6f08a78914f22bc20e88a711ea136c53648f592060192475c739214d229e20e800f11d6160c45385e491d7260c6eb8b88917b21ac3fcc835117a263a059d2a5265239240598202883b10744578a9300ca1fe43bb81d311b31aac50f47f980ca003c3fc88b38e9e0fdc95682b907b2209ca1c8105065202e43fa8a048ff31fe467f48af921201923f8ccad0fde2fba20ec065001e1fc420e8cff152622bc3fc83dd01c2459434a82b90b061794436913f10d644ec41380fb0eba534c1e58bdc8ff3160c2f2886b22761fe465348af81c20f7495295e51c9235ca455c6c711ad107620e85830bca21b43dd8cd11bfa2e0a42fcb431bfa2f6a3f8c5eb00c910766b0841c8fdf37d44c1455b820257ca20ecb931bfa33821a5cc2f082a308215bc0b50fd901962ad841d00ca003c15b84db115d0ade1a582b7153a0f740708d1513122fcc2fcd4b71b7e080c2d481650dda137a1a5c2b714120d2a15bc3e12cca142c54e82b9021603841c98313056e0a94092434b8696160c37f434b953233dcaf2834b1a6d158e5e4841517b1156e20e8065001e156c68a8bb91ad5156e2ad8d150b062e341e185e510da0f642b195572cc9158e2f288730f3a21b4201837b0f05156e2ad85830bca21b43dd8e0d1719156e46c855a88470f6415c84231c3913d6224844709ea1d522adccf71a922e9220ec41d0bf2160c2f28ba900ca17e42c185e510da44fc20e85630fde47a42c185e510d621341f391dd11fe2ef46db8c7b09e61dc462d810b1b0a062c23a855b21a6133c6e747ef8b061794436913f11fe47a42f288730f3a21b43dd83e723ba1acc48c8b5d177a1c3c314912b06e6051c3b88bcb0c121ea61d783a106d51e263c4885e8bf3107400785e38e3631f220ec56300ca0f9c007841d0b061794436913f0bc60f149e5875d130a1bdc34a83730fe257a22f1c5830bca21cc3ce886d227e0f9c2fc8771058a0f149e5875d130a1bdc34a837b10ce178a2fcc5830bca21cc3ce87a906f617e23d4c5830bca21b41f38783a27e0f149e5875d130a1bdc34a83730fe236045aa441d95321dc42fa83e7083a1e0c1bd8a02883b17e41bd8cad188210745c44783812231022fcc3e7140517d640a88331305158e032800f0ac6160c2f288730f3a30dc436913f1a7e1c6438b83e70bf223ac1e2894b11ce47a44c286970d360dec2fa45f980ca003c2b1858307ce477435983c51166239a2fac7830fde1dc4193456389b658f42f394890cc221b4439913f0f3a30dc4e589b68aa729d46f08a4280cb01945498065153a01942a9800f153223fc44d8a528aa701942a985630b061794436913f0bea171c8f48a3a8beb01942b185831ade154e1ea855307e250322b1c00f1531154e0078a9911fe294a26fc21d019604921ccc49909da27421c9c10b2a3636120ddc50516d101960078065037624fc1cc85830bca21b489f83930a6216a46df8a2a872724fc1c98ca1127e23fc5f44393927e219c34a875d072626245f44399927e33fa0ddc065001e06ec1cc85830bca21ac4628ca31a050e661cc871b19090e666948cb707d65794b0d856323b90bc604981288377003c3bf83d727fa4664863860107520f840d48d93205e575c82881bb13122ebc5de823717b506ee3bf919907c206ec1788d1483771dfc9fe91990752364c1eb86010b0a06ec7d78ee5012623d47158c5085e336748ee4065801e137c03282f1172a2e4c3d485830bca21ac436913f2cba20d4462810b07ea468c359847509b61da43b284d10732154c42142f1801e0bc408585f525324c342768dd485e322ac1788583122636d2178c8ab144901966f280650bf20bc46b545f9901a3212032c99302160fd40f982b9234617e435980651ad6160c435886d23ba231441a87bb07261d946fe91510e3205244cc913f0f76270c50985c708ea1124268406593f6106423a84db1306231441a866709a21354436876500ca1eec89f8a13029235e24c9c9931ab235ac435886d22761eecb038337003535662898c84932733fc4c98d6a94df0e84a8d49999c7a0f64393cf21037d17d66c2810b07ea55f48b685f52346266403d86c51149137e00784df0e4e29bc5ca8b9316d632f62c18ce694df1dfcabe8a6f09b225645ae4a258e362d923d4cb95172623fc5a247278f521c9c489cb4311ff0fb44c447a996962e943e58b7089bf003c51284df11fe35ac43687bb1a061dfc3d4957d1c2923fe69484bd11fd137e0078a2509be35ac435886d118a1eec6fe8de11226328e2828ca692271dfc3d4957d18d1137e0078a2509be1dfcabe898310d621b446287bb1bc2244a26fccb70526137a512ca251a2a35ac4368cb10f7644fc1458dfd1ad22ff465e8be6944b28946b5886b10da44ec3dd83371bfa37845ed8bbd197a2fa2512ccff194628942f38bef0efe171c4648d9d28f9289643687bb1bfa3784512886d0f7621ac89d86332a7d28965128bc49947339c6564a2587aa328c5f149db99760a2c5fe48ff8a26326a393cb73169e0a2e1f48988801f003c1458b1689d7203c30887c884a31bdc9e5400f85162a5400789cd001e0a2c70f80270e4e342c14584eb1c3e0f14128854511fe540468285851b8247744bb88e710da1ad435c913f13b631e4b3187218dc6))) (q (ReplayFast.packedGroup 6 0x388e49b8a9d105229ca70fc43d2cca2a241e28403101e205446288331ad62a6454e85051b8219246554e1d8b9a1db2482c4e71209385627380e50d5a38bc6f9464187ca19025e3c1f30e9e0fe407c88dd26522f1c9524e0d825a049427380f69bef139c071812a842f0fa410b4df589da54ea6f2c4eb049255dcb2b4dd789da54922fec5cd0bf9373e1f8877f08220e841c94dbb87ae575a6dac4e72bb5267e1f681eb0ed2267c46482cb0fc53676864934927d641526c9d34927d6444c8788fbc9b0317446df4d738c460eb26b7c39f028935a600a8011035d356616183df07752f1e9cb95ce94db2f1c5368be49a8b027c049802899d351fc77281269987037476e4287a06640f481c903b050e211a44ec2ed05de092c1d482bb045a087c10d85b3020e274444e4ca3a9624d84376423b845a16ac2d4821f043a0e9c08386ed04760512650c0bf2929212e1ba884a98a3596c07b813b270d30be08294b498473adc3144bd99b5e0ac25e5c323063e30b25dcc4e30b3a3a22427c0ab109d2db631b91fc94db08dc5da4a5f9b5e51cc25d4195829a06522c0c5812d31292e1d78333135d28ae09d81dc941308dc62147bf8f7e47ba377c2b914110d5607086ed0dde066c1aa4a2582d6081250ec19d0b2e078a424c84916d928661ba87fe941336141fa810b032e066c1c980b913c9280e2cf87f693ff02a42d2963a93f7167c1c489f38152205a4f2c0a7024927460b081710051272e0c59436845308a4115880493930fb450c49c387a20f3c55749bd8d66267a4dbd48b116d266615a831f2959017e15a831f00bd264e400837c80bf1af402f45398d8e1eb43918f4e889b176c50e43258a721134192495d8d561b82290c7010a4125161e88d448a734e94291869506e60922291c23f22ba148c29c88de86030f9c3dc87bb06024d5a4a1c3db1c8a05941408208924349ac58e4919863e0c8456b424382ee090a486d5850a0921a637a891511910eae3ea8fde86530ca400882b907560ca46d994328fe32adc591815b16111f5651080c9144d0576098815c8f1b0dccb074787864210123c1c3870e33091c9ff46558d8e1b7a0e4c1c91bf910f612c806515290966224871100ca003c32a8259087a1a461ed874f07f2177405992a5297a4ca49868e49046627fc11c939701f2292c762443d9a0e33ec21e898917d5096603286550faa35ac435913b10e61e74348886d227e1eec2c184490e2233ec5c295a9279644ac37b814704b20dcc1bd836d187e091c0e9425988921c44032800f13520964203469199f61e0c8948bea8cab1124484871084b309644c6865518f1112600787190e220194224869119a62a642c18cfb079621a44c28a6b04b1112622487110fb21a4238cc7110d22177422485310e22019400787d91a0e160c67d886904b21bfa348c00f03521c440328d0719a61e0c38c8cfb087a21a4348478383222faa348c5830d211c663bc902e889301940078d0713e635aa223c44708921e32388c0651a161c44032800f1a0e160c1f380650fae13b454a47118e22019468547118e2201940078d0711fe33ec44d8bea8e2f141465947118fe201940078b851a0e342c1e28d6b10da1eec6fe94e7227e160c1f387871a7e47741bd87170e3224343c18710921b2724473875b0d0e251241dc5e511ce21b43dd898c8fe31fc4032883b081633ea405c3eb2cd2202c38b87190f1120ee41d8d6b10da1eec032894291070afc014483b8fe201940078d1b001e01945cb883b1bfa102c674483b8efe1f0c4618a99104b50a450f47f18faa01946b587f110d621b489d87bb1bfa20945f58d6b10d644ec19b828b1a3e12246614825904a0cdc67647f1973623fc5a347d5801e019468347bfa27a28520e4c151039117e61e8869f056a1efa2fac43b0a7d178e117890c883b06445f4439587b6550c3468a1105021bb410485a913c9090e1ee80e10bf101960078065083a090c2fa839513421acc535848f1ad621ac41a89bc891f24841e2840518fa0c7c65643958bc6160c6b5886b227659441ca4243801e019420e82430faa29ac3bb88dd01662a642c185e510e61e7453f83c507c620e43f6840314c62a241b9848e8fab1074032800f0bea1dbc3ea87f10b061794435913b2ca22f323eac3e310721f542c1828b184617923eac76f0fe1198e1a28bc481670f7407080b28487090c0078663144a160c6fb85e48cc7090c20e8065001e198c3ea8d6b10da1eec89588730f3a37f46f0883b14d62f2a41dc1471072074c6349399182d1f563318d6b10da1eec6f083431779198e4c1886d0f76378463e465587f21d3c15c92ad0216198c3ea831289eb1b0c044424d89ea1342121c00f00ca107412188828093074c38686ab0caa58141268777009205e47e44243883a160c2f2886d227e01949e586f71076074c3bb886d227e56a434a876f0486093432a80491f9258140bc424390e61e741218b6916ea244e1f187ec848721cc3ce886d0f7656446fe8243193e20e4618483b883a160c2f2886d227e4f2c37b80650ede1ddc435913b2ca2217c89f95a90d2a0ff4838883b143e293a42fc5830bca21b43dd885e91eb22cc4ae48838ede1fc40e986ab130621b443987bb227e1e74656883927961bdc441883b18811dbe3bb876f269d229e3bb8a6b1dd91ca6394817e8eab) (q (ReplayFast.packedGroup 6 0xa4c679434f87860f8c28286bd10360d4458642c38b9a13ec66d83e30a0a1af48ee88c90afa25120a2c7bb227e1e7a002c00500120514161834f04762da465689fb071217d44fb89fb0bea1eec1e181ff227e07a4ad48ca90a261064245948b18c117d6436968119550d3e21e8af885870d2c0074145800a00241618145069d171e0549524828b0d2c1c483c3072e139c20b85c70bca21b43dd81ff225602fc0a39495025604bc0818107013600a4119822d2a5205141ce949e8b8f32b42bf8caa8a47231427542c380120014161834f80b22da2161c00500120b0c27385c7069e48143dd852322550d3e1a785830b0a33122e3c70f11c248143dd912b028e39ea292d32302d2050c43b434f95fe15fc58042c380121e8447d8009000a139c0f496650a4a179416185e7028e0d3c0e18e1f15d22c1457f84eb0a1e0d44421857b89821da21a7c2c3028e59941e18403069e161470f8caa8a4b21b43dd912b028e387c291ccab02a62be21a7ce1f09862bfa161c57d078644ac3e188c315f216142968caa809308fc6f9400580120124002425989c6118a024c2590486012212cc5dd07f2096499492a5297a040c4e8822d03a60e2430742598a06096400783e303a61ddc34888dd0f06246455a83c5080a20446f1814704b247948f3857d09b20b0c2e384c316550b0e0e9877711ba003c38686190bba0fe43a781f3254a590498682c3069e1494398864d0dc10d3e3868115069e17d2281c4e703a61ddc35486e0864b0f0418f94f2800b00140048325072e15ec1e2823b07c6140c5cd84db23ce0c842b08b588a070f641c48947102221b48e783210a06148c4c18c4e8a070e2430385028af708ec1ec83890af625042be8503113a1a54ad48683916e23140dd457b87120f644a38db88a07034406e822d03be078c04789d0872f03941ec86ad11390c960028009072e0c94281843d04862b02281c7c117190c961cb800507c600240fc8503087a2cbc217832115ce0e1c11f83250a461a0c1d4917911be037408e821b0e1e47ca217c3c3085e358c24891e68a070e5c002800901ca0f6435684e728124cac66183af07520af415d89ed0d9a19b433786e10a0621a42bd8b1f05263442434c6ed02525094111457b8e1e13fc0b48ae310ed140e24d81b30af6140c3764397800a00244348243072e10f43b88ab8872f0f8c1e283d928120af44f686b30d9a1da48ee86f50cda23242be839693e7173470d49ed89ce497a434c3c3000a0f6428286bd10d123ee1ec86ad2812330c1d482bb0899205e27395de8d03166c29644178712222c9d3859f102e029c6d8434b8b2e23ea002c009000a0d2c11dd14d28f6036c067823a8697002400283e3078a105c4f6868116ce32444c184db10da21cc8f387bb0f3a0c84895834b028e25d2340c3c50d021dc45b0468187c61a042be85050d7a1dc41a886f519160dcc4f949ed882a20a440a883313da260c5cd49ed863e0f8c6f18147071247942be87f6882f002400283e3147e27b45b384e7082e1794712886d06421eec6108ca12c51105e2be88fb193615fc20b8c9693db002400283e309ce0e2428286bd1192477489f857d27961bdc4f648fb994605c447d4a3f801200141e283e3063e53b41c491e523ce1bdc2be84d913db02a4a928f8908a6078a47dcca3033a026c0ee4005801200141ed87d3087a23ec21e8829068a2cba002c3e300120f1400289ed1c46139c51f4e2396ce2abc35e91dd0b0616145b2864916c528fe1f1831f105253b46b191e50dee1a542be8e892c3927b621e8ab9068a2aba450c387048e53ea002c3c5000a10f445088fb95e21dc457b48a19b1620a4597400587c6139c00288a115ee141435e835123ba2bcc470c57d08c52286273800519020f8c35e881a800b0f8c18f84151bc620440a387bb2c5202fc002893929da358c26191e50dee1a5459a857d27ad00164148415102a20cc6b583e3063e378c0a9880f118a051c0028e1f1a210016002870f1cf5206e8ee86f50ed2070cb2f479f931a56a238cca7910522aa235dce2523ca0f0451d4507aa22491a10ed2a5032e4ca440f85dd0e9e07cc2e886c9103602ec2e2850701cf186c0e9400994fe2a2451f8009043a2a7451f838901ce0f6449b86bb2d0221b44a38a408d7728fc1f186bb06421c641c28a688e334e9c11f8a628d770e24a7694850d5f1bdc4b9421d8bba0e240e9870d2a261aba073c16d28f6391407380d50b5208b410e955503b500261f183c5001229c41a2831f082a2a34a768d63102a1bdc34a883310522a443d08a992d0247948f38a8f0afa13647444009947e00249a2879f07b62a6410383c507c61aec18f8c1914f22ea4b4046bba3ca06262bf8a96801328fc1c483e307fa00240e9877711ba04542be89170e322972004c009063e29ca004c3c507c610144078811102a23143dd913f106606244708a3b14f653b46b18de32c5217943b4945d13da18f401a851b0d761adc37193df001106261f183c5080a205441988110f76203c46294ed1ac60d1431e869903122a9c47d8a450ed22284a2e418987c653b437b83c5080a205441988110f7624e45248de3028e062473d8aa891431aec37181891141387e3879518947f229c51696651512387c1bd8a7f078a388c6b5858310da479489f831f2b524f2c5318a3f14e5) (ReplayFast.packedGroup 6 0x375c8cd893320aa2d4a005c3e5078a1794af58ecd11ce34fc8ee886d00c21a7489f800b0df24f2a434c4cd108521769d3859f111636c440bc9f5101724cc05392e729991e5e0028bcc8ef316f45e68ca70eee1d1c65583c5195a15fcb40927310da1eec89f8c5b2b5247a44c68ca9268a2da23a3c3890f021d1c4a786bf1375044627995eb022247723acc59729211d1e2cb87468e43165c43d46af82ba08520cac3d907ca17944d4891510d90576030815d22a103061e696610182454401a819484ab095464f46998d46022212ad3fd04a9070e0e181bd2569095612a8af8882315540884255800a09545e68ca706862da212acdb7082210f43e08bcd1b6e095465385e510da44fc1f28989196232ac4d58c5b1a7e4774ad493cb0cc21a3e34c872084ab36dc5e68ca704aa10462c28caa84ab0f943bb8989195a1c943c0894f0dfe1afc1b989bb0e89080e21a91d90eb24aba010c4cd2915001601080050816327a002c021000a329a0fed2a5032e17741fc94bd26521d3c0f987d90ef247ac1c681fd04aa1a3c2e994508043080c20886af0f2e4ca407d85dd0042240c60985eb0d661fdc21e8ab315d62c2c34f80c9131e496c24c47f78bba139c60986c30ef647ac4164797800a00843cb84110a061aba3cbcb0900ca33720eac4e703a910462088203a836080a208c797097a1042154c4e71c2a37cc154944088231abc3cb80210efe494c2088cd719b6141446788331ad62c1a208c00f09ce0fc420883bd0bb6189c10f94bd020606840d980df025e011c25b86950fee31d461d831d20e11fde86b85048f2f00840028b0919ca1c443cb83eb0d7a47742c18ce10f822ddc28282931192387466f47978d5e00840028b090e221e5c67241678c46059c10d9425024d1e5e58485050f2e233c67088331ad51e5e1f585050d7a23243dd913f18d6139c58492792cc61d7437b86950f2e2ddca72966123ba35e466f80bf0afa051c9eb47978fa620741328d731c220e74028c05108991abe01087970d5d080e010800519a1039e0f9896907ba00e4a8989e304060eec07393d88f2f0014a0d8a8a803b495c00e924a8d5f00140108a8b097a1aba016c2ab005a574a357c00500422a2c3cb838b10fa1fdc1c5877f14c21abc6c982968fef4bdcaa892990c4e097a3cbc021000a494454546af863a29c220bc00721ba3b12010c021082e0e240e987770e1a4e8a20bc021000a1abc20b4783846654a2357c909162a140c21e462f9bb6265c05f896c8c0f28e4b478a68882f229c010c0050c0e1e0c8768020872f4f5436d40218042340a1a5c4db08ea13cc2bf889e80430d2c4058021072e27ec31740218712105c28288c9119644fc3cb8cfd18ee008435796628c5f14144648cfd19f613cc317402183d213cc2bf87f700410d2e1a58cfe901708ec5c147f79ace15623cfc52d1721181e00286070f06102c3cf8ab71b6e016459085df02ee1d8c12187bd15dd1e7e388805917051e0e002840b15251dae2bf8aba8d6f1dac28bc5d12622145c1044607800a181c35b840b16291ade21e840b0d6e0fac35e91dd23be15f42c284d908c633f235bc2931a4a139c47084e707a217944368691a27e1a02303c0050c0e1c443484607953a141446788330c0e1a462058a2e8c0f35ac6e08a990816192455042c38bca21b489f91dd03d20f44473875b09262172099c5830afe2cd2004c3eb056a0f340f485e523ba239c435886d10e61adc34e88050f76124c405813322a100160048005193d0756071881d02f2010c0974009800a0024161860703a918661ef8bc68c0f4ca407d85ad19a622f44c145ada54a4ca4081822d0136065c1fc85dd297a037c6d441d583aa0b0c00280090c0e18642d68b8119da33dc1aa84db18ea52343c5857d0afe0dcc679816f0fed186628286bd119a1e6430c83550d222de230cc505119a1e64464913f0d7a1864636869189b611d426884450b8f13b42e34619a3d2334a2d6c06729622e046e58b7886ab21946df896902be16b41aa46078012001416181d50c0e1864190869118761aa6053893325d6375a348c7710d7a30cca4480a712661364326d2eb2a4918661e183e3080a590c40784db118a14146764607801200140ce94b1020e0f8c2cb84a70c0e0c844998c3b0ee230ca303cde3028e13920eac009058619a40028b75000a0024161830509ce075418f8321182a11260539469102e5654a4a834fa7aa353a0eac3c307c6389420294ed0afa203c40884c30dee23143dd850503fe33cc05f81d4860b139c07294951c290b0e002800905860d3c0078449161626840e987770d66136c23a83050c0e2aca182c3e301664ca457580fb063e0c12303cd8b11b22baa1a7c2c30a060022161c00500120b0c1a7871116262acc58589ad0a0a03ec464913f23d22bac2768888869f0b0c002800907c60d3c3038b81162633dc3e08583078a31d418f91e48c0f20a428288cf1066186430387c118d1181e6b58b7c869f0f8c1a78b81162635cc1e28cf3141e279a1a7c34f1052141446788330c0e370430ccab30f822baa303cb7b0f8231ba1a7cd7316e90b0e00282c30e222c4c3b88b0a85870014161834f0786181c5898cf71ad621b43dd913f03fe56a405f860f8d2a4762303c3e30d7a4774a44857d0beb136423142c3800a0b0c1a7c34f1626)))) (q (q (ReplayFast.packedGroup 6 0x36dc58f8a2d156a363c18082592b5258a4b378491162d09ce00282830092112c3f3883910f615143bb81a913361abc8178551145a0004276827300620712357c0490506112c3f3883910f636dc55a891f0d5e2bb2444c3c507c6069c58f487b933620fe2bf8b189073112c400c00515951f9e58a844b80920a0c002844a897f12fc403444b85161f9c1f18583087a20fc6db8d6b10da21cc89f879d1072200435680952796112c59d483f8fce0f8c2c1843d1ad621b443987bb0f3a20043e0883f012a2d2241fd4e71685200661487e78516160c43d87e18a8a1ddc20ec1a9083a40ba331c0e511c917a62a3843d0adf144c57a442b87e617da16ed1e9079e1a7c16e4345825a04ac04780de80cb046425b4049a7fa0a0c002804908562a642b785e90fde01941c4866316960d145e283d90ac2251c3f08bb28cc7356c331406580ca2b4a2f4c00505060124215856f15323004505854703620e242f48b970d5e32341ec8561128e312c3f0c8112c9d1abe1e183e3082a13ac40884c322761eec35791288bd3151c6ad867d191915be5fc87ef1a350b7645b88bf100a1f9c196926305b915361c489ff1531151e21e8b2c8857012414180050a8e10ac400800f0b2e232c2f4854d009615842b7869d87c623ec34e83c3080a0c843b88bb68d3b1dc45a7454d801e165c46585e90a9a15bc47d88d88bd31c84025854dac06473c6f388108a8f10ac3f7800f0b2e232c5fe8a550e4215bc5a2850d97ee07a426d84750a0a17a4464913f100e143498a442b885620fc007859711961f842b7854d13361a742b087810a8e044c5cd456f87121c3c0ba80a909da12c47c4856f2c651f8602587e08a9b003c390854d0fc120fe0078597119630142158389107e2d1c4148505178227dc464483f801e1c8452b442b801e165c465842b17e91f8660c91c08f032654624463387a2528c76685e5231605722a6cd5b126d02564d483730a9901261418005009202543194665973a161455e4633953233fc2738665107e266c2be86330226118c5d2463399fe2a64332883f13361ddc2de888923de47040d487c7063e40bc3dd8b650c662bd2332c6650f021ddc08991ef174a11e469b4781a3de1f1c89f8a512b51199627385df07b649a49a2882101c605944cd857d0cca1ab4a0493a50fc23af4423809311ed19968f791c122760c7c4358c931b822bd22dcc5a5015254943a5845303c1151e8f7847987a216e20cfc8930dbd025604a84791f96012414185470cca4d844ee819f0d3b15f446583c5022647bc8e087c722760c7c3dd913f10d62d9cb488c968ccb151c2be88cb08f20a0c024800511121924332454788f201244cd8282812b1a7493485d12a020f6c23c80490506151c4cd857d0cca4d841c4872102da082c06b80e9138a078404a8a5d238119964cd811323820c7c332469d917a24da2a3cfcb07d21ddc39287811196253c2be86bf01123de41b986fe88f30a0c024889f1f96222c9b0859713ba232c23c8547033f0f6449b86ad281203946618c5f0fc2139c15e819f0a6e1a722a3c11323de32245ca87c722760f3c2a3488b9116227432483e90f2e11e244fc28324d217441ed889f1116540423c889d0b0a156a44ec1131651222e465857d0ab511e60898d2485770ea41ce9409126d0126141800505762a645fc8049239e203c46283e31ac61a542828479181d1656072819485771924002828317d2227444589170afa232c15d9361071223ec2ca88d891f7203c46288fb0a0a302a47dc80f118a1414407913b09862eaa46cc4150ac62cf41a88bc28577139c00282bb0506001446c8415101e44ec462850511f516561ec86ad2812039462f8e130fc20af429b8594922f2fa444584e7122a17944358873118a1e742b182bb87b2502407282ba922b164c465488b809657ec44591cf0afa203c46588c50a0a296a47dcd5d13a5236656285851785232e3bb87250f02253c35f89bb0e85227602c889c917b038c1ed88210d5a502462f82ed057a3af42c983650a6e1d222b1c5050ac5227693485d107b62fa402595fb239e2054419889d113f4d841c4859702da082c06b80e9138a025c0f0489dac321792024c321063e2ecc0248bc491170f8c02595fb122d22261ec89372812039427382bb857604aca07812e90f7339c5fe480b9d3e44a23d7c7af100920060808cbe8f2f16140fd4779916e230489d879b0426272c6bc4747887a2c92141c193193d095603080c0832b02a46d4419384aa506c12a800503261d1c65380b50f2e065453f8d5b07b20e246588b691956251c38788c9278e3e220cac3c514fe356c5b484c32c1e101453f85611ab630940ca828305360a74a1e80a91f751d1e002825503262f346538a7f1ab616f43bb8747195606565b48cad0afe065234ec597294a351ca6a84b9089e1a9a2a6c3d9129217920c9c255000a1e5c0c993a70b3e222c6d889f51016167c44593a71b621de44fa8715150e4a040c580ad29990df62cf81750712449a0c9c79704aa00143bc8ca714fe153465583e503d6064c6318c67022315fc088419384aa06c4656802587ca0f140f5857f2d0249cc37f8ecd10d621b41918193227e0df49e595a910021be416580248a9b0e242cb887b1956316c2cb83e5078a32c434e84c309d610142a68323233624cc612469d8152) (q (ReplayFast.packedGroup 6 0xebc1d0836b013a0292090c33904e60c2408583f50242086c29885a9128601bc14cc4ed02590486008843d067209cc184872709120d9409083730532179443688730f761e745768b15083e222a113c43d0bce21b43dd8aed044e222a090c01106120ce413982c10e4e04841d083af125255146c243ab887a003c19c827307ea24f43a4857d0bca21b43dd8aed1116227426d822682430ce413987270e1a1c1c09086b1037e54721b2c43d001e17a455e43639b1a04a219ac3f507250c26008829f887a28b214dc43d12b22cba148c2b1274211b2143c2b90f0903d621e80f483cf289c0f38227962a0c8c1bf8b1e83cf10f44ac8ade82430ce41398489087a1bdc2f3886d227e4f2c58a405b87ea392410d4047a36e4b7a008c33904e60044085805b070e02740d18046814b47cc6c240938e1a1c1c1db81bf0c11011e1c3809d09ce213c05580d31d020abc023826729a200a423888e50dc21b6c39a8335037d016e0f3801100b2139c19c82730216240453583f5013e024c0d180a5044e4c0c441812100b60c5c36d92eb08d20916257812a80b70ce4139822702420e841d783730912177c36290dd061246341db8257066a1a141b78737028e47cc14384b5108e1d8c02d854f122d04863a08739066a232a052c33904e600440f3805909ce042c48083f502420ce4139801103ce027c0d1805909ce240437b870d0e0e095c0df86090db6237c34a8147048a02942bf858324662aea122c0a524661992090c1212605089e38687070e7a06fc36f41e7867209cc008810b09ce04b2090c3af074245e448c94fd1b622362023c4e70e1a1c1c46581bf0e760c5c36d962108e1004619c82730022048404c81e7008d02963ca8756808f004419c82730242029404c84e1070e09e424189e11532011c46585111d2e42bc84e870722d2467c30190bb0afa119484888810c6e1794843919110da10b427984be808f0ce413980110bbe0484052848913c22a642708387120229ac023822724c20764122826929a2363418786db0d2a0464383833506da1c54438901b1bd21d8c09995a922de5172122c0110bbe0ce41398121014a02642708489044e0434119890124c2011c4f08a99070e09e453582f50556091c12287490e2a23f422c82910ec604cc2bf858307ce5174579852315750a46833909f211641645b690a2848b007c19c827307ea07cc383872f06c60d940df8001138e195c33c845910120a6484f8fd50a5641f2113c9e1070e24041fa8e090436450c98685a90b6a03bc25c86cf02320c6418b87071b1a45e2023c0a501321384480845f08ca1cd439d804724c2076425b83350d9e530408c404793c20e1c1fa821b123e011a090c38707ea07cc1578e8111120ac4133801f048a04841ed88392a6208cc5088707138d048627088a3070e0abca6884710562091413388891d0204840cf8f688243240439a873b008e07641878335015f046436d404787ea086c8a1930d075606ac07783a1066a26bc995401180220ce41398901008e232c7e581210535011e0239269067209cc008890123da1ed41488a62808f004419c82731f5e41c446590af1f960a7c6d686071531004619c82730022186c54c9269008e1d0439e8737015e298c27082270afe160c5194227867209cc480847108e6150c6d88fb2815f0fd4ae180af29e21384111826d00e20c5c2d9918d219a06fa023c33904e60044480812114c641542a184e1008d04861ed9538808f410c6d8846c80230ce41398901008e0a6c54c8a63067209cc1fa856b002204843a094d70c2e095c11382998afe160c58c41218ad60a6482193671e6d00462b5854307ea07cc0088e49114a086c10f86170cea0c1c2db800103ae04843a08357044d0a6e1fa95512a1e570c270821f0cfe16a42da841682430ce48218db1208a471c429806502423e62032c29b053e41d2023c33904e60fd42ed914313c23f2c218874110f60cac02384e129520192218c33904e6176c40c83f5043e27847e5894108621574022804709c2164c38688df295206fc7a74941867209cc451c9e110f7164c21c478587ea546c10d429987ea450c10d85db2a360e8443d429185320a447da4299a2260a647e2449b9f7a228c87891128347042c1fa94ef0346068424d80df0f09027604e9378927b13bc82b83af0666392c18c478387b6043408782390f0524a61d783a12a8504867d48fab02423e92429d06d20c6487480147039f96269c0444431ab824f8a0dac853086206d43814431a056409c8108f9b08623fea48fc38727323a0402191f29233550caa2491793161f7433248e589c602ac49e884e87570504941836a81eb03d41d58a3091b324a4111472787ea07cc15c8e3d07b21c9c46b48cb89c2144408c91ec917b03d451887d51fa5227e02293b0913b35e455c488391065452136c6c504d9224e03880ae91172ab456f8de115ad222613482ae90f73924aa28141875e050241cc10f021a0fd40f982b1055e0c1c1228a048fcf0ae41ec87f48adf15bc55e44b59ff2447c2639122882f011c25a407d80fa105a3c2c2bf251d1abe27d91a08c370fd43c2926903b254c424d42179d3a085a277c61b1cb11246918836c889716cc0be84410a8109ce9fe827286030f8c18f841509de4b52139c0490506112c3f3883904e621ec444857d078a) (ReplayFast.packedGroup 6 0x2c6a02dc33904e605942be80d324d217441ed8fcb09c2082402d845108d211c421b8ef100de026403881bf0aee095c38186d70e5e1cdc8bc869281a7034c0908b1f067209cc090848902ca3f2c11c857d163213847e5833904e609dc36d8695023256a4a618849116d09de359947d06a22ad211cc57d16462adc270835108f23624a3e953f2a7a1c54359818b01f615dc18b96210db5034e7e581650afa0ce41398489024200445628ad115aa2b341e784e107ce288c0698aab09860d442f8840528ba1da41b983230e2a1acc561929b0db6530c34c4165867209cc16f833904e600442448291024209dc6db850904720c240b24277867209cc16f833904e600442448291024209dc1848b3516522cdc0128af686132c6c178c1eb0bca21ac89d83ed23ba25dca9e84112a7d0a46090833904e6122400889cd04ee2c7c2f2886d227e05a40f58545162a0f14ad493cb09260c2213bcac515aa2b341e788e707ce1a548ee8a230d66139c36d423993862b1456a8acd1556079e41d894a81a702f49a180e3047204240694165965224d456083e50c65048619c8273052216140908db7268605942708a97017a038c6a282768243079c14885850b0615f419c827305e20d0c0908b8685e300442c185850afa0ce41398bed02431c3c2928649153202f409041e78522161400c81e71b6e33f20f3c0190522160c19c827303ce340c4e68cfe83cf006414885830b0a0044178876119fa2e0c6a681e685e32fdc3248bf885230ce4139829103d60bc41a183e5078a17944c4886d227e124cad493cb0d2a0c241a68eb500b22a721a6cb8d139a2e22184c63d1a7e477433086e30d0e2242178c01900220ce413982f11a061b1c7c187e119fd0bc614885e510da44fc435913b03d600641f688ff23ba25dca9f8661031a0bc46db8c7713ae33f41e796630d1e239a178c339227e1eec63b8b83044e376c166899685230ce4139829105bf0fdc36382de85230a440088bf285bf1ddc3d68f930e460464a7c42918032004414883e714a60a7627387d6852300445f4427784ee04a2143c5e510da44fc3dd801107ce252c69f95a92796477433086870dc62d0c4c682c284ef042411c426d8eee139c36f42638f8a14b2113c661227e4c54371913f07a2265c98a8493100a18f43438788844710f458b41e799fe23fc681417d962e47a4576417b8ade2cb20b4c3e51629034e27182f0817b0afc082847d01a602f2090c4e31a8a04b4097810901bd043e27191f081df042452540938cea15da043d3971409016e2e88e1104ed006619c848904e5004619c8273002200640498727001e07cc1ec82b90e1e0fd402d810d021e021c1ab82e901de365c13140efa46a05f4724804d043e16cc4a94087821e04340438d971421021e1ec82b92a2e1fd4043405b80b60e1c143405b801e1c3c02d40a58b36547a049c33904e6240400c408787b20ae41fa81f300b6043408781d9140a4c8c00f93cc80b70ae41fa821b0f0a05046f74019810e0e1c0088019067209cc2448a6b07ea016c0858db70242089c26c82bf1b6e042c6ea40878022006421e833904e61c3c043810b2c4a1e4c7608a31012603d43ea86d50da63f647eb8fcf1fa23f6c705829d1c85021e00c8011010e003c052859b09da02ac15792eb08e1029600c8011010e36dc19c8273091229ac38783f502420ebc1d0836b028e0eaa043c33904e60fd410d833904e629ac24480110032016c007843d0e1e0fd40a080ef239a05ec18c874d0f261b4c049405b887a1e4c0f34019867209cc008870f07ea00641c3805b02160a442738309010e4c8c441826d02d210d405241698e821ce437087090231021e0f983f50e1e0e1c08582910612139c0438db72a364c34b0080cb1c1902962e696752cee0294259405b80320e1c008833904e61c3c1fa805b02d253c447941698b9a11040be91970a823924a4f405b867209cc1fa821b067209cc008870f00320e1c02d934b11e5016e2e6844102fa465c02d40ef8e1e0e841b580cb01dd006619c827300221c3c00c8371044607640b48e7a84470ce413983f504360ce413980110e1e006432483f5228616cc0bd852510ee5094077c871055d006619c827300221c3c1fa8019021603bc11185b302f6547a14dc3e7103505ee2cd801081df0ce4139801100320fd4387810b0522139c0a0951b074253f447640a589fa046200cc5cd0e1e0fd400c817b24d20b7c3c1836d2a3636c414d40198b9a1c3c1fa834d00324c8c10f844b0cfd00662e683f51c924c3405280ef075e0e848bc952929fa36c400c94f709750d362c686af13c10cd69aa886c860710d42718468810f17341a6835b010e36c4181854086131734220817d1c920a6ea9a85408523163435781a2814b1e140ec84ff02d21242049c43d1179004619c827306121c9c535810b0022003c1fa80a50c120c4c35986c525d6024c19a838704ce0a4438a8e4b05360ccc1ca841f06c90a463a286d301560a4219ac33904e6029419a83088537105c14d441f887a5a045958abb0a262bca20bc43d10d623143b284db165d0a6e21e85e710d623143b2829b15ed0486a8a9303044e596c6e440a5867209cc184810b0022003c1fa83af074204841c38e0901260dac052821b072a032c13382ae814b0ce4139830902420e1c0858e090126))) (q (ReplayFast.packedGroup 6 0x198408a857d0afe04dc436898304ad045659e83510ed20f442f288e710da1a1c3dd913f22a207fc0da85150df252e424582c28007024c5ae809318f6056419c80110362024c08a8131000615f41f2835108f2130c2bf8137042a583c43680fb06e6179c26c817d1b121c54107417d8022326c9b080a92a4a260c094845101be32420acc09314e504c6008947918ed04560498b5d067200440be83f7036231dc1f280030afa04c41c487770f5a3e4c08a8723076e3ad429c8695014e1de44cb413787a21eec89f93e122a104c62be8a790afe0e240e58a9880070f941e881eb0bca57ac766886d0f7644fc249915103fe05743ad875d02b202c431e85150006201c446847708ea1a82049c0a10022024c0988137146e0f3ca3c8b4503ce2d3c47383e70d3e0a745a341e78d8e1c6c1368b46826f024c0f381370bca0f34050886d10e61eec89f879d2cc21d7416a81d8826f04dc00894790a260f34098809301422fd4273838911ce179434a886d0f7644fcb30963f036a02fc0a386f7096e0db46d885a501520abc11c864c83cf0f3404985e510da44fc3ae86951d6904de1e681e90262024c050848914aa04dc0f38a5a826f028452c86c70bca1ddc4e6886b0f5a42dc54c884d0e2a13cca4584cb0ab104c60498339002206c40f585e510d621b489d913f02620f3cb31875d23d21bdc1139479071209dc1f292730dfe44a419182cb100a1b9c09b832f132509de34a8b8f09ce092c5ca83ed12e625da125c6c70eee1b72113c0930bca21b489f8131079e1d74b31886b227607ac19c80110362291c24486f90496290a098c0930bca21b489f87bb10d644ec0f5833900220f34b30963f0eba1a544c682cd24e651e475a8d0307da25dc8ee953f0262089a125c3e524e657ac8948025059601843d74093814200442be809304ee2d2451b857f16964d840548dd708a2092c13ec71b168d09de04980a117da144c2be857f14a6095e5f78239802202a4276952526c211441258bea84571b1c3bb828e8127024c5c380930afe2904008857d171213b4054847308e20e249b0845104964e84158854304fa2d520b0c71b171d024e115857d01262a5c11c83e509d644ec10a80fb2252062c462851300220e2427680a9041e07840948715028e05846c48de31a5e0c8c06f897d18a908e62448cfc841f02a47c4877928bd024e289833900220e240f5857d036215fc1a88479098608e404983e509d644a43e4821500c2083c0548778812712241c480a91bae024c6948d1b2a7e374405e818b00fe27440f040938152375c6fa848907124d84228824b1a3e4e84a9f8dd10562062c049424b817a10e40144239898611e4244833900220e240f581b115260f9427591290f9208540c58061041e389c0ef423189da16e2115c01107ee15f4289822b07121ddc7c987ad022a1c8c0e283b7275e3412115c513067200440be83f7036215fc1158777139a3e4c4658d1a8457130c23c83cd03d60f9427591290f920854030820f01f62304413879b0566201411580c082fb0f4c1c0817c841f0f3498a89970df20b2c3d741e38afe31ea0ecc50b0809072e7e587251f064a6c10741b5a62a598c59e40938a86024c452417f9ad254a41d383311ad206bca9495fd00f61f6a0bec77b21bd05c66c2819b032e042c1fa809b014e220a050ca6b0141028e2d281e481430fd4008838902fa05fc0b881df032e028c050822d03b20afc0b4d39906261ecc152870706d9028e008817d02e205fc1fa94af0712028c0b4417182c205c40e540a3802205f405181b502c2072e0e5867e836b00441c4817d02fe1c349f280a30e0e06fc0ef88df032e08c20bec01107ea0e240f9817d02fe07940f18171045a0afc1b082b082ff1694008417d80220fd41c485a503ca078c0b0817103360764441416986da011412b84ef0e9104864578aa48037006c68f40f58aa62a7a02dd0ef1f860a3488840199be22e12008c0f501d6016c1ec833904e60ae40088019281222cc00781211b6e219c34a8acb02d22c5470c83c50eba22dc460913b118a20cc89485e5265e3624038412181d603d402d833904e622cc15c83d92812003c0088acb00322c540b4822316362ad458f84192aca025207ac0eb145903be8118557211103ae19c827300b610f407a80ef0f8203aa077c74f07ee4ab41ec80e501de0e8c0bf40eb8022016c02581a9126e160c19c8273091203d43a783f7255a10f41ec82b902fa02fc075886f0d9604840c88e2d205e409479089d90e761d043539412824335ac43687bb024258a45a1417d87ee0f6415c83a322ba0bbc23782e902fe3c843538e0f1496092c1a98361236e53c40da4121aaae2d12077c3d90572039405e87e705de11bc077802881eb10f402d83d9067209cc15c8011091250246fd89370b06048407a850b1311048602d833904e60ae421e83d9281224dc2c18dfb0912120c0088be9050e2fca07ac5e5110a2e0a02dc05b067209cc0be82390d8e04842be87770ee616cc6b2828f01e908e619c82730912016c21e81210afa088c58a882b163d05f602d843d01a605942bf8b2b0e362bca0b2c00f165a1c6c57a4133962e2ad46f08aec8243016c21e80d38bca0266436913f02f9016e19c827305be04840b2805b1b6e15f42708463156901c6099898a80b7059402d8121107e) (q (ReplayFast.packedGroup 6 0x5f62988d85021616a42da819b032e0a0422d8a25005105b60b6817d036a06240be87a1041606d40be816d14f2291c54283e3063e362c35d9643154a15f426c81d30c2e46320dac1b50f4205f20dac17d02da2a64b40886d0f7606d4aac823394d60012113c00316e9082e535817c83bf1c64550417d82fa05b454b41db8982210a0bec17d02da56240018a8883970f9c1e181e91bc61014287880f108623142bd417d83b6072c0b68a49148628f435e8da502fa1a220edc1cb02da292451d88291479072e2f781b582da05f42f2886d227e000ca2c8b7482db072c0da816d2652040c952822d0136207c0ef85ad03b5077e48d85ad195631ec6c58d0483972e1c0dac16d2652040c952822d0136246c002881f0bbe06d4aac87bb102221b4b40848f0b5a260c0e541b582da207c0ef81b516ca1c6c5cb41df8b5a05b60b681df283633f46888c7b105232aa0efc16d000605c40858b8719aa04b409284d9017e179c8c5896e82db077c0b69589000905b6a0d81df0416089c5c194af07c252c4083819d03be00142cb84a7126608e45ad816d046508e60ef800516d20c7c119c70129d9089e5c98b71174a20a45b2420b83be079e00281e38c865a020efc10b02e20a620edc5df03fa33f20e5c1fd1a3506d6952818b265203ec5c281a78afe136c23a85e110d620d442684d5271e255a0c4c907154105fe1ef8777178d05f62bf8a9882eb15fc4a6416d863e0c845a841698f5205a20aec1751405023e24091f880c30e244ff4009817a0d1408480df28c200a2001c061067200441c48003009200140c9815d02fe023c004816d0afa15fc0c4865102f9062600485bd002105f65fb8b49079e0f8c18f8de323ce051c26c87770b7105b60bf83390006064c0ae8061000a05b42f24009811e05fc0ae8061067200441c48003009200140c980090afa077c2bf8bf7063e05f2004c339002217944368873227e1e7420a8bfd23d200245fa93451689023e0bf815d00c20ce400883890006012400281932c06023c0c4857f0b7a2fdc1f181e683131794439879d082a2952047c33900060014030817f2c0605740088389009215140c9808f02da1794b4085e70afa13640be8df91aca13f44fa86eb0e5905f62be8bf718160f8ca42863529d905b6439879d082a2fa2047c33900060014030817f02ba01240c9801102da15fc0478a5882db1794439879d14b610540048b4482bb018419c8003000a00440be816d00c20ce40018005002205740be8909177e0f140c983e307120124b40857f10da479489f95ed27961d74a3482470eee1bdc34a86250e8905f60ae80610672000c0248005032600440bf8bbf02fa21745e1417dad0221ac43988c50f3a158a0b6c5bd1785057619c800300c200145264061802201841c4817d0afa19440be815d0022000c2de8339031201220aec1a702fe0ce400880610712000c024819302fa15f42bf815d0ca206d20aec2b502da0f6c1f481eb07121c3c9d38df91d82542411a80bf065a05744fa8715079e0b743f194cf03b506d62bf81ca834f01840088389034e05f42be86510672000c024857f002216f453c40618672000c0c983e900220e240248061036a078c0be857f041616f45c8831f03cf079ca76420b8672000c024857f032600441c483d107d206c4050931503cf1bdc4b541e38022103c0da41db9a4a3b6468f41cb95520c0455041b582fe018419c80030092064c00881b1036a15f40ed81cb03bf205c6fc41cb836a15fc0e58cfc83b70ce40018193009201840bf80110362023c0da857f1526072e5c383c519fa10548b080c0836b1794439879d082a340c0048b8280c30ce4001819307d200441c480490a8a06c40d385bd0eee506c2ad857f00c22d8c1e293a3014209420d3c339000601240c9801102fe31dc1e2808f07d2078c0d38c8082ff506c008417d8672000c2ad819282bb1054409832482631d5426940a1916e230489d879b0141024e3dd809281830f9427580931aa102861098093a27607ac10a822902b9000e0088003011f0df46fc40038142004400183db02da023c1c48093103a1c845de80c10bca15f4b1d81df014e05fa060c86d227e47a45f540938142294c047c011000605b41ed809328f251ec40e80cf01b60e2439080c107ca04c4053808f046654da098c1e503b615f4b0640c1818204c20acc7770ee504c62a6801081270044001817d02b20044001838901262a640b683db026249a4a9483a7075e06242f2886b22962a720bec77706161dca0acc0030022506c1c48093153205b41ed897d26f62a4c09885d10416035c50886f703121662098c1890bca2ea454a40c194ce5a0467e40938022000c0988a73012603045318a950646360a060c59707124d840b683db0181024e008816d0b2e3f2c9cc81bf01261f1c89d913f10d6179c26c88f10db5024e008838907ca05b41ed912901260852098c01126c229cc001816d07b60e24a0d85970e362a7c2e8820b01d2035c167860c812703ec0c5809303c10456a0d8c76818349a42e8952904160e9c1d780d701d22714a7181e081274e6470483b7037e1ecc18b83a71b1a0d9a030cc830afe3212010c3e5079a07ac2f295eb23ba3b34435886d00c21eec24980210181000e05080110126000c5e18b3d149a51e45df822b17920f9c1a8876928ba) (ReplayFast.packedGroup 6 0x21ac436887322761eec3ce912922565564901818b028e04841b9957484a33654a55960a822b28ec38d8a448183000c5388a8d09b6045200cc97b152600644bd830b064a03041288a070137026c2f34251ab122a5a060c1b1000629c433e828304a22a3c0d8859f018109464e680251531072e0098a52803325ec00c81b59486004c52a800315462a2c53a83c7004255640ff9151154202fc0a385cd0b3e06d426c9562836b0fb417740218f721eec0ce964a8033004c4bd8003061600645de8a7b14e209b453c800314e2167c2fa81b480330c2c192897b004206c42cf80c1140e0062060c509078617d42f3918b01810086001802107ca000c13b89f880430f0c0d88a8f152200842bf81cb04a20c8c2f38a61033a25d43dc8314864b004c4bd8a52862f0d046f2430b92f62902184ccfb0a261fbc62e430189ce255200dc01b1ac2347a17ecbbf101a2fd2177c5e72bee477c43684cd128a13c4a5c42df8cfa32a216ecdaf28d10b56363859f02b21ddc2d985a9130e531c36c427d84fa2cf2166c5ed13050b2e0c585a285930f0c2d1855118450b0e2ce84a4854b47bc4c18cb2853b260c31d8d1e852f260c66e42918026000c5a28bdd2b122fda146d13b118a0a1e2f9953e84db0f94aac87b90f7644ec436826c84ef13ac503913b04db14bc2f342578cfa0a0a128c3c307ca07ac435886d227608a43dd912904aa085211cc86b13062e1210ec3e31799082e009800317c22eec5a0857f07822f8c05484611b5e51a45d6832303962f9c4e68777287a0a5a0e5c1cb1bbd08261048c832ab231aa104cde12c7e34640ad8cdc83fb51645c841cfa3de0a0a0ddc86d227e069ea2c8b86833b44ec462863a8313353ca3440399686004e02380390026167c1c6819c8027011c1fc85dd002600e40c48dff0026011c00183df031206ecac981a71bb106ee9948046834f0fe43a781f3248626820cec1d30eee556a0c4ca6b008d02162e685c508fa17f2023c013008e06ec0c48039008e004c54c8085000626442ed819d252a1c540d381cf13de0f9ca2e88c9118a136c53b8a8d148a07a4ab0957f1bc9073e0c48039008e004c54c85db033a4a5438a858f09f615cc22281a7296203eca5785ef07c21d9c466879909ae1af42698a828377369454c407d800631a2023c1a7031201f401c80130c8e000c549948f02de25d42cf820707420e742a2872b0376141c9459247008e28020ddc20707420e743239143043616cc93d86f70376546c52e41bb87ce200a0d3c18900fa00e4a4780bf002629ec5538d6d117e1a7c418820a831300e4364807d831201f426d801315290626a0d8189034e004c53d8013000629c40dac3c9036a29d20d3d41b031207a403e8013000604542f3886d10e61eec3ce80f51bc258fcb3081a7154d04565468a8b019252acb14407d802601f451d8a7b022a004c0dd941b14e906ee0018a71079206d62f3886d10e61e7453241a7878e0f9c1bf82c90be106260098a4080fb506c0018013153a264403e8a41022b00e404dc59f0be901f654985e710da44fc3dd837f148226343ae40198bea179a009c013254a4ca4081822d013600e40be87a50006177c00c807c81470f8c051407d83fa05fa00cc5ad0027006403e80130312203408a4189a83633ea009c07d002600640c480052cca56140d385130a0a316a0d3c1e9079632a463c82b5063e13ac4028de3068253b20c4cc810a26342a00cc01300fa00e43d28b8d0d0600620bed4b1020e040c09d819d0b1e13920b6c02719ed004e03e803907ea14c46c2810b02fa05c42d985a90336065c2cf812d024a31440098c2f11061b1436086d3071e08bc3a6416b8a0a057e0f488c9118a197206bc59f01520bf2051c31f1c4901f603e80390b3e000c02a8005079619a412c81bb119244fc3ae875b0d2a1bdc5dc407d8072167c12c8669171901562e685311b0a042c0b880bd00fa16d40cd8197045a073c06f844100aa279452f407d8a62361405e85b30336065c2fe403980fa00e454b407d81ae4a940cb93290dda026c40f807d1bad00e60b680d7103e028c54c92a50072062c99480fb034e2a52051c16d01ae207c0af80050fb2062465683f90bba52f4952819726521bb420d83bd02d6026ca2c88c30f3a028c1b9838f19fe22e450a8321183906260b680d7254a065c99486ed01360fe42ee94bd0502057c002857f007a1364097415f94d6035a01cc6690072087206bc189152e06240da80d70412057c54c816d296252bc1ce8f2f0b56369450b80050a661c544b287668413035c0c485ef1532057e0af84db1529057e2bf803d000629c43de8a8c81af06240b680030ba200e406b94b1295e564c1ce820901d201b403c94af073a06746d281b1143a0e3c4a88a5d2bae444c86c8fc50b7e441a06bc16d03122a64279857f0072001401e80d7028e519206bc4d9007256ac2e892f90812035c1ce822d0436492c03680792a4900e6ad58039032e231c116403987ea19fc10f815f007216cc6b7420b89322a9a0daca9d031305b40c48c7b02fa19a46558d111aee34120c4c16d02fa00140338189036a326c6ba8c62836b05f400286690afe316c6ba89b5192106260b6817d000a019c0c481b51aea34520dac17d00ce32b20c4c17d000a19a42bf81890f7a35d4685418982fa19a42bf87bd1951))))) (q (q (q (ReplayFast.packedGroup 6 0x25ec2d284ed1bae04bc03c80e501ba034405c811b032e07740b1829188863bc49264121801a02a46fa897b09da375c21380fb025e02fc07282910ac20482148c44505222d5c2a1856a85232674269427f8d5a37cc12880e526c909f61f281eb077e57e4b4b85e705f221b443987e3227e1e749e5833f134509de007874684e70f941ff40b386aa02ca136c00f0a8d095e1eb86b684a338546da42398efe36aa105c793124107f61f281fc84130f5c28b42078c2e187a0e5c283194906d6162800c81d706c40754195867209ca024c3390091064e19c8192830f06c43884161836210f20acc3e70fad04ee1e18dcc822309e447b41098dde001205bc4d90bce21b43dd913f0c5e251203ec3cd0f7644fcb308d990eb90136a4a82f72bbd00961e4815b00290036a0d800c803300e46a0818b028e4ad200ac3350bc9004e1b99570801b003463b871b001a006467d400d802629cc009800d0152000c27695252a7611442278daf28d2229413f8c16801b0f14006801500261694026802518f90136054816f140607741b982ca804b004c03e81e318f50056009801480370dd45d740138e36004c00c8a948027006c00680250032004c00d8beb009a02dc68283e5139a1c04a76831f195102de00c801b00262fac0268d050b2e0f9400180a91bea36bca3480b728b2041609d966e816f313c380832329d90136001804d19da273412b404d800602a46fa8daf28d230cc1918136804b05bc2c78e0324fe013406789c509c9006e38d801b00320b7c00c81051529006e38d800d0036009400c801302de000c5ef810917a202dc18f94ed0dee1ddc76a8daf24ed042600c801314ae041600d83f70032000c006802502de081c93f83a101b61ddc413853914360482012c71b020a006468380190362009468241058032004c001871b0222300200dc01b020a004c006850b02de0064001859f021247a434f88b71c3244ec1b9880a8213342c66984c9064625d461f4105801a006400981088037006400d81050e36341a082c71b020905160f5834a820b06c40a281051a0905160128d2e8037004c00c8003003605144c18c00828b5a045f6411197be078c5ff410982de49fc05f884517d5006e436913f23d24f2c4ef8bde8033006400d8a92815b20cc042c19d0bcd006e00d801914e5006e00681f1015a1d3c08485970bb21c9400d8d9b09f6196c0cc8084803702b4084801b0032273412b8111063e29fa088c3e50f9253b440787010f55042600d800d003206c454c802508ce2a5a012c1e3004902b600d8019001a042454c8111015a05bca9640ad8b2e000c09b8323028a29a4b3784d9015905162cb800309c259bc0568a6128b204ee0ce88b6815b0e3c0568bd92a7504de1f283c10f925a5c0ce880e8223006454e4109803600640068a9d08ce2a5c082c3e503d6044207ac3e71309006e0e58019801a038c0ca400d801a04dc07a801b002600340a2813705fa058400c80030eee167c1848159020a04241fb86c70f5a16cc2d4813b05aa1c8c29d82c105ba3d3a00dc013001a051409b82fd02c214240f4801901f606c4001801b07da54f4a0395f729461f1c89d87cd0f9e1eec43588cf052e51f4b3584c10296169c2a486e90ff621442c34161826e00340a2800304121eec3e1886d1186179c26d89f0826f004c00c8003026e045c9078161036a0f7c1fb87770f5a3a64ade921b05a9058609b801900265714006814502c2483c0018187036a1ddc809815b154106d609b800d036904de06b8239001a05140f4801901f6000c4c88137041656246418cb507d247bc15a913b0f9a55fc1cd4137800600340a2801901f6264409b818904a104de0f4800307da54f4a5187c722761eec89f8ddb026e5564641957f29fe1d7209bc13719bd0946692958919c908e60068013028a295418082908417337c1418479249d07f61f683e9197505860018a8a828b0034521800d16be0584006800300322d7c0a28b9509ce2ddc1e38013168a03ec0c48b6b07d247bca5187c70afa44fc29681fc828b004c0068b45003203ec0018b7716be0f1ca9e87c7227e0fb427394a328b215f43cf4039814e56ea006c01901f600e40a283e5042a44ec275800d14e505160e5800d8072006407d8003001a0f94afc82150f8e44ec407820b028a25e426d8c6c828b0f941e181450809082e07d83e5042a1f1c3dd912b028e57ac89d880f2c5202fc105897900060b0c09b8c6e84170f941e180fb042a44ec4078405028a1f1a006c00d002a004c0d3895917d5069e26d8bea801b00e40068015034e004c06b820b102210545e6420b878607a43dd9561225655645e983e3063e0c5ca7641a78506028c2be80d70415003601c80190312003400ac01317790036006801309ce56244aa8bec801b004c1e1800317ce003440888150f7620cc89596290bca051c05f857d0586082a006c3e70026000c2028323175a0f9c08484e7000624cca34830f0db61f5cae9857d04160054027800c807300e400c81a701f60f9410a913b0471069e01c801304f900e65208019007203ec1f2821500062dd43e3913f01ae069a0c4c77709ce1952090c933292a0c3c0c44115a8ce1b6a060c8c90f8e21b414385e4803325ec00c80c101eb27bc2f3886d0f7603d2060c01912f604540098251018204844c18a948243) (q (ReplayFast.packedGroup 6 0x4456483e300d30be44c14035809200440b0808b006a2c245598b0b00d2144c57540698022235c45586b31626136ca44403582c2012401a8aed156a144c58b40358092058446b88ab0d660f2c01a8b21124a09dc55b84db130611d420c886d297220d43dd913f09ee093201ac16100d200d426d8e33165d00d600781610bce5224435886d165e2cdc49a88350f7644fc23a898f03fe45443ae931509a202c401a814b0d2e1a6c37d844680d32b040349488811701240b08801011604c410680dd0276179a106c9b115f904c65908aef0a262ada06ec0dd1569022e024808b265203ec106813109b207e63bb895d03a504c60b083cb0bce07e4435886d106a1eec89f9151029603744928277262a1bec0988b20841b058457e8ab10ff21062045c04902c203442f380690116260c5978b2113fa2432068c86b118a03442828b2901ba2b02068c8730f3a21b41e58afb15622994582403d80920584400800f007a2c045988d75166d00f602481611002083401e80fb03f900f60248161007a2bf45978b2113322bc201ec04902c2034426d803c81a3012400781610bbe1d8c2bf807115fe13b4068403d807a5234579420d8092003c0b0886501c236fc0a385a909be03ec1068175165508360ba8b35135a2bfa0fec04902c22c5c024816115da47a445f88310d3e0e620fcc1611569073e083929900de04b20c9c04902c204ee26d8b1681a3012428289ad1192234407d913f0f3a04b48f481211b8d022e26d8afc80d3136c55c4049a836006e0068049057a01a400680490116006c068876f015237d49d0959111921f1c436829d0bcd01a606b80a9001a012404580d10ede13b46fa8dd7084e111409d8d1f0832136c23a883506b201a4268413b8152375c6fa800d0092034400d819307120e3c3fe85432b2223243e38dd0809304ec00684e30091064e00d83ed0b4a03441078715250236240c588c91aae12c209dc13b0152022c00d80d1001a37d49d095910f8e21b4152413b8152022c00d813b032613646fa843b05ba1ddc79581b580621b0c0e285e2832703441e885e710da1eec89f8ddb0eba02fc34a80a9003613b450f81290eee03ec0fe95f6827702a4045801b0ec213b409d819309b60a5a0c9c8cf0f9a20cc152413b801a0fb406885e723be57dc43686b301f6564436d82e5025104463bb86e08117003408882bd001a044415c808b015237d4118800d022202a400d85a501a20f9409d83730326179c04584d91bae0ca46fa93a10bbe07e42e9820f0ef219cc22995a9036a1a54af1892f0db60bb42b2919e832721ac436913b0f7644a4895818b028e06d2088c08b00360034088819309b2012605480e50d5a375c09486db00f243742a280490609064e06885e710d621b4439913b0f761e74894912b2406062c0a38373036904461f280d1078600340e784d905aa02a42d282ef041a044410a8049032615fc26d8780842b003410a82f7050508561f280d105be0b2c23f420d89460ac423982410885073e06885e710d644ec50381ce836b02a49ae408b842a083400d82c309b20b5417a85450b3e14241f280d1078606d40d880a91bae0bbc2c3885510b621643f987a7110e022c13c822481170c9c04586031f8108561068545001a0124182801b0b3e02a416184d905aa375c088962f04c20b0a106c00d05f60af400d820d05f6003407282c309b20b542cf83e501a20bf4053812901f608543e387bb2256051c96981e085fb136417d800d0b9a03943568e1523a616ec44a42fb80360b0c26c82d50152375c975893320aa098216ac3e501a20f0c1b995f52936595a161c0d10bce21ac436887322761eec3ce91292256480c0c5814706e612c20d3c3c303d2069c0ee87b9116e557c89541a7867a0cfc919401b801a006c37780d1057a069c5fa847509b602a46fa8dd709da109c22283590d2a1b6c35984d1106e20bc95b8496857b1ab407284e704fe24cc1cb848484630f6471e94de834f006c118800d0dde069a118c5a501a200343b786ef0bce59bc43682c30a160be20aec389016b02d49d1401b801a006c08d87770152375c8cd893309362eba084cbcd01bb0f8c17c40b5815237d425482308037003400d83d9016a502415e80a91bae5aec91640b5801a0ce408483890ac2064c068815d016a2fd42868bfc816b07e41e180b50d3a23ec3c38bb080370034182801b01ba2f3c5fa8bfd135a0a4607d897a81bb00340548df50b4a13b409782fb01ba0a42116ca171a05006e068800d2cca02a46fa8dd7233624cc3fe822d05aa0f0c00d8dea85ab0a0c16a8be6845b003408480d105f2034400685e70bca13642be812d025e040c05f80dd045a57fcb2b42fb825a04bc081810701ba08b451542f9879221b4759887285ef38543f78c3285df00544e58ecc85bf22dc460913b0f3608544e0896e85bb32ec3f78d1e85ab1dc45ef42cb87860fa48f781010f8e5584afa409381262042162ca070bc902561f1809485874cd45f342c1899a03fc07e88430f22155437484f8852f1c5c68f40d1801a0344127c0e112c613b409742258a8641520eec3eb05f504861df832128b5034600680d10eee02a46fa897b0b4a13b4238828f143e00c409780790d86437477882250bc5046e0e99329254a041c08186ab032e08b405c824e81a3003409080a91bea) (ReplayFast.packedGroup 6 0x10d43058d4508d603ca0c8c6b323de243c42b40e9a8de00f2016c903005a03a43fb803c81d300b410b88a6805b381410382250ef603a401e805709ce062401640e9842e3814112877b153203a408b81a91fea40bc9f3819110bd08962f58002844755f400642178bd600320fdc1eb042d03a6300820707e61b1c0fd93f880e7138447984350b36182c234807301d247c461a956283c31d343a5949327fe4fbc9738d5303c1086e2e795d4841f0f2419c82350ffa59ec1074205a4ea4fb4102421587e24f42016c82d120a1c7c016833b0d6632b46208c7d056a0c743f58bee841f0d24b35420d97d2329c8f787c7227e33f4ab3890a805b0e2c37086df005a19c4a7d802d2b361f7c12d41ff88763ba20fec57f09e614820fdc3a11e9d001e00388dc836b13b4147895d0369064e36186de82ff139c07188f3086a166c8f8830300e630d497941758e4650d2094c37707c61bfa02bc05701a605fc09480eb007a0624141828b17b504a602b80d302fe03ac2c1803d09ce1794435913b025251bc0c98bdd066e3392094c05701a605fc2c185e510da44fc3dd886b227603ac01e84e70a8a064c0fd8ce517022f9c3bf829307a2376c98a899729a6241467980bf0dee1a5407d8c751ae204a416b817483f7015c069817f01d623fc5ed41938b061794435913b01d659440ac8be682ff00f4069800500ae160c2f2886d0f76042c273842501a600f400280a3024e089a0bacdaf0d09034e1e580570b061794436913f0eba1a54069803d09ce0442069c3cb00ae147c2c1803d09ce15142f2886d10e644fc3ce817528de034c0bf81930d0234920c9c8ef17e506062c185e510e61e7415b89da82ff151402b85830a3e1794439879d02ea034c01e946f11fe30dc5f4417b88662b82069c3cb007a139c02480a300fa034c61b87ed07c633220bac3cb00ae160c2f2886d227e1d7434a803d09ce495402b8ddd171a015c2c185e510e61e746ee8167986e2e0a099cd4511e5034e01e87d3073a1f04a3780e309ce0124051807d1906349465a83eb0a0a1af446488cd122244fc3f48c450eba0c7434a926526563a9203ec7d3073a2074071816680af01240088b07007a01f40c4805700fa1dec024803d28de24143fb813303d62ad4576866b15f101f60248b1f00fa0f2c0f1803d09ce015c0ba877f01a505d602b816b007a51bc0248aab15a2059402b877f14a2239a0b5d2531b9d01f6024803d00ae51bc27381e300fa05ac5828ac1166a0fa447081fa82d700f427380570efe0f2c069c2f1051a22dcab3875c80fb00f4024805728de1dfc482807d15562b545638ac5139205aa03ec03d00ae0124008808b24a6094406940578092015c0088b0680af012401e84e700fa015c0c48777120a05d45778acd15f60f1c0f191ef16461a443e34175807a012402b8777120a062403e84e7077e078c0ba806b95f201ac8e04175807a01245638ad1158a1054348881080af01f4024803d09ce015c5948acd0796078c59182f1051a04ee45b868080af01f4024813b00ae2c7c1df803d09ce04cc0ba82f1051a203c45b960f29ea56a49e58695067e4c744cf4175807a37ec0248aec82670124565405780922c7c0f180490266015c0898afe80af0efc01e84e702ea015c6c7868080af00f40248ae90992015c56c413380922b1c568813302eb198c01e413b80fa00f4273804903c604ec56a8ac1166a2384162413b87ce04ec0ba82f92b0a17941439599059105d60248ab48277078c01e804915562b4417c81650bc904ce4148ac4824f042c1fa84e711ae0ae40728df30d8a0d8c1894099a61a56fc6ac407d807a139c03e81d50132028e0858df680fb0124008803d09ce1514051891b021614c4096812b0b5216d402080bf01ca2bb455a95d10d0a01f41d8881105a62c5420394f5141d028e01e80a30092004427381f902fd028e01e84e70a8a0124093813302762ca45828ac101462384038413b80922c540938133009204ec414803d00920344b4085e515fe05962be8258827720a4558413380922bbc57b8aaf15d204c635e8e32824f0124008803d01bb139c07286151c29034e3bf92531b9e0372058c9390241026601e87d3073a20740a387c101c6151402481750132086c0658126813303ec3118af316462bfc4cc8b348117039435682a926a500f601a808b0d8e00f43bd828e806b00f401a8049001e05840588b3701322c04069861d02c9034e0bd9569157902660248035013202c6058803d127e00f4058803502c201240698181165d034e0b0813101a61ee409940d382c20a340694131aad22ad2058c049044600d402481610161037657c8aed1b7a2b72058cb1f0f962be201ec04902c22c5c01e808b009205843b78e20811701240b08b17006a0584024808a81331fbc136408b8fde2be201ec03d0092058458f403d8092058458a8049044600f4024800f02c22c6a01ec03509b60fb40f585e712b611d44358843227615548944035809200f40248161006a064c0454035897a00d4024803d82c22b2a01ac035007a14c42d48dbf021607f201ec04902c22c5c01e84db00920584045c0990bcd00f601a8049001e5794059803c806b01240b08035159a022c563804902c22aac56780b10a262b12058c04901621dbc56a40b1809200441668ac8811701240b08aab159e))) (q (ReplayFast.packedGroup 6 0x37f43dd886d1b8217940b28bd2825302b400d811701b201245638283007a03a45e782b7102a20cc6e08bd300ae043c5ea4117815a036402481950322306c0948117030200f20c8c129041a03620c0c3eb0d7a14148ef88c909b21a42094c129022e02b406c8049032a06040c88be105262d020c8c45d1692063e2af8dfc83030fac0c780e908ba06020c7ca7d17c106065fb80c38d7a030a094c117015a03640248195007a04a40c08aab1a9a012402b8ad28303036402480ad022e0654106812980922b246ba8ad0822f02b406c8049032a00f400d8ad517ce045c6058129169e37740c74129803602b408b8c0b01b201240ca8be715aa00f40748181021e303a08bc0ad01b201240ca801b17ce2b546e0886d10e61eec3ce8dfd056e2d3c0748bfc815b03640c88283025207c408b80d9032204a40fb83ed03e22624141801b04222dc410e8b6b056e203c0568814843b00f4273801b0efe075a108c0d9032207dc106c17f007907de0f88487050507c60248af8835f0a0c66281af196d04a60c8828301b200f4024801b160a117466481f116e604a46a68ccc83e3006c0c8828301b20124582845d199200f40748181021e33320c8c1130321075e2c68435295212320eac6951379064606c8049032a00f400d80570322075c0f881d51a9a33da0f8c1d503ed075e01e804900362c4c59b95891a9a2cd20c8c0d900ae00f42738049032a006c0f881d703222e045d28bab0796162c131419180ae01240ca803d003608340c8810f19ed06461f483cb03210836074803d0036043c69441d781b201240ca81f103ae07de1f4801b0f2e33ca0f8c03d0092006c5608b1323de1f1c89f817f1419075e00d845d1a2107566c38dfc835f0efc4f5410f81c6138c087419186ee260209fc13f1591063e6a68c0e81df006c07740d981b2294a094c28300362dcc6ee8b04822f00846fe41099a9a2a6206cc0d914fd040600d8cb081e701cc0c340ef8f82061a073c77f20250366089809580362a72035c01b146900b61e5852c803701ac11980d9000600b4008801b126e012c1ec874f012a0fdc36392ad11ea38f415c91750d5a1a94a1c8f230c724bac4ea81af01f61ca433a86d503ae00042f2886b227603bc6ca8ea913dd025606c80f3000600b4008801b0f82039c0358283126e040451b85bd012a15fc52c410181b200b4008801b00d60a0c3bb864481e7039c1e2806b05060f8c06c8003005a004400d80f31b2a479c1c28a4e81e701ac14180d9000600b4008801b126e16f42ad857f0fde2a92073c02d01b2004400d823081b301ac11980d9007a062406c8057007a0124035828301ce0f8c079880117c60f143bb8905026a2eec5f0831f12fd03ce07380d9007a01ac3bb89050cfa31a2073c0d900ae0124035802d17ba2c24670855b0b0a04d466f40d980d62a2204cc18f01fe0842035c77700d605840798377013206244e687ad153241e42c188ea813301ac0b087770362039c19c802d0e9e03640f983f913421e8445388dd254a1afc482809881b303cc03580d9068608746a440d980d611743bb80e701e60ddc0b080d9020224140848135170d04265a58b710f7e2d92080c0e7153204d452340f38eee01ac0b081b1005a03cc0c489cd14d6107454c40f380d605843bb802d01e6139c13687a1026a0832079c77700d606c401688a704810366477858302522cfa069d1c90b1a11ec908866f250d01ae03580d90f42229c0698b1a81b301ac1fc85dd01ce00b4006801b00961ddc0e98a6b000e21e41e580d901e6290419c81f70e560be44c286e50bce15f437b84d90e9a571ca9240f3805a006c549406b8202012456580f300d604060798a2d01ce003449b876f0202078c51b811714b2042404d411781ce00343b78101146e0424700410181ce1ddc006876f022e3fd449b8101140e179c26c827712aa0932080c10116d104feac48ad081e7039c016877701e6012401e818904da2adc5668afb120a253c0c88aee81e700b43bb82410ede003451740e781ce00f40bf80f308ba07c4073803d0312034c0ea85d101c604fc392827d17d903ce073803d0eee24140c480d303aa01240f8822501e60a1c569422583e2039c024803d03aa1ddc0c4890505162b441128ac70e020c7ca81428b83e2039c035c049007a1ddc0c48905005a01aa143cb010cfa2bd213ec377077e0f944d185a308421bfc40a818b0d2a15f441994a512ce179a09fc377077e249c3f68985101e161489d8c0723de3312073c0e7027d06168d5800c827f294c13e813f03e206140068a2c84fb294c3e0824d8ede2a543f78a7e830b0efc1bb88ef0b46181454c413f867209342ec87250096003c00685d10eee0c6c1ce88630812495c0c2813f0ae9093654c81f1049a00340f18a5911de28ca126c1f115321f04126427783c62a5a126c76f03c6269452c827d150907c6126803d04ee03cc3d0828681e71c942ec81f10e9e13ec8e4858d0ae211ec23e865b006e03cc337915710410a1e13b824d007a00b427389cd0eee083213bc24d04db00b40698cfe81cf039c4534261945e117455040e787f2177419c874f001a25c4073424d805a2a4a118c1170eee08c2120c11704633fd4540810117d1089e3e0800c842f078c550410f821e11f410b4225801a2b12007c00f0096003210bd52d0b16) (q (ReplayFast.packedGroup 6 0x344201ac01b001e002c1bb83bf134620544198dc1101e0214554401d81e6002a007c01b0016061c007845d01d201cc54b400f8036002c0c3807308ba33f2005c005001e0124005803d01462b2a005c00f007a01cc01a805107ce0074007803d0092004407180051bf60f140348aeb161a04dc00583230afa2b6c42780ab01f61184afa8daf06e60ac2034c00f009200f401a805109ce2c640ac94590afa0412028c00f01d2012458a4035801e0124035401d80ae003e5168005001a25c45298005001a257c00782b907ba012c00d801d0436365c54483890e1e26fc3468f89074e0ccc725886e803b00b400687c1152a051454b400f800a00344b88a53000a00340168a93077e0ce404a800f07ba086c06a859f02de0ae4025801b018244fc3ae875b0d2a1bdc1758ed524f6184c3fe84ff09fa4eb41679594801f09dc016400580d200d400d801d030e06c400780ad000a0ce43bf807d1bba37f40a887bb10da179c26c80510c02404c838825110fa060c828905f04f6075c615407d80d200d400e800f015a001451e805708ba2dc410e8b6e80d300d40748051801e29fa01ac01b003a061c00780ad000a00d402880c3077e0ddc1f38c37102220543dd913f106637f46e08b6f0dfe179c2be88ac80a300d400e800f015a001400d8cbb16e659946a44035803600740c381b1015a00d4273807d00a2030c01a801b003a061c05687d3073a0f9c03481b1001e06bc708844d0117027c43d4035803a006c0c3807300690146034801b003a061c00780ad199a01446b98a8680d3007405680050b0601a4061837707ce1bfa034c0570036003c543401d801e007457c802d801a012449b401d801e0074a0d8af8803b015c0078a2901160074016805701860f9c034800f015a001404d8a3c80d30f9c00780ad000a28f40348a828187003c653408b801e040200ec01d005b003c016818515f100b6007802d1955014600780ad000a006c22e8cc8806b003c056800508ba2a12016c1e70159007600780ad000a015c51e81fd1509003e00d801d030e003c0568005067200b401a805100ae139c04581cf01861734068850511921eec89f8dfd0bca15f4073821509f6189c0d080d281cf2d941e3852c81a71bb406f888f025d034649d800e818724ec6e0850511921eec89f8dfd16c60f1c31f875c80a3006c0c38051031e011a01ac01d005a02b400d8187001e0824a378cbd153100b600e800f015a001401a80d1018624ec00d818709ce17942be802c818724ec6e080c3031e2e42068c035003a003c05680050a0a232446887bb0f3a37f461b8a42806b00d400d801d030e003c056800500a324ec2f285e70afa1364016c505119244fc0164035803600740c381b1001e02b4002803500ae1f4c40e8e11073a24ec6e0850511a21e7461b8d21089a010c43d403587d6006c01a8937127637040ef40358b0600d2023c45d148d00d60d8889704c1007601a801d001e0fac05680050672011c516803d0116494c3bf825110fa41c4828905f04f62bb417f8aad02be1da2023d41b006b007400780ad000a011c073803500a203b4068813110522aba068c0ad000a006c02b80d10bce13640f980e50d5a0aec99591d3125e11ec36d86b30d9a38cc33680d3157903b60988a2080a3003c00e80ad000a011c07380350672014406e80ec80a300740568005001e011c0738051144207f451940e7815a00141df800f001a012449b80e703c606040988a4681cf01240988630808f0fac19c8047145e2adc35e8505007a477c8ee88c909b215f43dd966b12de051c2bc87f0808f0fac024804714861af48ef84d912aa27ba01ac3cb07d6006c01a8a31144228bc20c842f03d2069c0ee87dd06821b92023c049001a24dc52181fd1541007605680050672011c07480e7044e01cc00e40e7808e02b407483f1001e0fac491820b1aa9011e00780ad000a011c024803d00ae1f0427380e701da01f66b9807c81db141441488c90c562bca073cb250a0a35cc464862b1645011e00780ad000a011c02881e301ce089c07686ad23b228ca073c0ad000a003c02881e301ce061451787711461039e10b87711549014649b80478036011c5138829145d003e05680050796003c00d818700a2045c073812909ce2e346fe87c311861a02094c01b030e29246ee810881cf02b400281b10672006c0c1812901cd045e02880ad000a0f2c007845d0036061c08b816500ae139c0c883e3122635244088ba50b1a44fc29641918036061c5ca8d4d1a51059600d8d2511762e82028c01b001e061c028946f15390146007805101e7006c0794051815a0014007845d0036061c0d88aa91a4a0f8c21087d3103a384434a8057073a09940288d36803b0fc42e883d7230a4c44431801c825305540a88ba0822f006c52488bb1545003e007806b80362c7a007d41b00d602b4002800f022e0f8c0248339003627e4524809b85f2026a08bc04900362a8a035c0ad000a003c00d803501b2045c03583e3154e01a45244117815a1dfc111406b803600d4551400f815a006c0078185022e01ac02b8623075a2cda08bc00f030a036600d80351469003e05680050036003c1138b3503c6516459b88c304ae1e7459484150f822bda007c0ad000a006c01a800f1532078c55440ad81b2012401e80ad022e0a0c5638129167e) (ReplayFast.packedGroup 6 0x38f448081bf22ea0c6403b921f021a1a5400a83b905720f64211802f05d10056006800b00220124520400f801a00440248a53001a000c008800500160124007802d07b20304aab8a40801f0034008804901290036002801d003605ac00e803d001e00d46a6801d007a003c00a802505260f4400d81e9001a2f840109151029e05243bf809b116e54344cb4035801e0054012829307a2007401e84e700ae07a40068be319de00848a8814f0292026c09d4025802a003c1e8801d00ae00f4024800d15922c3c1f68021004a2c3405089f2804b0074024800d159200540078005007a015c010801b004a2bac48e84792a7a0954a9f401b803a001401a8027001e006c023829307a20074002803d006a049c08584e700ae00346708c7119de0f9c14d84eb0d662314304945d075e1c54ab680af1c121b6c4698dc4808f0074002803500ae0124006804680370074002803500ae003400d816c806b007402b800f007a0124006804b006a0a4c03483431a9a2f82034c00f001a00740248035052600f402b804b1a9a337a01ac00f07a2007401e800d009200d42738ac9161200848a88ddb028e02fc09580fb2bf254f40ce8479116e080c586404b97c62c3c1a18ce0808f009c587403580363394589834317cd009607283b4803b00345444015801a00d2007c00b16ea0036007857d001a00f400a8259008e00540258d4b1bfa1f0c46189970d2a0014006800f2b1200940108051007a00745fb40518efe287a025c0152b120142023c00d0092006c00a9589166a00f4007805703d2011c59183e71c665614a2e82f90b0e1ae42f380dd10a21304579808d09d61c743748842808f0034024801b002a562459a8005001e00941e481e9004e04fc010956912de59ac579877f018a052c50f809b0d2a2582012c0570092006c2ef8b3100e237f46a587c30ec6230c3bf8824803b022c0d14015801e003400a801d007a139c0028583079602f4024857d001610d4296813308d2230c27f879d2cea1c2c38281bf11961b6c3bf8119089e01a40398b92803b00f427380050b0a0f2c024800b004a01f400e8b910efe009c50f828f03aa2d2200ec3cb07ce070200ac00d079600f4024800b00ae2af400a875b28b21bdca908aba802b006c0058049158222dc46088330bce067400e400d808e003c0068015009656240428a99012e37f46a587bb0f8621b446185e7132e136434a8d4d24aa2a8204bcd4d146502162be85831466118c2e68435016d011e007800d002a012c1e5857d001600145108583008e2a6421a95210dee1c2c382875b11861e7427081bf186e52a452181190c59012e006829e802b003c00680150096002c00d89f9146a160c084404b8016006c524400d801a00144af800f009602540f4802d0afa2a4c1f38e332cde56143b386b309b2152436d8695132e076c45b405180363442025c00f0afa014404b800d0096021204bc02d0afe002c5234085886a23cc270809724be43742344051801e15f4034800d00160014522882b12be290a012c6650b061daa00ac16101b1003e002800f002a00942f2886d0f7637f40248acb00ae009c58d4025802a003c012800b000a05ac5a14025801e01240428050802b003c0288015004a027c1f6803d23ba1acc1e588e70d2a139c46d409f8016027c2f24025802a01240058ab4802b07ac1e48025002a17940ab814b013621aa04fc8730f3a059a028c00f007a0124005801b00a20f2401280150bca05444368b3500ae17343b68b368137231489d83ed2a7a54fca3e8d8904520b0200ec049001600145558057004e2af2007c00f003a026c2f2886d0f7637f4516409b801e02541e588e70d2a026c00e800b00362ad40c3877f23d9026e00e808580160f2c2f288730f3a2e0c039c00b00e617c200ec01d0bca21b43dd966b227e558470b93150dee0d04035c59f20e641241c7820e803b001400682b9001601a400e83ef07aa1794435914b28622d0a00ec06900160f2c2f2886d227e2e0c3ad80f51a7e1bdc2cf83730e2a1d22007c005001e179443688730f761e7400e83c91bfa25bcaac80bf1632003447395610d2a18a48bf8cfc803b002c0dd85e4801f01f400e800f0059007600e806a80fb002c00d8ba108ba078c0168ac080e70ddc55a406b805a002c2f2886d0f7600acb3540698016014600d8b8c803b006c6ee81fd1669003e005801b171a07f4688400b8036002c0c3801d02fe003c00580eb00a2161466a405180a2006c0058187003a001427380a302b2002c075800f00a2006c5f383e500a2002c07581b10036283c37f4051803a03a4007800b01d6006c0c3806900a201a400e80e9001e002c075801b030e038c07792790c1e239a034c01d01d2003c00580eb003633940c380e3000a337c2c2806918d649e4473869509ce028c5ee87a302f501a600d8d81030d01462c1810f19c100d600d8cda803b003c00580eb1511003e00e80050036002c0c3800f006a028c0288377077e1bd435983e7003601ac0c340518036014201ac035001e0efc00583770036061c03483e70dea1acc035c4e12c123862034c01b08ba302a028c45d155100d600d800b030e01cc00d800b030e003c1bb83bf134620544198dc1101e231447785d1006a038c028945d0e2a09f468640518036002c0078377077e268c40a88331b82)))) (q (q (ReplayFast.packedGroup 6 0x3dc15c812d27aa0c341dd82e70db501a602e9533032901760ca807b03a24bfc153893104ea4eac32b861701e200cc2d485db1c0e4a148d68d3d0286357c221805d0e7a1ec202ec48305ea1b6c13f8ef127ca01a402e8109212a4194af8909880bb20f442091bd110e053c02e904b1fae42ac168834680bb19ec02e86372099053e83692bf20d1050e30b8391028626cc29e873d0a21050e30b86212a561c4c14a40f183a201ec0a181a5032a13ec15393ab0c2e24c498580f11a7a06cc0a780bd08850656975847100f60744153825f280224c40d4955104ea22a446b84690db609143e8419188ea51346e14177aab245cc4854087836e168a03ac3db001e090c0bb81f303221d3c952932907f201d44d08e49261a021a0c8c00f048601640058101003a04dc6bf418f878a0f3c05b4075a54a01d49944005800a00920c5c91b10f1062611d86ef02e2042c3c2812d024a0ebc1d082bf09ce551a0c3c4ed0156244409686df0dc2042c08385b109290616140812482c326ec0b0836882a7094c93a8045025d01ce1bb802480e301c403b83eb00e501c61f383e300e103560a980d483030f0432c417f9bda2852027c04f10c905ee271861482f3035c1ba80ae82e716ac9af4131826201dc1f480e682df22dc460913b0f363aa4a4d9628809f013c0bc416d8eea1bb20b3c5310b5236fa0b2d26b0039058e004839082c3091c293415f8c961b820acc39f28ed055e38f87070e89053e15388928007000c8e1414d8006562a0a5c003179505260018920828b000c89a413f8006554a09dc003182104e600195a0826f000cabc413380064f4a098c0031e8104a60018f3a824f000c689411b800627a208bc00318c9043e0018bd6821b000c581410980061372082c0031a6904060018d0881ff000c69640fb8006302207ac003166503ce0018d2281df000c66340ed800634e2075c003193103a60018d2681cf000c5fd40e580062c9a071c0031a3903760018c7281b3000c67540d780062c4206ac00319e1034e0018cf481a3000c67140c9800633e2063c003163903160018b388187000c55f40c18006323a05bc003190d02c60018c94815f000c57240ad8006315a051c003187102860018c2c813f000c60f409b80062ed204bc003188d02560018b7e8127000c62c408d8006314a045c003189902160018cc080f3000c6654077800632e2039c0031a5501c60018cce80d7000c64e40699f9a400c80088d5201901360df83b7063101263a88753011100fe1e2832106f609ca017c39d26a100660058009a832009400194191716000c00c9419001201247a0859f0eee01340da8777000631fc34f80c9007e553462186f7005d0136001859f003634243bb8189120a013401cc00300710136001837303c2554a024c003283201246878003169a000c9fb804d181a32643b78068809350640244069aab2361c6654049800634243bb818909ce241402480a7071e51a4370819f0b621212024c0032aa62fc401cccaf0f7e31fa00cc0090eee046c30c4009807200640248003283201c40048ba71a7634cc69c830502b61c0464e806918b209444258323046e435480a87330e7e073481840098006506403986a900125164460879b27ea02fc03b84e7025e05c40358cae80ef000ca0c8d088013000c6298d2d0162139c0048cc680e3000ca0c8cd880d3139c22440498006506468b94190072006401280550d5256240018d35181234b470a8071192900e600194190032012401c95531a2e009402a800307ce00d402b93f70ffe007419086ef195d015e0018d0e80ab000c5c5403980062d3401c8cf9174e34ec69c804d88ea01a201cc003169a013401c95891a1d00e60018ba300722e7a026c003169a0f144e78b7f19ea2f94678847509e6522c40387b9116e23243e388371af2376c9ef945d1d52199c0a680ff1425012624180a728d24e846fa403988ea26dca2c40198032167ca0c80390092000c68b8025000601ac026859500aa32ba026c00300ee3302024c0032832006401c804919f23164699859504a2015c64e4049800650646088019009200e4026808500f22fc2042c00318ae34c41ba859504a2595c1248d99193101e600180711a12165400e404d800633d46758be50b2a01c463940498006035c5cc40398006167c6a08039028e062c03c804918224ad4001804d180501e60018b99009b139c0264019800650642cf80730032120c024802500ee01e468b407da1d6150c87e407980d6005203bc3f5021614c40b886ef072604942d985a9057e3142035c0b1006901262cf8d4102c605cc376897a8033000c6088bf10006167c28481b10032554c024800308ea0f0c0f485092406168cb2b86e5101e204406386f710861eec89f81391af2385c04d834100d6152c69d404d9a82013401c4073800650645c5407187ce07a4275913b118a54fca9e8d8928fa15544344069a91635ea004cd85032e002202bc3232b5d012e03c90dc80930f941e192030b46024c40740478006321cadc8ce2807b000c53640358006310a017c38f0e9900b627981fa804b000c66c40218006345a00ec00318fd006e0018bf0802b000c6574011a4d6003e0018a9a801b506c005400580060012005c0031a0100165048c7e80070014005800d000600441ec82b90092003c0f983f51e42) (q (ReplayFast.packedGroup 6 0x1d3c0148777002203e4361802703a622840c340298a06023a008c011005200ec021c059001d00ee0148011113600ec02680430f82047c0a040438052003a01dc669001d00a601d8011802207b40618029023e003a014c0111136003c013805b0f4a08ec0338e5f0052010c835804f018202c406e811701d613cc090879d1131013e34f8100808751cc820806b031647fa014c0a30116023404f80ad0e0200a2008d26b0022003c027811f00e9004602181491136018c008806500ba0502032c0e124ea226c0438081072201b4830406380d2018c531889b07220192031c04301c2047c031806f0441018e02180e100d2020406d811f019e018c03792a080c7172c20482a10432018a08fc027023d01a6021814900d203840138087023f01fc02d408781c249d444d85cb023e0e447d1806da086021c09a40698292226c007806d00d257a409a4043a4d6003c0a4889b004e010c027805d00b601fc0a040438bae172c9f488b5184e0e7408182a10086513a08fc32b024608849508589081101be08f851c80db01b4037855d293222d2036c5d72542087c036839d294d01d644d807480d701ac013807100fe059c06e8a190161059e0138237039604fc0b3406b80d6024c11b80c880b7226c05b8097004e01dc18e805b047601d202dc097016e01dc18e80d1008e410410293f126924fac2e7805b0e0203ca061c011009f0d540a480350486009caf2889b009e0174061800b002a0c8440180250e02015a0b4c46d1c7e11c2025c6df009611b20b3c3c51b4d056e30b81fe82b34b540ec407387ce0f0c039415780fe01dc05b831d012d007e238801f08e5053e147897b0096171a0a6c237063a02ea0a5d1ef0029050e3bb890482830e4483040398072002a09ec4e909da003a09bc379006904d661e927119a101162d882ac808301040228158824b1f1c89d89f7101e1e3208cc3d10ebe23043cd8d7d00ad042628280ee815f025c08480ae820b0054282802081f703cc07d86410209042e3208126821302b4320809a81ff043c320807881e302dc07185f900ed00be1d4956b005d039693580a9001d037e3bb882c81ab1ddc0ab400987fa0022065c77702e9030eb32822c817f15a437840bb84f23672043c377186101ce0e180870fb9000e935800f139a000a01cc073018d000e01c8003026a165c48a87250eee2414061894f06361d0c1ce83a90152552c35586d129be11ca001c7a1003600543d080bb078a000c48a814900e6260201cce0500161e8448a80bf003600940638377007102fe05f80c3871e1ddc3ac40bf8f422454702813f026202ec03f80bf0396200c3ff86f7047a03ba05fc915017601fc00e80251c0a1e840988915027e1ffc3c5817f0d2a1ddc09a86e109ce03fa05dce05001502560058039003501fe0a581170642027a029c2b907aa0fbc1dd402989e6064200fc01f08aa1164014812d001d007e22a919b061e007c36d40298ca6014c03f84550cee467c91e8590803f19dc96f80bb274212ac8cd8307061a007c0298db30ca619dc05f80950b6600a4061825b05c60d7a061c33106c2520204ac01f012902fe2b3856d093902ee05f85290196007c0298db308aa194c8cd830f061a0c1c1b0825b01aa00a66d9807f0052218405d800f0186171206ac13d05c21b6a05fc5430546116422b80be8197115c2a182a308b214d405f40c38cee01fc2ea919e817f07940d681488173051481b40b3a1ba1b6a04ac5010231013602e817901c9009e0b5810b12f602cc3938027021636149868e49009a0fd40858d85004e02cc8a185a90129013670680cb009902ce05c93f30166031a05cc0271b0a4fcc0858171032e066c0c2801881674fcc00593f30362042c99480b30042042c99493f3004e06c40b3801d1bee01cc1e2813707ea36140128101024e147c34f91e900ae512445b8323118a00d43b486b31eb60c640d583a1247502ce02a80c7001604dc6a48024812b39140658298809b042c1fa8095070e38249cc804d0e0e05a204acd85004e042c99493f309da0fd40858095028229bc393810b07ea450c09685a92a6e01bc4a18727003a042c04a8e49261a1c9c70684ed025602fc06583f52a360e841598141031e04cc0058137006a0c8c20088110fca0b6c16c8695046a585450f409582160fd4a5781711b0a04940cb819b050200641c4818880f71a9435f86dc80d30e447d1404f81c202cc163804f05d9017602e837b06f2034202ec09706ee028a019c02b0186035c0ad80f48057053406a80948047008c1c7802b00ba008c0978195033201ec09693d501be02e4a4e93aa80570654011800f0baa05cc1c78032804701740ca807b00d246c445282a308e211cc2b6856701e20ecc2d783a50b8201243258437087610fc327892f004627848d681a506de58dc8c388f9005629e453887011c51008e02e847300d203c4024843f032a01ec8d889e100ba11cc03480f1009210dc21f864b074a16bc03d91ad034a008c204892f218503c693580f081ef0f9c0c040f180ba11c407b81950ace15b4239806901e2127c03d88a502f6003a07bc1f3250a36ca078c00f032a0174238856d00d201ec8d880f10a6246bc0d2812f025a4f541868307077608040fa84a10db503c602e812f032a0174238856d00d201ec8d882f30a6201ec8d781a50046) (ReplayFast.packedGroup 6 0x2c1e28011000e100c407913b00430a44754401f80760062009c09f0142017c049400d827a029c499800d28d100460058001802200040098021003e00d2010c00f06460c8400e88670029007e009802100220f14007801f003a038443393a5002a00e443a401f8042004409e8007003e04048f488b7118a045200fc0130042004409e83c5008600e498e86f48027031c02a800f027a0f1400080071a9200640b780250eb61bdc00987b9101e18446bc89a3003a051c3c781328027008402a8019000a01cc09e913b002654fc849859302890046007813d000a1a540088055132e05bc00d4011818e007c00080110d460074011831f0029008e0008323006a008400783c5000a02f40218039003600942d18da31b3e051402b826904ce00da008c021003e1a5400880072b5222dc46287690d6a1ae43b388bf106244ec0808475000a006c08d81eb2ca2084c7548843024e18ec04c818d01fa1ba4a80943f0852015a008c0390021007e34a86a5003e0084ad4892b0029007e00f92c30f8d007e15c814907ba0f14003800500421d7445b88c3118a1e743b38715003659448a581272c1e37441d38373026600e41348160800304f4000800f003e0f141e5818f07a203440488054803f002c010801f000a031c00d8007000a10140ac880f227623140098ea90ed243fc26781b9037a44147df845f2211007e0038373001600841e28401102244fc40788c50ed21acca1386da8033001400d4001801600d400085430266001c00283c50032100440788c5004e007c88687410e6e008c2bb80b8804f001488387410e6e008c2bb81452069007e26287690041006612e90ff00fa1314263910311623fda009c19d00410006099906107220ce4730905323fe41a41ae835b0cbe41b48018637002600643a0873720ce000428d86e3218a19ea00cc005001e1b7c3708e0f05ca0fec188812a8027004c370856b294247fa009c7410e6e47fc0008db106b609aa008c021003a03dc080400d8b4a007a003c03f000b004c2cd800f000a4ff400985a5001a00440038054802304f4013805900220e1c04e80ab10fe3a04221846c801b003c09e802706e604cc05589110dfa21fc09693d50b8611b2003c0130b4a00149fe800b001e0f44003802700e20032009c0050816003c0038027020a003c0098029002201541e88007004e01c41b988d10f3a0062014c3870009004e007813d004e004c014919b015611c2014c013000a44cc00382ab047e0084005800f004e0054414801c8033100c00540138026003c008805507a200148998007004e002c01088750029004e0078005226604f40138133002633a4a1d95b723363b940b486da8027003c0029133026600d40548288800f003c00280291b6e01541e883f90bf604f4013870f0b7a07e43bb80030196074c28188dd000e057c45086e108da04cc0ab94a101e204a41ff88110f7635e40a387310a7d0016002800f027a0064016812d025e004c157402d801e02ac0024019801e0064002813d0b26061c055891105e61cdc0b6812c80330014007813d004e061c0558911025a041c00c874108e202cc8cd8044803302ac09e86fd00270d3c1584005800a006425e800f0292004402a813d004e07e403880130146352404b4013800a006425e800f004e04f40fc80710292004c008805500160c846a481ca80330014008800f004e506c00c94b1006a52bca3f839d0ad6047401740138022003c01380350026506c00c94b128fe03942b54013801e001470a801100aa04f40138149097a04fc1c890ff03f201c400985c90015004e1e880d101b224b400940058022003c09e802700ce055c002801902fa207c0a99041008e01ac0164005801e009c0338157027e0e4401a80050175019e007813d02a6009c0e7826f02ca019c8ff80a280cf00d400780271b420052032c8cb09fa0292031d42b0dc101764858056807f04e409d80e6807700540898020805b027c05088290125004e202840707ce0ddc064400d8806203c462800d1ba60314282810c801b042407640098222003400480130eee035405a87770326037a009c00d00121ddc06a802b0856004a015c7771ebe1b7c018959b09e9004e01d8003035205140068133203d00360048013000600ec1c48383070e26e40a2800b203a3d7c03f4009800600243bb814e801300244818039002600ec11580948013000c01d8009018e05140d4802a8013000c004800c80270174009802d06e600e42568132805b00ec001876f02860174063801300ca04c40a28063005a03cc1e2832101f500b600d82132276203c01f802c80c7018c01d80030ede050c02e80c700260194098814500ae019c00d406580ca01da033c067005b03a401680e280cf23a402a87b702aa019c04880ad1046022a033c0d310460362031c03b0ede004c02e80c70286000c0d481450ec6018c0708065203a0c84488884680cb01e4077810f10460212031c0030ec60f142be803b0ede031c3bb81a9028a015480e802b019a015c4238581064201e2015c18300563fea009c05d018e1dbc3bb803b000606a40a283f3120617dc1038013081a01540c1802b04e23ffc0e38d911ffa0a14423405d849e506c00187770286057400c405b80f6013e27a86de8077003c014d32902061ddc46e92a5017e03e435f85dd03e6))) (q (ReplayFast.packedGroup 4 0x63c0068157001e1ddc001814f00220004002804d015d0046a0d80c727fa0034007801500320004012801100aa08e46dd8da1003900460068dfd00221ee200cc0010069005e0758da101a50036007813d001a092c0288006801b04f434a8f5f000e506c244877f03de01541e880c7004a00340a8966b0dee5312006c13d00023d7c003941b001a031c00281450efe07bc02a8489004a04dc0e4857d00320034007813d1ebe001c3bf8695002e0a3c288806502b600c43a180490d6206fc3798052801b04f47af80070efe07bc02a848928361a5401086df00621b140064021827a3d7c003877f0dbe00642c6813d1ebe001c3bf81ef00aa1a5434587430a6e057c29f81470a31006609e8f5f000e1224a0d877f03de00cc02a86951af21f0c461805d0049003637b822f023203d40bb80d6800300841fe8019001e003409e800100121ddc0018193006208bc0118027011200a439c815a8053003c006802107fa00043bb813d0062064c2f18008802344ec0084027801e04f4006802107fa00043bb80310012064c38f85e280471ddc015871f0e890086929800a803304f4370877f0eee001a008c0050296006a003c019001e002c0088021001e004400680230032002c0088007001e04fc013806100a9009e89d84eb024a0072011c019001e) (q (ReplayFast.packedGroup 3 0x3a001c013000a0044000800f027a001c0048777000601ec4ae81c5002a1c14ab683af0082018c209874502c6002a00ac77712ba016a009c0050022003c09e800700121ddc03d895d038a1c240274005801a007c0098001002200340ab800f027a001400480030b7a04cc0a4818f0016042c00d4013800200440068157001e04f40028013003a1ddc0018021009a052400a83c501fe005c6d782532692012c44f4017878a0014820803d0c82005a010c01d00061ddc0a7800e803b00440034015802600440068001027a01dc05b80d11b4205346d794732692350c2394013800200440068005012e026c00980010022) (ReplayFast.packedGroup 1 0x3027a00142ff8000800b168400040038efa000600c80030ad6003c09e8003025e0014006800111c622c4236847101061b6a002c0030532)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41151 : (runProg 6 (evenMask 217) (s41151,get4 s41151 0) p41151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h27 h39 h46 h47 h62 h64 h80 h88 h91 h100 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s41151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R (R Z7188 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z717,Z4536,Z717,Z717⟩,⟨(R Z1628 u64 64),Z5279,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2487 u80 80),(R (R Z6173 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z141,Z3794,(R (R Z7449 u16 16) u80 80),Z141⟩,⟨Z993,(R Z4815 u8 8),Z993,Z993⟩,⟨(R Z1920 u103 103),(R (R Z5453 u27 27) u91 91),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R (R Z6326 u16 16) u80 80) u116 116),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4023 u8 8),(R (R Z7637 u88 88) u116 116),(R u39 Z320 39)⟩,⟨Z1158,Z4973,Z1158,Z1158⟩,⟨(R u109 Z2121 109),(R (R Z5658 u27 27) u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2965 62),(R Z6484 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z507,Z4278,Z507,Z507⟩,⟨Z1451,Z5126,Z1451,Z1451⟩,⟨Z2246,Z6014,Z2246,Z2246⟩,⟨Z3317,(R Z6664 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R (R Z7298 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R Z4733 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5326,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6212 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z181,Z3847,(R (R Z7470 u16 16) u80 80),Z181⟩,⟨Z1009,(R Z4852 u8 8),Z1009,Z1009⟩,⟨Z1960,Z5510,Z1960,Z1960⟩,⟨(R Z2757 u56 56),(R Z6356 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z386,(R (R Z4075 u27 27) u91 91),(R (R Z7786 u64 64) u116 116),Z386⟩,⟨Z1206,Z5003,Z1206,Z1206⟩,⟨(R Z2159 u46 46),Z5732,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3028 124),Z6534,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z551,Z4334,Z551,Z551⟩,⟨(R u93 Z1486 93),Z5177,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6050,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3352,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z921,(R (R (R Z4756 u8 8) u27 27) u91 91),Z921,Z921⟩,⟨Z1756,(R (R Z5357 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6258,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z255,Z3878,Z7492,Z255⟩,⟨(R u93 Z1083 93),Z4920,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1980 39),Z5554,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2817 120),Z6414,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1317,Z5060,Z1317,Z1317⟩,⟨Z2187,Z5890,Z2187,Z2187⟩,⟨(R u124 Z3097 124),Z6570,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z580,(R (R Z4424 u27 27) u91 91),Z580,Z580⟩,⟨(R u29 Z1502 29),Z5213,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,(R (R Z6823 u88 88) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨(R Z958 u27 27),(R Z4786 u8 8),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u100 Z1855 100),Z5424,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2586 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z287,(R Z3989 u8 8),(R Z7533 u116 116),Z287⟩,⟨Z1128,Z4945,Z1128,Z1128⟩,⟨(R u120 (R u100 Z2068 100) 120),Z5602,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z6448 u64 64),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z488,(R (R Z4207 u27 27) u91 91),Z488,Z488⟩,⟨Z1350,Z5093,Z1350,Z1350⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨Z3211,Z6616,Z3211,Z3211⟩⟩,⟨⟨Z615,(R (R Z4487 u27 27) u91 91),Z615,Z615⟩,⟨Z1553,Z5240,Z1553,Z1553⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6130,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3506,(R Z6974 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R (R Z7194 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R Z721 u80 80),Z4596,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5293,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6184,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3800,(R (R Z7453 u16 16) u80 80),(R Z165 u36 36)⟩,⟨Z997,(R (R (R Z4826 u8 8) u27 27) u91 91),Z997,Z997⟩,⟨Z1931,Z5463,Z1931,Z1931⟩,⟨(R Z2705 u61 61),(R (R Z6334 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z332,(R Z4032 u8 8),(R Z7660 u88 88),Z332⟩,⟨Z1187,Z4980,Z1187,Z1187⟩,⟨Z2136,(R (R Z5675 u27 27) u91 91),Z2136,Z2136⟩,⟨Z2982,Z6498,Z2982,Z2982⟩⟩,⟨⟨Z511,Z4288,Z511,Z511⟩,⟨(R u124 Z1455 124),(R (R Z5132 u27 27) u91 91),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2269,Z6022,Z2269,Z2269⟩,⟨Z3323,Z6674,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R (R Z7303 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4737 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z5333,Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z6224,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3854,(R (R (R Z7475 u16 16) u80 80) u116 116),(R u100 Z185 100)⟩,⟨Z1029,(R Z4888 u8 8),Z1029,Z1029⟩,⟨Z1966,(R (R Z5523 u27 27) u91 91),Z1966,Z1966⟩,⟨(R u120 Z2772 120),Z6374,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4080,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5011,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2171,Z5742,Z2171,Z2171⟩,⟨Z3037,Z6544,Z3037,Z3037⟩⟩,⟨⟨(R Z561 u91 91),Z4369,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1490 93),Z5193,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6058,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R (R (R Z6787 u16 16) u80 80) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R (R Z7404 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z925,(R Z4767 u8 8),Z925,Z925⟩,⟨(R u39 Z1783 39),Z5383,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2553 113),Z6268,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3882,(R Z7501 u88 88),Z267⟩,⟨Z1098,Z4924,Z1098,Z1098⟩,⟨(R u39 Z1987 39),Z5571,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2828,Z6422,Z2828,Z2828⟩⟩,⟨⟨Z460,(R (R Z4144 u27 27) u91 91),Z460,Z460⟩,⟨Z1328,Z5066,Z1328,Z1328⟩,⟨Z2192,Z5942,Z2192,Z2192⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z6580 u116 116),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4433,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1506 29),Z5221,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R Z6100 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3463,(R Z6863 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u1 Z103 1)⟩,⟨Z969,(R Z4792 u8 8),Z969,Z969⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z5431 u27 27) u91 91),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u49 Z2590 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,(R Z3996 u8 8),Z7562,Z291⟩,⟨(R Z1142 u88 88),Z4952,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z5619,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u49 Z2907 49),(R Z6458 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z495,Z4219,Z495,Z495⟩,⟨Z1355,(R (R Z5103 u27 27) u91 91),Z1355,Z1355⟩,⟨Z2231,Z5986,Z2231,Z2231⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6630 u116 116),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4493 u27 27) u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5247 u27 27) u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6138,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3540,(R (R Z7053 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R (R Z7200 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4604,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5306,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2502 49),Z6194,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z173,Z3813,(R (R (R Z7460 u16 16) u64 64) u80 80),Z173⟩,⟨Z1001,(R Z4837 u8 8),Z1001,Z1001⟩,⟨Z1940,Z5480,Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z347,Z4053,(R (R Z7675 u88 88) u116 116),Z347⟩,⟨Z1194,Z4986,Z1194,Z1194⟩,⟨Z2144,(R (R Z5692 u27 27) u91 91),Z2144,Z2144⟩,⟨Z2992,Z6508,Z2992,Z2992⟩⟩,⟨⟨Z519,Z4311,Z519,Z519⟩,⟨(R Z1460 u91 91),Z5141,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u124 Z2274 124),Z6032,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3327,Z6692,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R Z7308 u88 88),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4742 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1736 u36 36),(R (R Z5340 u27 27) u91 91),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2521 113),Z6238,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R (R Z7481 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4907,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1970,(R (R Z5531 u27 27) u91 91),Z1970,Z1970⟩,⟨(R Z2785 u126 126),Z6386,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4099,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5036,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,Z5802,Z2178,Z2178⟩,⟨(R u124 Z3081 124),Z6552,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z565,Z4377,Z565,Z565⟩,⟨(R u93 Z1494 93),Z5199,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6070,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,(R Z6794 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z929,(R Z4771 u8 8),Z929,Z929⟩,⟨(R u100 Z1800 100),Z5397,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2557 113),Z6280,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3886,(R (R Z7506 u88 88) u116 116),Z276⟩,⟨Z1107,Z4930,Z1107,Z1107⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z5587 u27 27) u91 91),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 Z2869 120),Z6430,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z471,Z4168,Z471,Z471⟩,⟨Z1341,Z5073,Z1341,Z1341⟩,⟨Z2199,Z5960,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6588,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z599,Z4452,Z599,Z599⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5226,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2364 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3488,(R (R Z6935 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z117 65)⟩,⟨(R Z984 u91 91),(R Z4800 u8 8),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5437,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u113 Z2614 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z295,(R (R (R Z4002 u8 8) u27 27) u91 91),(R (R Z7577 u64 64) u88 88),Z295⟩,⟨Z1146,Z4957,Z1146,Z1146⟩,⟨Z2083,Z5633,Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z6466 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,Z4231,Z499,Z499⟩,⟨Z1359,Z5109,Z1359,Z1359⟩,⟨Z2236,Z5994,Z2236,Z2236⟩,⟨Z3260,Z6640,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4512 u27 27) u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),(R (R Z5253 u27 27) u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2472,(R Z6148 u116 116),Z2472,Z2472⟩,⟨Z3546,(R (R Z7078 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7291 u64 64),(R u65 Z23 65)⟩,⟨Z767,Z4671,Z767,Z767⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5316,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6202,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3830,(R (R Z7464 u16 16) u80 80),(R u100 Z177 100)⟩,⟨Z1005,(R (R (R Z4843 u8 8) u27 27) u91 91),Z1005,Z1005⟩,⟨(R Z1948 u46 46),Z5494,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2743 62),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z351 u103 103),Z4065,Z7750,(R Z351 u103 103)⟩,⟨(R Z1198 u88 88),(R (R Z4995 u27 27) u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,Z5718,Z2151,Z2151⟩,⟨Z3016,Z6520,Z3016,Z3016⟩⟩,⟨⟨Z542,Z4319,Z542,Z542⟩,⟨(R u29 Z1475 29),Z5160,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u100 Z2279 100),Z6040,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3335,(R (R Z6749 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R (R Z7342 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z906,(R Z4752 u8 8),Z906,Z906⟩,⟨(R u100 Z1751 100),Z5347,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2525 49),(R Z6248 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R (R Z7486 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),Z4912,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,Z5537,Z1974,Z1974⟩,⟨(R u39 Z2804 39),(R Z6404 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u1 Z421 1),Z4120,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1307,Z5050,Z1307,Z1307⟩,⟨Z2183,Z5846,Z2183,Z2183⟩,⟨(R u124 Z3088 124),Z6560,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z573,Z4388,Z573,Z573⟩,⟨(R u93 Z1498 93),Z5208,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R Z6080 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,Z6811,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3730,(R (R Z7416 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z933,(R Z4777 u8 8),Z933,Z933⟩,⟨(R u100 Z1848 100),Z5411,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2576 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z283,(R Z3983 u8 8),(R (R Z7511 u64 64) u88 88),Z283⟩,⟨Z1116,Z4938,Z1116,Z1116⟩,⟨Z2030,(R (R Z5593 u27 27) u91 91),Z2030,Z2030⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6438,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z477,Z4195,Z477,Z477⟩,⟨Z1345,Z5087,Z1345,Z1345⟩,⟨(R Z2210 u47 47),(R (R Z5969 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6604,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z611,(R (R Z4472 u27 27) u91 91),Z611,Z611⟩,⟨(R u93 Z1531 93),Z5234,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6120,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3496,(R (R Z6941 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z989,(R Z4806 u8 8),Z989,Z989⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5445 u27 27) u91 91),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2626 u116 116),(R (R Z6321 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z299,(R Z4008 u8 8),(R Z7612 u116 116),Z299⟩,⟨Z1151,(R (R Z4967 u27 27) u91 91),Z1151,Z1151⟩,⟨Z2107,Z5646,Z2107,Z2107⟩,⟨(R u62 Z2952 62),(R Z6474 u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z503,Z4258,Z503,Z503⟩,⟨Z1427,Z5118,Z1427,Z1427⟩,⟨Z2240,(R Z6006 u116 116),Z2240,Z2240⟩,⟨(R u124 Z3297 124),(R Z6654 u116 116),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z671,Z4528,Z671,Z671⟩,⟨(R u93 Z1595 93),Z5262,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2483 u80 80),Z6156,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3555,(R Z7157 u64 64),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u1 Z6 1)⟩,⟨(R Z718 u80 80),Z4551,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5280,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3795,(R (R Z7450 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z994,(R Z4817 u8 8),Z994,Z994⟩,⟨Z1924,Z5457,Z1924,Z1924⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z6328 u16 16) u80 80) u116 116),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z328,(R Z4024 u8 8),(R Z7639 u88 88),Z328⟩,⟨Z1167,Z4974,Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R (R Z5662 u27 27) u91 91),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u60 60),(R Z6488 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z508,Z4280,Z508,Z508⟩,⟨(R u124 Z1452 124),(R (R Z5127 u27 27) u91 91),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2249,Z6016,Z2249,Z2249⟩,⟨Z3318,(R Z6666 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R (R Z7299 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z776,(R Z4734 u8 8),Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5327,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z6216,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3848,(R (R Z7471 u16 16) u80 80),(R u100 Z182 100)⟩,⟨Z1017,(R Z4858 u8 8),Z1017,Z1017⟩,⟨Z1961,Z5512,Z1961,Z1961⟩,⟨(R u120 Z2763 120),Z6362,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z392,(R (R Z4076 u27 27) u91 91),(R Z7802 u64 64),Z392⟩,⟨Z1212,Z5005,Z1212,Z1212⟩,⟨(R Z2161 u46 46),Z5733,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3030 124),Z6538,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z556,Z4336,Z556,Z556⟩,⟨(R u93 Z1487 93),Z5178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2287 124),Z6052,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3353,(R (R Z6782 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R (R Z7400 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z922,(R Z4757 u8 8),Z922,Z922⟩,⟨Z1763,(R (R Z5358 u27 27) u91 91),Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z6260,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,Z3879,Z7494,Z256⟩,⟨Z1091,Z4921,Z1091,Z1091⟩,⟨(R u39 Z1981 39),Z5558,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2818 120),Z6416,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,(R (R Z5061 u27 27) u91 91),Z1321,Z1321⟩,⟨Z2188,Z5902,Z2188,Z2188⟩,⟨(R u124 (R Z3099 u116 116) 124),Z6572,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z581,Z4425,Z581,Z581⟩,⟨(R u29 Z1503 29),Z5215,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),Z6090,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,(R Z6826 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z100 1)⟩,⟨Z959,(R (R (R Z4787 u8 8) u27 27) u91 91),Z959,Z959⟩,⟨(R u100 Z1857 100),Z5425,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2587 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z288,(R Z3990 u8 8),(R Z7546 u116 116),Z288⟩,⟨Z1139,Z4946,Z1139,Z1139⟩,⟨(R u100 Z2069 100),Z5603,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u49 Z2895 49),(R Z6452 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z489,(R (R Z4208 u27 27) u91 91),Z489,Z489⟩,⟨Z1351,Z5095,Z1351,Z1351⟩,⟨Z2225,Z5980,Z2225,Z2225⟩,⟨Z3229,Z6620,Z3229,Z3229⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4488 u27 27) u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1555 29),Z5241,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6132,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3525,Z7009,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R (R Z7195 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z722,Z4597,Z722,Z722⟩,⟨(R (R Z1653 u80 80) u88 88),Z5297,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2497 49),(R Z6186 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3806,(R (R Z7454 u16 16) u80 80),(R (R Z166 u8 8) u36 36)⟩,⟨Z998,(R Z4827 u8 8),Z998,Z998⟩,⟨Z1934,Z5474,Z1934,Z1934⟩,⟨(R u113 Z2708 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z334,(R Z4047 u8 8),(R Z7662 u88 88),Z334⟩,⟨Z1190,Z4982,Z1190,Z1190⟩,⟨Z2138,(R (R Z5679 u27 27) u91 91),Z2138,Z2138⟩,⟨(R u124 Z2986 124),Z6500,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z512,Z4291,Z512,Z512⟩,⟨(R u124 Z1457 124),(R (R Z5133 u27 27) u91 91),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u100 Z2270 100),Z6024,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3324,Z6676,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R (R Z7304 u16 16) u80 80),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4738 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,Z5334,Z1730,Z1730⟩,⟨(R u113 Z2517 113),(R Z6232 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3855,(R (R (R Z7476 u16 16) u80 80) u116 116),(R u100 Z186 100)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4904,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1967,(R (R Z5525 u27 27) u91 91),Z1967,Z1967⟩,⟨(R u120 Z2773 120),(R Z6378 u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4088,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5022,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2175,Z5746,Z2175,Z2175⟩,⟨Z3042,(R Z6546 u116 116),Z3042,Z3042⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4373 u27 27) u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1491 93),Z5194,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6060,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3378,(R (R Z6790 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R (R (R Z7405 u16 16) u80 80) u116 116),(R u65 Z67 65)⟩,⟨Z926,(R Z4768 u8 8),Z926,Z926⟩,⟨(R u39 Z1784 39),Z5384,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2554 113),(R Z6270 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3883,(R Z7502 u88 88),(R Z268 u8 8)⟩,⟨Z1099,(R (R Z4925 u27 27) u91 91),Z1099,Z1099⟩,⟨(R u39 Z1989 39),Z5572,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2831,Z6424,Z2831,Z2831⟩⟩,⟨⟨Z465,Z4148,Z465,Z465⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨Z2193,Z5946,Z2193,Z2193⟩,⟨(R u124 (R Z3103 u116 116) 124),Z6582,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z593,Z4445,Z593,Z593⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5222,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2359 109),Z6106,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3464,(R (R Z6873 u64 64) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨Z972,(R Z4793 u8 8),Z972,Z972⟩,⟨(R u100 Z1866 100),Z5432,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2591 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,(R Z3997 u8 8),(R Z7567 u88 88),Z292⟩,⟨(R Z1143 u88 88),Z4953,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u100 Z2074 100),Z5620,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u113 Z2921 113),(R Z6460 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,Z4220,Z496,Z496⟩,⟨Z1356,Z5104,Z1356,Z1356⟩,⟨Z2232,Z5988,Z2232,Z2232⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6632 u116 116),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4495 u27 27) u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),(R (R Z5249 u27 27) u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2466,Z6142,Z2466,Z2466⟩,⟨Z3542,(R (R Z7068 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4619,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5313,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2504 49),Z6196,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3816,(R (R Z7461 u16 16) u80 80),(R u100 Z174 100)⟩,⟨Z1002,(R (R (R Z4838 u8 8) u27 27) u91 91),Z1002,Z1002⟩,⟨Z1943,Z5488,Z1943,Z1943⟩,⟨Z2731,(R (R Z6342 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z348 u103 103),Z4055,(R (R (R Z7677 u64 64) u88 88) u116 116),(R Z348 u103 103)⟩,⟨(R Z1195 u88 88),Z4990,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2145,(R (R Z5693 u27 27) u91 91),Z2145,Z2145⟩,⟨(R Z2997 u126 126),(R Z6512 u116 116),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z525,Z4313,Z525,Z525⟩,⟨(R u29 Z1468 29),Z5142,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6034,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3328,Z6694,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R Z7331 u64 64),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4744 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z5343,Z1737,Z1737⟩,⟨Z2522,Z6242,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z201 1),Z3866,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z201 1)⟩,⟨Z1042,Z4908,Z1042,Z1042⟩,⟨Z1971,Z5533,Z1971,Z1971⟩,⟨Z2787,Z6390,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z4104,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1287 93),Z5037,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,Z5810,Z2179,Z2179⟩,⟨(R u124 Z3082 124),Z6554,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z567,Z4379,Z567,Z567⟩,⟨(R u93 Z1495 93),Z5202,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6074,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3430,Z6799,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z930,(R (R (R Z4772 u8 8) u27 27) u91 91),Z930,Z930⟩,⟨(R Z1817 u103 103),Z5398,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6282,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,(R Z3975 u8 8),(R Z7508 u88 88),Z277⟩,⟨Z1108,Z4931,Z1108,Z1108⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z5589 u27 27) u91 91),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 Z2874 120),Z6432,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z472,Z4172,Z472,Z472⟩,⟨Z1342,Z5074,Z1342,Z1342⟩,⟨Z2203,Z5962,Z2203,Z2203⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6590,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,Z4467,Z605,Z605⟩,⟨(R u93 Z1527 93),Z5228,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2381 u126 126),(R (R Z6112 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3489,(R (R Z6938 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R (R Z7437 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z985,(R (R (R Z4801 u8 8) u27 27) u91 91),Z985,Z985⟩,⟨(R (R u100 Z1870 100) u116 116),Z5438,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u113 Z2615 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z296,(R (R (R Z4003 u8 8) u27 27) u91 91),(R Z7582 u116 116),Z296⟩,⟨(R Z1147 u88 88),Z4959,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),Z5637,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z6468 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,Z4251,Z500,Z500⟩,⟨Z1413,Z5114,Z1413,Z1413⟩,⟨Z2237,Z5996,Z2237,Z2237⟩,⟨Z3261,Z6644,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4519,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5257 u27 27) u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2473,Z6150,Z2473,Z2473⟩,⟨Z3547,(R (R Z7080 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7293 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z4672,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5318,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6204,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3842,(R (R Z7466 u16 16) u80 80),Z178⟩,⟨Z1006,(R (R (R Z4844 u8 8) u27 27) u91 91),Z1006,Z1006⟩,⟨(R Z1949 u46 46),Z5498,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2751 62),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z352 u103 103),Z4068,(R Z7753 u64 64),(R Z352 u103 103)⟩,⟨(R Z1199 u88 88),(R (R Z4996 u27 27) u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,Z5719,Z2152,Z2152⟩,⟨(R Z3020 u60 60),Z6524,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z543,(R (R Z4324 u27 27) u91 91),Z543,Z543⟩,⟨(R (R u29 Z1483 29) u61 61),Z5164,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R Z6042 u16 16) u80 80),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3337,(R (R Z6764 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R Z7382 u64 64),(R u1 Z43 1)⟩,⟨Z907,(R Z4753 u8 8),Z907,Z907⟩,⟨(R u100 Z1752 100),Z5351,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2526 49),Z6252,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z4914,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z5541,Z1975,Z1975⟩,⟨Z2805,Z6408,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,Z5057,Z1309,Z1309⟩,⟨Z2184,Z5856,Z2184,Z2184⟩,⟨(R u124 Z3090 124),Z6562,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z574,Z4395,Z574,Z574⟩,⟨(R u93 Z1499 93),Z5209,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,(R Z6812 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3732,(R (R (R Z7417 u16 16) u80 80) u116 116),(R u1 Z90 1)⟩,⟨Z934,(R Z4783 u8 8),Z934,Z934⟩,⟨(R u100 Z1849 100),(R (R Z5419 u27 27) u91 91),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2577 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z284,(R Z3984 u8 8),(R Z7516 u116 116),Z284⟩,⟨Z1119,Z4939,Z1119,Z1119⟩,⟨(R u39 Z2032 39),(R (R Z5597 u27 27) u91 91),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z6440,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z478,Z4196,Z478,Z478⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨(R Z2211 u47 47),(R (R Z5970 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z6606 u116 116),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4477 u27 27) u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5235 u27 27) u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R Z6122 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,(R (R Z6942 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R (R Z7445 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z990,(R Z4812 u8 8),Z990,Z990⟩,⟨(R u109 Z1905 109),(R (R Z5447 u27 27) u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z6322 u16 16) u80 80),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z300,(R Z4013 u8 8),(R (R Z7622 u64 64) u116 116),Z300⟩,⟨Z1152,Z4968,Z1152,Z1152⟩,⟨(R u109 Z2110 109),(R (R Z5654 u27 27) u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2953 62),(R Z6476 u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z504,Z4260,Z504,Z504⟩,⟨Z1430,Z5120,Z1430,Z1430⟩,⟨Z2241,(R Z6008 u116 116),Z2241,Z2241⟩,⟨(R u120 Z3299 120),(R Z6656 u116 116),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4529,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1604 u91 91),Z5263,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2484 u80 80),Z6164,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3559,(R (R Z7173 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R (R Z7191 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z719 u80 80),Z4552,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5284,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2493 49),Z6178,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3797,(R (R Z7451 u16 16) u80 80),(R (R Z163 u8 8) u36 36)⟩,⟨Z995,(R Z4819 u8 8),Z995,Z995⟩,⟨Z1925,Z5458,Z1925,Z1925⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R Z6330 u16 16) u80 80),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z329,(R Z4027 u8 8),(R Z7652 u88 88),Z329⟩,⟨Z1172,Z4978,Z1172,Z1172⟩,⟨(R u109 Z2128 109),(R (R Z5673 u27 27) u91 91),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2975 124),Z6494,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z509,Z4285,Z509,Z509⟩,⟨Z1453,(R (R Z5129 u27 27) u91 91),Z1453,Z1453⟩,⟨Z2255,Z6018,Z2255,Z2255⟩,⟨Z3319,(R Z6668 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R (R Z7300 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4735 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5328 u27 27) u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z6218,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3850,(R (R Z7472 u16 16) u80 80),(R u100 Z183 100)⟩,⟨Z1018,(R Z4869 u8 8),Z1018,Z1018⟩,⟨Z1962,Z5516,Z1962,Z1962⟩,⟨(R u120 Z2764 120),Z6366,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4077,(R (R Z7807 u64 64) u116 116),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1223 u56 56),Z5006,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2166,Z5737,Z2166,Z2166⟩,⟨(R u124 Z3031 124),Z6540,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4347,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1488 93),Z5182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R Z6054 u88 88),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨Z3357,(R (R Z6783 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3704,(R (R Z7402 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z923,(R Z4759 u8 8),Z923,Z923⟩,⟨Z1765,Z5366,Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6262,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z264,Z3880,(R Z7495 u116 116),Z264⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨(R u39 Z1983 39),Z5566,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2820 120),Z6418,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,⟨Z1323,Z5062,Z1323,Z1323⟩,⟨Z2189,Z5910,Z2189,Z2189⟩,⟨(R u124 (R Z3100 u116 116) 124),Z6574,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z585,Z4427,Z585,Z585⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5216,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,(R (R Z6828 u64 64) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u1 Z101 1)⟩,⟨(R Z960 u27 27),(R Z4788 u8 8),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u100 Z1859 100),Z5426,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2588 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,(R Z3991 u8 8),(R Z7553 u116 116),Z289⟩,⟨Z1140,Z4947,Z1140,Z1140⟩,⟨(R u120 Z2070 120),Z5607,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2901 49),(R Z6454 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z491,Z4211,Z491,Z491⟩,⟨Z1353,Z5096,Z1353,Z1353⟩,⟨Z2229,(R Z5982 u88 88),Z2229,Z2229⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6624,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4491 u27 27) u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1556 29),Z5242,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6134,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3528,Z7011,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R (R (R Z7196 u16 16) u80 80) u116 116),(R u1 Z16 1)⟩,⟨Z724,Z4599,Z724,Z724⟩,⟨(R Z1654 u88 88),Z5298,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2499 49),(R Z6188 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3810,(R (R Z7457 u16 16) u80 80),(R (R Z167 u8 8) u36 36)⟩,⟨Z999,(R Z4829 u8 8),Z999,Z999⟩,⟨Z1936,Z5475,Z1936,Z1936⟩,⟨(R u113 Z2713 113),(R (R Z6337 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,(R Z4048 u8 8),(R (R Z7666 u64 64) u88 88),Z340⟩,⟨Z1191,Z4984,Z1191,Z1191⟩,⟨Z2139,(R (R Z5687 u27 27) u91 91),Z2139,Z2139⟩,⟨(R u124 Z2987 124),Z6502,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z513,Z4293,Z513,Z513⟩,⟨(R u124 Z1458 124),(R (R Z5137 u27 27) u91 91),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2271 124),(R Z6028 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3325,Z6680,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R (R Z7305 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4739 u8 8) u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1733 u36 36),Z5335,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2518 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3856,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u100 Z187 100)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4905,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1968,(R (R Z5526 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u120 Z2776 120),Z6382,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4095,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1254,Z5023,Z1254,Z1254⟩,⟨Z2176,Z5797,Z2176,Z2176⟩,⟨(R Z3051 u91 91),(R Z6548 u116 116),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4375 u27 27) u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1492 93),Z5195,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6062,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3417,(R (R Z6791 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R (R Z7408 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z927,(R Z4769 u8 8),Z927,Z927⟩,⟨(R Z1789 u36 36),Z5385,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2555 113),(R Z6272 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3884,(R Z7503 u88 88),(R Z270 u8 8)⟩,⟨Z1105,Z4926,Z1105,Z1105⟩,⟨(R u39 Z1993 39),Z5576,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2839 u103 103),(R Z6426 u116 116),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z466,Z4156,Z466,Z466⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨Z2197,Z5954,Z2197,Z2197⟩,⟨(R u124 (R Z3104 u116 116) 124),Z6584,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z594,Z4447,Z594,Z594⟩,⟨(R u29 Z1508 29),(R (R Z5223 u27 27) u91 91),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6108,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,(R (R Z6902 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z981,(R Z4798 u8 8),Z981,Z981⟩,⟨(R (R u100 Z1867 100) u116 116),Z5434,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u113 Z2612 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,(R Z3999 u8 8),(R (R Z7572 u88 88) u116 116),Z293⟩,⟨(R Z1144 u88 88),(R (R Z4954 u27 27) u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z5624,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u113 Z2927 113),(R Z6462 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4227,Z497,Z497⟩,⟨Z1357,Z5106,Z1357,Z1357⟩,⟨Z2233,Z5990,Z2233,Z2233⟩,⟨Z3258,Z6636,Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4496 u27 27) u91 91),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1569 29),(R (R Z5251 u27 27) u91 91),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2467,Z6144,Z2467,Z2467⟩,⟨Z3543,(R (R Z7073 u16 16) u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7203 u88 88),(R u65 Z21 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4651,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5314,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6198,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,Z3817,(R (R (R Z7462 u16 16) u80 80) u116 116),Z175⟩,⟨Z1003,(R (R (R Z4840 u8 8) u27 27) u91 91),Z1003,Z1003⟩,⟨(R Z1945 u46 46),Z5489,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2734,(R (R Z6344 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u103 103),Z4060,Z7734,(R Z349 u103 103)⟩,⟨(R Z1196 u88 88),(R (R Z4991 u27 27) u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2146,(R (R Z5697 u27 27) u91 91),Z2146,Z2146⟩,⟨Z2999,Z6516,Z2999,Z2999⟩⟩,⟨⟨(R Z536 u27 27),Z4314,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1471 29),Z5147,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u100 Z2277 100),Z6036,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3331,Z6696,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R Z7334 u88 88),(R u1 Z40 1)⟩,⟨Z883,(R Z4750 u8 8),Z883,Z883⟩,⟨(R u100 Z1749 100),Z5345,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2523 49),Z6244,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z7484 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z4909 u27 27) u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,Z5535,Z1972,Z1972⟩,⟨(R u39 Z2801 39),Z6394,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u1 Z415 1),Z4117,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1299 93),Z5041,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2180,Z5838,Z2180,Z2180⟩,⟨(R u124 Z3084 124),Z6556,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z568,Z4380,Z568,Z568⟩,⟨(R u93 Z1496 93),Z5203,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6076,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,(R Z6805 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3727,(R (R Z7412 u16 16) u80 80),Z87⟩,⟨Z931,(R Z4773 u8 8),Z931,Z931⟩,⟨(R u100 Z1845 100),Z5402,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2574 u116 116),Z6284,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z281,(R Z3976 u8 8),(R Z7509 u88 88),Z281⟩,⟨Z1111,Z4936,Z1111,Z1111⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z5591 u27 27) u91 91),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2880 120),Z6434,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z475,Z4188,Z475,Z475⟩,⟨Z1343,(R (R Z5076 u27 27) u91 91),Z1343,Z1343⟩,⟨Z2205,Z5964,Z2205,Z2205⟩,⟨(R u62 Z3176 62),Z6592,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z606,Z4468,Z606,Z606⟩,⟨(R u93 Z1528 93),Z5229,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6114,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3491,(R (R Z6939 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R (R (R Z7438 u16 16) u80 80) u116 116),(R u65 Z125 65)⟩,⟨(R Z986 u91 91),(R Z4802 u8 8),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5442,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z297,(R (R (R Z4004 u8 8) u27 27) u91 91),(R Z7604 u64 64),Z297⟩,⟨Z1148,Z4960,Z1148,Z1148⟩,⟨(R u45 Z2095 45),Z5638,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2942,(R (R Z6470 u88 88) u116 116),Z2942,Z2942⟩⟩,⟨⟨Z501,Z4254,Z501,Z501⟩,⟨Z1424,(R (R Z5115 u27 27) u91 91),Z1424,Z1424⟩,⟨Z2238,Z6000,Z2238,Z2238⟩,⟨Z3263,Z6648,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4520,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z5259,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2475,Z6152,Z2475,Z2475⟩,⟨Z3550,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z4676,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5321,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6208,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3843,(R (R (R Z7467 u16 16) u64 64) u80 80),Z179⟩,⟨Z1007,(R (R (R Z4848 u8 8) u27 27) u91 91),Z1007,Z1007⟩,⟨Z1956,Z5502,Z1956,Z1956⟩,⟨(R u62 Z2752 62),Z6350,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z380,Z4069,(R Z7775 u64 64),Z380⟩,⟨Z1202,(R (R Z4997 u27 27) u91 91),Z1202,Z1202⟩,⟨Z2156,Z5720,Z2156,Z2156⟩,⟨(R (R Z3023 u27 27) u60 60),Z6528,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z545,Z4327,Z545,Z545⟩,⟨(R u93 Z1484 93),Z5172,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u100 Z2283 100),Z6046,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3339,(R (R Z6779 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R (R Z7387 u64 64) u116 116),(R u1 Z44 1)⟩,⟨Z908,(R Z4754 u8 8),Z908,Z908⟩,⟨(R u100 Z1753 100),(R (R Z5352 u27 27) u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2527 49),Z6254,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3876,(R Z7489 u88 88),Z244⟩,⟨(R u93 Z1077 93),Z4915,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,Z5552,Z1976,Z1976⟩,⟨(R u39 Z2807 39),Z6410,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4126,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1310,Z5058,Z1310,Z1310⟩,⟨Z2185,Z5874,Z2185,Z2185⟩,⟨(R u124 Z3091 124),Z6564,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z575,Z4399,Z575,Z575⟩,⟨Z1500,(R (R Z5210 u27 27) u91 91),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3454,(R Z6817 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R Z7421 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z936,(R Z4784 u8 8),Z936,Z936⟩,⟨(R u100 Z1851 100),Z5420,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2578 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z285,(R Z3986 u8 8),Z7518,Z285⟩,⟨Z1120,(R (R Z4940 u27 27) u91 91),Z1120,Z1120⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z5599,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6442,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z483,Z4199,Z483,Z483⟩,⟨Z1348,(R (R Z5090 u27 27) u91 91),Z1348,Z1348⟩,⟨(R Z2212 u47 47),(R (R Z5972 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z6608 u116 116),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4479 u27 27) u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),Z5236,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2424 109),(R Z6124 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3500,(R (R Z6944 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R (R Z7446 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z991,(R Z4813 u8 8),Z991,Z991⟩,⟨(R u109 Z1906 109),(R (R Z5448 u27 27) u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6324 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4015 u8 8),(R Z7634 u88 88),(R u39 Z315 39)⟩,⟨Z1154,Z4970,Z1154,Z1154⟩,⟨(R u109 Z2115 109),(R (R Z5656 u27 27) u91 91),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2963 62),(R Z6478 u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z505,(R (R Z4266 u27 27) u91 91),Z505,Z505⟩,⟨(R (R Z1437 u27 27) u60 60),Z5121,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6658 u116 116),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4531,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1606,Z5267,Z1606,Z1606⟩,⟨(R Z2485 u80 80),Z6170,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3566,Z7175,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R (R Z7192 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z720 u80 80),Z4595,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5292,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z6182,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3799,(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z164 u8 8) u36 36)⟩,⟨Z996,(R Z4825 u8 8),Z996,Z996⟩,⟨Z1927,Z5459,Z1927,Z1927⟩,⟨(R u49 Z2682 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,(R Z4028 u8 8),(R (R Z7659 u64 64) u88 88),Z331⟩,⟨Z1186,(R (R Z4979 u27 27) u91 91),Z1186,Z1186⟩,⟨Z2133,(R (R Z5674 u27 27) u91 91),Z2133,Z2133⟩,⟨(R u124 Z2976 124),Z6496,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z510,Z4287,Z510,Z510⟩,⟨(R u124 Z1454 124),(R (R Z5131 u27 27) u91 91),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6020,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3320,(R (R Z6672 u64 64) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R (R (R Z7301 u16 16) u80 80) u116 116),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4736 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5331,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z6220,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z184,Z3852,(R (R (R Z7473 u16 16) u64 64) u80 80),Z184⟩,⟨Z1023,(R Z4875 u8 8),Z1023,Z1023⟩,⟨Z1963,(R (R Z5521 u27 27) u91 91),Z1963,Z1963⟩,⟨Z2770,Z6368,Z2770,Z2770⟩⟩,⟨⟨(R Z401 u80 80),Z4079,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5007,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2170,Z5738,Z2170,Z2170⟩,⟨(R u124 Z3033 124),Z6542,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z560,Z4367,Z560,Z560⟩,⟨(R u93 Z1489 93),Z5186,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R Z6056 u88 88),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3359,(R (R Z6786 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R (R Z7403 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z924,(R Z4761 u8 8),Z924,Z924⟩,⟨(R u39 Z1782 39),Z5368,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2532 49),Z6264,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z265,Z3881,Z7497,Z265⟩,⟨Z1096,Z4923,Z1096,Z1096⟩,⟨(R u39 Z1984 39),Z5567,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2822 120),Z6420,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z459,(R (R Z4143 u27 27) u91 91),Z459,Z459⟩,⟨Z1327,Z5064,Z1327,Z1327⟩,⟨Z2191,Z5914,Z2191,Z2191⟩,⟨(R u124 Z3101 124),(R Z6578 u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4428,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1505 29),Z5217,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6094,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,(R Z6862 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u1 Z102 1)⟩,⟨Z968,(R Z4790 u8 8),Z968,Z968⟩,⟨(R u100 Z1862 100),Z5430,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2589 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,(R Z3992 u8 8),(R (R Z7556 u64 64) u116 116),Z290⟩,⟨Z1141,Z4951,Z1141,Z1141⟩,⟨(R u120 Z2072 120),Z5618,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u49 Z2902 49),(R Z6456 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z492,Z4212,Z492,Z492⟩,⟨Z1354,Z5101,Z1354,Z1354⟩,⟨Z2230,(R Z5984 u88 88),Z2230,Z2230⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6628 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4492 u27 27) u91 91),Z618,Z618⟩,⟨(R u29 Z1557 29),Z5246,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6136,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3531,(R Z7021 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R (R Z7199 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z741,Z4600,Z741,Z741⟩,⟨(R Z1655 u80 80),Z5302,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2500 49),Z6192,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z172,Z3811,(R (R Z7459 u16 16) u80 80),Z172⟩,⟨Z1000,(R Z4831 u8 8),Z1000,Z1000⟩,⟨Z1937,Z5476,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,Z4052,(R (R Z7672 u64 64) u88 88),Z343⟩,⟨Z1193,Z4985,Z1193,Z1193⟩,⟨Z2140,(R (R Z5688 u27 27) u91 91),Z2140,Z2140⟩,⟨(R u124 Z2988 124),Z6504,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z517,Z4309,Z517,Z517⟩,⟨(R u124 Z1459 124),Z5139,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2272,Z6030,Z2272,Z2272⟩,⟨Z3326,(R Z6688 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4740 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1735 u36 36),Z5339,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2519 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z188,Z3857,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z188⟩,⟨(R (R Z1040 u88 88) u116 116),Z4906,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1969,(R (R Z5527 u27 27) u91 91),Z1969,Z1969⟩,⟨Z2779,Z6384,Z2779,Z2779⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4096,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1278 u27 27),Z5028,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2177,Z5801,Z2177,Z2177⟩,⟨(R u124 Z3079 124),Z6550,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4376 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1493 93),(R (R Z5196 u27 27) u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6066,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3424,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R (R Z7409 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z928,(R Z4770 u8 8),Z928,Z928⟩,⟨(R u100 Z1799 100),Z5389,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2556 113),Z6276,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z275,Z3885,(R Z7505 u88 88),Z275⟩,⟨Z1106,Z4928,Z1106,Z1106⟩,⟨(R u39 Z1996 39),Z5580,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2868 120),(R Z6428 u116 116),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z470,Z4164,Z470,Z470⟩,⟨Z1336,Z5072,Z1336,Z1336⟩,⟨Z2198,Z5956,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6586,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z595,Z4449,Z595,Z595⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5224,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2362 109),(R (R Z6109 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z116 65)⟩,⟨(R Z983 u91 91),(R Z4799 u8 8),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5436,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u113 Z2613 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z294,(R Z4000 u8 8),(R Z7575 u88 88),Z294⟩,⟨(R Z1145 u88 88),Z4955,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2076 120),Z5632,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2928 113),(R Z6464 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z498,Z4228,Z498,Z498⟩,⟨Z1358,Z5108,Z1358,Z1358⟩,⟨Z2235,Z5992,Z2235,Z2235⟩,⟨Z3259,Z6638,Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4511 u27 27) u91 91),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1581 93),(R (R Z5252 u27 27) u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,(R Z6146 u116 116),Z2469,Z2469⟩,⟨Z3545,(R (R Z7074 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7265,(R u65 Z22 65)⟩,⟨(R Z750 u47 47),Z4656,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5315 u27 27) u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6200,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3823,(R (R Z7463 u16 16) u80 80),(R u100 Z176 100)⟩,⟨Z1004,(R (R (R Z4842 u8 8) u27 27) u91 91),Z1004,Z1004⟩,⟨(R Z1946 u46 46),Z5493,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 Z2742 62),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z350 u103 103),Z4064,(R Z7747 u64 64),(R Z350 u103 103)⟩,⟨(R Z1197 u88 88),(R (R Z4993 u27 27) u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,(R (R Z5701 u27 27) u91 91),Z2150,Z2150⟩,⟨Z3011,Z6518,Z3011,Z3011⟩⟩,⟨⟨Z539,Z4316,Z539,Z539⟩,⟨(R u29 Z1473 29),Z5159,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2278 124),Z6038,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3333,(R Z6700 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R Z7335 u88 88),(R u1 Z41 1)⟩,⟨Z894,(R Z4751 u8 8),Z894,Z894⟩,⟨(R u100 Z1750 100),Z5346,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2524 49),(R Z6246 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨Z1065,Z4910,Z1065,Z1065⟩,⟨Z1973,Z5536,Z1973,Z1973⟩,⟨Z2802,(R Z6402 u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u1 Z420 1),Z4119,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1304 u91 91),Z5046,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2182,Z5842,Z2182,Z2182⟩,⟨(R u124 Z3085 124),Z6558,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z569,Z4385,Z569,Z569⟩,⟨(R u93 Z1497 93),Z5207,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R Z6078 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,(R Z6806 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R (R Z7415 u16 16) u80 80),Z88⟩,⟨Z932,(R Z4775 u8 8),Z932,Z932⟩,⟨(R u100 Z1846 100),Z5403,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2575,Z6288,Z2575,Z2575⟩⟩,⟨⟨Z282,(R Z3980 u8 8),(R Z7510 u88 88),Z282⟩,⟨Z1114,Z4937,Z1114,Z1114⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z5592 u27 27) u91 91),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u120 (R Z2887 u116 116) 120),Z6436,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z476,Z4194,Z476,Z476⟩,⟨Z1344,Z5079,Z1344,Z1344⟩,⟨Z2209,Z5968,Z2209,Z2209⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z6600 u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z607,(R (R Z4469 u27 27) u91 91),Z607,Z607⟩,⟨(R u93 Z1529 93),Z5230,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z6118,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3495,(R (R (R Z6940 u16 16) u80 80) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R (R Z7442 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z988 u91 91),(R Z4804 u8 8),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5443 u27 27) u91 91),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2617 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z298,(R Z4005 u8 8),(R Z7611 u64 64),Z298⟩,⟨Z1149,Z4965,Z1149,Z1149⟩,⟨(R u45 Z2096 45),Z5642,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2946,(R (R Z6472 u88 88) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z502,Z4256,Z502,Z502⟩,⟨Z1425,Z5116,Z1425,Z1425⟩,⟨Z2239,Z6004,Z2239,Z2239⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6652 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z5261,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2478,Z6154,Z2478,Z2478⟩,⟨Z3551,(R Z7107 u88 88),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R (R Z7296 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4691,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5322,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6210 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3845,(R (R (R Z7468 u16 16) u80 80) u116 116),(R u100 Z180 100)⟩,⟨Z1008,(R Z4850 u8 8),Z1008,Z1008⟩,⟨Z1957,(R (R Z5509 u27 27) u91 91),Z1957,Z1957⟩,⟨(R u62 Z2754 62),(R Z6354 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z383,(R (R Z4073 u27 27) u91 91),(R Z7781 u64 64),Z383⟩,⟨Z1203,(R (R Z5001 u27 27) u91 91),Z1203,Z1203⟩,⟨(R Z2158 u46 46),Z5724,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3026 124),(R Z6532 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z547,Z4328,Z547,Z547⟩,⟨(R u93 Z1485 93),Z5173,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2284 124),Z6048,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3351,(R (R Z6780 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R (R Z7398 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z920,(R Z4755 u8 8),Z920,Z920⟩,⟨(R u100 Z1754 100),(R (R Z5354 u27 27) u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2528 49),Z6256,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3877,Z7490,Z247⟩,⟨(R u93 Z1082 93),Z4916,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1978 39),Z5553,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2815 120),Z6412,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4128,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1311,Z5059,Z1311,Z1311⟩,⟨Z2186,Z5886,Z2186,Z2186⟩,⟨(R u124 Z3094 124),(R Z6568 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z579,Z4400,Z579,Z579⟩,⟨(R u29 Z1501 29),Z5211,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,(R Z6821 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R Z957 u27 27),(R Z4785 u8 8),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u100 Z1853 100),Z5422,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2579 49),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z286,(R Z3988 u8 8),Z7527,Z286⟩,⟨Z1127,Z4943,Z1127,Z1127⟩,⟨(R u100 Z2067 100),Z5601,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),Z6444,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z486,Z4203,Z486,Z486⟩,⟨Z1349,Z5091,Z1349,Z1349⟩,⟨Z2223,Z5974,Z2223,Z2223⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6614,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4480 u27 27) u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1552 u126 126),Z5238,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2435,Z6128,Z2435,Z2435⟩,⟨Z3505,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R (R (R Z7447 u16 16) u80 80) u116 116),(R u65 Z130 65)⟩,⟨Z992,(R (R (R Z4814 u8 8) u27 27) u91 91),Z992,Z992⟩,⟨(R u109 Z1917 109),(R (R Z5449 u27 27) u91 91),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R (R Z6325 u16 16) u80 80) u116 116),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4016 u8 8),(R Z7635 u88 88),(R u39 Z318 39)⟩,⟨Z1155,Z4972,Z1155,Z1155⟩,⟨(R u109 Z2116 109),(R (R Z5657 u27 27) u91 91),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2964 62),(R Z6480 u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z506,(R (R Z4268 u27 27) u91 91),Z506,Z506⟩,⟨Z1450,Z5122,Z1450,Z1450⟩,⟨Z2243,Z6012,Z2243,Z2243⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z6660 u116 116),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4532,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1627 u16 16),Z5278,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2486 u80 80),Z6172,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3581,(R Z7176 u88 88),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41151 ok41151)
