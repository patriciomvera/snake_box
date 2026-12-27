import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s28894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783720896249823267) (lf 57349) (lf 57349)) (node (lf 846771849111306380) (lf 1134999473396121640) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 1144030862041055296) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 76971183046668) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7305658333200028598407) (lf 116553870237760) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691405351) (lf 94563235004460) (lf 3691405351) (lf 3691405351)) (node (lf 16980353229) (lf 138554572243040) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 972886381230080022) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 139654083887171) (lf 46732801187861) (lf 46732801187861)) (node (lf 2089151) (lf 900815589428756526) (lf 2089151) (lf 2089151)) (node (lf 6912794663) (lf 1130493676490096662) (lf 6912794663) (lf 6912794663)) (node (lf 3178833) (lf 1108015258624950320) (lf 3178833) (lf 3178833))) (node (node (lf 56628540203047) (lf 112155421147164) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502109321) (lf 1080981570393391156) (lf 119310502109321) (lf 119310502109321)) (node (lf 1144046262788374758) (lf 140754334302278) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3408255))) (node (node (node (lf 1204363) (lf 1144008871808360492) (lf 1204363) (lf 1204363)) (node (lf 34637770711055) (lf 963862685006020648) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311307415701) (lf 963880277192065096) (lf 119311307415701) (lf 119311307415701)) (node (lf 1024123) (lf 972859992413749262) (lf 1024123) (lf 1024123))) (node (node (lf 24740957888523) (lf 139646432993344) (lf 24740957888523) (lf 24740957888523)) (node (lf 532535) (lf 954857684640317484) (lf 532535) (lf 532535)) (node (lf 23623114832) (lf 138003205914632) (lf 23623114832) (lf 23623114832)) (node (lf 3178789) (lf 1153012775078117412) (lf 3178789) (lf 3178789))) (node (node (lf 188437) (lf 810742494416699420) (lf 188437) (lf 188437)) (node (lf 97926681079912863791333380) (lf 9298113871936450363438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 891802894427799588) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 140750642544708) (lf 3490139) (lf 3490139))) (node (node (lf 6715398561535624495238) (lf 138546787385372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 9298059833138968330294) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986896979) (lf 138005084799080) (lf 7986896979) (lf 7986896979)) (lf 98960543219740))) (node (node (node (lf 9463472261) (lf 918841538447507508) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 9372080988917983051816) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 1080981572004003916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513900345000124) (lf 882783599270068238) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1215997189164187654) (lf 131955087138892) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564843) (lf 1144046258291195948) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 138003205947404) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 9076689887159191650340) (lf 3457327) (lf 3457327))) (node (node (lf 319523) (lf 95663954444316) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1080963978207084596) (lf 1630279) (lf 1630279)) (node (lf 132507057873069) (lf 137999850209318) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211625) (lf 130856380121168) (lf 3211625) (lf 3211625))) (node (node (lf 7046766629) (lf 7379481348182792060968) (lf 7046766629) (lf 7046766629)) (node (lf 1062962225558880396) (lf 9371900852629469298742) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662517) (lf 972858892499451912) (lf 16443662517) (lf 16443662517)) (lf 13087014940))) (node (node (node (lf 2617368583) (lf 107214598045750) (lf 2617368583) (lf 2617368583)) (node (lf 3557072917) (lf 7896017206044386557996) (lf 3557072917) (lf 3557072917)) (node (lf 778323) (lf 138546787385422) (lf 778323) (lf 778323)) (node (lf 17249050865) (lf 81370840432660) (lf 17249050865) (lf 17249050865))) (node (node (lf 1204243) (lf 116561319559252) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 7896026214343152943150) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 1130534357884059662) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 91266444820518) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 100062001020956) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 7822338320538517733428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298226494919463764140) (lf 1130512371275055172) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3277173)) (node (node (lf 15772000427) (lf 9297969753449839362088) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 112155421147200) (lf 53331750412365) (lf 53331750412365)) (node (lf 65428660084791) (lf 891787498379329544) (lf 65428660084791) (lf 65428660084791)) (lf 900812295390167080)))) (node (node (node (node (lf 90119) (lf 918828887084204067) (lf 90119) (lf 90119)) (node (lf 8707709974640019669132) (lf 7896107275837910876200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135158341) (lf 1144031961552699456) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372058511608756486326) (lf 1153029266142167052) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9740205152082650513412) (lf 117653516083264) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7986405399) (lf 131952938582060) (lf 7986405399) (lf 7986405399)) (node (lf 6510338127) (lf 16844980251) (lf 6510338127) (lf 6510338127)) (node (lf 3244301) (lf 82470352060438) (lf 3244301) (lf 3244301))) (node (node (lf 116558232961156) (lf 774711497837576220) (lf 116558232961156) (lf 116558232961156)) (node (lf 581699) (lf 918829987938271278) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1130512368188047382) (lf 16577781959) (lf 16577781959)) (node (lf 3277139) (lf 8707755023276515573828) (lf 3277139) (lf 3277139))) (node (node (lf 88859811084653856798556166) (lf 1144026463994478620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118760746287240) (lf 1135006070466150452) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144046262788341934) (lf 138004682096720) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 954870335063883822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 1144006672785195048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117540287063797563540) (lf 1144024264971239496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089211) (lf 7305649321597894688782) (lf 2089211) (lf 2089211))) (node (node (lf 9887797112474035109892) (lf 954873085252239432) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 434217) (lf 1135001672419491884) (lf 434217) (lf 434217)) (node (lf 876647) (lf 1130537656016338952) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 118758262046756) (lf 3309861) (lf 3309861))) (node (node (lf 237595) (lf 94563234840604) (lf 237595) (lf 237595)) (node (lf 125907840344261) (lf 131953073061934) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023324234301610) (lf 138003206144036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408225) (lf 1098987168514834502) (lf 3408225) (lf 3408225))) (node (node (lf 1384489) (lf 1144052852273938460) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 918834385984782390) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 1130537662727225452) (lf 16443662515) (lf 16443662515)) (lf 107214597963804))) (node (node (node (lf 10000375941) (lf 963869282075574307) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381414440) (lf 783720898397323308) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 119311441649815) (lf 1135019264605683788) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902398014) (lf 1071975468100337678) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1171595) (lf 116561319460942) (lf 1171595) (lf 1171595)) (node (lf 2056363) (lf 7527082325669036064814) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 1130537656284774412) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 1062939679261327396) (lf 3162419) (lf 3162419))) (node (node (lf 1368227) (lf 819754091852234780) (lf 1368227) (lf 1368227)) (node (lf 56630151012359) (lf 918833285130879028) (lf 56630151012359) (lf 56630151012359)) (node (lf 139104396091621) (lf 1130538757541249062) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506539) (lf 130856380121192) (lf 3506539) (lf 3506539))) (node (node (lf 57727649128457) (lf 783718700582027304) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523139655) (lf 9371909859828724056118) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549845) (lf 747672308155727880) (lf 16980549845) (lf 16980549845)) (lf 138551552344092))) (node (node (node (lf 4765048839) (lf 131953609695286) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 9371756731943835041836) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 1144052852273938510) (lf 1810643) (lf 1810643)) (node (lf 3260675) (lf 140751985082388) (lf 3260675) (lf 3260675))) (node (node (lf 10134659219) (lf 1144030862041055299) (lf 10134659219) (lf 10134659219)) (node (lf 138551150149804) (lf 9371765740242601426990) (lf 138551150149804) (lf 138551150149804)) (node (lf 15369543845) (lf 1130493676355878932) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 140748629278758) (lf 3293509) (lf 3293509))) (node (node (lf 125906229502117) (lf 109955995140124) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 9298077846437966217268) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 1130533261996294212) (lf 69826438291535) (lf 69826438291535)) (lf 3277175)) (node (node (lf 1417261) (lf 7527091329569755938856) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076936) (lf 131955086164032) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13798732086116386390070) (lf 118756383260680) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 92364211552291)))) (node (node (node (node (lf 1106053) (lf 954870334929666092) (lf 1106053) (lf 1106053)) (node (lf 26941189349391) (lf 9371846801737359360040) (lf 26941189349391) (lf 26941189349391)) (node (lf 1531270608053633044) (lf 138554572243008) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248985305) (lf 76972793921548) (lf 17248985305) (lf 17248985305))) (node (node (lf 13490004101) (lf 6442999872) (lf 13490004101) (lf 13490004101)) (node (lf 855784546461073558) (lf 900814489917128748) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523604047) (lf 1130481580922486792) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 9076861016248450646038) (lf 3375385) (lf 3375385))) (node (node (lf 1237015) (lf 918826688060915740) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 954858784151945262) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760200) (lf 1130533258909286422) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3424597) (lf 118760409792580) (lf 3424597) (lf 3424597))) (node (node (lf 96218610196615) (lf 138546787237916) (lf 96218610196615) (lf 96218610196615)) (node (lf 5302214667) (lf 9372080995515052818484) (lf 5302214667) (lf 5302214667)) (node (lf 16175186156) (lf 16846094440) (lf 16175186156) (lf 16175186156)) (lf 92369915805724))) (node (node (node (lf 2483101701) (lf 1135014320159031342) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 1080981569588084776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834291348) (lf 112156629123148) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1711436586065756268) (lf 8707601871202370748430) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 13758472331) (lf 1135017070347386952) (lf 13758472331) (lf 13758472331)) (node (lf 1007677) (lf 9371900847131911159852) (lf 1007677) (lf 1007677)) (node (lf 1925349) (lf 1130484879725854732) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 882795692287361060) (lf 3227943) (lf 3227943))) (node (node (lf 1279055281468424212) (lf 1135001672419213340) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 125908377247941) (lf 9372080992216517935150) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792429645) (lf 1130537657895387172) (lf 68726792429645) (lf 68726792429645)) (node (lf 3514795) (lf 1062958370959196230) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128487) (lf 7527046293573482151976) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124496039062568972) (lf 963870381587415094) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 1130538762373087342) (lf 2007157) (lf 2007157)) (lf 109964249595932))) (node (node (node (lf 13221666949) (lf 107214464090164) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 1080959579623637036) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 9372081008709192351820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099734106334) (lf 738671708118220820) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1433743) (lf 6443089987) (lf 1433743) (lf 1433743)) (node (lf 4362575917) (lf 1080962878292787246) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 1130493675953225742) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 140748494864420) (lf 3391803) (lf 3391803))) (node (node (lf 29140078370853) (lf 963869282075574300) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 98962489475124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091565) (lf 16844980272) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342701) (lf 9076897092324469669996) (lf 3342701) (lf 3342701))) (node (node (lf 11342758052) (lf 6715425583125804515368) (lf 11342758052) (lf 11342758052)) (node (lf 52232238784527) (lf 1135039059707527222) (lf 52232238784527) (lf 52232238784527)) (node (lf 16443416757) (lf 118756382998536) (lf 16443416757) (lf 16443416757)) (lf 774711497837576227))) (node (node (node (lf 11208302727) (lf 109964249595968) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 7822239236948668891180) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 1135039061720793172) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 738672807629848598) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 16107462752) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 954858784151830574) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 1130512368053829652) (lf 7986815079) (lf 7986815079)) (node (lf 3227975) (lf 108857020432432) (lf 3227975) (lf 3227975))) (node (node (lf 8412526040113757855906) (lf 117653516058652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 98962489589812) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 140754334285892) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375485)) (node (node (lf 59926672416781) (lf 1080963977401778216) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 117653516173376) (lf 5704933395) (lf 5704933395)) (node (lf 16577880247) (lf 9076861008551869251592) (lf 16577880247) (lf 16577880247)) (lf 107213658783784)))) (node (node (node (node (lf 1597573) (lf 107213927219244) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 918826689403387944) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307530389) (lf 1080976074177347656) (lf 119311307530389) (lf 119311307530389)) (node (lf 16510779608) (lf 1153051256375050252) (lf 16510779608) (lf 16510779608))) (node (node (lf 9597722763) (lf 16107724864) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220062870) (lf 918828888426643500) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 193520556818512) (lf 137997836484616) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440925) (lf 747687703466000420) (lf 3440925) (lf 3440925))) (node (node (lf 12282159239) (lf 131952669949980) (lf 12282159239) (lf 12282159239)) (node (lf 46734412161093) (lf 1135002771931119662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353597059530792) (lf 140754333909014) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3359067) (lf 1107993268392165444) (lf 3359067) (lf 3359067))) (node (node (lf 127004935774343) (lf 131955757334556) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053954476615417994) (lf 131953609670710) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1990771) (lf 138005219836022) (lf 1990771) (lf 1990771)) (lf 95668450738204))) (node (node (node (lf 4630618117) (lf 98966985769012) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 1134999473396383784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65427317907527) (lf 7896161338824648720460) (lf 65427317907527) (lf 65427317907527)) (node (lf 141304224719085) (lf 1153011674090078222) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 112711552835717) (lf 963882483530252364) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548467) (lf 131952938844204) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 137998104920076) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 972886382169604132) (lf 3375405) (lf 3375405))) (node (node (lf 1826967) (lf 95661806960668) (lf 1826967) (lf 1826967)) (node (lf 7822338331541218279556) (lf 819754093462863924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429788191944845590572) (lf 1130511269750145062) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260771) (lf 140750776762438) (lf 3260771) (lf 3260771))) (node (node (lf 3288670245) (lf 9297933724652820332584) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 1144014369366589494) (lf 121509793800333) (lf 121509793800333)) (node (lf 13724936101522781798452) (lf 140754334695542) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 117653516083228))) (node (node (node (lf 1543577607) (lf 1144013269854748707) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 810742495222071340) (lf 16308953267) (lf 16308953267)) (node (lf 14564384981) (lf 131955757334606) (lf 14564384981) (lf 14564384981)) (node (lf 9408965512754617893054) (lf 882786897804951572) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1171597) (lf 139646433083459) (lf 1171597) (lf 1171597)) (node (lf 4094074909) (lf 7379517380278345973806) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 1130512367651176462) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 1107975676206317604) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414891845003001860) (lf 100059853537308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789314) (lf 900818887963639860) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127393965) (lf 138004682096688) (lf 139104127393965) (lf 139104127393965)) (lf 3309935)) (node (node (lf 11342741640) (lf 810740297138339880) (lf 11342741640) (lf 11342741640)) (node (lf 100948774286038799349235726) (lf 109956397858880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134705544077493) (lf 882780299124572168) (lf 134705544077493) (lf 134705544077493)) (lf 810740302842593320))) (node (node (node (lf 13355835527) (lf 5235015715) (lf 13355835527) (lf 13355835527)) (node (lf 1098977826827436180) (lf 9297978762848117375020) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 1135024762163822678) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 1946329093) (lf 138551552344160) (lf 1946329093) (lf 1946329093)) (node (lf 1564855) (lf 1135002771931004974) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 1130533258775068692) (lf 7449927751) (lf 7449927751)) (node (lf 3391821) (lf 129749620490288) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 139646432968732) (lf 1368103) (lf 1368103)) (node (lf 12101424440460528091144) (lf 7896161325630509187124) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507192058031) (lf 1130533262130511942) (lf 132507192058031) (lf 132507192058031)) (lf 3506557)) (node (node (lf 90673421238057828838834188) (lf 918826688061112360) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 139646433083456) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 738667307924226060) (lf 16577781975) (lf 16577781975)) (lf 1134999476013858856))))) (node (node (node (node (node (lf 90117) (lf 94562295316515) (lf 90117) (lf 90117)) (node (lf 1062952877763674276) (lf 7527172394363048755240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 117654187327552) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 7305793435686459179020) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1122313) (lf 116561319460928) (lf 1122313) (lf 1122313)) (node (lf 7986405427) (lf 954857684640202796) (lf 7986405427) (lf 7986405427)) (node (lf 138553297895628) (lf 139654083887200) (lf 138553297895628) (lf 138553297895628)) (node (lf 3293449) (lf 891795196571336726) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283283) (lf 139654084452478) (lf 117110136283283) (lf 117110136283283)) (node (lf 1441187619047702576) (lf 9298059828740921819182) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577847527) (lf 1130494776001740822) (lf 16577847527) (lf 16577847527)) (node (lf 3211601) (lf 891820483728162884) (lf 3211601) (lf 3211601))) (node (node (lf 56628003266567) (lf 963882476215304220) (lf 56628003266567) (lf 56628003266567)) (node (lf 118760746303684) (lf 9298122882434240004148) (lf 118760746303684) (lf 118760746303684)) (node (lf 9372026984762366017710) (lf 16846094416) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3441023))) (node (node (node (lf 1597579) (lf 1144021519279570988) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 92365419823144) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771093) (lf 109957605867592) (lf 134704738771093) (lf 134704738771093)) (node (lf 1040507) (lf 6125057700878335901710) (lf 1040507) (lf 1040507))) (node (node (lf 42333143932939) (lf 139651063988288) (lf 42333143932939) (lf 42333143932939)) (node (lf 450601) (lf 963864884029276204) (lf 450601) (lf 450601)) (node (lf 843877) (lf 137997836943368) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 882795691481890852) (lf 3195173) (lf 3195173))) (node (node (lf 188425) (lf 819749693805658140) (lf 188425) (lf 188425)) (node (lf 97926681115941660810297348) (lf 9371900848231422787630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 1130512369127571492) (lf 15906726059) (lf 15906726059)) (node (lf 3539291) (lf 9076861041537218084932) (lf 3539291) (lf 3539291))) (node (node (lf 8486285992611741450374) (lf 139646433230876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710733) (lf 9371846809433940754486) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 138005219033192) (lf 7986896947) (lf 7986896947)) (lf 107214463729692))) (node (node (node (lf 10000343173) (lf 107214463942708) (lf 10000343173) (lf 10000343173)) (node (lf 11215908654132681343016) (lf 6641611587432091074604) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104422856248573974) (lf 9298122895628379537484) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445872513899808129212) (lf 972886380693209102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1216014781350232070) (lf 1135019269370642508) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 2056383) (lf 9372080991117006307372) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 137998105378828) (lf 1925283) (lf 1925283)) (node (lf 3178801) (lf 1153030367264423972) (lf 3178801) (lf 3178801))) (node (node (lf 352291) (lf 131953072652316) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 9297978767246163886132) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127639757) (lf 1130533259983028262) (lf 139104127639757) (lf 139104127639757)) (node (lf 3228009) (lf 17180721232) (lf 3228009) (lf 3228009))) (node (node (lf 57727112224777) (lf 7527055300772736909352) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464460) (lf 963870382258569270) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104664576181) (lf 972859992011096072) (lf 139104664576181) (lf 139104664576181)) (lf 16107462684))) (node (node (node (lf 4764852231) (lf 954863182198366262) (lf 4764852231) (lf 4764852231)) (node (lf 7852171301) (lf 810742497369554988) (lf 7852171301) (lf 7852171301)) (node (lf 680011) (lf 139646433230926) (lf 680011) (lf 680011)) (node (lf 141304291885296) (lf 1071938082557263892) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1543675923) (lf 131955623100483) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 819750796135940142) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 1130538755930636302) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 7305793449980110340134) (lf 3178821) (lf 3178821))) (node (node (lf 125906229469349) (lf 131953609588764) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 7896125296833490157620) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 138001863278660) (lf 1957999) (lf 1957999)) (lf 3342709)) (node (node (lf 11745452171) (lf 9371756729744811786280) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412361) (lf 954875276826345536) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826975162455) (lf 972886380290555912) (lf 69826975162455) (lf 69826975162455)) (lf 900827139132686376)))) (node (node (node (node (lf 548871) (lf 918841537910636588) (lf 548871) (lf 548871)) (node (lf 1062952877763625100) (lf 900812290893873192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 46734814781461) (lf 16106913856) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249001717) (lf 891789697402585100) (lf 17249001717) (lf 17249001717))) (node (node (lf 11342520455) (lf 117660831105088) (lf 11342520455) (lf 11342520455)) (node (lf 65424633159703) (lf 1135001672419377196) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 138004682096667) (lf 8523620447) (lf 8523620447)) (node (lf 3326221) (lf 118757322981398) (lf 3326221) (lf 3326221))) (node (node (lf 116560313360530) (lf 810740295393411100) (lf 116560313360530) (lf 116560313360530)) (node (lf 614467) (lf 1080976072432517166) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 137998776270870) (lf 16577781927) (lf 16577781927)) (node (lf 3293523) (lf 8781541999571487998020) (lf 3293523) (lf 3293523))) (node (node (lf 88859811120682653817520134) (lf 117653516173340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1144013269855109172) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983726) (lf 138005084799056) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 109964249595939))) (node (node (node (lf 1089541) (lf 95663954616366) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 1080980470076440616) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406036) (lf 9298122893429356281928) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056435) (lf 738668409583337486) (lf 2056435) (lf 2056435))) (node (node (lf 9887797121270128132100) (lf 963880284506996808) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 532521) (lf 1144008871808450604) (lf 532521) (lf 532521)) (node (lf 942187) (lf 1130538755527983112) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 90166933192740) (lf 3326245) (lf 3326245))) (node (node (lf 33537050976269) (lf 963864884028997660) (lf 33537050976269) (lf 33537050976269)) (node (lf 112713432342661) (lf 1135002771931267118) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 137999715991588) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 140750776565830) (lf 3440993) (lf 3440993))) (node (node (lf 2751782949) (lf 6641602578033813061672) (lf 2751782949) (lf 2751782949)) (node (lf 59928551661581) (lf 1080976072969388086) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 1108015258624950299) (lf 16577880275) (lf 16577880275)) (lf 10939269148))) (node (node (node (lf 11074117765) (lf 963869287243235380) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 7822203208151649861676) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1144026463994642508) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544365527102) (lf 9076861011850404134926) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11745222795) (lf 117653516173379) (lf 11745222795) (lf 11745222795)) (node (lf 1126004373065187498) (lf 810743595673223214) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7315726437) (lf 1130538755796418572) (lf 7315726437) (lf 7315726437)) (node (lf 3195187) (lf 1071946878650286116) (lf 3195187) (lf 3195187))) (node (node (lf 1400995) (lf 98960341893148) (lf 1400995) (lf 1400995)) (node (lf 56630687883271) (lf 98961281515572) (lf 56630687883271) (lf 56630687883271)) (node (lf 132507057823949) (lf 140754334040102) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195245) (lf 1108015265201700972) (lf 3195245) (lf 3195245))) (node (node (lf 7046766601) (lf 1080959579355201576) (lf 7046766601) (lf 7046766601)) (node (lf 44535523139599) (lf 131953609932854) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980549813) (lf 7231871349203642138632) (lf 16980549813) (lf 16980549813)) (lf 139648916504604))) (node (node (node (lf 79187223900077411688054791) (lf 131954483052598) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 134702322573477) (lf 819749694476828716) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 9371909876321398472788) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 9076861015148939018260) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 1144030866671910996) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 900815587818078254) (lf 4362592311) (lf 4362592311)) (node (lf 1099008066820014244) (lf 1130494775867523092) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342661) (lf 9076861025044543668262) (lf 3342661) (lf 3342661))) (node (node (lf 125905692565637) (lf 112155286831132) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 9371864822732938641460) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291503) (lf 1130534361507938372) (lf 69826438291503) (lf 69826438291503)) (lf 3449251)) (node (node (lf 59926403964941) (lf 819747496393097256) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 1135019264605519936) (lf 1728595) (lf 1728595)) (node (lf 13798700558169410289718) (lf 74773770665992) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 92369916117032)))) (node (node (node (node (lf 1138821) (lf 94564442800163) (lf 1138821) (lf 1138821)) (node (lf 61026184060971) (lf 918826688195428392) (lf 61026184060971) (lf 61026184060971)) (node (lf 1531287650685304852) (lf 139654083887168) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140753999134936) (lf 1062926485121794060) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 13490266249) (lf 13087014976) (lf 13490266249) (lf 13490266249)) (node (lf 1107989974220161190) (lf 1080973873275011116) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587351) (lf 1130485978969063432) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 747687701318516772) (lf 3424537) (lf 3424537))) (node (node (lf 5838921751) (lf 92364211552284) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 963865983540903982) (lf 1663171) (lf 1663171)) (node (lf 1621353597059760168) (lf 1130534358420930582) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3359063) (lf 107759119499332) (lf 3359063) (lf 3359063))) (node (node (lf 127005338443943) (lf 139646433083420) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772262603) (lf 918834384642506806) (lf 15772262603) (lf 15772262603)) (node (lf 140753663541484) (lf 138004548747372) (lf 140753663541484) (lf 140753663541484)) (lf 107213658325020))) (node (node (node (lf 4630585349) (lf 1144021519413788718) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 9298122875837170237480) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 131955086180428) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347516) (lf 8781388847497343172622) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11610988677) (lf 1144024269602144328) (lf 11610988677) (lf 11610988677)) (node (lf 516123) (lf 963864884700430380) (lf 516123) (lf 516123)) (node (lf 1990885) (lf 1130485979237498892) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 972885282657959972) (lf 3260711) (lf 3260711))) (node (node (lf 1279055281468424204) (lf 1144008871808172060) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 117111747289221) (lf 819754092523339828) (lf 117111747289221) (lf 117111747289221)) (node (lf 68726792429613) (lf 1130538757407031332) (lf 68726792429613) (lf 68726792429613)) (node (lf 3539297) (lf 1071965570348154950) (lf 3539297) (lf 3539297))) (node (node (lf 2751782921) (lf 7895981175048344272936) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871749) (lf 100062001217590) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329415253) (lf 140754334629998) (lf 68727329415253) (lf 68727329415253)) (lf 112163272884252))) (node (node (node (lf 13221798021) (lf 131953475354659) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 9297942734051098345516) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 116554675683406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106302) (lf 738671709728833556) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745222795) (lf 13087014990) (lf 11745222795) (lf 11745222795)) (node (lf 4362575901) (lf 9297969756748374245422) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 1130494775464869902) (lf 7852630117) (lf 7852630117)) (node (lf 3506491) (lf 118758262505508) (lf 3506491) (lf 3506491))) (node (node (lf 88253503491431971867082756) (lf 98962489376796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 131953475452980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057627309) (lf 16846094384) (lf 132507057627309) (lf 132507057627309)) (lf 3162479)) (node (node (lf 92919873962120) (lf 810740296198815784) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028331806735) (lf 1144046258962284598) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461525) (lf 74773770403848) (lf 139104664461525) (lf 139104664461525)) (lf 774711505823563816))) (node (node (node (lf 13355786375) (lf 112155286831139) (lf 13355786375) (lf 13355786375)) (node (lf 846776247694688404) (lf 7896026213243641315372) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056415) (lf 1144046260975550548) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 738672809240461334) (lf 3449251) (lf 3449251))) (node (node (lf 945853788350218387) (lf 16106913859) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8523341879) (lf 963865983540789294) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 137998642053140) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 108858631045168) (lf 3293511) (lf 3293511))) (node (node (lf 8412490009117514285188) (lf 6442975260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 131953475567668) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735787) (lf 138001997496390) (lf 140203907735787) (lf 140203907735787)) (lf 3391869)) (node (node (lf 59926403915789) (lf 9297978760649094119464) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718232147) (lf 6443089984) (lf 7718232147) (lf 7718232147)) (node (lf 17114783975) (lf 6051171644292049518604) (lf 17114783975) (lf 17114783975)) (lf 131952669949987)))) (node (node (node (node (lf 1138823) (lf 131952938418211) (lf 1138823) (lf 1138823)) (node (lf 34637904994319) (lf 1080976072029863976) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510599237829) (lf 9298077857433082495048) (lf 121510599237829) (lf 121510599237829)) (node (lf 17181884632) (lf 6051198666989325418510) (lf 17181884632) (lf 17181884632))) (node (node (lf 13624254603) (lf 138549404860480) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 1080976072298299436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818512) (lf 1130511267736879112) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473693) (lf 972868789983297572) (lf 3473693) (lf 3473693))) (node (node (lf 14429642887) (lf 1134999473395925020) (lf 14429642887) (lf 14429642887)) (node (lf 55531042086981) (lf 1144009971320078382) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621353596925313064) (lf 1130494776941264932) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3391835) (lf 140750642348100) (lf 3391835) (lf 3391835))) (node (node (lf 100617059360903) (lf 1135024762163740700) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 1135007169977516086) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 17181925592) (lf 7986913395) (lf 7986913395)) (lf 107214061027356))) (node (node (node (lf 2483200005) (lf 900818892459933748) (lf 2483200005) (lf 2483200005)) (node (lf 26941189365801) (lf 1144006672785342504) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426780905495) (lf 9298113888429124780108) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719069) (lf 140747018207246) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 918828891447050372) (lf 112161125564492) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548459) (lf 1135001672419639340) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1130511268005314572) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 891802893152731172) (lf 3391789) (lf 3391789))) (node (node (lf 1826959) (lf 918829986595848220) (lf 1826959) (lf 1826959)) (node (lf 8412634141899923931268) (lf 7822239241346715402292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429720636300764741676) (lf 1130512369261789222) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3309923) (lf 9076861042636729712710) (lf 3309923) (lf 3309923))) (node (node (lf 26940786647049) (lf 9371720700947792756776) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 954863183003811894) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724904574675183108148) (lf 7231790284410349322248) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 117660831105052))) (node (node (node (lf 2617319431) (lf 1144013272338382900) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 7379508371979579588652) (lf 16308920467) (lf 16308920467)) (node (lf 14564384969) (lf 1135024762163740750) (lf 14564384969) (lf 14564384969)) (node (lf 17249067261) (lf 891794095449096212) (lf 17249067261) (lf 17249067261))) (node (node (lf 1171593) (lf 139651063988302) (lf 1171593) (lf 1171593)) (node (lf 8389107765) (lf 7527091332868290822190) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 137998239399950) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 140748495061028) (lf 3408193) (lf 3408193))) (node (node (lf 99517413531813) (lf 918834384642424860) (lf 99517413531813) (lf 99517413531813)) (node (lf 963880284776317062) (lf 1080973873811882036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9298240007368016167116) (lf 138005084799024) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3482023)) (node (node (lf 3154485291) (lf 7896017203845363302440) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 109957605818432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298262528114529304756) (lf 972885280778911752) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 819747502097350696))) (node (node (node (lf 11208417415) (lf 10939383872) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 9371765739143089799212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967398977738) (lf 1135039061855010902) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3358983) (lf 882787995705966614) (lf 3358983) (lf 3358983))) (node (node (lf 3557007381) (lf 139646433230915) (lf 3557007381) (lf 3557007381)) (node (lf 17114325175) (lf 1144009971319963694) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 1130537656821645332) (lf 7449927719) (lf 7449927719)) (node (lf 3457357) (lf 17180524592) (lf 3457357) (lf 3457357))) (node (node (lf 30239724216359) (lf 109956397858844) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 954862083492184116) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203907735727) (lf 1130534361642156102) (lf 140203907735727) (lf 140203907735727)) (lf 3539325)) (node (node (lf 130303739125925) (lf 92364211748904) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309199059) (lf 116554675683392) (lf 16309199059) (lf 16309199059)) (node (lf 16577781943) (lf 7305649320498383061004) (lf 16577781943) (lf 16577781943)) (lf 1135014319756378152))))) (node (node (node (node (node (lf 155653) (lf 107213926957100) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 900812289685913640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8929188018558074372242) (lf 131955757334592) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323383) (lf 882782498147827724) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2751537159) (lf 117653516058659) (lf 2751537159) (lf 2751537159)) (node (lf 3691307031) (lf 963864884029161516) (lf 3691307031) (lf 3691307031)) (node (lf 1826911) (lf 1144052852273938528) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 1153030366324899862) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283269) (lf 1144052852273938499) (lf 117110136283269) (lf 117110136283269)) (node (lf 1597507) (lf 918829986730311726) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 137998776008726) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 972886384317087812) (lf 3244369) (lf 3244369))) (node (node (lf 88858040197222780681601030) (lf 131955086163996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514207752328) (lf 9371909858729212428340) (lf 110514207752328) (lf 110514207752328)) (node (lf 1080995317913796782) (lf 16845176912) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3473791))) (node (node (node (lf 1335443) (lf 95661806960675) (lf 1335443) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 131952670261288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704470204565) (lf 131954817744968) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007723) (lf 738668407435853838) (lf 1007723) (lf 1007723))) (node (node (lf 42333143932933) (lf 918844288233209928) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362510377) (lf 94564443078700) (lf 4362510377) (lf 4362510377)) (node (lf 876645) (lf 1130533257969762312) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 891802890870849572) (lf 3227941) (lf 3227941))) (node (node (lf 172041) (lf 94562295316508) (lf 172041) (lf 172041)) (node (lf 97926681115943859833552900) (lf 1080981569990737966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 90165322481691) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 118760544010310) (lf 3318163) (lf 3318163))) (node (node (lf 8486322021408760414342) (lf 138554572242972) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 7822338321638029361206) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 17181925480) (lf 16577896691) (lf 16577896691)) (lf 100066497314844))) (node (node (node (lf 11074084997) (lf 954862082686738484) (lf 11074084997) (lf 11074084997)) (node (lf 1369121227842879528) (lf 6715398563727063498796) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 103367511432038389123694614) (lf 9371909871923351961676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9335178535360133824700) (lf 891790798524825614) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9961593105863866925062) (lf 1144026463994478659) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466539) (lf 6715425586424339398702) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 1130533258238197772) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 118758262308900) (lf 3211569) (lf 3211569))) (node (node (lf 417827) (lf 1135002771930857500) (lf 417827) (lf 417827)) (node (lf 56630687948871) (lf 9371765743541136310324) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104127639725) (lf 1130534359494672422) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309929) (lf 1108015258624950352) (lf 3309929) (lf 3309929))) (node (node (lf 3288670217) (lf 783718699374067752) (lf 3288670217) (lf 3288670217)) (node (lf 8707854107422429315212) (lf 1080981570527608886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134706483601589) (lf 738665111048454152) (lf 134706483601589) (lf 134706483601589)) (lf 16107724828))) (node (node (node (lf 2617434119) (lf 100062001127478) (lf 2617434119) (lf 2617434119)) (node (lf 7852171285) (lf 1080962878158569516) (lf 7852171285) (lf 7852171285)) (node (lf 12765696389844098957338) (lf 138554572243022) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3162371) (lf 1098959680724140052) (lf 3162371) (lf 3162371))) (node (node (lf 3422724115) (lf 131955624009812) (lf 3422724115) (lf 3422724115)) (node (lf 16980091061) (lf 1080963977804431406) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 140754333843470) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 891803992664358950) (lf 3195205) (lf 3195205))) (node (node (lf 125905424130181) (lf 1135007169977434140) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453701) (lf 918833286473154612) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324303) (lf 138003206406212) (lf 69826438324303) (lf 69826438324303)) (lf 3162487)) (node (node (lf 15772016811) (lf 819747495453573160) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395977) (lf 963882476215304256) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975162423) (lf 891787499989942280) (lf 69826975162423) (lf 69826975162423)) (lf 918826688060915747)))) (node (node (node (node (lf 155659) (lf 94563234840611) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 1080973873006575656) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 138546787385408) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896665) (lf 891789699013197836) (lf 16577896665) (lf 16577896665))) (node (node (lf 13490004103) (lf 6442975267) (lf 13490004103) (lf 13490004103)) (node (lf 100617327796375) (lf 1144008871808335916) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054863) (lf 138005084799003) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 1071975468637208598) (lf 3162383) (lf 3162383))) (node (node (lf 954862087049461892) (lf 819747494782369820) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 680003) (lf 9298077843139431333934) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 138003206029334) (lf 15503777959) (lf 15503777959)) (node (lf 3342675) (lf 9002902928456405270596) (lf 3342675) (lf 3342675))) (node (node (lf 88859811120685952352403462) (lf 6443089948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302231115) (lf 1135039059573309492) (lf 5302231115) (lf 5302231115)) (node (lf 141303419363565) (lf 138005219033168) (lf 141303419363565) (lf 141303419363565)) (lf 116561319460899))) (node (node (node (lf 872488965) (lf 131953073610798) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 9298113868637915480104) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 1144024264971386952) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056427) (lf 972867688995258382) (lf 2056427) (lf 2056427))) (node (node (lf 9887797121271134789642) (lf 109964249792584) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 516157) (lf 954857685445673004) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 140754333794312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 140748494602276) (lf 3162407) (lf 3162407))) (node (node (lf 10478020865789331144716) (lf 94564442800156) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125908377215173) (lf 1144009971320225838) (lf 125908377215173) (lf 125908377215173)) (node (lf 68726792478797) (lf 1130533259848810532) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473761) (lf 118760544206918) (lf 3473761) (lf 3473761))) (node (node (lf 3288670247) (lf 6715389554328785485864) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386436) (lf 9298077847537477845046) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577880243) (lf 1108015258960576620) (lf 16577880243) (lf 16577880243)) (lf 4496818204))) (node (node (node (lf 13221601413) (lf 98966986031156) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 7895990184446622285868) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 1135039061183922252) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457101795695841518534718) (lf 972859992816402452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1171591) (lf 117660831105102) (lf 1171591) (lf 1171591)) (node (lf 1548349) (lf 7822230230848925761582) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 140754333827084) (lf 7852597349) (lf 7852597349)) (node (lf 3277107) (lf 1098968476817162276) (lf 3277107) (lf 3277107))) (node (node (lf 1466531) (lf 918833285130780700) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 954862082686713908) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057823917) (lf 138001863180336) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244397) (lf 1108015258624950376) (lf 3244397) (lf 3244397))) (node (node (lf 92919941079177) (lf 9297942731852075089960) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806791) (lf 1135007169977778230) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443547861) (lf 747672311913824264) (lf 16443547861) (lf 16443547861)) (lf 139646432993308))) (node (node (node (lf 9597689991) (lf 1135007169977540662) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 7527091331768779194412) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 1135023662652194900) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 7231862349700968775702) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 117654187327555) (lf 14161191059) (lf 14161191059)) (node (lf 4362592303) (lf 918829986595995694) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 137998641790996) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 891820483057057840) (lf 3162439) (lf 3162439))) (node (node (lf 125906229436549) (lf 5235015708) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 954862082686828596) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438094895) (lf 1130537660042870852) (lf 69826438094895) (lf 69826438094895)) (lf 3187075)) (node (node (lf 26941055082509) (lf 7896026211044618059816) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1144026463994478656) (lf 5839167571) (lf 5839167571)) (node (lf 17114783987) (lf 118756383457288) (lf 17114783987) (lf 17114783987)) (lf 92369916264488)))) (node (node (node (node (lf 1204357) (lf 94568939520044) (lf 1204357) (lf 1204357)) (node (lf 34637904994343) (lf 7822338313941447966760) (lf 34637904994343) (lf 34637904994343)) (node (lf 1531287650685190164) (lf 1144052852273938496) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17181884660) (lf 1062968268711362572) (lf 17181884660) (lf 17181884660))) (node (node (lf 900812293645844612) (lf 16107462720) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1107989974220161174) (lf 918828887218683948) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827031) (lf 1130493675550572552) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 7231871364596804927524) (lf 3375389) (lf 3375389))) (node (node (lf 12282159251) (lf 963862685005709340) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 95663954706478) (lf 1728707) (lf 1728707)) (node (lf 13282128667113555558440) (lf 1130537656955863062) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424599) (lf 1062957271447371844) (lf 3424599) (lf 3424599))) (node (node (lf 100616656707719) (lf 116554675683356) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758980235) (lf 100060793143350) (lf 13758980235) (lf 13758980235)) (node (lf 17181843694) (lf 138004682965102) (lf 17181843694) (lf 17181843694)) (lf 94568939094044))) (node (node (node (lf 1409392645) (lf 819754099167117364) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 9371909852132142661672) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003847) (lf 1135019264605536332) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711436586065756220) (lf 9002749776382260445198) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 13758472325) (lf 112163272900684) (lf 13758472325) (lf 13758472325)) (node (lf 94905178124558540946620442) (lf 1080981569856520236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 1130493675819008012) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 882795693897973796) (lf 3309863) (lf 3309863))) (node (node (lf 1237135) (lf 810743593928343580) (lf 1237135) (lf 1237135)) (node (lf 125907840311429) (lf 7379517383576880857140) (lf 125907840311429) (lf 125907840311429)) (node (lf 68726792233005) (lf 140754334023716) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162467) (lf 1098987168515031110) (lf 3162467) (lf 3162467))) (node (node (lf 7046766631) (lf 774711501327269928) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 131953609785398) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329415221) (lf 1130538762775740532) (lf 68727329415221) (lf 68727329415221)) (lf 13086867484))) (node (node (node (lf 1105927) (lf 1135006073083625524) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 9371729710346070769708) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 131955623100494) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 7305793440084505690132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745222791) (lf 16107724878) (lf 11745222791) (lf 11745222791)) (node (lf 8389140541) (lf 9371756733043346669614) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 137998239137806) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 1071946878650482724) (lf 3522875) (lf 3522875))) (node (node (lf 88255274414894044227608610) (lf 131953475354652) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023060679) (lf 1135006070465888308) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590605) (lf 16845176880) (lf 139104127590605) (lf 139104127590605)) (lf 3244399)) (node (node (lf 92919873962120) (lf 7379508369780556333096) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197523471) (lf 9372080996614564446262) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461493) (lf 140746615554056) (lf 139104664461493) (lf 139104664461493)) (lf 878296496611885096))) (node (node (node (lf 10134610055) (lf 112161125400640) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675319574692) (lf 819749696624312364) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728715) (lf 9372081013107238862932) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 747680006884605974) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 16107724896) (lf 1220629) (lf 1220629)) (node (lf 8523341871) (lf 95663954591790) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 138003206012948) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 140750776483888) (lf 3342663) (lf 3342663))) (node (node (lf 8412526037914533249156) (lf 16106651676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 1135006070466002996) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090799) (lf 138003206422598) (lf 132507192090799) (lf 132507192090799)) (lf 3416479)) (node (node (lf 90671650296583557193433100) (lf 9371765736944066543656) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839151123) (lf 16106766400) (lf 5839151123) (lf 5839151123)) (node (lf 17114783959) (lf 6051207673089068548108) (lf 17114783959) (lf 17114783959)) (lf 131952670957608)))) (node (node (node (node (lf 1204359) (lf 1135014320024813612) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 9298077839840896450600) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510599237781) (lf 9371864833728054919240) (lf 121510599237781) (lf 121510599237781)) (node (lf 17181868248) (lf 666610815545278478) (lf 17181868248) (lf 17181868248))) (node (node (lf 909820592747806859) (lf 138546787147840) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362526773) (lf 9298077842039919706156) (lf 4362526773) (lf 4362526773)) (node (lf 23623114846) (lf 1130512367248523272) (lf 23623114846) (lf 23623114846)) (node (lf 3490077) (lf 747687705076613156) (lf 3490077) (lf 3490077))) (node (node (lf 14429905047) (lf 1144006672784883740) (lf 14429905047) (lf 14429905047)) (node (lf 46734412128261) (lf 954858784957300782) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449976939) (lf 137999715532836) (lf 7449976939) (lf 7449976939)) (node (lf 3440987) (lf 118760409989188) (lf 3440987) (lf 3440987))) (node (node (lf 127005875364007) (lf 1144031961552699420) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 900819986267308086) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679251) (lf 138004547862632) (lf 7852679251) (lf 7852679251)) (lf 98959536447516))) (node (node (node (lf 4630683653) (lf 900827139937992756) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622125) (lf 1135039058768003112) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672326) (lf 9371900864724097204300) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445872513900345131228) (lf 7305793436785970806798) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1171471) (lf 112156629106755) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 1144008871808598060) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 1130512367516958732) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 8707755005684329529380) (lf 3457325) (lf 3457325))) (node (node (lf 122058542596238) (lf 95662746484764) (lf 122058542596238) (lf 122058542596238)) (node (lf 8412670170696942895236) (lf 7896026217641687826484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091627) (lf 137999850012710) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342691) (lf 14496366672) (lf 3342691) (lf 3342691))) (node (node (lf 57727649128485) (lf 6641611585233067819048) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472097464516) (lf 1080980471015964726) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980549875) (lf 7305577260705321746440) (lf 16980549875) (lf 16980549875)) (lf 10939531292))) (node (node (node (lf 4764803079) (lf 1144021519816441908) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 7527082324569524437036) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 1144031961552699470) (lf 14564368585) (lf 14564368585)) (node (lf 141304359002353) (lf 891794097059708948) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1155209) (lf 963886874261880899) (lf 1155209) (lf 1155209)) (node (lf 4094009373) (lf 819750794927980590) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 137998239596558) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 9076861023945032040484) (lf 3506497) (lf 3506497))) (node (node (lf 95119098552453) (lf 100060793061404) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035937878814244998) (lf 9371846808334429126708) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298240007368016167084) (lf 138005219033136) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178869)) (node (node (lf 11745468587) (lf 810740298346299432) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 131954817695808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 882780300735184904) (lf 2023543) (lf 2023543)) (lf 92369916002344))) (node (node (node (lf 13355901063) (lf 13086867520) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675319459988) (lf 900814488306450476) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832804045) (lf 1144046261109768278) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 882787997316579350) (lf 3383707) (lf 3383707))) (node (node (lf 5704491029) (lf 138554572243011) (lf 5704491029) (lf 5704491029)) (node (lf 1564847) (lf 7527172397661583638574) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 1130538756333289492) (lf 7986798663) (lf 7986798663)) (node (lf 3359055) (lf 14496366640) (lf 3359055) (lf 3359055))) (node (node (lf 56627600613383) (lf 963880277192015900) (lf 56627600613383) (lf 56627600613383)) (node (lf 110514274869385) (lf 1080980470881746996) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485231) (lf 1130537660177088582) (lf 140203773485231) (lf 140203773485231)) (lf 3359103)) (node (node (lf 130304812884133) (lf 92365419708456) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 131955623100480) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 738667310071709708) (lf 16577650871) (lf 16577650871)) (lf 1144006675268616232))))) (node (node (node (node (node (lf 286725) (lf 900827139401121836) (lf 286725) (lf 286725)) (node (lf 1062952877763674252) (lf 7822320299542938452008) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 1135024762163740736) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 972885281047347212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 4899282953) (lf 117658683621440) (lf 4899282953) (lf 4899282953)) (node (lf 7986405415) (lf 94564442964012) (lf 7986405415) (lf 7986405415)) (node (lf 6510338135) (lf 137998641618964) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 118757322784790) (lf 3195149) (lf 3195149))) (node (node (lf 98966046916740) (lf 1144052856904466556) (lf 98966046916740) (lf 98966046916740)) (node (lf 565315) (lf 7822338317239982850094) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1130511268676403222) (lf 16040911015) (lf 16040911015)) (node (lf 3162451) (lf 891820485338775620) (lf 3162451) (lf 3162451))) (node (node (lf 88859811120685952419553314) (lf 1135019264605519900) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 118760746303624) (lf 131953475715124) (lf 118760746303624) (lf 118760746303624)) (node (lf 1144046262788374702) (lf 138004547862608) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3506559))) (node (node (node (lf 1597587) (lf 107214061174830) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 1134999473396236328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002018649834406084) (lf 1135017065582280776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072827) (lf 7231862345302922264590) (lf 2072827) (lf 2072827))) (node (node (lf 42334217805837) (lf 109964249645128) (lf 42334217805837) (lf 42334217805837)) (node (lf 532533) (lf 131952938696748) (lf 532533) (lf 532533)) (node (lf 942181) (lf 1130534357481406472) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 90165322580004) (lf 3260709) (lf 3260709))) (node (node (lf 153933104447496) (lf 918828887084204060) (lf 153933104447496) (lf 153933104447496)) (node (lf 117111747322053) (lf 9298122879135705120814) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943787) (lf 90168208523300) (lf 16040943787) (lf 16040943787)) (node (lf 3375457) (lf 108858631127110) (lf 3375457) (lf 3375457))) (node (node (lf 8486322024707295297670) (lf 139654083887132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 7896125297933001785398) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 1130534364192292972) (lf 16443662547) (lf 16443662547)) (lf 100060054863900))) (node (node (node (lf 13221568645) (lf 954870335466537012) (lf 13221568645) (lf 13221568645)) (node (lf 1369129474381430824) (lf 783720897457799212) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 135804250415303) (lf 131955086327884) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529118) (lf 140747018469390) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1216014783430647814) (lf 1144026468625399884) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 2056371) (lf 810743594733699118) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 1130534357749841932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 90166933454884) (lf 3244337) (lf 3244337))) (node (node (lf 1351843) (lf 1144009971319816220) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 900818886352961588) (lf 47834057990151) (lf 47834057990151)) (node (lf 130307900154029) (lf 1130537658029604902) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342697) (lf 140753461166160) (lf 3342697) (lf 3342697))) (node (node (lf 7046832169) (lf 7895990182247599030312) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472097415308) (lf 9298122883533751631926) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980549861) (lf 1153011673687425032) (lf 16980549861) (lf 16980549861)) (lf 138549404860444))) (node (node (node (lf 4764917767) (lf 107214598307894) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 139654083887182) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 140747421122580) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 1135023667417153620) (lf 5570207763) (lf 5570207763)) (node (lf 16980091053) (lf 9297978763947629002798) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 1130485979774369812) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 140748629082150) (lf 3227973) (lf 3227973))) (node (node (lf 99517413499013) (lf 1144014369366392860) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 1080976072835170356) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324271) (lf 138001863475268) (lf 69826438324271) (lf 69826438324271)) (lf 3252619)) (node (node (lf 15771984011) (lf 7379517376979811090472) (lf 15771984011) (lf 15771984011)) (node (lf 1513254010252525640) (lf 112156629106752) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 69826975031351) (lf 1153030365385375752) (lf 69826975031351) (lf 69826975031351)) (lf 918841537642201128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213927071788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 9298059825442386935848) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 139646433230912) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001689) (lf 118756651696140) (lf 17249001689) (lf 17249001689))) (node (node (lf 11342520453) (lf 10939531328) (lf 11342520453) (lf 11342520453)) (node (lf 135801968320663) (lf 900814488709169196) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 1130480481410842632) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 1098997066401480726) (lf 3244303) (lf 3244303))) (node (node (lf 116560313360516) (lf 92363272028188) (lf 116560313360516) (lf 116560313360516)) (node (lf 1614019) (lf 9371864819434403758126) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 137998776467478) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391829) (lf 1153030369411907652) (lf 3391829) (lf 3391829))) (node (node (lf 100617059377319) (lf 16106766364) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181295691) (lf 1144046258828066868) (lf 7181295691) (lf 7181295691)) (node (lf 140753663541484) (lf 17181925456) (lf 140753663541484) (lf 140753663541484)) (lf 92361661374492))) (node (node (node (lf 1409359877) (lf 1135002774548742190) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 963862685677174824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 954875276826361932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 738668411193950222) (lf 2072701) (lf 2072701))) (node (node (lf 11610988683) (lf 131954818703432) (lf 11610988683) (lf 11610988683)) (node (lf 499755) (lf 1080980470344876076) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 1130481581190922252) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 7305793448880598712356) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 131952938418204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 1135039059170656302) (lf 117111478853765) (lf 117111478853765)) (node (lf 68726792478765) (lf 1130534359360454692) (lf 68726792478765) (lf 68726792478765)) (node (lf 3490145) (lf 1071975471858434118) (lf 3490145) (lf 3490145))) (node (node (lf 26940786663433) (lf 7379472340983537303592) (lf 26940786663433) (lf 26940786663433)) (node (lf 12248998395249496195084) (lf 9371864823832450269238) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224480056519836713138) (lf 140754334613612) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13086752796))) (node (node (node (lf 11074183301) (lf 98962489499700) (lf 11074183301) (lf 11074183301)) (node (lf 92487031301390908245950482) (lf 783720899605282860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 1144046260438679628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304358953199) (lf 7305649324896429572116) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11745222791) (lf 6443089955) (lf 11745222791) (lf 11745222791)) (node (lf 4362575925) (lf 810743596881182766) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 1130485979371716622) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 1107975676206120996) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 98961281417244) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 963869282075672628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091597) (lf 138001997414448) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309933) (lf 9076870070726705397868) (lf 3309933) (lf 3309933))) (node (node (lf 92919873962120) (lf 9371729708147047514152) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535523106831) (lf 1144014369366736950) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443547829) (lf 1153012773199069192) (lf 16443547829) (lf 16443547829)) (lf 139651063988252))) (node (node (node (lf 10134560903) (lf 1135014320695902262) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460773) (lf 819749695416352812) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827027) (lf 1144030862041153620) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 117660831187030) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 95662746632238) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 1130511268542185492) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 107757508788272) (lf 3211591) (lf 3211591))) (node (node (lf 6641602578041397330052) (lf 116553870213148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 963869282075787316) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538450182222) (lf 1130538759554515012) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3219847)) (node (node (lf 59926672416805) (lf 819747497601056808) (lf 59926672416805) (lf 59926672416805)) (node (lf 7718215763) (lf 116553870327872) (lf 7718215763) (lf 7718215763)) (node (lf 16577880279) (lf 140746616012808) (lf 16577880279) (lf 16577880279)) (lf 92365419733032)))) (node (node (node (node (lf 1335429) (lf 94564442988588) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 7896125290236420390952) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307530437) (lf 7822338331533634011208) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753999134936) (lf 9076861010750892507148) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1006739467) (lf 16106676288) (lf 1006739467) (lf 1006739467)) (node (lf 1107986125593821334) (lf 7896125292435443646508) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2089183) (lf 1130494775062216712) (lf 2089183) (lf 2089183)) (node (lf 3391773) (lf 7305658340891777351716) (lf 3391773) (lf 3391773))) (node (node (lf 14429642899) (lf 92365419511836) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 131953072914478) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 1130538756467507222) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490135) (lf 1071964470836330564) (lf 3490135) (lf 3490135))) (node (node (lf 127005875314855) (lf 1135023662652096540) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246155) (lf 100062001102902) (lf 15772246155) (lf 15772246155)) (node (lf 17181843692) (lf 138005085618292) (lf 17181843692) (lf 17181843692)) (lf 107213926793244))) (node (node (node (lf 2483134469) (lf 98960341893155) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 131952670408744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 1144026463994495052) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436586065690684) (lf 9076536752677232869390) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 13758734477) (lf 954875284275494988) (lf 13758734477) (lf 13758734477)) (node (lf 1564861) (lf 9371909854331165917228) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1130494775330652172) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 891802891542118436) (lf 3326247) (lf 3326247))) (node (node (lf 1564823) (lf 819750793317302300) (lf 1564823) (lf 1564823)) (node (lf 125908377182341) (lf 7527091336166825705524) (lf 125908377182341) (lf 125908377182341)) (node (lf 13429788191944845590604) (lf 137999849750566) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195235) (lf 1107994367903989830) (lf 3195235) (lf 3195235))) (node (node (lf 57727112241161) (lf 1080958479843557416) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 1135007169977630774) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329169461) (lf 140754334679156) (lf 68727329169461) (lf 68727329169461)) (lf 116561319460892))) (node (node (node (lf 1006706695) (lf 1135014320561684532) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 6715425585324827770924) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 1144030862041055310) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445881521099197104318) (lf 882786896194338836) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 9597722761) (lf 138551552344142) (lf 9597722761) (lf 9597722761)) (node (lf 4094074925) (lf 819750793988456494) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 1130511268139532302) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1098968476817358884) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 1144013269854748700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044231) (lf 1144013269854847028) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 138004547862576) (lf 139104127590573) (lf 139104127590573)) (lf 3285391)) (node (node (lf 11342758024) (lf 7527082322370501181480) (lf 11342758024) (lf 11342758024)) (node (lf 100949364644900102929465414) (lf 918844280247222336) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664330421) (lf 7305793433487435923464) (lf 139104664330421) (lf 139104664330421)) (lf 783718705078321192))) (node (node (node (lf 11208351879) (lf 112163272884288) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319574676) (lf 1080963977670213676) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056403) (lf 131955757416534) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 82468741185558) (lf 3514795) (lf 3514795))) (node (node (lf 1946329107) (lf 138546787385411) (lf 1946329107) (lf 1946329107)) (node (lf 12819292335) (lf 131953072799790) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 137998642249748) (lf 7986864231) (lf 7986864231)) (node (lf 3457353) (lf 6979977264) (lf 3457353) (lf 3457353))) (node (node (lf 8412526040113556504708) (lf 138546787123228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1144013269854961716) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735783) (lf 138001997692998) (lf 140203907735783) (lf 140203907735783)) (lf 3441021)) (node (node (lf 90673421238059478307651596) (lf 900812289283194920) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102158438002440724053245970) (lf 138546787237952) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114783927) (lf 6125057699778824273932) (lf 17114783927) (lf 17114783927)) (lf 131954482937896)))) (node (node (node (node (lf 1597575) (lf 1144008871808172067) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 9371864816135868874792) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771141) (lf 954873077803106376) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056315) (lf 6051207674188580175886) (lf 2056315) (lf 2056315))) (node (node (lf 1155085) (lf 138551552344128) (lf 1155085) (lf 1155085)) (node (lf 450613) (lf 9371864818334892130348) (lf 450613) (lf 450613)) (node (lf 193520556818512) (lf 137997836746760) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522845) (lf 8781397866791225835556) (lf 3522845) (lf 3522845))) (node (node (lf 963870385950048390) (lf 783720896249823260) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943860034904130) (lf 1080980470479093806) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 109412288176133265261412394) (lf 891802890870751259) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473755) (lf 1062968272469459012) (lf 3473755) (lf 3473755))) (node (node (lf 127005338427527) (lf 16106913820) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551710789) (lf 900819987475267638) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679219) (lf 138004682096744) (lf 7852679219) (lf 7852679219)) (lf 98966985670684))) (node (node (node (lf 4630814725) (lf 918833285130780707) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622121) (lf 1144046258022760488) (lf 35737416622121) (lf 35737416622121)) (node (lf 12617996332616565440534) (lf 963882476886474828) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445872513900345131196) (lf 882783597659455502) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 43433863536647) (lf 112163273048140) (lf 43433863536647) (lf 43433863536647)) (node (lf 1564851) (lf 1135039059036438572) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 137998105182220) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 9002902910864219226148) (lf 3359023) (lf 3359023))) (node (node (lf 303139) (lf 963865983540641820) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 819754094670823476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057873101) (lf 138003206160422) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178857) (lf 129756868477008) (lf 3178857) (lf 3178857))) (node (node (lf 2751766537) (lf 6715398561528040243240) (lf 2751766537) (lf 2751766537)) (node (lf 990904631520952460) (lf 9298113876334496874550) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662549) (lf 666607517010395144) (lf 16443662549) (lf 16443662549)) (lf 6442999836))) (node (node (node (lf 1543626759) (lf 100066497396790) (lf 1543626759) (lf 1543626759)) (node (lf 3557187605) (lf 810742496161595436) (lf 3557187605) (lf 3557187605)) (node (lf 119311374647496) (lf 16106913870) (lf 119311374647496) (lf 119311374647496)) (node (lf 17249067249) (lf 118757188567060) (lf 17249067249) (lf 17249067249))) (node (node (lf 9530605704) (lf 116554675683395) (lf 9530605704) (lf 9530605704)) (node (lf 8389107757) (lf 7822239238048180518958) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 1130533258372415502) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 118758396264486) (lf 3522881) (lf 3522881))) (node (node (lf 125905692598437) (lf 963870381587218460) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 918833285265195060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855504637150434525356) (lf 17181925424) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195253)) (node (node (lf 11611234443) (lf 1080962877890134056) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 1144024264971190336) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826975260759) (lf 1153029265873731592) (lf 69826975260759) (lf 69826975260759)) (lf 900812289282998307))) (node (node (node (lf 13356032135) (lf 116559171977280) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 918828887084367916) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 9372081014206750490710) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 891795194960723990) (lf 3178761) (lf 3178761))) (node (node (lf 5704687637) (lf 138554572824700) (lf 5704687637) (lf 5704687637)) (node (lf 17114325167) (lf 900815588220796974) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 140754333892628) (lf 7986798631) (lf 7986798631)) (node (lf 3457359) (lf 17180721200) (lf 3457359) (lf 3457359))) (node (node (lf 30239724199943) (lf 1144024264971190300) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502125705) (lf 9371900851529957670964) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203773452463) (lf 1130538759688732742) (lf 140203773452463) (lf 140203773452463)) (lf 3383707)) (node (node (lf 130303739076749) (lf 131952670146600) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1135023662652096576) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421719) (lf 738667311682322444) (lf 140204310421719) (lf 140204310421719)) (lf 1144021519011135528))))))
set_option maxRecDepth 524288 in
private def p28894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42fe27a9072a0db11248365085899e415627785148e8f37140928ec51b8a3adc0918e7100ba3b1c1b781c91ca24214838905501121a1436b874721863b343088ed0a10b0174763836f039210848428eb1217e40e2862c60f1da1430e2669038a18314843278580a17f00cc76381c90d071d143928683011142f603f8f9aa1773e2481c50338d0a40cc28a50b9a0661a1285bc6b7095a1b5c39e50b5883211ea1aec31106b942ce188807d089a0d7a858c47d08550d761b1835c9fab122c7ea50af8ede1d2a856c4d9081e16ea855c76d0d191d563b38754a15307c426a83ab2119429e04b80c081530e6c05450a5a0120912849c1412125428e02180948ec71adc2dd86d70ec5421e0349086a14307c485046cf8efe1b3c15a50a181ba37f284fd0851ffe3ac2839c141035e41ca84ec4f907aa40827c7c28520e910c60a48f8e885b10b42348430a1370c3c19e5087a0ea409413f90871d9d4266062868f0de1425e23a8471089d425606d8e2aa12706241239009a0121ab2848c2bb045d423e142818aa1130c3c0269088a10b108421190851d6140960a09024a11b147429d508b86120a2c829907520d741ac379508987760cea1dcc3b9076a11ea843c44b023d421626c8ecca10717b426347378ede1cdc25641a582920692840c76d0ec91d6637985710e4a1d6283fc14100b6409627f9024a0fb0c1c0198322a0f714842c25079886609fc08f507783ca0b2a80ad0150dc941d60a08501031541ce10b8188a0e301247f45057a0ae1ada837c011003e139420f833c8ddf3e44377506d824639c2835c7250d6941a623883bca0cf140c30484bf0b1541968308516a0c7145c81090619fee1cfa82fc21903113ff6188837d1ff9417603f85a8a0b70fe4229505989ca107c7ff46df861e1b7a82bc6d70e8e144a82ac031005a37f2829c4fd08760d4a828c7250d05413e037809485331424039835e852f0a5c15f82989fdb04fc7f6504582824112826c141050e06d40c5900b0a31412e2c2858b0cbe1952824c141042e062406090478d621a3e3b3868ea08b13d4032818a86b30c441ac504380f20d7213ec161020a09e613e82b904f13e3e03f8f8ea08341045aa82df14b1410616a82cf05a2299a81fc46d08ce0bec32a4fc98bee3f2281ec147009605ba81dc0e9020d1af63ad86bca07313cc28b503789d205da81ac28f03a13d9617b8290845308a43118f64a0671b5c3a34157827e00dc0f98156a06303a4086502f8292069e28581a68dab0ad437086d4a05b0fec2d7502b8e8240a63b7875ea04f052c0ef8028a00b01748025025850e062a811c50120430c241a8501f861201a41a9501d8d4e1d863ab8760a037014408450198292141c26350178b1219fa80ac76f0d01404e3a190118ece1b1a807c515201b0624805c5890e7d40263b686c2a00f3fdc380500586120d4404486ed0eda19fa801c37706d63272800c26119f51c463b587109fff0c3c1c08ffd808e0cf23b9c4c70c5616ac23d46718ee619c47fdc72909393fe618383209fef1db43764ff5850e279a7f9c13f02ad18ce31086328b4f18ac2d34ff1860e133c1b883209fdf1a2435245a78b4e11ea7f6c26109a200ec0ac4feb8bae19027f4c0e902110ebe1c683ae9fcf125c18086569fbf3f7c24e4fe58c52124c30386549f7b0bb47de4fe385be14d431b4fe1893e3f7e181872f0e621b727eec62708fe172432246438902190a087c6270c82190c2d284df098d042e0858015021d00360068005074e02a27edc05106713f6629283989fa301f47e84fd78c5217b432a846f0b5d3f5624f864b1fa73d743934fd18622113428483609f9f0bfc32c4fcd89de14627e5c4d102ad3f2617d86529f8f09641654fc588fa0f0a7e1c5d10c313f0612882929f7f01440864fbd85aa0c0a7ddc76d0e7d3ee6074811e8cb318a432c4fb787f211ea3a9c76d0ea53ed6670847a9f671a8c3a04fb189d2014c19d46e98e4a1ba2351c76f0d4503ae07582ca8d5703a40278271021919be33786aa9f5f0c441ad4fa786220d722d4c3111f4d09ae13584e70b52176a7d6c4e30abd18c631086309f5714842c04fa98c52069c283850b0cb13e9e286835c9f4b142c0d24fa38292069a7d0c1dd04693e7e23e84288dfb12241ec867d8cfa1bf27cec31106c13e6e188850d06c13e660a4850d034d3e5e37386898ece1a227cac77f0df91d363b3874c9f27189c3214f918ede1b927c7c50d03493e3639387138efe1c4a37fc6970e5119d633a86fe8d771dd435d467d8cfa1c9c24f4f8b9ebe1ca238bc7310e2d19ce33987148d531ba439286a88ca718a4329400b8016000426783210a2e3e26372876f0e813e1e290855c9f0b140c2c04f8383ba08c27c0c4bb097e16027bfc4af096216027bec6770ef13dee04f852b1eed3de60a5814d05953dde0ee82069eeb189c17385590c8918d631086349ee71b6c34bc7750d2d3dc60ad82e304013dbe189831508f53db61f684409ed709447b4c1dd05c60b2a7b3c12902611cd67af86da8dbf139419e45898eda1ab22c3c5870972162233cc6790dbd199e333873509593d9632587850d831d6c36046bf8efe1afa7b1c0e900513d861fc842a9ebf1dd43b94f5d8efe1df27adc09f040d3d6617182029eaf0c0c7aac77d0efe1b6233bc6770d393d4e09482d30261) (q (ReplayFast.packedGroup 6 0xdac72747698a1a0d7a202cf6f08091d9e03090488eb713d4826469389ea1a4a3abc4cb20f11d2627a8fce8e7b13d4847473b82923ea21a8c07b06a11ce602b90be8e63016c839472f80d2422a392c30920a51c8e0348f8e8e4304fc7e5471f8c423f8a370c6271fd50ebe1f083ae82ab04fc0aa4153827e054a0acc13f02b104ce0948132825b04a4096412f825204ba18fc307063d0c961838324831b05040c64185828206121a9c30906a506260a08188830f05040c3464d8c461932324c6230c91191e3118646869f0c241a746378c4218da325c6230c951a7e370869e8e0f1cc438346d78e621cba336c6d70cd91a2e36b868a8d0b1b5c34246cd8e4a1b32335c7250cd51bce39286f28df71d6c37d46f78eb61bda369c7750da519ee3ba867a8df31dd437c47098efe1c22035c77f00d51b263ab86c88cd31d5c334471d8eae1da2382c7670e091a1e3b786868da31db4368424f8eda093a332c76d0cc9147e3a4851e895b1cf4256471b8e7612b238cc7390959119639184648e1b1c74232470b8e3e1192384c71908c91c1e39084648da71c6c23243f78e1a0fda368c70707ed1b3638583f68d931c241fb42b58da60ad233dc6d10569093e364824e8cd31b34127406b8cf601aa007c669001d1996332800e8cd719ac007466d8cda003a753c50100d23a661e790209ce3018c84e4e5180d241d214cc311053138ae18890429bfb051c81b44d78c5640b20abc4d702ad349e03490229a4b0c4c7ec46438c4e190a3bec1c11fd91dae1878fda8b5f18ac2d746518c52194232ac6290ca9195e3148656834705240d1439986260e620bbc14702ed05d60a3817482e3051c0b84173828e05ca0d0c14903410ce61878338867f0c3c19f45298c5a14a2320c6270c8118fe313863e8c7b189c31e435f86220d7a0b7c14702dd191631386448ecb0b8431a433b861e0cea3afc07b1f491d2e28490b28e2b0bec7f246ef8c523f9a376c07f1f311b961878fb08d3b12047ba420b858a0b0414940a984163adc05480630dc90d8601484bd03450d36279830920ca0d32105c20b06c21a741bf8ec486b7166c2dd420b86b63a64763836106fa3ac4267836309ea082c7e88ecf211e018484a435b86220d84105806f06b6112476246e58e2a38aa365c0c900511ab628984a50ae10cf62d28608831713d40a0900b0315082e1b08e710d5a01c410580db1c56017c2d480a8841739c4762836106c60dfc19e80671d6d081610282bb04151b1e2fe86188bd3119415a85e90e411ab67388e9900ca1ab41b183611d3201940548073024239440e890a28d5b0cf4762469d8a1a0d84348c0731f4d0cf61b080a91d8e43241248ecf09e21a44765833d1d323a9c349c1b10dc91a461bf80730d1b14147d3433d86fe01cc2d4424986fe0c44223829884371bbc810413189e61ab47dd9038815302a4762412789c24222056c2f71ed502a686480a902f23b1c75b84f303a202b41b390931d6102b676380a9036a432475b84f306c2349c692900f211e40e472881211ce20c842058eb081533b1c75b84f306c23a64038812706c60d9c7628eb12192011c82c80951d9a06a475380ad1ca2099406e80db1bfa38ac04b8ed10c1e3b3c2cd80a90ede1d0428940a9806a0c3c343875f0b76101c07e80a9067102b61b08047012a06a418790c91d8e349c69280f508420cf419c84e107363b2428987410e861dbc3b380dd01b61d2c34386cb0d8e37f47159087012e07c410d8211015a0924055853b05a60a9c1508007000a12ac098824f0d3a0ad42f4c7310da5049e74c868d1d8a3a9c862812686a303a484f41279d9e3b4475b83091ca2403476381c720721cfc3b686ed20a639c4279835308660d8403880e9023e09fc3b280430c223b342cd85e9024e428c22e8fe8824f3b1c75b84f30612394480681c720721cfc3b686ed06a610cc1b080711ce203a408f818f1d8e3adc279830906a20d4c24683610106349c06d81271c561a44349909d0efe1dac3be872b0c96128417782f515e91a3674c836100e23adc76381211ce23b1486490ad034e3e9410681a9207204d439f8e2b0eda037434690a71bf943261b08ec7099a133c76690591d6142b67538ecf1d8e071c7688ec51d8e3adc279830906c2184476684cd04ca430c2cd87410e7e1dbc3b6875f0dda42b42dd83531d62101c219838108bd1ade36b86b6a0f3071c28a4dc5836a3712356c14106121ab4376818b20f20d4a850c433023d427e147811ea1273b1c74c81b506c20744289840b0e7e39c43b686ad1b89421e1b090a10489403e80683611d8e13cc0da85170e7e1db43568dc51ce201bc0749086a01b0d8476384c9099e427a7e7c1b102823f3410c900c8e2b036c1b046e582820864807440b808e0e04827432389263f3a190c03d06121d0439f876f0eda1b94376832106460d4c1a8840b091a0e3423287150881423e0da90252017402c28b4fa582920a3c7d2470f87123e9a2d3c7750e1d10162d3847b01e210121b0c3611d4d41b61838322a0bf05040c54dc5828213d484741a780f6052414781a68e8f050482f43618e8e3b146e2906d0e8e0c440ec8dc51d8e072409181251ce2394403e80e9023e0be409a8e2b00ae0d8471584ed0a12143428282931d3208dc1288217137a0a9c84950c788ca1c5638a876b0e39) (ReplayFast.packedGroup 6 0xe9c06290ab0e020f9a6fcceab1d4637e427a8eab1c9f39bc7c88741099e1442718c4270219387e7e78e1e869f06c41a74e1f9d4a0d3c75d4e1b874a3fc23b3ce1b06fe1d9a70dceb906fa3aca6fac2fb059537167c086089a4b132c2884a8f8a0a3e723efc0651b891db60308ec48ecf0e04757434f9a4a3b3a14cc3d31f3a141474f40c187a63e742828ed4801b02a400682990ece01c40608e1f069e02540218a8e869f06a4717851b0e823e4471680dd1be639bc71381211c36086e210845e81831d9c0388769053200340548df500be0d3c04a802b008e010402180c1079e281410d80e28dc7401c1f3421b838e048472940e39d563a8c10d8df88183017c75d8eaf1bf6393c1838e6f074e025c07186e30dce42ac33286890fbe02ac060823b1d490d3e054800d05321d9c6fa80710ed206a43b683cf011e037475f8121079e017c7188dff1ca63a4c1a786f10e0a0f9c1d3845f08423ad2749c43b1d253afe7188ed29d53040c0794e939db2183c76d4e73899a145a3b6c1a91d761db475c80dd1bf6146c3a08f9108be10847578e6f80723b0a6fac0710ed239bc04a8047008237d2737c0710ed239bc03183cf035239ca71cc4d920d91d9e14c800d0ece387c7118e2f00ca13d471281b103a22824089905f1a4b16246924e379f120c7a71ac11306a538ce210909a8ecf0a640548d1f03a2037471983cf1d763a5c7528dfb1f9e13d404b87669c671dd45024c2187ce14541cd8fd88d1f30840898b9c8797085c0c4429981520f2c14c8e2300e21da47494299801a0f2c70f80a905321a3a547c1211c350a667498e2f1c6601cc14c84f5008e416471b80951c6a0a2c0d484cd20ae41123b6c1211c9d0f2e54780710ed21a3c00680a90796117c56584210ed92a3e68f868f001a02a45658ec120b23afc3ba83cb050a3b2c02f905f0b121cfc06e8ea91c72025c54783cf1d7613342894ecb89ea140475d4ec19d2e0dac74e4ebf9dae0dac75f476d82421db2754cdff06d637ea547c2171d611a3e0548a8f0d1e38b2547c0711d951a3e0548ec11d521a3c75c83cf1d3614045474ec19d82011c0398ecd01293f66264833a9ce739cc7e5c4f32042418428d4c17881e305a736c475077d086e01c8ec309e6086a6facdf51ce639bc73684f3079e018c01c821b1d853ec638286e69d833acc1b88ed29a4b1cfc28dc51b09461462690c4250dbd347e0398fae8d1f3aa40d68e9a8bd3125c09e4419872a02721e8cd2308f50f2e739836b1cdd04ae33586b4818f3fe42519020801b106402080470056005403780a91f9634947d8811f04fe031c006875f025638bc7148df31c4e13cc7618f911c4a1d040e38ebc82570f3c75d8dfb1d5e3b0476184f11f223b243a08518801b010c0208047005602a40068e2f1c5237cc7138e231d861b8c2c48e5103623892006c3cf07960f4475d8d1f1a4237ec7578e4f1d2e025c1838ec30282018437186e70cca42ac34480e701ca0034060812b043e08842f440c79f96106405480471a4a28141558bd88187018c75386f10d1e030c0638097042e37e27e7cebb1d2e06c47524d2580de34927e5c08f08313eee6fb83a71d293ec60378fae9f533e2475e4d259f5e2b2e5658ebb06e23aba04dc09b076a34927c7cebd099e00f43a08f9120d93b4627990209d9f018410b84f503113af626785149d2738bc1b58e289c733a941b58eaa9c6738bc1b88e2687d313cc810900707d12a3e03082170312411c0634419883202a221ccd2720d6394220cc06f012a01bc7d781a908723b4406e81d1029238e407483510272047c09b828d031e065c22f903b0846106420e825d04ea0af4171847b1ede00a41cb904b1d9e38cc5ec8aff1c622a3c11e8eaa9c7301bc7688faf08723af47c790351d260f3c3078e389f1f01bc7d784391da23af406e81a91f1e0f3c7178df31c3638dc27980350a321d047c890291d86389c82c8e35099a09942cd85bb1f33101c22f4ec3874e3fc275ec0dd0352393c6fd8ebd006a3e643078ec29f333aec76084f10a321d047c88ff11d5e416475f82651d9d3b4621c81a900de3ebc7688eb9079e38b22d2c61d0b4a186a768cfaf1da23ae2749cb9d05422f6221cc1a900de3ebc0e88f9908720f8c749836b079e38ba749ce931d76393c1b88eaf20b209e475f82651d9e0a3c7d2cb5105422cfa7ccce9303520d4422f903b0842108c12e8ecf15970dac1b28eb4887301bc7d781d11d2606a47d2836b06ca3aac7178e531d6a416413c8ed704ca2dbc7cc836b1db210e430a8b7116e6197c5bb8b4b0bce0bbc59c849d031e1c9c5658f5d043a192a7d2c06f1f5e3a4c75d8e4f06e23abc82c82791d7e09947678f99851e2ce41508b4a9d9f3aec75f84cd1d8213c42cd845f0a26101c767477f8efe349a7c7ce311c5e3b646ff806309fa025c81086f10d1e030a718c4f30a321cfc3a18ff70e0a40841f38063073637cc1d383a91c4e3dac7184f75899a146a75ec39b074e0ea47578ebd1ed7138419d4ed19da613cc28c873f1fee40840318e2c9d9f40ac2dd4ecd83a23b2e3b48e929d933a940e38eba9d8f071c7544ec59d4e140410b877e9d6f09fc3044e33879e0f347194eb1818a411c0c44e939d720dac769477f8dea1adc0c447758eea3aac0d68e9c8eeb06d40e38e928edf141c0d1476d9ca6))) (q (q (ReplayFast.packedGroup 6 0x9840a94fdb89d23f6a735c4491f3900ae0158f4c9c67012c06f4e1f834602b40d244a5809e139c1388174805704c401584a50a0e387c79d807f1f3a3e9c1c484491d2100ae70f8f3b026237c47258f0100ae00aa1aec04d067100ae252850700fe0d740988df103923abc0988df1005600c40178edd1cd613a47a5837b86f638ca70fc1311be23c040e48e4b1e963f9470f8f229fcb04c46f8836f1e020724725805700663f8e2678fbb811241443a290389c3f04c46f880571d4a3b74279836f1f760e6c7a283cf1c3d3eee0988df11e9e10847a28e6b079e00bc8024fb189a216a27a7c4e900a60cfa757c0891d5741447554ea589e60dbc01884d11f753a467528e909d2f13442778eaf0b51146601680570111129628c8fe31d223ec42528e171e9e3d342778e97026237c47f2805500b601747758f3b1e8a37fc7918f4b08920dec3b44fe59f6204c46f884a51c2e00b474b80889fc73ec40988df1094a385c0168e9700b2022428ccfb11e9e3d342778e9720a21d1428c4fdb80a6426a7ecc02d0d053eee81980889f633d3409885711be112967a681311be212942b8c3771e8912967dd8e97026237c406c8e4b00ae022406c8e4b1e9e3d342778e970cfe41443a987451e0214542528fb10ae13eee7a78f451f760f4c06c8e4a9f773d3401581311be200c476e80331e4600bc7358fd91ea213347dd8f3b1e9e13bc74b85150e861c141f3839b0dca0dec7a54fd989d21094138833f016e05da7ddcf4f1e9a13bc74b81311be20d0402e8fbb20424014378802b006200cc01787051dba3c8c73584e91e8a3f3c1f38c21099a0e6c1c38f5108460cfa7e7c4ef079a418a7e5c0511a413eee1e68f448e8f13ec3a34fb388663e727d4c2631f513ec61e98f449f53136c0ac4eb389f200b47594f9b872614a27cbc25105293b668368ed78dd61a140444ed5824a39aa769d01703113b2e27c8eb3879a4012752c131024637c274cc50d03453a5e0988df1038a3c02717c36b0a2916a601b81ed1fe504c60988f4c86430194142905e82633c042d48eeb035a3d2c27a81311e7601cc1bf8e2f0a261cfc2c4832100ca3a4474ac4491a3d38be7a584cf099a3c8c82c8f50864313d40c482191d2d04c676a8f4b02623c8c82c8f51099a16a477584f51e0206b47598516826316a4775806909ea3c040d68dab1b5a133c1b3903903160a14748832100de04c40748e6a8b533d2c7808f4d038e16a41bf83811e763c8c2678e2e8e1b1c4438645a98b52073476e8e951e96098c7a890591e463c047a681c71e8a0dc428d87411f2239bc7524e959e9a16a40e68edd09a201c476945a99d2a01c48518e6b0b5209941308f511dba011427381748b5301c47808f4d038e025402380451e4616a476e4e959e9a3d2c76590591e4609740388f01038e133c2d48edd008a073474c45a9899e01c47668e950b513b2e12e80711e023d447658edd0372136c7a68e951da73b4c2d4c5a91e753b4e76e8f0103723d347698ed586d63d12769c4f320721d0439f86a31fee056400080372042385c06b8e4b079e3d12766c03f06ce05647d990389d2b3d2c1b1837f07023cec7919039007e3a543a04ecb9ea201c47a58f01008a07347a681c7099a3a667658f3b012a38be2798f4b06c60e0481c8f451e461cfc7178ff71c2e035c72580631d313b2e0e6804500e20dfc2868431209e068c764c25105ee0a52763c2452026146a762c4af1f4d3b0e02280949d830b8c7bb4ebf816e0f02759c73f0b123b3c7594eb99e021db47a24eb580e20252759c0db1c953abe35187410a293aae3a2851a87d30f3c1f44ea581ba385a751c1a5034605d405681729d3b13a40ba4e9b89d205ca0b7c04502dd3a5e3468f4e9d2b1a8c0ac43c789ea06dc0c443c1878211ac1e3477f8a0201a410c83cd0efd3a4e2a985909c5f133c85d8e6e984313cc1b590210de23fdc382873f184138b61168e278a0e3e8a365c0e90d953896116876e9bff3ea47374df385f20a522d6c4030b5a03ca20ec41d21691d9e12e810a818316f4263400d818238b4060800d0702389c71780a906c603746f98e6f1c4a3e440e380e38e82146a060c0a9001a0d8c06087670702038c75a8063079e394c06e8dfe9ca700e41d380c69bf312743698728818f0f9c38187011f223fdc06340e380c60f3c27990211fee1cfc6fc80e28ecf1d9c7694dfb80c639c410e90988ecf03043b3800c9bf3071c28d476780c602a41e783631bf5091e28581a281870a8412340c1801a03041bf80c30ece0d8c0548ec90a361d047c88e6f1bf103060608eb89c5307942634e238b1a13aa70fc6e3204115c610e85709bf73b1c7e58ed2853313cc2679062818303040388f9a81873aec1bf8ed28183030471180a9001a0a6471485011c4a0d8c71683811c5e030c71342999c4a0d8c1be8e2f1c4e13d4061c1b11d7a1d047c88e6f01ba37ca060c00d06c602a406083cf00c6030c74d83811d3a13cc81086f10e0a037414c4df78ba2109a14ccfbb07cd038e06e80e2818700341b180c101520f3c06e80c2818300341b180a901823a5c039837d05323a7406e8e951f7637dc1f38fb11cdd0d3e26a8097007207c40558f971ff10306054800d01820d3a6fcc0dd1bf50d3e1b18e1e81830d8c1be80dd00e637e41a7821700c2030475a8dff012e) (ReplayFast.packedGroup 6 0x131a8a7c2550b823f5a191c5f5064545361298028a24b173c30a460588fa0c9c89284268c031814300514b832203541195149a27200440238f9d070d451e02683889c533de471482caa28b09541655143861e0c441c15141865a17642754209841209ea89fc2cb1ef20784263513d8e7e3fdc738513b809a0cfa010c021023d44e61c4838300e63e7289bc071034144d60b38204a2671d742dd5131892e0c0432c512f8afe131a300c601098d44b60f08f9aa2431174890512b8eca03d42d8842ca25315f47cd512785f20b2a892c4750779448e0b181d8a2430c9c216511f898e446c0ce8292a23b094476e4209858a08222d9c5b30e6d446e2f885fb098d37ce1288df2a233056c0ec511785c605a488ac1dd0405444e2ba8579098d394e1b28e529fab188c7ea50eb86d643aa27dc06109f5436627a90d89f9f0dac7e74ecd89ba3b32717c4f31c5d0a661b38298a223121c7b650ad89de34927f2c4cd2159385e16c8e169dbb0b8c76e4ea580763f9274bc1bd1d2d1b460e18ea4879701841e546cd861a1b32364c30d0da1189618686c887ef0c341fb424f828a093a28fc6250a3d19a60a28668a10f0b748434dab85e636aa87bc2e521ed443e170813285af01a416b421f807a087a1bdc05106f53b3e0d88ece8e4b019c39243b789c60eda74dc0531d3537f60298dfc9dab0b8434b8f5f1ece3b543b2510d81fa442e1708f66a213063c7b24dab891e36aa883c5f10bf614fa882c48b0939440e243849ca20315ec87fc65f0ddd43f6660847aa1f712747e9cfd30c911ae617b86b8a1f3125c180865488cb0e3423250f78b9618fa6f8c2e31be209d287ac2e302b637c476e50f3886a1b4a841c5f3210543c618084970dde19542bb90828bd30c042f443b7809607fc0bb43b387660edc23d50ef89be42ca876c06f1f7143ae0348fcea1d3177c39b500b864e0e220c4d00b0311439e142818aa1cb172432050e3816e156a7f9c03f09ba3fca870c05b0d25437e27a8514a1bb0eec1c24e358b123fdc71a8e50a1b7133c7fc4eb18096138c0ff817289f7088c27d83d31d61436626581b70a29435e17086369d3301fc74c43e986d60fa2759c36d1d65429610c90a50e8d43560f88244a1a70e8438446a98bea113a2b8c03f09ba1aa42b84d1f88a6347a868c367219f13cc75e46a98d523fe2004c3a7001143361be8220a197196c3204dff89e60dac6ff468781b608ba004c36500720f9c729870300121a1c05550c9879a0f9a862c5bd0b5d43067f780aaa0d7013c83544bf897e1582752c05d1d4937ee04b83d51bf542fe2c6850321813ec60de8fb0a17716342ae503b80a240ea85ac05d06a542ce2909018a15b13c428b50a786e237fa84fc4b90ac1427614389d09f77025c0554ed780ba132c0e4836f1f751d3e76b8ff8869f0eac1a746e98e9e1ba47fc509981b608d284ac4470529424e0498384a11f1164227508b80ba3f8a370c47f05ca1b82844c19103263e72843c0a7026514fe29f854b098d41e624a85fd023a114a83ac117023600a2839c48b0c4604a4369506b84e24112832c1e30469418e1878313077941862a4853d098d170e2e185d5098d414e7e9849ca09b121c2458c08a0931bfc24f4deb9e2637ac1b48f26852f063c1194195832a0a5a823c3ed0825410e168823d20853c0615d82b703223c02822c4e702ed0e76231839d082108de2fa84930ca908ce11b82c10465392e725871ea087076c0fb50378a9e0ef281ac18f052d40ce7aa8648a02f01dc0d047698e961da41494777a02e1dda816c4e302e53b5607a8ed482e3138c0b8502b8bee19527e4c65f0af63f22811c5cb0c81405e3888412a027066c7b2500f8cd61c6a806c54d0a82131a803c2ef0c91401616d85b70c693fb61a0844e9fcf02cc7f34feb82b609ca7f3c0af00513d8e0ad81ce9ea3094413b4f4d88e20f0a7a5c4e121353d160ca82909e771cd431b43ad871a0eb2791cf5d0c953c06067822e9dd70b8429586369dbb056c13a445187f2114276ac5b104ed3ae61c683da9d2315447c94e4b8ef238e636b84989c5b154c05b82069b8b140c6e24e258ada192a70bc0fb1ecd37c616282028e0f1c1c3c34dad8686110a6d5c5e70c91348606882348e2f1c5c3c346918a121a423b3c5dd0c911ce627381708e63109c390c0511ed51ae60c7822e8d0301f47d7457189ba16a228cc04502e50f1e03a8f6285af14040c4424d80ee38b2110c0790d19087e2078e3880573a4409a802a826301dc712402b8e6208840988df11c96015c10f8f23006602243408f911daa3a4401584a320da3fe420390711c2e0e9c7a2402b844204c46f88e4b00ae087c7918033011219fc2c4802b1dd60f2c7804221826237c410f8f2306e63d1210fc02b1dd604c46f88e4b00ae36ac6d685190e623d343b38edd0062087c2b88088843f134401884f500ae1a0433f86a30b121c840ac8739078e417c12682d7043e088436786b903ed1d9e0158eeb1daa01443988f4b0842392c274837b21363cec1b18eb88e6300ac7758131036637c228ccf4b1e9a3b5402885191a423d44266802b1dd613d40988df1036e392c210909b09d23b743b386af0e611d9e0988df1005a1a8c3b381588a330d8c0158eeb026237c47258f4d09ea06dc28c867f0b121cc63988f009dab04c476a8df09fcb)) (q (ReplayFast.packedGroup 6 0x46ec8dc501780ee405a949c2e11515480600a825302064802754c3fd1d514a461ba8f10a51f154490951bb838a46ea6e6c61104ed37266e68dc8a51b0b4c0995287a50e3c741b48f2ca517052c101528986ce378a943c36f06ea3c120fac2d503e94a162718560a5073f6c1e052818a1a14fa80bd017048e3e5a709c1ef03da384a93fc1c5038e37b287dc48b21f537360e381c5035a373225fc4b3097d49c60a39270a4fb02d40144ea984a63aa293dc4e30a31427e257909ea4f30b1415d920ea4ef176413a52759d3610a41388426a4e70b8c13b513f85c644fa938c149039d49be7928f3d06de37a289dc4e1227524c616982d105aa24c26fac62904a237d2770c2c5057609ea6e9d09b078137266e98ee1039637226e9c1b3036a374a8a6cf79229a0b2a39ac2d50e6a467221ec6d709410086243843c8037006c01052218b7e4882936d0871ee73dcc8f151e58602479291cc47f247140f611d81db044d05c674d8171207a0f02924c2e10d2e3d7c8878637013e4922935c18f04161ae2934c30122ce08dc08f45c78aae171c31f51e58c523de48f2526782a227f28fcc2f323f1265607d8994a4cb125482d526384ae4422930c141216e061a92fcacf053a2b8a1dbc3b703b1497616a8636a4b317bc92c525b8bde17e480652598bf214fa92bc44b0c111dce2848772a4ab03fc82345839f0e14842c1525385ce0b2a928c1750409493e0af8204a49b138c2ad410f860218a47bc810f1f2548fe2fa923ea49717dc32c410f8a8a043a1dac47d08f60ed421752498a5608127c1c18f05ee3e0a201c4030b5d491e3079246867b186c19e861ca48f18442d7500b88ba402a8fcc48f23f148d67b3876501ea48d24cac0ff132949160808f7d2009490e0a3814903a1439623f90e4a36b320c8da8b2885030a041134583895e160a920c257052948fe22c905aa47b420c8cdc481233548c60e8923103ad48ee2b18238a33715542e3863c8c870bec8cd40c18902190c32085430aaa030291cc5c90c7948de32d9166a3af0be48eb51f5858a47d2919d2330d7148d62d88f60a4670b148845231808a4112917c18f041640d409a86b8a45b117430e428d851a08ba915c257059548a612c84d78b7e135a913c52b0781040616c81011ecd3dee17086971ebe443c7bd8636a44b17748034e9d80a63a72911c7790cee385a910c5cd098d18ce1708633221d44be2be912ea43f04642f4521d89a2056290dc011021148667f49200a42f09dc0278274a42b010c0e7521385ca175c23f86449f3f0ccc0828f9e878b11f41e28475085d484602383c0a41f4804022827293df27bc5cb82a313f9373e0da8dcea41b0d541c34ef5879e3bd2905c45707f20c9c7cf52098232404a903c4df0ab948160b68278a3eb193c8fa520382960524118520184e647840b951ff89c615728fec193046547ee2b18646a3f3179c32651f784a2173c2e0911ea0ef18b483b51f584560a4a8f9c3f908ae11f41938426a3e3046408a8028a3df47a48f6c07b045d47ae23e8f60a28b18ac8a240498092012c13c51e9846a08bc8f3c5070349432e17285cb21953ede23e8fb6a3cb12043218543021d478e1688302a3470be48d148bb917622fc014502b85f640aa8f0c27309ce09da8efc07d023d3d1617c8f44a24f0944893517384ea138c8a84fa383a207640388fa283ef45cc0fb500f823a46f20fac2ef060506060c0817f201d053e0a781f49ec311647b0414f81ea053a8eec4950279476e2fb82948e6b1cd418151d988fa0ef28ebc495023a04f28eac1c11dc118ce34f8632a3a715dc32951d18a1618528e7c2d3239b03f47b351cb80da01c4117410f8c4e43e437784970a06043a8e4c0fd208d471e25e84c10b01471600c80270211470e2d8827487ff0ffc2f791c18b82454a6e3cdef037a371a8dfc3671bc146f61288290a30b0b848c246338ef618ca8ddd1b9038e328a8dccc99039635528dbcda5038234d28dac56d18bd09a613482caa3671de433b910ca36309442fb8292a33f467c8d7c06f023d46b60388246a35708d41178507235301c40d251a783b20744817c071205d389e0388e26a34b010c13c4f4582323d1288bc54d222d468e2fe811d052946861d48636a32b09448c080ad0c5646524f7c2ab054227ba80ed01d0b75069e24b8301034d467e12980e904e5467616a8634a337181c32c5199839a08ba8cbc5510cc243da8cac251015a0bdc316911ea3273a6c13c51918a0618228c7c15b040940fe32d85f7207e19028c6c5cf02c609e28b0c553040943c6377857321e1043e7b7810e834f069c8b09130a317153c32151898ac617748984e25892238920a7c14f04f1461e0a6914ca30b18dc7be910e9e9b119c7a651838c5a0784165518185c605a42e78274a2ff158c2c8517d8b6209e26f8c15b0a5616c46f8517b82b607428bcc2531ed145d617091751ecd45de2e78618a2ab03548aa51759efa1d92821d04322e71af434d5171817a17a28b7c329078145b603d81a2a2d7120c23d51698cbe459e2fb90f8a2cb3dcc1815163864e0f0239dc5210405069e0d3873b00ee17a28b0c24d0e76457e03d813ca2bb027c887515b865244e28acc2c5057638a28abc2c5057609d28aac0d30051454e12a85aea2a309d413b8819809e05ca40ac8151032131a478c8f111ea) (ReplayFast.packedGroup 6 0x36420c2c62d0c52019419082850e8e13b40c292df1b3d030e21c8ff70b1207340d482c3058e1cbc061829106a613d41af83211a190d7e76784f506be333c2d18d17050e39440c38d0904320dfc1108d128b4718a41248d0900d20b5c80f8747041a10cc8338d1286bf13d41904353839a0b1c16180c3052210e47fb862b0c52340c1af92d71a76019c39283532042352421986090a0635141e68d3c86bf030c0e68d03058e0b0c14881a908721cbc84082c906be14242828d49046235141448d3f06fe2b6410e8ba086bf1a1c03983110c5a18ac0a384c709ce351c2d18d490512166c2f5843306be0dfc69f468789e2168c6a440c38352073428d87411f22030c27684f517464b5a061c1a9039a10e439785890c5618a406186871d9e417c13f8e951f32142422686089f333fdc0d485890e8e417c13f8ecf08f218ac239846d0c5211dc7cc86090a06036c7da4f9988660d4c06d8cd89d2b06a421c8589204a036c6714687818606a40e684390e5e3fdc16182c71d2a34ec1a984331f661a1c1498f988d0f18b416482c30c52140c343858a9f674b545d04f99839a43b467581a90a361d048148f911a9234fc0498fb31a72133c01e8f9920d93ece7ed9059080e351c266859b04ca16ea74ac1cd1d2a34fa5d1c2c7058607342d1829306220114316862b08da11dc0a39261098e34e427381631a8e087c67590ed01d2112471845a3849234fa061c0c30b46024c3a545a38352073421c872f0b122e8c06d85a29747073469d80631743036c66940c38352073421c872f0b12030c06d85a31a76018c66945a39d9e01a466c42159a7a01a46b940c381b6030a0bfc0930441030e10a81a9039a10e4397851b0e86404416482c3045e05fc0d480c282ff05fc5d04215858e0b0c0e68293000206a421c872f0b1218b41648629042a08bc2d18ba11d9e08642538ce0974318b43148cd3043a129c6a2421586220b1c16181cd052606a421c851b0e823e442c4862d059218ac0a38215030e168c1188505219a131c69c84e31a7a386c6a145a381262b6210ac1a9039a10e4397862d0c52083410a8d49043236c4253c5050b15085616382c3039a0a4c3148215012608845d18fb31a89085604981a9039a10e4397820f042a086416382c305263a5405e83410a361d0485790810c3e189c314822117422e8c64586190b622e743408491080610cc3c087850bd63d7c33a84ab094e168c1ee867b071a0b7c29d86308e5f162469b87df1a0a1cbc6ae82871ca2353c6a98e9586fe3a527d9c56d17391cbe2c487df1a0a354c7fb85890c5209242258d4f05ae3944693820d04fe419c6ac83cd1aa110e60d4873f0872146c6aa44398e7e07340d4851b1a823ecc6bb92e70e5e0a1c6878439026a4ba666e83cf1b094b9e0d4873f0a364b966d18d9125c7183c6d252e18a06162a930c62d0c56051c18784e9098d3ece7d98da31f9b09246c84fb3839a3f346b38307062235040d4862d0c560b0c31482c7028e177427f828705264b7426384c909c6139c6ce8da10b3649846cf8fb325bf08342c54fb39a820a1c27f80730352061c359871d1f6617aa930c2190a3a498296ecd41050e0b2416185050462367c10c8ad925b70dfc6c84fcd8622350431682c908f218ac23982c308da0b1c0a384e906fa1dcc2638da30526141414382311b3e086456c4f75862218b431581471eea131c27685051d7a3f346b54f7589c6139c96c84f51eea351a96cc7571ce636a296bc4f309ea34ea96acff70b123b3c6a28e711a754b4e6bb8d6706d2328a968c4cf099a35b2967c0610362085c0c452cd86ca0e9426a902100023fe2736c47d1cda10ba0c4c4f503110a36162828ca5971b5c24e52c981fa442c963c6ff22053da61718f6923061612962c06f214540261e58fbb0d121ac2121c06904321d1c8048242a153016c0d78088888b431c222501f8a02407a374c3ab00721ba485452c38f023d7c86b5165a2ca3d4a819c2ef091e40cc0fa52c1854227c295fc2ab13bd4af62458e39200d4aee06e83c09fa7122c7e952b988fa109a90dc01d24353e2e824812e84130b8c0ad8208893312647c58764a44f1ca434b8f5f221e435c04f9226a56f122c16a849f0e4e1ca47ae8f5f200e18d42ee85b10c314a762e5929ca47b153c95945438cb648e487c854324794ad617f865282a3054405452b38cc248e2958c45d070519162a18f9a8ba715542e986448eef40142db8776a5270bd487d43e980c60fa2894c2d32525171e17385c69c4b0794894440385ea389212dc25b0805031e1b280c68d9701d436546ad89de1ab23b4c07d0ed14abe099899c9e47122c791849ca513112494442eb85de0bb41758ae8a5030c440a492809bb7376c1b88deca55b09d47e58272a5570b7c31a52a985ba04ca0b6c16d09d54a9e38f8924a5270b74949436182920d82952d08714d5476621091d8a5471a5c88644e589ca0cfa950c41f04ed3df67be871ea53f1a5c887809f05c6081c1628ed49eb73b5488782c51eb54a2603e835ea4ff1434263513b877644ea6e8d27f1dfa072c6e85287a50e376c9448deca53b0b943224e399c721e1a7e9cfd3093d4a6e245910505de3c8e7918726a533016c3ad529789160bbc7f040ed81da0422945c14725154a5622e838686530e141878329098d46ee1778fd4a373)))) (q (q (q (ReplayFast.packedGroup 6 0x36447358d0e82bf05fc3aa8065035218b423c862b08da051c6518c9d0622143493084c71936132427184e702be058c1838ca51952146c3a08f912052328464f83bd1c360e94003831f0a6e104c27884f88a6f189c25585370b720a9c5f545378b6e14bc52e4413a15e16cc29b417f80ca05fc33f8c9b0826327a341c44b1a2d13e6655860f1959104e3aa806502fe328c26784f909e606a471790a70e821cfc6478f911fee1a0c6538685259a104c2718ca48d0b141c3168629079e162c1168c90882713cc31686271da24b340008ca50826436a341c06502fe328c26781a91c5e1cfc7fb87411f2213cc8538c8f09f218b431383cd1f9e4b340008ca519fa436a209c1ff082519fe27c875500ca05fc65181a90c5a18ac18784e924c240642858ca71956146c39f8ff71ce21c946488135192513e6032817f19460d048018c9e84e31084950417f84e205fc1e5c36d1b0905fe3aa827100ba0d04316862b07960c3c27490191b3e13e437886f50e0a1a140bf802f19ee36442108d851e9e0e6c86444f984e21d541e592610a16368c316862b061e13a480c8d9f1ce21c9466e81351a1d0f2e3aa827100ba0d046b3803302fe19fc7fb8c870d06367c27c83cb20411a0e02e8683204213f43864c8784e23642386d2e31b451a0e31686290a0e162c11692e888270e6c2b0427183520dbc28d875504e249842858199032e18b431584e9061e40640d4836f09e61cfc7fb90b508661d14828841306de13cc02e873f1fee40841e683cf0246338409a8d1288270174044802f0826047c0748cf28827342c3928d8c84e31a0c1b784f300ba06a430f8d1f006609c46468125082509c60d48ecf04e200cc1b784f300ba187c0928c870827434414c87410e7e3e447fb8d0d21b642d41f68413071a12343864ecf89ce18ac31385db080e3a568688d499f12343268fc6831ada04940918d6519de341c21186aa9a2f18ac314850b051e1822341c36f09e601743aa81a90d0639cc39f8ff7216a4084219862d0c5204940918cef1a0e0d4403d80e9023e04d4917819719ae162c1ea8d6a8d0706a41b7805d00661a0c8614d0d899e0dd483e4cfd8736138c5d1c1ff0ac11d1e6a88ecf0e8e36246b9822119b52b6628a90b921511db66a08d550c5a0b241618629045e33742c5876d0a0a35da3efc62d05920b0c3148505044208bc2c54763a4c214146cf81e900b642946aa475580ca075a397c6630c291c8e074906b0c3211248ef417f80ca06a4044836325a604947ed817f1b211ace016802f19611ac682b907e8d5b0eac7fc469182463442343c05b0e79168e0918d0e894f111c304421586de0dd46b0417f884233da095cd7106d232b2061c5e71a920a1468b406583520734061836302fe08540328691025510966b283711b0504ae5d08363049204ac9308fdb084210942538d08884b0924095905906d6061428192d70c1e144c39f85891a9601a43918d050e8e344a095c72f06ce168a032c21502fe030c1b181cd035201940958ccf08e611dc22a8fdb20b2101c21084251a2e048467e4425857a0b1c13b82c305224b5c2128d031a7633ac6a382890876099459e4425850e109468a8ce71a121334132859b0ec63942212c7df0d661c74212843b094f04846784425850e189c0908bc7167a17ac2da8cfa82570d8c5d18ad91fb634240908cf1084a1862032c21501860d8c23984771a3e08540bf80c3039a06a40398311008a18b41648479058618a41638477028e037406d822f013a00a407080f306f60194253868680cb0c1c1b88d0b1a7a32fc66d80650fbe050401c809702551a1e69c8cbb1ac6335c6b5809709f50dee274837a842b030c1b182150d0e112434046878d0e030c1b182150e960c440bf81cd0c5a18ac0a3861909ce131c2768505035234fc6a98d991b2a35941438219099e415c0c34687858e0b0c0e680c306c608543a5829302fe06a416486270c5213a49308ffd09da14141188d3f1aa636646ca82870432061c5738ae90d6216247e187550e7e2b5c92f86ad07c64ada10ac17f018607340d48ba106c61a1c6678fdb0896108410a468785860b1c343829321da2e8410a8ccf999e0dac1b88d60999f35cc1b38d62842b4b5c1b1804505920af416384e91fb60cec82c840704ee05dc7168ccf06d636340c282151a7a33cc6c582870b36417c1328762999f0af4163827705860a4c69d8d7f19e235f4143826516811a1e3438ba0974735d41b38d64974335d456cc36b1b051a1e343872f8c1e3602343c36b0871168e3078d708873183c6c74185899a362a0bfc0c3039a35040bf8185050e4b921e5c3cd1b0906166bb82c3058e061414985fb24c20d7e6b383651b0906166bb8d551a820b241618d8501b608bc66e8217079e2b720bfcd55039a3504061836302fe061410c82171b3e088466e418581b635046878285058e0b0c14882c9045e06141a9c62d0c52129a0bfc1cd1a82030c1b1862d05920b0c31482c70e96368c149828702fe036c11784a7030b361466e8d9f07a62b720bfcd55039a350410c82171b3e05fc66e40c3839a06a416182c7087216240618d411aaa0614687835f1aee0d4c124837f1b460a4c96e928886bf030c0d484390b1207346a08d551fee18a4034850105ae394480f87470796083413f8e950866419c6cf43538186) (ReplayFast.packedGroup 6 0x1d54203870d08ba0a62386c70d194a3a546ce470d80c201647588c8f0e1a330a3abc0591b523ac46644755899e13646d0474f874a1d1e22e8a028d6f016435584a5063a101c0af80611b1613646a886b7193e01740198ed88e1b3524861431d80c20c743868c9f00ba00cc7f18d848e1b0c743558d5102be1ade35b8059094a01843868d848e1f0374103470d9b0e362c26c84f325b21d047c886ad01ba32fa356c0390d591ade02c862d0c4e3ac4271855b197e354435b8d890b1a363a35bc0611bf6036c66d431d8d560c7435b47058efe369a18ec3a7074a01640308705140e0c6c18e82990e1a330c8458c8e8e1b01647588ca5024641c4688429980b2018496280dd19860a646594705874e0164252804f068201841c28fe901ba33246618cb309b20a6603390e71f9e0a6465b8131198d0a666618caf079e0a6237ac0dd19891ade0af8059142a1adc0af80590c4e28740308a0308b6285c50c92c912211ade02c815f00c2280c1a083828d571aac679840719ee13cc35b90a719611ade267806100b23ac467c8ced074a38dc3ab46ab82be33cc3558cf50d6e184467f46b78682018402c82bd0c4e0b1c67d8277095a05d402283848d57016415e846d0c4e0b1c23b84e309ce478467c8cfb085e0e9450a8a1d0b6e275a33fd1e9226d16ce51f85378aca1fcc2d98a2a89933fdc2c4862d0c5618a43f18a11098e142c2818d391ad6349c2b682d6895b283c50385b713a9129e8dc8a0c879701a439e4357836641fa0afc05908f211b41df8eb1077901861ab806102be0d7e65183cb1aed085610a8c9d06ce326a1abc15f00c205fe8018c9f06de35ca030c15f00c2333c6bb815f00c2333c1af406182fe057c1b180591d361b940f482c3059201b4038822f057a18a4716858700c235cc66c8d3b1a9e35ec1e9835680c30b0c164822f0c52161c030828a86af085c58b428b85860b241178d550c52161c1458d3d19a635141e7821d162d0a2e31485870516336c6708219079a2c5a145c6290b0e367c10b83d5035a2712030c36b1aa2336c69e80611b1107fe1af8d7682ff0d8c0ff415f86c6057c0b2817e830b08644e5416580b205920afc15f030a359c0c6c14709d216e46a080591d3635540d78762830b057c1b18377030a06340e481b70516417469c428b828e13a411cc5b91a6d06360a38d6309d216e469e926109da144c02d873f0b120d043a3418582be0d8c0c28d6525a218446b8418580b23a747ed85d1030905fe0af836300b2328c64d8e9d1fb605fc26685d1195105fe0a3815f193613a42dc8c9708e60c44236862d08f21dcc6558ca306c63f6c203926109da016474e825d1942107c654859b0b7640a43a08513036232620afc3110c5a0b2423c862b08e60b0c2368629058e051c183815f099e0dd40bf85b90ee6131c2768505094e015403e807900e60d5c649829b0472324464b8cab194e0a2c111814115c22b74574818d0aca177c85b44a782be0dd41b1837103fe327a071cca7192e0b241618231193206c407141ff80b23b0a030c1b100c242920bfc15f06ea0d8c27384e3095e133c18382c3058e38ac762805500fa01fc0398c93192e32846528ca9192213d43ef8ca70a3a088c0bf8cab052201920bfc1410b360a2c25686b70319057e02c815f19460d8c0b2c0731d85057e1b98d8481c708644df40658c5618a428484a680b31d5402c836320ba01640bf8065193a35dc1bb8d7280b305fc07180591ae5038e0a387550b72058c0b284e700fe14340ff80e300b2057c0d484c90a6e06a43aa815f00b2051c2dc84e701c607fc286807f02ca058c26485a28a6f14dc0918d148a6f146c3a08f911a1a087c09184070216339a264cd851b161bc4679851b09473e2410f41ff81c601646b140e380b205fc3aa814709d216e46b9405982be05fc3aa814700b2139c2dc80e309463582071c1470eaa016427385b902fe13246bc8d7702be06a4316862701c60e6c1d3856103fe32f2071c4cf00663fe47c880e289931d540bf814700b2139c2dc80650c5a11e4315846d0a5613241de83851ac20e944528c1920321642264c15f0eaa05fc0a3805909ce16e4251c1231a1204946ba8cf1083e1aaa02cc15f0eaa01940d48147094614dc33f850d0b72498426486f500b214543a08f910d0a048c68340599ace343c01983a500b21d3a37ac07f0a1a39ac286807f0e1d1bc6236847701d239ac718467f8a6e14ac251815f02fe06a46bb8d4f25b21d047c881231a1204946ba8cf10cfe3584342c0331c3519fe23c846d08423d3c83883c28a6f057c0bf8755028e14dc02984e90b72048c68481251aea33c42108fe88a6f14dc251815f035219fc271816502c635a46ab8da925b21d047c88d0d043e048c2038cf92062344233fc5370946057c0bf8755035218b431381470b7235f46b08e730066429c3a08cbd1f223fc41cd8ba31af116e6316862b062249fa29bc17f0eaa18b431581471aee3674188850d0b71128e0af817f0eaa18b4315814709da498425185371aee367418885b989c6131a29bc75502fe057c276926100ca051c251862d0c5613c427784f909c6131c18883851af622bc2c68d8089f300ac0918d930d063442251c1a90946359c6b084f11ade048c683844d1a2d128e27684a300660e947fc8f910e82146c6bb807f0246)) (q (ReplayFast.packedGroup 6 0x189c314814702be35cc6b183111b0a00f40048d8709c6156c80685b90ee6354427685051a7a08c46c68d890362086484289cf13821cfc1aa8589138e179c0c34009807a07a46b180031ae6361426783070622018402c862d08f211cc23681470a56012c6c580091b12147427790ad0e821cfc85785391aa216440e387f30cce166c2da8d8d13be05a43b94009807a051c315862d000635cc1888505098e05ac0b48d850012012c0f4806100b2146c3a0873f1aa2002c27a8d3d1d320834763400b9b16358c7c8821f19e6002c21c8d82801736146c58d63099e0c1c3138d8d0b36031c2188d3d02821cf41438667001614b44f940c785860b1c149829500fe1bc2025c0031ae636141888d6300c2016431684790c5611cc236814709ce16e43b984c709da363469e84cf05860b1c14981b5050e1ac44f38c9f06fe360a01ecd63000635cc6c284cf02be018402c82bd058e051c0258cbf009e361c3568f910e8200f46c584e7094a1ce42dc920f1a7a436464f403d9ac6133c1d58307018e002401e8d82818f189c50e8c1b1b06072c1bf8c9e809f18b431392848097000c6b98d8500b2012c0b984e71b163ac46c38d63099e0c1c644815f00c2187c31386290012360c01e8a0f148228741bf845d073e116c64f8a39145a28cc24581230812431c21f403d9b1e00f43078d8c807b3f942cd84f10e7e00f44d887d10a5a199a01ec52f0a6a1f943334003800600f46c28009838e3542001c04f00b2000c1d283a700121adc6ce40098012013c00183a5074e031c02c82991d6216346664299809e000c1d284ac818f057c1a68d9d0bc2031631682c9058618a42c085870a0e08ba001c00900c2016426480031d62330c14c85e1195d000e2648009009e00f403080590dc636746aa8cc3000633740988d41035e035c651400389aa018c1e783e7018e1c0c3808003215e3e447fb90ab259a0314254823b0a751b8e00484c9007a01842f08299038e33522f0c03d00b204c42f086e31a6e072406b8c968dc700f40db81b101ae32622f0ccb9036232da14cc3cf0dc60a62264c009009e00f42f084c88e4b141c2c544c9899201646aa8cd502621c360da8d368bc3013c004803d00c2016426485e119ba04c40d68d408bc313cc72744c980c60f3c729417599ba33540d88cd2801300246cf8009007a071c6ac400982be013c1e6800902ea0d346ce815f069a12b601e81c71aad0d363168627249900262c8804f079a0164758815f0c5a189c271856103d2002401e834d074e12b21a6c04f079a0164758815f0c5a189c271856103d20024267803d00c213247fc8f91069900260048cc28993016475880390e1a12b60e38cb8869b0f34030870307cd05d61d28c32809f359c01e81c71a9900f60308059007a358c0ba8cef094a359c27992d1009e32ec28a873f1fee0a6406c8cd68533018c1e78ed0809f00f46a6809f00b200f40ba8cef094a013c030829903d207c48168d68853335b416482bd1ace13cc739873f1fee35c41a68a0d053226bc2c68206869b0d041c1860f08ba35bc3928fe91a0d05d601e815f0682018402c862d0c4e05d46b48eb109c6156c65d8d4d095a0e141a68d6b1bf6036c66b44ad85320d362c68d7085330a646b1417581ea00f40af806100b218b431586270c52051c2958d6709e6132c28a873f02ea1f8c5078a03141a14d44d78591069a132480c8d6f0ade34e21a6c06100b211b4313847709ce05a421784ad1ad905d601e8d67099613cc03085150e7e162407a83410c5618a41c18175095e0d346b785e11a72394422d8eb68bc31a0c0908d06869b00f42738d6d1ace132c27980611ac6145439f80f502be016415e86270c520b1c2b7834d1a7204c466b91e1079e09944ec417586820e140228383007a359c26584f300c2145439f852b02be0164316862b057a189c31482c702ea1d1c6b7834d0ade34e480c87f71b9a165a2b7cff70b120c240a08e51203e17842f38667148214b450f434d899613cc6b185150e7e1d4c3a083091ad60f3428e856f069a1fa48744747807a359c2658d630c5a18ac0a38747098e142c2818d3921d635aa3a3c341070614ac02c87f7063b183c2cb42999ad60f34502403d863a0a6401e80f502be018402c846d08ee1d1c273842f0e9a13cc3a78d8b081e3e3a3a7ce1b1f12433a3a6cd851b420e942078a148e8f0c740af80590e9a1d1c3a78d848e8f1d3418e815f00b21d1c3a7c3a514351d1e279874d05320d040308059141a3e3c1c1840f0e8d1d3618e84d50a560a6401e80610e9a13cc28a8f8f0e82103c7c885971c36360c3088d8a8e9b0c7426a852b053200f40af834100c2016431682c90c560af46c283a514061f9c7fc83850dce01143a6817303d242346cf9019040e035c3b6431d8532018418e8d8509e63e3c2078d830e8f362c355c6111b1d0c7618e8d9100b211e4239846d08ee37fc251cd931d6243f218ec29902be0c7425186ab1b3a1c3602c86b79d62330a355c059074e285407e891089470a6435580611bfe434425187568d5718446d28dff1b5e01647588ccc863b057c03080590e8e016403086ab07c20c72355c45d14150c7622e8a048533057c030805908da11dc35584a5063a109c35b8299074e1d1a14cc6b700b21aac252847708da0c74213815f00c21d3c02c84a50eae) (ReplayFast.packedGroup 6 0x4003805d24c2140c00180610056020c3ad8d5c8107018404190a88057018402c804b1d621d6c015408380c23aaa025c061005a012a027c00124c2140c0308c97195600ce034875a8007000493084e900b2051c2958003009e020c0198c9c8107326465182c9058616e42828c970b22329c11881b1030900ce02c80011d3614ac16482bd040e01849308003009e328c2658c9909da189c31483410106325c01981b10a061454655873f016e15ba041c003009e0164000852b09d20c3c316862b2032164465383cd00ff46e4512404f80b2000474d852b05920af4387403d879e0f346704033993a32646538c970a3a0f3410c87591a4d000e2958003007a00ca025ccc3196e4a64665403d8002498401e85050b2100f602c80011d360b2415e820701060e1c05b86e48067000c0418001007a06341c38032807b000c0418059000249842748061028e132c01983870b72141416482c30c52001c1188a3f144a272c2b6804a8067018402c84a6800f020c8dc40038002001c29580591d3611e4236845d00063d3a004c42104ed001e295800100b23a6c23c846d0dca000e05b83c28003000c0038059086201fc286800101060b0c163905d1f3a0e242249094800f001c00180010012018401984cb007a353469c805b018e1a4c10683531ad500f6004800700c2000400180330d0a3e443a090d91a6e07247ba40339ace35546a0803309aa0e9401e8ff8800f0004030804f1ad2367401984cf000e350c6ab81b709ea2b62003c04f028e18ac31680030622057c6d38505098e139c6d480011ad200cc6ce806100b204c40038cdf00ae022482887451fca13e20afc04f1ad2000c6ce84cf060e018402c86270c52051c2b184ef02be350c2dc84e71b52364c00385911d7a283451f8a3d0e8242f451284570a6d057e0278d691b3a133c000806100b61a4c6ab404f8312000c18880010012057c03080590c56051c75884e3069a013c80685b90a0a05d41d38cc3198e32e465b84cf21c105d60a3800309c616e400080611ace05d46a68d3900b61d220c4c00302be016416482c3028e06246b4817509c6158c2dc8d4d000e08c469c82191385062600183110002057c030862b028e00cc0c48d9d09c60d34027900d0b72355427685051a82367c10c800a831300040198083000600240c4838900c2133c7f88f910e82001c0d69055043d06b6267800700c206b486f8d42835b001c001800100c2051c2dc84e71b523f9401586830d2106260af806100b2280c003c007000600040a38d551aae06dc2718238800f000c188800102be18ac0a381c9035e36746a0834d009e143480640038002020c004815f0006018402c8d611aee0e140038d791d6232f46a783a70392280a003c0031ac235dc004800101060e140af806100b20e9450181c91a9d00060018001000e327206bc3d319b1001e001805900c200246b08d7701ae35e46a7800702d7037465e4007899e1ba41a780071af604c466c40d780063584004815f00c20164758804f197a353c0f48039074e39bc3738f910d121d047dd8cd9000e04c46bd81c72109001e69d92d7035900060048059028e000400380d7194a326c75884e3043e323c2dc8c9909de06b464b40d782d605d410f86f502d605d406b821f099e00247378f910e8201cc030851109ea06246a1421f8622002402c862d0c56051c75884e30b72131c2768505198e35646a281ad8362429a0bac3110c5a18ac0a38d691ad6138c28284c682d7057c030814702d635a4271804f0b7235340f48d3903620864763416b89de002403084cf01ae14443a08f911cde016423c847308da11dc25140d780e6011402c8174800f0004188800902be016431682c90c560b0c0a38d9d1ace3ac42718cc30b72131c6aa83a71a8214146cf8231043206b44e1400180c205ac00380011ace036c66e80dd1aaa0d3c6614001800235ac2658061043e34e427a85110e8640446a684cb259e06c466b835301ae083486a8cba843f016474c820d1a9a01840e38ec703e2037465d4001808a016410f800100e606260a385b909ce0164218850d0d8e3e72000c009074a0114295831102be018402c862d0c56051c14c8505098e139c0008d3f1a8e01cc236847706fe428c675842f182d00060398001036205d46a9400189ea1414265862d0c5214543a08f911c36000496f8188853335146ac85910362286a10fc07302eb0dfc04a400782d614ac188800902be018402c862d0c56051c6518ca71936132c2828307074a131c2738ca902ea34943a0873f1f22420470d831f000e000465084130956087c64b8c99036206241068352843f1414218807f04fe3e7421984470bd632aa0bacca309e232ac8dc8a0314360c741c4416b801205ac64d83a50ac614ac0af80590b2246e450d416b8012158c295815f00c201640b584cb043e164414c83a50dd230641bf817501ae33020baca1b0ac60b2416182351d322c2c10e81748533132c2b182c905860a6406b823519ae3a649678d38853314ac16482bd040e32ec1d481f11535087e030800902be158c2958d4d0b220e9460c837f1aa505ae004852b1ace0e942b1815f00c2164496d8c18818f06dc02d8188809714342848d450d0e36c201ed0152151002e0d7805b1da642a2004c00300c2016431682c908f218ac23982c308da))) (q (q (ReplayFast.packedGroup 6 0x59414588e101c60214094862106220c3c88586950d3e116c3bd88ef21ae0fb410c852b0e120e7c1c292bb117d087e8d990d68413094476a416583620214104821f02ca0c3c913421f81c6087c39482398d2e3d7c88783ab21ad087e0d880850413127c242821e82cb06c425080e3010a0c3c3948165047222da0d6d2a30e51038e04282e106220c3c07182090705038e0d8830f010a0a2c0d680e308ce087c913849e843f0c4418a84870912122c466821f11b50a2e0428311061e4ac20d6c31103620c3c7818d631e3604a43178621060a120c7b78485093e1c9c39486971ebe442c887876521ae00d426981ad014614b41d1870901ce1674145840d0d9a0fdc464878d0e360d24336428b886a3c643078f10847311740c2421f88b61aa20e2c311061e424a0d8c08505c2450c0d881c50413116c22e88ef0412238210cc48d11a508261f691cd01fa071e34c8711082107168a181c50312071a0e2d143038a071e394845b031907161878697221e027c7af90d70a560f048a1910d038d06c6042914302ea06c40db81c50e523d7c86b830f0d2e443c04f852b0782071e22e88b6838b12740c6848908ae23220dbc8e1117e11f407141b182ea02148a182e106220c3c0b2872908b6063445f91cd0d3e1dec86b852b078206be06e8384831b063424e41ada21a22da0c6c489090e23320c4c2e10d2e3d7c8d0910e830b1a5c7af912b221505f6244849c82eb0e9c1d2918482cb1a5c7af910b081e1d920afc5b101ea45d2042c17502be22940b281290c4222b424e87290d2e3d7c885910f210e1d9486b80f5006a027c1d180a3100e14ac1d585310a5a1b4c1f683f507e616c43c58305004e007c00c830f0046385c41e85bb04123b043ae87e306c2025433380850cc905d60af88a502ca1e2c0948621060a009c00f8019061e008c456849d0e521a5c7af910b221e421c3b290d701ea00d404f83a30146201c2d8852b075614c429686d3081a167407386250e32003c70b883d04123b043f18361012a0216042817d1b95057e0af8165915a1224453415f861e22b4913849c81c70c4c1879063077e031e2958089813e4612041c40f064901fe020914680c31484291823480b312bc25c855e80a707b401b83a902ae3fbc7dd404f874e15c2025c591040a2a4a016c3e507c630ca005c1c103723bda004c4d1037a38ba001c03f20d9000600180011b05001e2fc844e8003000c6c28003000e362c2668000800f000c35540018006000493084ed00b23a742748e9b00c20af43138629058e16c413b837b084235cc7a78fff0612327c8dc805d0a2e1d0439f8ff72042001c6c485070a0634f41e58d8c800f158c74985b31479000e00080591d3a0af41638007005a000c82c80088007002c00092610096142c0198001005a000c02c80610c4e18a4027805300fe020c5138a2913d6244c9618daa810700b402c8001009601fc93085031d36018404189ef07c227e415089e881070c9c7498a0c80ff012c00085fb24c1014e5048a21064e285c1f08a2e809f000493085f9009700b400080591f863a72019c1c70e1900b6005800700b2000474d81e909d20c3c030862d0c5618a47a78fff005a40647498033147e28946a98d950ada3b1a019c00b000213a40038fff038e354a016c0011e9e13a40038ffd0016498402c8e9b05920b0c01682310a1e3a4c019804b0e1900ce2ee85f90065012e0e3800a8067187c3148a2b147e28944e58a31092215b417a83ed1af6322c32683c90e0d00b600084e9000e3ffc7fe800b24c201842818d751a7e00cc6cc400b800e000400583811b21002e003800b0002016474d80530dca35dc16482bd012a01b40388e2d0515002e000837d02c9001e003800124c213a418780590c5a11e423982c308da0b1c0a3800b193a16e43b985051946325c015c29319560a1c071400b800e01640008e9b03d24984274830f00c218b4315800b0a1a40648dc8d771a9e35ec763821d19b2048c09a8d088017001c000800b031a35da005c0070006000493084ed00c201648dc802b1d62012c65e8d4f1a7600b4005805b0eb608646bf85031af5012e000926100b23a6c0f484e900a60c3c030862d08f211cc23681470ee61414187804b1a6e3514763821d19a6048c0928d030d9633aa025c05b0eb635748528db0805701640008e9b03d249846bc8d571a86141402d90a51b4d001e1a0800109d20c3c316862b000e40640158387237201640008e9b0dca3a4c0308a0c805700ac02e8001000e18b4187862b09d24064001806100b246e4027804b1b4e3ac46638fd90a35012e027800100c201641e6804b1d962894252841f0d6644ec2c8404f800601646ce8d9f1d623acc661404b80ba000c7598fcf099a1d5a015c3410c5a0004187862b09d2001c80c800300b23a7474d82bd058e329465383cd00fe154c3728f4f04e20e1a003c0071aaa01840009261000e328c1a0800309da016474d86290056140c6ce8d411d62012c005820d0b0e154c37292951e9d00ae01581c5009d00ae03081af0efe367a003c0610056001c64c8c97194e06c43bf400780060164030805d000e013c7558089005a020c75887051aad020e65c877f198d013e00180591a8635147588eb3196d00ae001800124c201640308503009e0174003802b1a863ac40258eae8057) (ReplayFast.packedGroup 6 0x393226cc3531ea512a604284d9246e12a447f44dd85aa3f7a26cc08511320a8443544a980721f12251c79b007220c20c2c6ef0c1e44c2080c311061e04046f5836702af0dbc6ec410186220c3c78181b71e4d02160428311061e13540c284a302ae05d410f83830f620b4c08044a38952061632f837b02ea061430690f882eb0c441878157070605d20c2c65f06f612ac26a845d02ea06148b384a2830b197c042830f062a12241f1849b0e521a5c7a980f5085e119c0c244a3803e009c08f83110f6a1ec43dd87a90686044c742437b804e0064187831508fe172425141019156229c45488a5090e0f8424d87290d2e04cc080837b232e20f226ac65f0881132612091e2898b0f8424f44c185a6126c256c6ff239912ae3da803911ad08e601c8f5301f6215a005c00b01510216042887d060208e432f8237111612ac22e887106860c0411b888b22ce21841888027003e49a40898e7e895708e4254c65f060208dc24b8311061e12a409e80db070a117a254c65f004e007c93444a78936129637f8e16883f11f421740858f5e0a2c43e83e3043e021444f428b851621da207c40f11ea224c1538661083e214437091c489471b84083842e88930b9c2a8863e888f0b9c748421f8902087a220c301046d103e20788f8887317747cb441f85420a9c4338851083b09441f3441382e609e2207c0390f810fde24090ca87cf172c1e5c2e504ed0f2612882fb23b5061623f847d08da0c4c20e8039118623e40c283c909421ca434b8e1710ae0b8c01c889f00720a8413b825110dd0f2647c83e111ad061601c88c3098212d400c830f004602ec2b0881d014e421c7048e190d2e0e940c2439f87c2392a1bfc15b04f10df637f84a086f71ec445280a7100d0d8607e88b686a700e407e88e6869f239c01c87b6869b0bbc87d43498f521f3c6d587ba864b0bec8d8431d81fa3e2a145c3e110f908e60ab914310e1087e189830f206d0636463871f104505d645880390f61055e187815706220c3c7828f2d06e23c920b2c0dd0409055e0ab821f1e21055e1b583651e3904de330858e810f1ea415087ae807f101c3e080191fd2044423684b5010e1c9c3948f5d0e263d7c80287a3026e047401f848707da11042ee87b51f82055c3e784030f3602b40c7879702e645f4955415788ce40ac32f87c4810f04740c6408385e643ea01fc7bb0073021c042862f06220594041837302ea0d941b881571bca0dc41b281a9098212d418880dd01b60c7401f81cd1c8a383479c8ee5012e13ec01c8f33047207a40f890bb1e6108e6188900909fe183c79b403f86ca0dc418e80db01ba06a4188828b007e137411c431d86223bca145c3111d7508e67228e0d012e07b486085a882af0594042808306e20d941888f2c81070594043808302ad087e1b38f3c82af0214188830f02ae03746f581b786ea46fa0abc085004e007c00c830f0046055c18c88bb078214ac10f4157810a0c440db81570d3e1dec86b83ab1c160d9c7084157836e021c26084bd096a1314885908701ea205470b832510a1020e0d4808506220c3c25087290d2e3d7c11c910b221e1d9486b8035013e136429583c101061bac33781570152385c420815b101607c477883671ded0596187834906223c0c042816501ba0a2a0b2c30f06920c44781808502ca0a2e6ec836f1e25059618783491e360c4478180db1c7e0a2c0b2852b0b1a435c78b877907aa1b5c25088d282cb0c3c1a48eef1c0a021c78a81f1063a128439486971ebe1d942d8830f1c0a3bbc78a81f1010e0b8470b91cd02ca204487a884682cb0c3c7028f1503e20f040438165101e463c421431d863a0d82145c349098212f425a84c505161a5c394834e8517442c1878349069a3c540428eef06a61d942698e0503e20f041888f03010e0b8409491cd1c2e03dc1b088d511820d0c1454361898212f425a84c5102a463c4284353898212f425a84c50ef21b5c1a7c4a111e10d36170862f098212d4295855b21ae0e6c3bc86770dae12848e681b68693021c04282e10c5e130425a831106260c3c1a68f0f1e0e0ddc6eb80dd01b6380c1a4852b21ae1de433b834f0ab647341df847d11c90d3e188830f069e1634785434986220c3c70180851e120f041d4834911690d3e18783111c7a025c7768f0706ee375c0d4856307a613ec4698ee307ca073445a8acb1d2607b4407434d810a0dac1b6802700320c4c1878ddd01ba036c72083cf11a60f9445a83bf08fa232408480fd1cb10d26013801f0032008c1ef83e31175021e0428363003e006404a8085010e0c4418783491bb237841b38dea86930c441a4836506e237921a4c311061e375c1b58ddc810f0214188830f069a021c39484a106e60db41bb8f06810f021418786971ebe0d2488790d7013e14ac1e080870fcd0d3604280870fe10d260428311061e062411c8f0306de37aa192c2e302b63dc41628272863f09441718fea863b0a9c44943059efa421a14ccf5f21ae14ac94f41858e5212820b2c30f010a128439481850d2e3d7c86b876509a6442c07b8e170e5a1bdc39381290c4212240b282988517122425087270c420a2a14cc45911720a2e1c68709043316740d8c6c9226505961a1812506f1038e0a181450cf502160d881650516021447080270032042407e8e5e810b0a2c0b288e101fa)) (q (ReplayFast.packedGroup 6 0x41646b880011a6a357c0dc82c90c560af4313830f19fe010c211829704ba176c08684df01d236bc1018d1903de0a241538a6a852f000414b8d34861f000469a8d5f0372098414bcecd051741746c042399b72000469a8d5f03720af416182c71a9607441498287214633fc139826113a1062e00091a7137d01a60008d3509a218ac31482491b0201a48758db30a06062c873827f24ae346210fc2c3058e17741498ff4831b03f40974175858a0aec139413b803202c493e41018032138c859402d805a3062043c3e507c23092042c085010e383c1d28e06810f0ea41d58f10810b3cfc70a83a71e3d00f607a8f528073198430a40278bba444200fc2ef0916137200cc1010032103c254803d08ba116401380d105fa3e840428039003e227c359837a803f103c00c84a90c4a00f422e8459004e034408082fd1f42021424e87290d2e007c18783151ea603d421785d10b9208e2042c1010f6a1ebc3e787b10f2e0bbc1f184a10e4e1ccc7ae86790692478c12082970f25009e00c803d08ba103c25480270f6a1a1c3d8878707c610f2013c40f095218948298026807b007c00c830f062a13b42144027881e006400f84a90c4a0c3c18a86a906f61724217849d01ea1ca434b8f530d65007e00f801908fe05d200fc01908fe12a4207847d08ce18940808027003e117422c849d031a1c9c3948f5d0d2e1aa406882fd027a08cc11a811f031e077429c82ab0ae1006601e8019095500fe251849c807b1adc08080238cc2165200cc40f09120c4c187802308ce006424e87290d2e3d7c04384d9007a0efc1de87c9016e14ac2f0403d881e006435b8085091212743948697004611cc04384d91ebe1c9c7ae8101097a007c09d8495069e1aa43d987c9069240141f08e4b052e1e8c1198e1f0f2d006620786b7010a087c00c88a30516128439387291eba1a5c20188270d9615c200cc6b7043e008c2078019027600f41f08692807b00f4330810106223cac1ea8f46807b198472340198d6e103c10f8489093a006445b84a30f650066207802302020c44013801907c204247318e5b02760f5470e402388121adc01e803f043e103c042810109f21c9c3948f5d0d2e008c7a984a306c21aac84382fd01a208d40ee8810804700f435b803f043e13e439986790e4e3d7420480270032042420780850202008c3e7868505de0bf40688233046a0b1415d81dd01761e5c06f91e304821e4c15381cd04e61e8a27cc17d081d128e16984ac88131adc01e803f043e009c00c8109081e1224042830f1106228c3d788770516188c09480fd071a399c72b8df90c761024732403f881e122435b8085093a1c9c7ae86a905fa034409e803f010f1ebc01c889e807f103c244834f093a1ca434b84d90f9200fc043403d8d6e103c0428f6f0c4e00f406884a309f21b9e17a86e38ada3c8a01ec10100791ade25486b711311b2e08086c983ba1b1e17e8d208d6f103c48187c511ca1ab616986ac843b087479146b38072227c33088988d5b12b488246ab91d6100c41446a9895613e420184a28d270d843d946918eea06e40d591d48d0f1ed4342c7cf08061e6a337c6971ff519b616e91cc8c4b122c33745e18c6e435c16f87968ab707cc0f68ef88a73156c24587fe8a6f07bc6a94517800202a40f78d50899f0b2429b40d786d60ddc6eb403d81ae00f46c483d519b5035e08083111af6035c6b944b587da03fc3bb41018202103a1a9c3ed01fa0e7438441bd82520ad2080c1bd0202158c8dd8353037a040424585631faa127c17a866d0c4a209c0e2c0d123ad06f61a981010ac64a6c145418d831a22d41f288a6831b0f841f188a4820314e404288a30a7202141a988c7037a16340e288b30a2e0f9408084a101ba1ca47af818d231e17820c6c18d0cc2241a0e2c539010a0d4c46381bd0b1a1a1426784a10e521a5c0e287ff047e09044198823096a027c34344b5896a00647609250899f14e40428353099e231a342c0850d2222cc0e286848d230c4418783e51dee3bbc1b38ef08d0b0aac3ff4517803e006445983e5012a04020dec539010a0d4c46381bd099f0f8446d41bd8d0a14e40428353118e158c25e84b5003e00641878f1b1b1e127c3938f951df6236c1c683db1e86145c26788b3259e3b9c0e287ff1d4606f2343d28d0f9d1a1629c80850cdf122446d466d85de0bcc43046258c46158c39387291eba3e54325864705660bbc43b888b10fa0e3487983d68c3f122c32345e1854e21722dac2f31fa916a61be8e168b1f122c25343538a72087c2c78539010a158c189830f09f2122c2d48fd5093e0ab4394869702663d9c04f83bf08fa0d4a2d4c539010a13e42c785631faa0bbc3d7456f9bbe15bc6f341bd837a02a22c7c539061e087c2d48ebf0b1e1e5c29c80850f9e122c3e485630f6a0f8c3d881c50f261ebc17782410c963d540fa45a98b5214e42a9852b043e02143e787c90f2e122c16f85b38ce218da2d4c539043e163e01c8539010a158c4838f2305de227a2b8c7af100a421c43b456f86ce37ba2adc7d50fce392c3fd45398952471a29bc0010405145e188830f1e363cac1b38f428a2b03d404f812e8a230b948114215842a4b4a284d049210d13fe16e81f1026513ee07e8e6889f3241c01c87ce895312a420744ed804e00641878315238a37dc08344e7824a) (ReplayFast.packedGroup 6 0x9d4001847908da18a406e83c3009e0ce4210805314b629a452f8a5714c60f8c2da405f89e213bc6d84037848e0a540d040318ee23d7420140038006020c00e800108f211cc23684771a5213440e080e11aea40e43a086a30efa33d47e58d9700be3ea40aa803721fa049c0864003810600c400e8d6520ba000469481c109a218ac3138d751d9a40e412e805f0e823e4435180031fe6101c2ed84df021b14dc6c940e1a0ba00c2061c9d5200a281a041c01d006241745d04031803a00c40ff801d000200c40ea8033057a0b1c041827513aa365c1318d288107007401980010062075403282c3058e182c14989e7054227da018c001003a074401982bd058e00c403792c504e602540238425010627da018c001003a07440198065057a0b1c01880c313ee182c13a8083854e2752018c2c3058e0a44000801d03a200cc03282bd0c52109469f81bf09ea00c42ee860b04ea088c289873f0b120384086805f13c6020c4ee410d80020a1468040e180020b1c15e827513a226b44f28187047a016a018c42500020af416386191f9609cc6cc828700622742061c62914220b0c163829113ce11cc23b845301862822039cb8d14ca14d45b3405f84c6365a02dc0011a3a098c6ad40538002014c698826519d1014e1319000809f00040958d1d197207cc6ab403199ea0984694401d80ca000415e82c7006200740e8804f00a609cc06e8cf7000234ac6aa81b905920af43138629198608040f68ea514ce29a449086a7024203f43b08d911a1e1a0c5318da3091612743948f5f0eca136c1ad4053809e00c4000801d03a201c49218d2b1aaa06e400c8043000234ac09f82c908f2036c06e8cdd013a330c6c28053012e00a401b81ed1b3a038407481531a1e1a84352805f0d1219947dd830707361c846b3404f8062000400e81d1248634ac6aa81b904c601cc6d08d67009e036c06e8cdd198636140e980530b72137c6ce404f800234ac06e8cc3009e361200ec031000234ac6aa81b9021a359c02d81ef13aa098c1308da119ee010c00e809483df04346b3805b0062000415e82c704ea09cc021809500e2087a086c0011a5635540dc82bd058e01cc956810c80e70004695826304c236847e58cf680b7016c18b81d280b700c40008d2b00e607bc02d8261214633da0f7c07300020af416390a304e5016e01880011a5635540dc905d1f9a350416182c71b460a4c84e4031800234ac6aa81b9057a0b1c65181d90062092413a8da104c63ea44ea86a10b12016c086905d042904366aa80011a5606fc4d581ef03da08e202dcca3000234ac0dc8d4100b640946d1810d0131087e0008d2b1aaa06e46a0821f0c16368a124c6111b2104363a585a2803b010c00e810d0846364211cccc3024e3672116c07105920b0c33f4223800213442668d3083ff32841bb8d8283a7333c0ff409982fe0d7a034cd551aa20dac6a7405d998632fc1b58cbc805f06fc000862d0c4e00bc27081270aba163402e80a91a5632546918cb51a5e0724759405d83da330c64786d1197900be0008223047200bc6968d9d0da235e2017c019047204ac026800103de34ac69183770392132c71784f300ba3b5c39f8fcf184200bc03483cf19d2334404c822d03a6346c3f08e35078e3402116c62d0c52141c116858a8473000464a81ef1949088e28b8d8682570004111812b1a59088e0f781ed198906fe00082c9057a080409384ce831716342c1412b83e232d203acc59164a15b463e4069800234bc0f78da680cb01a46568da500ca01d46c0874b031501d60008d3509a206fc018836f20721d046cd86a3044501960008d351b4a134403a806500d232b40df8db909e204ac82e8d8106de40e409181250e7e346467f8ff701d2428485a412b9b7218546d280011a6a01a465681bf1a9607541ab821f0d5e0dd43518d710efa3f2c67f407580ea0a2c0958da484470a5c0ac412b89e6000469a84d100d232b41b781bf006240e409287410e7e366c67f86a31fee3ea485a8db70866108c22f407584fe000469a8069195a06fc01882c3058e352c14982910e96088a032c0011a6a01a465681bf00620b0c163806504fe01d40958d4b052201f4111cd811ca21abc3518d9b052e48746d2412b88e60b0c03b915e80eb0b0c163829300f60a52032c069195a019403d818a80cb04ac6dc80751b0201946cd40759a9614040958db9000234d40348cad037e00c431586291b3618346db8fa90d42162416b83211a3201d42258ce50c12088c2818db28257352c02a80011a6a01a465681bf0062409435786b50d461bcc7d48db7047201d403e8ce51b0204ac7538d8e847301a4656818b82463462095c12b20de366a034c0011a6a0b2423982c3058e11dc6af81b900d201b4038807300de33941178d4b1b0234641488217050a062c6dc845508762b82034c0191b36000469a8d5f037218ac15e8629058e369411c82491b020a5c144860d1d9a09d46c78d7106d601a40238b5b1076352c8e885970c1249647b54297800234d4131860d1b6d0a2600c8da51b3608e41248d81000234d46af81b9057a0b1c3068ecd04ea363c6b8836b008e2d6c41d8597220e3daa11ccda51b36000469a8d5f03720b0c1638db90c2a41646b8823905120a5414b8ecd1b0214349444297800234d412e826119fe010c21190308513))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c142814b028e0f340a682b70402083c06e882d047e49c43fa420f8296051c100809f0a5615441b09185105e08fc1d3414d82960534130820f04bd0986313925284bf0f1c171834e841f14ac0a581470aa20d84107882f230a435c04f8779040219dc171835705ad083e2a8823f074e0bb42a8836105a604a42958149028e188486b87710ef219dc1d2910b05ae097c13086cf041e084c750858d1d3d0f362958285079a027c1e7889b230a1eaa1e7c55111290f3629582850296051c10082e705c6226c3d5832110710f1e26184b70296051c10090e3251508c60a4814b04610ef6169916485af0b5c41c423185fe08c21a7c2a705ad0c56394910285af0d840a3884d10aa0b5c1de87270e523d7418a884b090e0be41e3885b069e492417443c78292053480385dd05250ef616b9103062a212a1d4c2f9201d0e9617183a4874f490c3fc43a5829a051c1bdc27502be09ca1b0c7c70f861ef41d287cb05aa052c0a3801f00960d842958f5906f50e9632f916705421e921bdc2a70f3d0d861b0879486f3163410243618482490c3c842318af608c21afc14902960bf419c435b8916192a1abce170f310d3e31483011ef10b5e16b8835054e217a1a4c1470d210a160a4814705090ce6068822e8643488c86b43158292053417c811d0bfa0a6a189c313062a396c1b98e54862b0da41b68e56862736f46dd83651b7d0c462e48f60861f124c91f42d7853e0a8441c42c38be617b402d92b2852f14f414b865708ce11c47c982bb0a510a5e15b82c11f2611ac294428b8af61962144c18f1f8101c611a8071045d0a1e11a920302550a160e886910fa50996128901284c707348d4424d85da08f4936424983ca19120cfc19f0465091e200811708a508e630185ff005108b61f1834306f1088e2448bb4843f0b5479d8302842f077410b421d83ba3e8410bc22f1eee040410042158d2e3d7c91a41fd885640ec21341fb83f607f416542038c82119c32a8f79010502ae0f880aa83ff12e412884bb095e019a0f7ce9b24f60f020f6c2791d360f120eac0791f5d02a61e08dfd015106fe87292b305720adc7eb86530aee016a00cc0190a85068e00c913e834300648c34187803245320bfc019244105ae00c91f082ab006492d40c1803203020a9c01923ed04fe00c912e825700648aa4127803238a2086c01922b1038600c90f0818b00648ca40c380321802041c019210501de00c910680e30064859406d803243ba034c0192019019e00c911e80cb0064889405f8032446a02ec01920e9016e00c906080a7006429f404f8032170a019c0191fcd00be00c90268057006480c40298032131a00ec019005100260048e49079e3cba004c3cd07a6390a001c0030012183c0324009809e00bc00e800900a6036c27a8033000205fc110802b06ee02a46c684d10d6100ae00081d1058e0b0c01540539a7a0ddc06d8c96809f007400480330006019400082c905860b1c307861105260744117805300020b1c15e8275009e274415389e480a70b24161822f00020b1c15e82750c52346c69b8d4719a6098c4e989e3137a2774177821c809f00041438d5d1a6636d46718263042e26f2017c0090002074400e80090066282c314801d001200cc5088627141e000c0328001057a0b0c163848b093a1c9c3948f5d1ebe00bc2ee829313ce36ac504861108b209d4061402f8c52007400480331422122c24e87271eba00bc16482c32526191c91d89c0805f18a400e80090066000401781d51422189c50782c9057a036410089af009e0b7c2958a0b0097122c2d9402f803a0024019800300ca000415e82c700da0744851827313aa18440294009803a000400481d9005e012c8b6850700b618a48dc8a1113824174502856d1af634bc3688ca68097000400481d9005e11cc16182c7006e01dc09e400980e2016c017801d0006417416182c7009600dc0d4805d01ba00040048d1d1ab2353c6a880671a090026000805f1af634bc6638d8900d2002202fc00100be02a474b8cbe80bf000423c847308da11dc02f83d1196a37ec06d8cd080bf134474b8cbd00be32ca033c4d100bf019c7e7405d805e020a025c08320ba012c0d480db0002017402f8d7b1a5e134406e9039198e01a63a086a31f61017e000851b0e82017c3518d231f6205aa02fc0010e821cfc3518ff71ce233447d880dd195d01760008d1d1ab2353c66a84d1227a40e2025c0710346413c205804105920af4000820108f211b431383bf213e013c025405b80020b1c15e800300ca184413a860f20ba11cc23b805b00a604340e9405b80b601c40178065003a000c82e82c3058e074c02e81a9081600da02ed05d0c4e18a433186110c1e074c02380690446000406e80db00ba020c2c8805f1e96144c22c8741001a1a8c0f68154810718b4314872480b7007482e817e805f0064041800300ca1844307905d000218b431582c3058e038480c8131005e08b414a80c50816388a017c00300ca000416382bd0c2209d400e91b9005e05fc4ea402fa372184402d802f018904362108fbf08be03a422a402f80020b2415e858d040613ac0bf802f135d038616482c31a41020e00082c90586076484c80190c5618b40a48193098e063c032824d0106163406240838ac600040ec800300ca184415e84eb222a011c00082c7057a) (q (ReplayFast.packedGroup 6 0x10a600c866a850f077c0b5420f85422f1205cc2fd0aa60b8c0ee91171d82451410780b900ca45e4143442788ba1812212c2ab054e276a1d8c5690c8e13f41eb40ada2f202b408f437b9702385c4cc430d884e18d2185c0f522410c262d8919c860f0b8c0ad825106f506fe07781be846f0bbc1688403047a3d5a0a4c04b02923c8a0dfc07b023d043e1f080798ada46ea010c6950ee213fc86b401988d6109411b8129061a0c2c00c88d90912008424989048043008400c846b120248f495984291189008600c846b11420ec4474401980320084220865f11c60ec401084410cbe225a010c0190602109411b830d0612128c39387290e261a5c2d38e1708a6211444088dd0542121c0108863087e17740888f968033109411b8129061a0c2c00c84b70c42043c32f844100f1043e087830f023a225c1508868821f006425b8621084a08dc094830d061601e66fc8477046d006618383090cb648e40df847f00321bbc87c8441021e14842f9855f09c201e478744b7913a0a8443691670cbe23f2255c6950e4e1dc488791a1093d128e11b910311ba0ec44444477890e128a229c453084911ae11b8425061a0c2c3118129091637e222bc5d123e510a62128307061614ac2a8842888a703f425b40799f3a3f4403c85e8888b05fc30a425984b2431215fc627219643dc17285cb08d2119c2a4853d0406020c15f85af0ca215dc02d44299042029c84384290d350ebe1d785490a7a10f62fc85ef00510ec621e8424846f08dc47d83b111be115c22943b1912208dc47d846b11ee10941d888bd08fa0b4c09484450db21b6c23b821511d9111611b88fb112211ac47b82a7109e17440fa82a1088a2194155881704a21fbc11e827d1056442400b86b90953078c0b5446b876222f491e88f2876323cc21283b111ee0c1440b844591220a9c42782a110ca0aac12887ef0ba23b721d8c425060e0c2c235869b0df612a440b80a7088a0ec2254c891251e12a2235c4251c2e421c255445391221094169823708d623ea222c52b256508de448823711ee196c91b90f910ca17b42f988f300b643dc14e884e80b3016483d43dda42e05aa145c5730515088689883f9092e17a41108452846f23441808497088a158c479865f0caa08dc2ee83dc888b43fc47943dd91da10943108129061a0c24185848d0e16111433a811122e20f72222c4250c4204a418683090616111225dc49500ba04f225bc307061a1042255c84f251e205a22bc49111a1088622a845704410e7e244839e89530a9c42744a38912232a212c7ad084a1ee415382a10f4210ac3d344a1819a032400e44938c4237e2212c7ad0926044c3d381110f7e0be425087cd07921092250c2a7069a10e43d044938f7e121c184830d087e19cc395849c88f33e348814477861a0c2c311848f0e1111ce8c483d688db164c2de806488d704a4311830d06161c2434a91cc887b0c1c18681c781fa071c8e7443b8d2e4572215c251234510a637d83b0884f16c431b852b0c09109615387a08847024c805440f812644621bac2e50b9640fa1b7c5b11ebe46720d9cdef03663ba21b4c36f1e420da479c436f86ea0dbc787440b98de32144d1924517150f2e12883ca881340143bb877908c24b2a16bce1305ad0f562e08028874b0df4886435f83c602721a4c25124e50ca6068823284cf099c0acd01d02b1034e0e683a4802f005c06941bf802e06fa10ec0170439080600b82008473005c11c41ff802e07fa09dc0170275006600b80188463005c194417f802e05fa0b5c01702d5055600b81548183005c0604153802e054a09fc017027d04ae00b812a81c3005c07040c5802e0312061c0170185020e00b808280ef005c03b4069802e01a2033c01700cd019600b806480bf005c02f405d802e017202dc01700b5014e00b8052809f005c0274033802e00ca014c0170051007600b801c8453021c0b941498a5645fa00bc1490692490c00b414b8bea44c20a3c2f50451005e3ee814b0ff21fb40a387fd002e0d7c3eb82ed09ba12243f5414782961f743f687f905de122c0a383d509b9052e3ee814b0c4e0a9c3ec82e5224e0a843ed4017802e08f43eb82310fe9051e16a814703d2005c18186db24921e421eac7d30fba08f41af87d687a31a2c3a843cf814e410c84341ab83563ba21e6c2e31be903562ca85210b2d034e06a80d3003a05ac93143c783ae01140e842958be2096414a43af8b92198430943a787f241e200ac0150022047a1d2c0451d690d864f1891d147628d41abd2c71c2d0d3e244848714410c4674e83c0843b0bdc0ee822f0336189c173821d245600ca10ec2e70c4e0bdc0ee8fc704390b0e1698fde837f196c16185c9037d0b5e2ad8e0083f70bec8fa4087800207ea016c087005906de1b881b6851b0afc1464297800246da145c65d052d0a1623f8310848f1254123426185fe0a2a12fc4810ba50436160810c841f0af426741818a8e44b20a0c1410301019e17b806682a70bdc0a9410f85ce043a086c2c90219038632f80e08403124c11c8654829b09642d741078cb64392012c0b722c1005e142814b028e05349458f5905ce0d3c0a38205013e4a2c3d582e71136443c34f877b02963d6405b82d70eca16c434d86fb248a21fc924872910ea223c00b8025020e440c4438459085a0c5c1d7887a829b) (ReplayFast.packedGroup 6 0xa844b145e5854225922cec2e30542133c5e84547854224da260c4c11561126e2a8859688ff385c2a3431d85da17aa03cc539055e125418e8079160a24ec244849f16161ca434b91cf075e2c1a03cc07908fe249c4c08237131111fe23f8c370bfe2a5223fc2d305da122424f8fe10e4e08f47ae8403153d01e623f898100f2262223fc2a70936167423f449b8912127c39387291eba1a5c2018f5316d6313c947855e863b14e4157831d0bca126c24484c50e521a5c2f782a7126a0a8421589368bdf421c7a991cf01ea0a1452545e58bca17bc49489930bff0b4411e92968bdf0934555848b093e1ca434b8f53239e03d41428aa08bcb0bb4244810f098a1ca439986970cf2179449985eb847a478a2f2c24d1ea6473c07a828515610c7629c82af092a0c7423f859d054e465c4a7459d854e0ebc8cb858f96ee1ab45b6449b927a2c6c245849f0e521a5c7a991cf01ea0a14588447f931e0a9c23f848b18cd11fe24f872916e61a5c23f91cf18a90c7629c82af0912131439486970936163c1d79197063a473c70b8acc8b1f122426287290d2e043c15383af232e255c8e78b7e8937122426287290d2e126c4a18f53239e03d41428b1e8937122426287290d2e043c153849b12ae15ae21584a78542259a24dcf53239e03d41428c7289330a9c5b3431d854e24d2157c2af063a2bbc43c896d17ee124c5fc848b05ea3f547e9849f074a159c2b587290d2e3d7c70b876521ae134c2cd84bc892713545fa431d855e0c74244843315da209457c8939071a18840948af709aa2bec26283a50e4e1ca47ae8f950e121a5c7af83b122161d9486b80f70b3a134c29686cd09250c76157849912d62fac244849b094e1c9c3948b491eba1a5c8868be3063a15c62e884590bea18620d8c621071a122426287270e523d7434b8f5f080625e409490d70eca442c70b87090a62167407b81b089330e3424484950866126c3938f5d1f2a147c2b883f908b2163c4bc8407071a12622c7c2f50ada19341eb85dd1fd9126624484a70252126c3948f5f0d2e1c9c7ae8403182a1884885849921ae37e407b859d09a606c22b8c51f0912126c39486970e4e3d7420185708a3f122424d87271f2a0e3424a84d50bea052c2b183d70682147c1fc908e8a3f126c1f8c7290d2e15ca1f7d2a712ed0eb68949087239a2a0a06cc301016602bc06c84ba8633125432191d70ac617aa157c2af12d62f842448319075e2f8c24d84a70e522d2434b91970cda29fa18ec40317d90c665f482af855e2bbc49c848915ee0ebc578831d094e029c5639197148d0abe29c85ff0cc20abc4b68979091215b424d87271f2a174c05e91d712b217bc14f894a855f0ebc29c82af06322fe45408bef0757122c18dc0a706390c663308539092a0e34244849b094e1c9c3948f5d1f2a1a5c37c9087151a296417a856d20e6193487b86e107ae0fac2ee852b15060d041d6844f0632116c53e42af8cc214e414d9197089216c41578bf90b1e2d2a157c4890936129c157872716ae475c7ca856d0bd50abe1c684890936129c39387290dae2d345ab883716663d747ca86970b4e03f40c691cd05ea15b4839864d0ba6105405280a3055e0fbc1f885e5017e0eac18d851f085117fe29c8bf50bfe180460985b51731180624491d7017a19f42e945ff8ada304a2eac2e50baa18fa1d7c459075e4aca100c201040917f65ca829f169517ce29884928bdf43dc2e585490a7a10f621e86148bdb38e420145eb817a174a2f0c3ff0b9e00a216cc93105b24102110c11d0c0e0882267cf5f099d0ea61d4811d202e475a0e1c1c31d59133e77584ce8bb705fc30c45c38b8616120e4c1231bd106ee0e481bb1db5174e2448eb88b87078439d45b988ce41a22d9ca411daa24722d7c2070b22078497045a383be02722abcb770aae264a0dacefd036a3b7a003c46908ce001a2c9c43d02fe185a0d5c1ab036a070475041ab83563b6a2c4c15b22ae3dc22c1c59501aa162a16cc2db05b225da2b9c97517fa44346084571980225e48868c14835b06b424e43e78b960f9c90b8fe88adf05a48a0456987f2113c03e905a88ff11641ff83f9242611fc26f8355000d157e07e8c3c87b312241c683e107b1156e8f9815f2415155e634924518ad151e8e68b7e8a870fe42a0c45920f111fe22c83f908fe0b9c2e482851fba1a74398451b88b2499422c85f90a3514fe2b6896c8a73196c220429b8aa24aca11cc15b1eb104c6098829a84030c042a0854d047208042c691308a6f0bbc294c2d50291132e2b18f228537094414d41b3899606ca290c5cb0d3909a6000826882af37ac0db81571e05102615082a7168903fe07f840886d30da42b7451b87f205fc21e83312571145e08d813500ba00bc20c425784ae0a42289c2d5252d14365ba8ad3021e2da2280c57b064513f62ee91fb046513e60ad8f71040a18e48ab44f585420a9c59e44f385ce43920dfc1bf045d13c633085510892171c23644ef8b8e020a276c08325690b3e16982cf12a1137e2ab8545005113762e5911c89b3142c30444d186560f02214c4290925133e34b8f5a8997072c6e744c7854229ca261c4d3097b16ec3b0846a896f166c2f5871d08d5050606190f8803300640a0400f8032003a251c0190cc9124e00c871a88ef006439b446b80321c62229c0190ccd))) (q (q (ReplayFast.packedGroup 6 0xa845e046558af21652329cbef150225b41d7830517ed1936491871f12c9191634b8979182a385c7bd82e316ad142628489788c87421c54691cf15610c6e01684f114ae2cec18d83e11671190670b908714cd18963378e1689570b8425546179c2e421c534439f931e0e7c497417b85e205ec81e461389122aaa0fbd087014e07da1aac49d0dfe19b2003c355000d181e2458ffa8c072b4470b89428be7319438f8aa68ba7141c8b645c393561c7c4f045af8bb204149024571858a15c22d4c08f01bd13ee49b9087148913be79184518ac61652207c963210e29da1f5c967210e29ea15fcb730b52263a144c489098908a6271822884db0f842e9426984da09a212cc65b09dd089632d82be844317c412c421583ba1ae2101c2f7051107fe17b81fe82ab0b8410a41498cb6080a085c2a705422cd203cc2a716f900b60a481550216089458282ed00f200b426a8c37044214a461a422182aa052403c810b005a135461b848b044a0ebc617803f130105560a48079021600b41f18afd091213541e98c1c8293089403c83e502160f8457f802d02aa309c1f083e509aa30a416a82ed0291055603c83e502160f8401683af183e089429c8c290d5a25ea085c451021608942e183eb02aa30d461b8529186505562e185af0be6055449d8989046e0aac49382a71222103c4a64155854e088424481ad054e116c27d83f920f20554300c2a1166d055622d83f920f212241f582a1175e08dc0aa8a6c89f70fac27d842b0bfb0a845d245f3854e2da421582a11759170e26a85af854e2d9c215859b85422eaa2b8c09d003915be16a82d3130d1146085822508b611441538b5f186614de33085c288a314e41f5845b08a219842e184fb854e2b243718b6a88a314e46278b0b08770bbc37143eb85da0bbc587410b821601e411283e10c02135421d82a10a6e0fac2158bb888770a9c30b410b80f208941f0845b0c020ebc33085c3021610ec153894e88770a9c27d8b6c87d70a9c5bb439d873a2f841f18bd6873b0f941f08bd8844b01e42a3839d09aa08945768be10dce2fb21e9d0530805089626a83e117ee2bbc4b68bf905c20bd40a4415588b60ffc171815506aa01a42b785910052158c293864b040e10ec3c0415587f2135424a8451089e045c08d8155006616ba00cc019044e0f4c112439d8b360e745f6848b15da0bd42b8807917c20f8c2b6896b17ae198422d85c31692385c34a8f5d0c9a177430d439d80f2166c2b883e507c22fe45ec8623091625b40948661075e116c5f780fd0b862d2c70b86950d321c441ce870907d641e414f8b948b87172c1ff90f70c2617e402d459b80f215c432e8715057e166c1f08b93053e2d222cdc65d0e2a17f22b8c0790a8f2fa4289c3e117e914268438a8c896f14b429884b688531d942cd83ada21e435c05280a30a5a14c421443ab93522474499896712ae46740ad825105c6470a18cc91d126613744b342d182b63f040cb85c2855f2a344bc830517d909365f58c1512ee2a2c24585088433093410c848b093e1ca434b82af124a392c4b542af874a0eb45f1424d97d630544bb8bff07562a2a10cc979074a3002100d0871c2e296207fd2a512b101e603c82af043203fc10082a704430a84564842b15b508061008c37186a144c245823f047a127c5098a950e523d7c92e919d054e14ac2d890f516bd08062448201093e1c9c3998f5d0cf2100c18e8a9e8403122424f87270e523d7420182ab054e314450f8b6b02b649244c440ff843201e41578201161a0a8456d8221160e03fc2158ac88403086403c82af0402093426a8c32849b122416882d504990b4624482ed153a0b4411e8fe0849b0bb47f0823d09aa2a6a100c21900f20abc1008489130230d415383a516be15c4617420181b2127c3948f5f05560a9c100925d0a56093426a8b66849b463c94f8910840303645b48a1d02b608046264219855e01e42198319043209343038489098a1ca47af8547128a1c7c48f4547891213143948f5f0d2e1c9c7ca8f5d071a421c7a991cf14aa294c40080f723764af483983b124ba15942d083a78d9a17ca126c3a7049a26444c98929047a144a126c24d054e2aac5548a5f257a0e942ee8aa1098311647e143a785da24c4244810f1fc208f449982a1098211641d38a7a84330c64301821916362c6449e848b074a189424f42198432251c2a392bd054e0be408e85dd1f2e24d210cc489098a1ca47af86970e4e0e3421981291ea6473c70b80f704322b4c150842b15cd180e30186411322264c289848b047e127c48987291ebe49748ce82a70a5616c487a894e8c830a9c30b83a50c4a127c2458b77085618ee1508bb88c4b0a9c3948f5f24ba0a84295929f16da150c59c461796ea10ac306c2a1176d180e244838d021e131439387291ebe0aac1538603135224744ab925d1be24672301c2a71ebe1a5c21981291ea6473c07b82a10bfe0866310925d233a1c2429882188bff2e442158bd4863317fc30183190c0f292458c830512790c6624484c50e4e1ca47ca86970632151c84382a11489180e498860309aa2a9c126898e8c070bb424484c51fc21c9c11e8f9506320a8426a8a768bff17fc301460585422b72301c4d50c030a9c1508bb508562dca2ffc489098a1c9c3948f950632135415385eb0b3a17be1508b408bd7) (ReplayFast.packedGroup 6 0x158c1a685e707962d0c15589e11f0614321e5c1e9220a0a9c3948f5f05de1b5c1a685e30bbe122c31182d5003e012c31a852d0a620aac0de84530d861d7412285bb021e06b44a741bd828605140de879c87630ec41f082a716dd0ec624592bd093e46ec27b87291ebe0a9c4248b8305aa0a8431b84b70c69005e0c783c7002e1ae425492328563104415890d28743169c34b83ed01fa063483983a108210d262eb83ca85672934843893e8363063c27e926a80c7018c0d88c12855b056c2c4851504f1087631382e305f20944893918303be172c8c0921700be05ac7cb41b180c600b42458c05093a1c9c7ae8dab173225d4245849d0e521a5c8438e17036203445a98a8905c608747bd8c108363122c57b81b117e902b68f680ac844331ec4cc8305156906c61f085ec81ff2fdc38f8a8080c700b40d88063209a25e44b8849d0e4e1ca47af8221124a1c7c4bb896d1f2a3d74311838d07c2008c2b180fe84433e547ae80d105fa188c7d0896d0ac60e341f080ff8c96187c1eb82b3086a1c22031d04d00c60d2488187270e523d7434b82010a1236ac07f825103fe0ab4330851121ee11a4110805a855b188c34b90871f2a3d740949129151604cc02581891daa0e8c15d87090d8e158c540861f086a0f5a031c0d105fa41340ee84f11f4219142b1806322061c9c3948f231eba3e5434b82ad0c3e385c7b385e301ee144c7af8697106e2d545a5842903120e341a383d680c722146038bf109560e341f084c51eba3e541d883d707b61ca430f80630d2e3d7c21480f72215144e88b82e30937451403241b1836225e449c83af85ea14fc79141b1805a06c41d78c0922061ca434b82af0a110ebe33083af22061c9c3948f5d0d2e36ac84382af14d6291c100929305ca1b8412885dd07ce37ca1d7d04d055e0d261a4849c855f198424d41b1805a06c460491030e521a5c70b8c150a2614220d8c02d055e06c488187271eba36ac56b8403172906c6245802d03610d263948697210e2a12157c3af1812305488182e1055e1ca434b8f5f1c2e442c31a8b5701ea16c41a443af8a3e440c39387291eba1a5c7af8e17210e0ebc54591291006291c964804b0c6a4a4c29685310acb177c25ec5e309790ebe1d78403169614de17184cf17ed147e24581b1980e2bcc0d681b117e1144e14c8b568a03121c260c48918b90ebe57c8299158d0e9e36c802123c5039e2448fde81b30a9c300402d874e00b406891d701ce03642cd43a781ce03645f4437d9c2e2d22073c02d01b2140407384f1075e03448eb844d074e0df41d7910509271ca434b91cf0bf911364b58bed14fe2f8c245835481cf00b428080d901a2475c0738bed06fb0a845d740e781a2475c073856f06fa0e9e150895a86fb0bf406891dd0236045c8eb82a706fa44141cec2ef0e521ccc34b867906060a845d68a6d09fe012a1bec1dd006647a47b8860081cf122c17e80d123ba046c8eb8beb12d62e4c0d68be308b2039c24f839d053e2d241ff84c10bf2113494a838301260cb408691e881cf116406891d717260bcc39387291eba1a5c3248e170bba3f0c5a440d981b2039c01680d10a02475c1f08bb50542144a06cc37d01ce00b406891d7092614e406c82a114ee0e9c2448e4b17a1036606885e90236475c17e81dd01b247a47b882a1094b2ed424484c50e521a5c5a08e1712c5124e07385390a3e124a1bec0e70a0200b218dc16103b1042e244848b17f1039e01680d123ae039c18d810b0432122c1be85eb08a319bc84343e585422f421bec2a114ed042e17e80d123ba046c08b91d703ba3e8401991e90ac63dc408580d123ae077417e91dd022e046c01991e91ee2129218dc0e70a26039c609802d01ce0c6c245849f0e521a5c544908712e90c6e17e80d123ba046c08b91d703ba3e8401991e90ac63dc418d83e501be024c5ee431ba3ae1a1c609421985422f4a073c02d01a2475c073821907ca0f841be863b0542122c1d7802d01a2475c5ce895d08b60a9c29b831a86fb08641f080e7005a03448eb82fd23ba045c08d869306fa0a8401680d123ae0e9e5db830512b90df601680d123ae0a84537421981ce00b406891d705fa477408b811b0d2608641d783a705420df41f543a7891646ec24f85630e521b1c34b82c505760a9c150824d210e0f9c4a4424d94e2473c491421981ce00b406891d705fa477408b811b0d2608641268489054219f2126c6831555086624591bb093e158c39486c70d2e0b1415d82a705420864725908712c908664918a791daa295a073c02d01a2475c17e91dd022e046c34980e707c208643308bf9172a165417984ca84332a045fb830512d9039e01680d123ae0bf48ee811702361a4c073821906fa142210cc66101a2475c245849f0e521a5c07f84510b69039e2198219049a101c157865309160e342628e4b0e4e1ca44018a6b124a3d747ca86971ebe41cc2da82f3225219241d8910b0c6e16842b280e7074d1a4e06882fd03ba13c47d0803323d2158c7b88693094a042e8dd83e501be024c08544a58542259c5dc8b4509121294262469383ba3dc43228687073a1a2e04980de8c8b19145fc86898e520a22343c48b0b6a127c4ac84a516651a1615089228d07264c1828c688cff15e48fe467d97aa392c53d466b9ee227ca333c24113bd199604981d68caf)) (q (ReplayFast.packedGroup 6 0xb8c88081a703d20914089828704f606a40ad82430533467c0e7424387c217a405e826d07b239d41218e7684f70914151827a850f14dc4b6427b94020a64487424592b20a645cd418d809e25c45f88489098a1ca414c8c06809f1974224828b21f21bbc281804e82d3008c016803d090e12743948697031a059e32f80e1028315342cb40c3971a385c4d2406380c6008c016824500460dd40618487093a1ca434b82e30c52449c09881df0ae609440b382728187030c14581408187121c24e87290b4e1c9c12882e3026209d413980c30b6203d40b4904712dd04c60ad813082d3169c34b80c724922ffa061c62905c6449c0ef82fb04a2460c0b3827b0b8a17640d180c30aee44c20b3c105020605ac25085e8826318a4171912703be0bec128918302d2059c061816b226204c42f4424592e20914602424d832e3f02122c25105c60bec5f88489098a1ca48c18245180e05062a8865d0baa0502122c2e3041100f601e82118d2e1a245f840638046018c243849d0e521a5c108916680c7008c01680628423197c0c6cb531c2e25d2063c12907da47340c680fd0561018e24b902b0cbe301201ec9711c2e2d3a011c02300c600b401e80c700f2440c394869705420faa063c02d00c6008c01e80c7090e127439487331ebe19e410889330e3e0c744d489470c4e091412882e5224e078c155891d0b960f748844245854e255a108c02300c600b401e80c7090e127439486970c2e190c7a980f50692018c1698487093a1ca434b813301463d4c07c80f70046421c40f91cd1c2e04a47af827f1586188431b852d0a620e8c6fc83f300d629541558017137501ae243849d0e523d7c8ce86210e6619e436b872705da3ef4092812100d5031e4ce8ab70982114201ec03d081201e424384a7018e1274394869705560a842e582ad13e9031e24e872905560a841258bd480f30a845e4403d807a01e4243825104fe07a415580c7063212743948697050d031e24e82ab0e523d7c12e81e907561274394869705c63d4c07a827302b616ca03cc99d00f2087463f407980f20f8462e407984a20e9463585d11dba0aac51a403d80f209fc01e8487093a1ca434b80c701a20854155836083070f5c6fc810f868e0d141f983ac818f2b5470b894680f32e144ce8e170d2e1ca41448c5c807b0bb401e8487093a1c9c39487330dae1a5c7af8679054e255c42c812905a611fc7a98133239a0c0c07b80f9024a04840518b8f05362e44310919d0c6e14b429883a31bf20fcc035c5bb0eba114c12784a3056a0d2c0c1821100d500f61538b848047018c063803d00f244143948f5f0d2e0d342f385dd0046043c843871f081e0f2c4b2410fa20a1ca434b82ef1e46158c12689230ba23d4c07a810f09f61b1c109c2c5057609da087c10f14dd008e88287330cf21ca434b834d0bba0bbc0118213063a478c84389430482080c48c4213a20a1ca434b834d0bba24bc1d08f53155e03d42e8841d0e5d008e88287330cf21ca47af869705de3c8c2b1834d0bba084c18e91e3210e1c7c1208023128a080c48d4213869a177410983cb04a24414399867905de3c8c2b18729069a177412e893106060aac12286c520520f54101890913721b1c15d8ed487ab24c488287291ebe0d342ef8a53123e467431b83a10a6216ea109c34d0bba084c1e5c5cb0071084e1778f230ace44143998679021e1ca47af86970e4e0d342f385e30bbe097431189310606084c4988aa91252203431b81291ea614c436780f7056719a423540c7807a018c01680c7098e0a844af90870d2e181a063c07900c600b406382cf05650ec633086e085670bbc1a691050bba1ca434b82b304060ec449584c912290ec684382ab1365031e08780c7059f1b7436b9104850f3d4c07a841c818f0c74551403d80f2018c01680c7007a0a1c1a685e7220a1ca48cb8697055627c44b185cb05590a1e8cb820e807b031c03c8063232e0aac88287290d2e137420e803d123107d61438df2818f01e4031802d018e07d415591050e521a5c1a685e7049625944f983a1055a17445df424b9ebe0b548ce86370b6214ac87a929f121907d6063834d0bc6177c0fa42398556289a0fac251220a1ccc33c872905de3c8c2b1834d0bba0b8c11c82ab03ea0be436491811f82460c4e6819707aa3b720facf5f05c607a416a81f5233a18dc26782450b6214b429886c51dba1e3c23b423984a24414394869705c6043c1558239144e056c13980f51ea6264211cc251220a1ca47af82d5233a18dc2d8852b1dba4a7c48940c784960b3c15582a1178e2b844f6895f03ba08e40638f70859f043c1508bb084970aac88287291ebe1a5c12882e30496056c13a82730b6203d48ce8f531335092e1718a33099e245203cc063005a0ec415382cf079601e488287290d2e2994843895480f301e4169895480f3255424582ef1fbe0aac1a68f230ac6441439987290742277c36480790252179c2ee824b158a1a5c2b18f830c05092e1738fdd0c46084c5a086d505f2092c14984d7032e137a1e5c66105de13ba167c2a7170244143948697059e254484391cd14c20a6c5bc43b180c600b41d891050e6619e415387291ebe0d342f383cb0556170c1ed8a6716860c7400b8ad287b744143948f5f0e3e295c00b8a5f021e290a1e5c063005a0ec415382ef1e46) (ReplayFast.packedGroup 6 0x440c39486971c2e2d9c108d169007108068b48c4082d317dc89883250a0e094417d86291ed100e601181690072313a0b4c03902d2008c016818d175607de17985e721f506360fb8be482d308040c686270072008c17c816905ca0944893821d010e11341f38439069905a601191030e521a5c24c8168810f484c2eb852304ea021c7d6418d805a008c01c8c4122061c9c7ae8dab0e5231345d58f5f17d226142b782a7031a46745b38a9b0b62013a100c023007200b462041eb953a0c7458640d5854e2d8a01cc0d5004600b40f58039130626241a685e712b60a9c3308073129900e6016802301aa07ac10091030e521a5c7a98e17054203d401c8b6b0abe0d245d740398e521a5c7a980f51c2e473c1a685dd00720b94330841d21ca124a01ccb610b9200e2100cc4509160a9c5b186610dc201cc249849c83d715bc0f589831312261c881834d00961ca439985e70a563d7c33c82ab054e256c31a8911129a16c400b90f512760c7449341eb8ade07ac88187290e661a5c33c91cf1c2e0a841008b6b175e084454f831d161e0aac00b8a1e840315bc88187330cf20a8439486971c2e473c7af82ef069a3c8c15585df0bc608041108bad04960e72110cf5f05de3c8c100821104422a7450e831d002e2c32110c2ef1e46012c0c686350a3a20242614211809e0b8c2e882091875080641f8b69009618d428e84c283d7311462181eb03ef0a845d341eb854e2d8c24581ad187217440278a97031b0bbc2458fdf220a012c394869709fd031e063869481ab035401191030e521a5c0c6866102d2465c370844c831b035488187291ebe1a5c3938f5d0e66121c011818d04ba21cc5f6896b17d636ac09482e1035a442c88790d70eca2e4c5f180f501ee027c26985b105f208240278279057629fc0f5852f037a2bb400b80d11d3608bc216845d03eb034c06f41bd8c460bd494986d50bbe178c159418d81aa440c3948697004605a20c1c1e3003905a61be896a81ab008c0168be4818f1c4c7b640a38d2a028c34c40c385c214d40ed81f6814b044c2f38f6c81471c44051406d8b2a165c06a854900be18542de806d2461028e094835280e7172c87b85490a7a01ae02f861480c716dc92a404f85c60be41288f51242e09d48c1918104d2017c0fa40278ba248b2011c02300c601ac0278027005a01cc91b80c3090e127439487330d2e19e418e82a10306103a039d2370d0901ae031804f004e008c016865b246e01ac88187290d2e421c70b91cf0542295c3708a7080d7131c84386970e520a841448bb080c7013c0138023005a01ac0318487093a1ca47af82a10c9a459c32f80c680c724ac4cd871f0ef21b5c031406b809e009c011802d02d2440c3948697251a028c7a980f701f224c415091cf1c2e421c7af87271f2a121c09480a500d6060c0398a7714a20c942fb818f2262158c0c682ab1371063634b928d210e3d7c094862124ba0e8c553881b021e1b4a0c1d1010cbe459c27d406b81ea0a847af84870556060c2f98abf10360e34310925d0da614c4296806a8307038432f916714ae46344d64169892e05a4031c28900c505a63948697210e131c815865f0441031e1cf89a4814b1a5c84383e103122aa2027c02d0046009c02780a5018e121c24e87290d2e0a9c32d84f3060205245be91cf12a904c618081bf0bd1031e1809237029213d2061c2a112bd0296145865d088e112423385c704b216f432885770051013e01380230c5200b40278487093a1ca434b8169014a030c17180c703ba449c2f281dd251a027c15082ab0cd5031e1718301018e0aac2f5891b0bee0b4489840c7890e127439485a70d2e1c9c0638c710ba204c42ce40c3890e1274394869701850296243849d0e523d7c8ce85b1014a060c17181311ef617aa0c1c2a1094a17dc898856303060a9c4aa4183890e12743948f5f24ba188434b87271f2a04a40c48f53251a385c15f80f70746214c0c1410f821e0f5a052c487093a1ca47af919d0b620294098859d0bd504c61e6813122ad0296243849d0e523d7c92e852d233a134c16a82a10c42169c34b86d70e4e180c17682a7037a2dcc4aa838d0252031c7a9928d014a028c6fc80f700d505a60b3802281ff197c2cb40ad85422d0a035c3f300d5013e0b38c590912131439486971ebe0aac63d919d24ba0dec6f88a30807b04c49244027809e008c016803d015a121c24e87290d2e1c9c38980ff05ca05a4843923712b2044c32d90e521f2009c4b7416981fe0b94243849d0e52169c34b8727124a031c0838a8281ff121c24e87291ebe1a5c07f90870e3e25da07fc487093a1ca47af86970e4e1c4c7ca8803124a2a2c094862121ae442c8878189074603dc6fc80ff07e605a40c68473088506361a38345075905a608884370bd202f41ec40ad950a25c41089086807b013c011802d015a00f4243849d0e521a5c100894b246e0a7c4ac40ad815a121c24e87290d2e3d7c10083ee815b25c45428305180d01ce3208e1700e6435a031caa318b60c144c5404f80c605a4011802d009e3014243849d0e4e3e545cc8113031a0c04314824303ba0344056424385c6069c0f4815b0531052617186290cb6172c87b85c70a8a05220f4cb99054627fa0c6c5e9017a151c5fa8e8704da158c0c2404f804600b40c68487093a1c9c7ca8729009e)))) (q (q (q (ReplayFast.packedGroup 6 0x86411c82850912315417680fd077a0a8411e8a76800f052c2fa845b048e0b042f4811b02760f04195805d072a10640f383c3000e1612160c0cd094204ec268428585a60bb40d68fdf047a2aba11cc629092e17d40a58219085600fc244860c807f00fc63842199f6e115c22c85690d1a425a0efc07502f5060608a8ea880eb038432f854b0b2d006600c80750a4200b203ac18100ea269c16982ed158208f418e83bd03be1b7407a86d722060a1418a418180ea06044978237131d060603a8087810e08dc17f408789160bb4553823d058501d6039802c8033006403a8087135215ac4ce910305421ca41798966810f00b403a80190302021c11c85d1009e086211ccc6718e6078624481ac83bf0ef407e8c72810f02dc17185531c5a0f047a68087058a0b040f081df062e3a4c2c585030a0a141c2cb82391f820d1418683190cad0d1625080df235e04f218cc1ad08c2071a186c5d107fa040c6e690b0847312ec02e8455080212820c0c18118ea174402782a117a906068e7869705421ca42ff910318fd01d600c8075005a0bb40c086e3131d06062658e9280eb00b400c823905c60bb405b81d50b0e060418680751e450c3624582ed0dc606b462a82cf0a36040c082851683ab0b8c749856303aa0d6a11cc02d05da02dc1868553231e1b8c11c430d85da1b8c63240758ada01d488181f70e5208245da40e788ba0c3200cc2ed1262006407389330dc624a2073c2ed047a0adc07389928333058c7d1401992620664016801915820bfe1768f230ada2a9a0ccc931005a006417f82ed06322b0c0d68ab10ba211f47ef823f137609f424e872905421a5c7af8a7b1ea64a3492e82f904a203d404f852b1e8a3f147a682b508ea04540cc431985da3c8c2b6852915510066176823d077a03dc15b831d0dba1b5c88182ed047a0ef407e86db0d2e4a3405080350db21afc07a81db02520c5421582cf18ea2f0462b86210e6a087c24486cf09a6167c29780191fc10c5617680e718b90c4627f925c85ff122c30942fb85c6133c18a42f78be248a20a4c30102910bce1b7804e859f17448f542bf8902144215bc2cf06390a4e05b855306220092077c18f05ee17dc93590350526032c06780ef078e0072157c59700ee1852156d07b095e3e1a148cddb1bd10146028833a8513452427242878122023400e427b9e5e3d2472483e91e81099e074901a814b029438b91f8833303cc250813c810f02cc89a4037806e0a4202dc26713de021c02d85cb06fe3b742c482530166042437092130bae13e476e803304aa022c26f81991ec509161228c0a84cf016c04384dd232e0ab46054245965208fc51b4087810e0abc02d40a784ce1a62043c287181501b60cb820a80b7021c036805b00e712042a7929c80b7016c0368087150e01cc13d405b810e01b4039805b05122f9a02dc2b7010e198403682e521ca016c12280a705422fea053c0a705ba016c07e812d0d2a1c4c05280870cc201b487b85490a7a172c21e82a11805029624780a4848b0adc02d82a112e5016e31180870cc201b487b852b05ca43940398b97177625848e783cf02521a7c5718bb3092209141ff865500b50ade043806d044a01cc5e782a1181d0a2e24086610a9e18f42de918b056e466c145808323a600a201ec03d1f4d09b6065906480db01b47d2806d054e09b214ec6610902153c8cd846d0c7901b615f8b5100da0a72168c241047a272215fc06d05560a9c4ee42b582760922036c0870cc201b2043c08718150ace2e482b188b20fe40fe429d855227f2136c29f172d021e1368087053a0a6c156c2ab146d021e0438c4701820a7614e8c5f19062ca411b8ab8853b0ab45e58087188e120414e90cb170d0ab655c8b29246e317c11b8c82853703440c786b924d60ca40f28f848533141c149424987820f0c19983950039030617f865b23360a6406082b9053604fc12480288537196c2de8fd6853312e42bf84ec85130a845d4408784da2ae44cf839b0512320c17790870d2a3d7431382f9054e2e1c17285cb04a2449c20e842b242e021c63b8fe9091e1d9c7cb4289a46e09b2143c2a7170d09ee1508a7484db0a845e542678e22105212cc2c504970954038424597762f0c1f68465176501ce3308072848718e48b9422185f6492a10ec2fb1f823e5c2e98658828b2a1c05389728287050c0a286ce842319a4007402b8b8200aa100d17b1c4e44620afc15b1ee216240af8174831b06341ac41d5899e1e020c6c1d5007b141482e8232805b03540bd82e50072008c0168487007a044c32d810721f2177488187270e263db41508be2807b00b406a817b05ca00f401c80231726256c16991030e521a5c8e68107174905ee0168023031a05ec1508bea82f7440c39486970e4e1afc06a803900460a844b5910b01ea2fa487f910101c2059c2b18aed231a29fc0bd89f8831b008c01e802d22061ca47af869701aa00e45d68b9312b646747a985b101ea0aac13c89e902c603845d5402d807a008c016818c81ab00f4011802d01aa080406c8b4884030d5c153896a83d7136c13340d581aa2f9201ec039246e008c01e8211130900f601680230072080488187330cf20874108803d17d60aac50e85f702d2080c0f5403d8e5200f45f487330cf22a6c18e8b0b0bee0aac1018a1a843b00b401180390402) (ReplayFast.packedGroup 6 0x8e32a802283ab01147194183830647a20e7c1e50469067e2bc819e837f0b14092810c82c3063c35c8119022a078c0b0801c82630b141288130837b068490c416182c248540ba41b58326075a0d9c015243206be16281be83570e5425d41a781a20bf485e8329045e3e047bf8505021905ee06882fd03ba0b8c36480b7228a085a03ec07d02d342f4547832882cf0184903415588e206bc1df404781be011c1df414b83c6106209bc3f91f3d038e25984af0c1103362738dc280d706cc0d58819241d00e611d81b48047014c2cb401995162ffc1aa8976800f00640038af7026e001c00c8ac70072008c5798afb091607dc56b806b00e62be2035c93915e6440c3948f5f04a206b43b290d715e216c4295847d03020ad40278f450199008e0398af912722bec24581ad15e211f42ad8aef15d60f8c24f81550e51001e003801916a60064003802300ea01aa011c023169101ae003801916ae1b9c5a5403f83e6295a003c03f0032001c0b3816903d205a40d3917a80b312b424e4007805a125c180862900b2001c8b4842b07920c9403585f70442038c08a8c05026a065c09d814b20961744293827d083205aa063c0c72399001e02c8137005a001c60281bd0296174413e817b182230144ba910322521c9c394869722160c2c0948621090e04443898b9917ea2a245ee82f103b60d0c3678283088506f602c8137000e3014016814b182217444ba910302fb0334394417b8bd23aa4250414b87e2440a003c059026e069c016814b055a001c0bd817d0bd2036c0eb417d8bea125c0a586290432046c08b813b02fa46340eb808f1ba505f67f4804302c2073a0bdc05902f62e6c1518a0082f704dc2fa8497029600b4314821912ea2fd40f08bfc826f01d4016412582c649da071c5f7043903564b683e312d100fe00c803f075e25e201fc019007e035401686e700e6304a06ac03f003200b43738489182a06b46008c1308fa0b84244849d0e4e1ca47ca86971ebe0554887863701ce302404f852b17be0f0c1f18343071645fc1eb40cd9ebe1a5c170910f221618dc04f80f50a5607b201fc019007e00b40398bf4807f00e400c8bf90916033424585d117ee03545f881f7007e2e540278a8081ab11f40aa8ffa819b2fdc0d68bee810f1744027403f85ea188c0ed82dd0252440c791929300961c9c39487330ace179c29986cf0d2e038c0de80e51ecd006601f801915a200b403a803f003200b456a82ef1e46158c043852915a5021e2a78136807f006406a8019010e00fc14592370bdd00fe01f8087003201d44aa403f810e006401f8075171a0334176824717022dcc88182c30e521cb411e86971ebe1bdc5328f53233a497405b80f5024a16c42959121078a05ec5ad403f8032021c0a4803f09aa2dcc0f08b7c807f2dd426a8489007d052624b862907f23edc1c984d50bea052c22c85850a0a113a066cb8125922df2043c0870032255c24583d3129d02f61508948810f00e41698019019a02f4043858f08760522043d23d171e172434e923d010d05265c291030dfe11fa05ec0bd05a6052421d8b91170a440c394872d0d2e3d7c37b81331ea6467492e809f01ea04942d8852b22c60f145ae817b862e08b20a4c2ed16ee3c8c5b982b70ac63a4c52f40cd85a6006406681490b1e122421d866f08fd052624a86271f6e0e4c24082b30a35033600c80cd017b02f4244843b172206b45bf40bd96ea155c05e8b6c819b0fe4066843b0a820a845a240cd88fa2dd45bb81550c0d02f624581ac80d7033490f405d8d2e3d7c1884019805a006402e806b00ea250a035c94712860bbc03985291289017600c814900ba01ac0bd817d017905ee24b85d102f60f2419285f70442060408c8507043a04ec2c2827d0a4e08e40b540bd893a440c2448b1280d701d402ec0bd00d601740bec7290d2e473c58f406b85a617442c3817b00ba1ca434b8f5f02663d4c04f80f5083a3d4433182bb165e497429583c51f360cc403540bd80e605f405e805d0e521a5c7a980fd05a62c8c59082ef003e012c0ea84ff149502f616985d100ba1ca434b8f5f02663d4c04f80f5224209e40c080bd030211f417c81f124ba14ac7a682b5023204f20f8cb31069a17740fa8fc0817b0b4c02e87290d2e04cc04f8f5f08fa02f406681f1049214ac92e41f180ba1ca434b8f530e4e1c4c5988b1916062c9c245834307c6048421f84630df905f6175807305a601740be87330d2e19e4099830305422ba45738ae100960bec0f88a4483cf3aa408180f12161077e03b916f00bd052600c814903bd05f6394817d0c09077e215817b85422b920a4c4d50856006402e87290d2e3d4c07a82cf054203f456f405da20a12742448b1a8033006402e814900ba016611282e50b96196c31f86ef23ca016202ec17b00ba077c0f3820902d217aa104c169016e057c104820f047e4b02107cfbd0dba1b5c881820e8413052c31484970bea08640b48209035a0a84111420985422ef20f3c16907c901760ef817b00ba0bb449881e71fbe12244c741e7847a24ba02ec05d03ce091c1048284848f121c2448c588413174417682c3093a08f411f8729054226dc34b827d14ee4a341e48209022a05ac04f82bb0473128420c41e783ce08e4243848918b508e617682c283cf08f455f405d892e18a421585f50296)) (q (ReplayFast.packedGroup 6 0x4492039c253061901862e882fd092a116422b81e7000604ac0d58fb680930ccc08280490789015e8a581b50b01011613180de80330bf411786b90bd207348768278801300b412e800700ae44040688019002e19fc04181550046117c00480450c3a1864071909b00c21b1c2c692ba80c303448ab81cd046616340c240458b9e170408680650d8d002612e80070032015c041815501a2008c22f867f06b2000c00b807322020bf489181d903ae037c84d81670322027c05892870c3206842ee80090d8e0b2c2b182cd00f2121c24e87270e523d7434b8647026625fa004c01904ba001c02b808301a2037c05881d7032206840aa802308be0bf40398003224619fc0ec81670c3a0d6484d8017057608ac13b85911fd20022011c0830d16024c058912303ae064c0c89089003a0e1c10c85970b22183c12d80648033015c12e800701a202e417e80610032008c04a921b24f2472a011c0b5008a010c908827902ea152c2e080708033097400380610122055402b80d101720bf40118019034e186436391ab0bf615d48ad805e80330974003805700c2008c0488155011a034405c807305fa16c42e785c102e6019411986c704da164485e82bb02ea14ac1c181bd01ea0c5c09e848502c2127400c872912621a5c2d38f67082a265a011c0d101720bf41c08023034e1b1c8d5857501ba0f040ef858d0c29008e2e08611004503ae1b68f2c80c30974003805705fa02e406881b3034e1b1c2b1822f01be02d40aa80ed08be000c04f91010c3a18642c685dd0ebe04f424285b91d3609e407a810901d60b34030849d0e4e1ca47ae86970c3e04b448e41b384ba001c02b80d101be02d40aa80ed031a117c04f80732202173c2e086df00ca1b1c0f28153250e164429581b300c2049a0d9c97d230a30aa076c0d10326037c05a815501720bf40d386c7045e15e42ba90bd070a06cc11883bb04f209542cb80ed248e0e1a0d3c2c50576455c0d391731d3607b20c9c5cf0b82008c032861104661644940838682cf170413781f082c319c4318412793ce07dc508406188be374202bc05700c2097400380d10bd20bf48a786ef027e459c22080151fd246340bd813123de0aec90c406184ba001c0308251024e442409a8160824f015c15f825d000e0184062842b05fa064c0ff825124123e740688297037606e40e0845f0c3a16942e78167024e09bc0c780dd242202520e0c1b3001a063a0d9ce9b03660e120ddceff039607046ea8ead036703740f74193869e28ac48c849d225212b20c7c18f0376371a0c7ceff03863752030c25d000e05ec0304187816a16a2097c2fd23ba046c08b8155027616a2030c06104ba001c02b80d105fa020c0aa81870c3a185422f85dd01261a2c0da81d903ae027c05886090002064400e85ab031e04f42d6848501ea12743948697025e25d41a684a6831f027c12e800701a20bf4088813904120ee416682bb070a1b1c1a0856300f2121c23c844280f3063c24580792099063e24e87270e523d7434b8647255d061e04182bf0b9e17040b381850326043430480290c36117c04981910c5a1a2c0ec80b104de061a0c2c1d703a20374049928282ab034417e91dd0236045c25d814b8276052a041c08f063501ae0719151058a09548c8823480c30974003817b04ba001c06882fd00ae020c030813d090a119c8ee82bf0c3a185422f80e3093a1ca403584310a1605540d28e9b243609e20b6c2c50576485a030c61d0c2a112c071801500c1029e0ba91aa8107097400380d105fa020c09e848508ce47742e785c10b62015c15f849d0e52029c18b806b0862055422f84d90c35029e053818f055625d2035c25d000e08bc16282bb00d605b2041c25d000e173c06882fd010601ec0d28507030a00547dc817302ea08d20c2c057057e0974003808300f6069425c9207022e04ec17e80d1029612ec9088184831f44a40c78729093a118424584890216071c62b418f8d2e3d7c8e6876505562ffa053c919145644a48e680fd014d061612e800701a2037a0b6c697123228ac89491cc8107097400380d105fa05b404181b282db097484880068107097400382fd01a2045c08d813b029612ec02b82bf04ba001c0b3921101bd01867f4841280af097400380d102f6015c128920900c2125c1e48325044204540c7857d03f604ec0a9841902d6037c0f791a480c309440bd866305ca120494e829b0485015e041825d000e034402b85e907ee05ec17e816700c215748ff81c922ae47ba041c25d000e015c712816d01a217a40e48083226204fc2e083ff04b6186408f8f01030907268c6912300863fa20d3d217243105b612e800705fa034402b85e923de0aec0bd81b31c4a17a417e83ff0646046c08b857f027e060c2f0833502d9015e12e80070cc6120410b81a705fa4a742aa80d104b2172c172817b04860f9c13a921704323d2c004c0d10432117c0d48619217e0ca40e6928700ae0724004868e80af3a3c6e18e211d023a2c7468e87099a015c7e7421981264374345421784ba001c17e866305ca120494e855501a209641f391dc830b0bf43148131059617a40c28dcd045643b40eb420f82e6090c8ab824a841306bc7dc827683eb47a40c182c5242d07c6135812683db16e409e41e985fa077488b82e309361b220f0cefb1dea38ea0b0c1612465) (ReplayFast.packedGroup 6 0x1c5b84105800e303a07fc007190503be0038c4a81cf001c64240d5800e2cb2065c007157903060038c2c817b001c61140b7800e2d6205ac007160102c60038a90815b395c73083671cb502a62a6924e80d7001c606405d829e04b202cc065021a08d2014c62b0c5a00a202bc007054a245a025c00714c62aec8028aac80830a440208f3d06e63c72020c377252100fe0038a8724ce2d42016c5f10299007e24790068013318c003c009005a001c02e80d100b20b84035801f02aa02d406f80410a56012a00fc05d00d6122c02c81ad003e001c016802501a200fc02b8b4f14c22de4177929b074e158c7ae86c7200e0b142ee84d700ea19fc212407580a61642035c007003e00fc02b8075170a2d5c0e2840880b3007c003802d01a2015c02c8155038a02d406f80410a9e02b45aa4059807e00b414e8b82803f02a402e805900ae001c5a9929b0ac61b24532801f170207142f740598152122c00380d105fa0174016805716a62e34169848100b22df42e4806b17020ac48ee406b80ae001c0168b8d00d6299402e80a916a60bbc245807503ee0b0c5a0829b0ccd02a602b80a880bb001c02b805d007e25440e280bd1295017602b8954803f440c00f805d0e5101ce2d891c880af01cc245862500ae011614f804480e7015c0398e170d2e1ca424e82a700ea042a039c075053e259a02bc057091618940398007038a0a9c4b84073807e001c03a82a705360aa4487405780e6001c70b86970e5212740e2807500ad01ce003807500e607144ce407380ea00fc4d34007800e0a9c039848b0162001c3128938816301cc003848b093a1c9c3948f5d0d2e100c70b82a712d901ce03a800700e6385c34b8729054e042c24e407380ea01cc4bc40a9971e01d600480a900ea125c00382610af602c4016803f1f92034419485e90ebe04bc1508b3c816302a403a80070af6125c1308301005a00fc068804706522d3c2f484bb030e1d7a054c00900ea02c42f78075015202c407792be816301d45a940a9800e01d60168075054e02a407d8357005a097405880c1182245d42d880cb08fa301422c83f903fa0c3a058c0a906ae00b405880b70292301205bc25d019502c60548357180a14e460840a9854e25d2006c0db001901ce153800680d702dc2ac82e71eed00fe0398007220200b40398007004a0024243829d05b202c424e87290d2e3d7c31b852b007e252c5a58a59035a443c0f98b4d013e02a407383e3168d00fe0168073000e0a74012800905b202c4243849d0e523d7c31b852b0d2e034417e804708660a84035910f013e037c1e08f4d008237f409e800d02d600fa035c48700e600b4003802500120a74058849d0e4e3d740688957124201ac00f81b10482242a058c00716aa2e440fb8b430556005c4f04073820a0b6c243849d0e523d7c31b852b01fe121c24e87271eba0d5c01680b1004a0344039897905420a944b38017123901ce0828487093a1ca47af87271eba0d5c16d84b504ba00b40fb82a712b225bc0d880e701aa01ca058c0b1054e24e4201896c820b0d5c01682a712ee153c330859681630a9c4bc4045854e2562012c0d105fa1b240ee80b7004a02c410a8579008a08ba076c3f5021d033e24b822081972ff49228b528163154c01280b1016e3b0205cc47d056901c606780708083010490840b1852605c2046c007159d020622c859280f3136c0ac403b807607aa039c92502e20544487406b92ae36ac4a44061873245aa024c5f70405011e0f180cb072a02c404e402382760f0200cc47108ce02d40234009805a0974003817b005a006412e800700121744024827d00c203440118003031a01ac754807900e3022c0c8808080d7034433f80170ba20bf40d7806b045e01ec08f83fd020609e40e680df02720ed2035c5d1057606fc13b84d721da0d440eb404980320974003800908fa44042e882fd01a202e402480ed00d604f42378073257249d41939157031a46ac0468dd100e20f8c4f582a113f50236005926f00e101ce12e80070032002406882fd0ba20124076806b1d52060c0cf813d08de02e4880845d031a01cc2a5902d00a6096413c9157248e10848d58369031e01c2039c4710b7247648c9406b84ba001c004801905fa1744068804901da440405c8057076206bc8f782bb22ae48048b9827700d63a6c3918183235e109c03d8dc900e2055c1f1849d144e05f44894019803200b2038c1271411015e2458500803309740038009017203442e882fd009201c407680570bd204c400d807300321bbc8a7813f024a46347808fb88033125c31482fd0ba2034402480b9011a007418683fd02060aec1da801901bd0236780914b024a04fc32784d680e7097400391ef057648040fa8277235e01ec07a8dc912320d3c894866f1ecd015e17e85d101a2012407680710172198c0398057058a094c0d7822f027a0644238801d0276027202bc2fd0ba2034402480ed0172015c08182770576023411a405781a2015c780807880af0bf483b827704ea09a40f1801d0116015a076c0d104a20604904807982960072039c08d0d8e0b1415d807880e30bf42e880d10092189c17286e12426041c12f807304b2083c16581e3003a022c8a581b51f55012623e8333020a16bc0b68049085e0fec03840b988b204dc0aa408d9b8a185203cd15101c6))) (q (q (ReplayFast.packedGroup 6 0x5600f80d105fa19fc0498387017a106c193832d028209a2001c07d00f6047c07890bd002a000409c801f01a20bf40018fa1046a0b24012859107663daa012c1e5016201ec08f80f101d2005400d802502fe19fc0ab40258162016c20f80bb01be02540e68ee10089000e058807d00f6047c07880e9217a0bf400f80d1035e0004203813900b615d42bc822b23ce05fc0d4809901ba073400682790006074c05682cb05d20814034859900760a8c10a825f068607b2001c01f220201ec08f80f101d2005417e80d1035e006c00186192162038c19d40038272106c001801f00b6034417e82cb08f60ba401281408133037c075809901ae106c04d847a80fb005417e801f01a2006c000813906520ce42ba85790592077403e80b10d0205fc060904f01be02ec07580d70842105c1da40c18af215d40bf86810162077402d81d703a243b406e82131bfa39b4022c0ad038603ec022407d8cca000400f82fd06720774194857900b6117489c83271d3601be3488160800304e400f80d105fa01bc22f807d035e068406e800100c3075c12040018036117c02d807b217a047c05e80f12276165c2c892470aea15e48f381d904620004030407d823205a403e806f002e117c02d80bd01223fa40de407d802e016c13381bc80df01bc08a811900fa1a04058805b01a2005c0e380df20e204ec060835d02f1071e037801700fa016c96281bd818203f2037c07d003e034417e80151fd206f40378095028a067a0dec07d0d0206c607580b082f3001c189407d82f2068406e807d070d0686068868b048105e60d0819d229206841478619033a05ac02381788343007c17e8329067215e40f1914902d5067e10a826e808b01140b841458cfe463402c85c104f2084c8cc40c185fa034400f814503d2030415d86c723de15d40a9827903aa05ac0238159821605461558160828b09440d740c185fa41dc12081531ea102f61c280d7016102de94380b080bb1aec34b805c8163072405880c1028a02d68b4801e8163000c15080b7055608240a8824d002e02c405a8237017902b60ac80ac81fb03f4155828481fb061c153819e800f001c07e817082f30a2489c415982b239741b28e5882b30dac0ac416782ce3a2473d83671cfd05661b88e54829b17ec2bc819d0a1d0516150820882830e6429281ce825719fc02c410d828a072a085c25900d503fe16a82df034d01960a080650b29012602d8048819f100c099404984ee07fa00fc01f02160a840e3401f837a04340e38251234607ac00f812b019e0bbc02480fe819f071c12891a303d6007c0958249029a012602480ce829b034412891a303d6071c07f848f0362033e1558158803f071c12882ed0492033c2ee85f7003e03fa067c1c705da083417c822500b637cc7e0814d048a45b439a85070b62033c397414d85f23f040bc8df3023204540e382ed044a095c0d083a7047a076c35f82270ac6033c0a642578066057a124c2250f023d7412b414d80b6198c07f820d038e05341248587046e36cc12681a084af3b541d382e3034106f60de82a7038d07160b58257003906de0f6848d1b5a07220c2c133091a12440f68441020903ae93780eb036e378a0b3c28b06e20dac73c4161830a063c0b3830502c1070e0dd81c502e20c140e142a58806053a151cf351e520dc4786426f837e0a7c10140d581aa043c17a810481ab0bbc17680d4816f09bc05b40fd81fa070214ec6230c42039a06cc0d903950a6e0df817b03f649140354215854e0a8410a4297854e06e2149c2a1042d0a461558166850b0aa40df41b786d637b2075c37701d5055e82780d7850a055c0db80d685173a2474183651cf902961018105014a07ea142c157050a0dcc1b28de4850b37741b68f06844b016c1124283854e023213dc16b2482007213bc2a100d509d60e2829f036909ce0e282a7034d04c61558130849b094417c82e3009e460c8c085c100be09340d1426f854e0722135c05b036509a6014847a84c30b1c000827284bf04dc14f810684b3072c0d3830502f5008e029802284ab13842cb4007800e2652125c00704f5092600391b4848b001c1224247800e0b4202dc00700b5051600381448487001c2054241800e27ba11cc007102508ce0038a4e845b001c5954225800e3202111c0071891088600389a0843b001c6184219800e2b8a10bc00712c108560038b3e841f001c5d44209800e2e7a101c007172d07fe0038bcc83fb001c5e741fb800e2fea0fbc007163907d60038c6c83e7001c63741f1800e2aca0f7c007187d07b60038c0283d7001c63b41e7800e31e20efc0071119072e0038be68393001c5ed41c7800e302a0e2c00714c5070e0038b648383001c5bd41bf800e2d420dec007170d06ee0038b888373001c5c541b5800e29d20d9c007157506b60038aa48357001c54c41a7800e2a1a0d0c0071571067e00389dc8327001c4e4418f800e26d20c3c00713f906160038a3882fb001c496417b800e25ca0b9c007134505c6003895282db001c51d4167800e245a0b0c007143105660038a3682a3001c505414f800e31820a6c00718bd052e00388ce8293001c4c6413f800e314a09bc007176504ce0038bf28263001c511412f800e2c22096c007128104ae0038b28824f001c58a410f800e2bd2086c007133d042e0038bca820f) (ReplayFast.packedGroup 6 0x2dc00b8419078205d403b80d31f81005e2418017072e017c2b086191f8200ac0064017802e1014109809c809b3d2c7a6876a8027016c03581f5009a01148e786990e22004c215804f00e6079a009c05b00250136135804500b607d4000822d008e039c17a806b047a3dcc8e7403588061e047af919d24ba134c3c486790d2e12441698129046e442c8878303006a1034369838f07220e3429d83d1015500b601681f2808f197c00080b501c21bbc2bb819f03320902007c2d302520c0c39a80470db21b6c26981430d2e473400781ab03e214b42b29032801f0b4c18186db0d2e473409486d902861cd426983050a5e076c0f786cf2066167c25e400980a202d414e804505a609fc094814b029e00240d682ef009a09740008127047a076c1818735043e0c141d386db0a56087436786970b3e19b4885910f027e03e407b80a1030202e43348055001d0146022814f009a0c1c098404d854e041a023c12f24da08ca022c001025a052402d8221009a05f40bd804502e6100c3c08f5f00a2011c0b88309009d0146149817a809b05ec0228173000204b411b8148808b011405a8216808f0a9c0bd4045854205ea021c08902bd01067b391750d2a16c47ae92250c3100fe0678104807b032c18280ee805b07dc201813e80530a4402d893122d2035418186d91eba00a411682a501cd00a649883030db61a5c2e8821f2216443c29580f5013e09e474d83c502a1009e02d9169053a035413f810f03f607b408285d1091e05ec09481a703b6016c03580ff03be097409984030ada1e040a386971ebe19ec02e8097017e442c3b2859f01ca00d41084025846e04da011c1a70396030c087401b85f2071200cc2f904f5005e15e8260802b00a40d140138376016c153806a8023091c119823f031d00362c8801e8007000c066400b80820e2405840038242048c6e0400185fa034400091d723ba046c08b8003027605542d482408007000406882fd23ba045c08d91d7003e002c058845b00060374019807f007648340c18fd10c32076400b90448017034400f800105fa477408d8363007a475c024805b048219fc00580df011e12ec0f1809d072e08bc0e6800d03d202a400c821501020a6a006c10b0542085c0da8305041d002e06e81d90dca02f2001c68b01be02440c1400185fa0344000813d08de17a400f805b0006005406f800d03d216542bc800b002e004412980f30206004c00d859722ae18548d5807702a1006e919868b08be0cf2009c0df0b2e187493d868b08bd004606882fd000204f4238801506be007c001800d0b2a15d406f8287031a004c008807123960b1400d82290b2d006e00f85950af2455c00bc5cf0b820162009c01d03aa010c04780a702a609e2005c5950ac6037c242847108ce07b4099817b034e002c91985970b521a2c0458203014a02c40c681131d52059c0098f6a8017016c08281ed0ac6037c14e800b040646ac05285e7022647e40f18ea90f060a1c33981b68017061c2ba8153237a0944132829500ce09542cb83bf0202072c0058279210e028c851802703f5003600f80d1002a037c00182fd000204f4237805b003601ac0f6817b037e385c34c8711053e018c10181fb002e008c032816f007e003200dc0fd002e085200ac003003e037400a801a804716fc016401b81fa0edc2cb401581ba000c17e80d1000204f423785e9003e016c0f485950aea15e400d82412246165c02c80152381006e8de8ec9217a017c12a80bc802b464425f83bb017a42f40304003800600540cf401986f23e8200ac2fd01a2007c000813d0bd2000c00d8015032211bc85e804501ba023c33f8263001a024c058802300b607a40a2802500b217048ab86c70b1a3d3408580510031009607191768047016c30880470256008c054858d1e9a009412f827505ae0f7c06c40478c1e1844238846f248e096c2b840458cfe037c05e81d90076013427486110c1e016412d9153006605da01dc3870361009633f8609025618648c6912302c6024c10d84ea8047164411a8fa10cfe04ac03a84e30216455c15381c28037000c120401580060bf40688001027a11bc2f4801f00b60ca419c858d058a0aec0ee81e300c203747a6810b002a0904047809303a2022c00e80f320d6096c30c812b08be049410a401580b6042c071860f002a023c049833b00330a84042820e802b1464037400380020bf40018339058a3d92001c01f002e0bf40688001027a066c0ce90bd000617c43078059002a00648ad80b1012a03aa00ac01700b6056406280fc8027011c00c801c8007005c0008ec901f9000600f805b01a20bf4000800302320454146801501621a04009816b03aa005c0a6801b004a0a3c26b80590b5e0cdc2e680d7004613ac8518069015a042c0e180fb00ad009600f8017022a046402d82fd06520ce42c681dd0172056200dc01f029a005c068801302d6075408a811905fa006c19483390aea077402d820b0be2017c19b86910046058200dc28d051e135c22284b100b1004e08a811900b60344009804703c61ae482780df0066056200ac003003e000406882fd002a09b40f185750af208bc147845d0bb500560018115000205ac143832f08ba0e22001c01b000204e400f805b01a20bf403e807b217a047c0788003002a47bc0d291e703ba4ac42c88327213d)) (q (ReplayFast.packedGroup 5 0x410c80250369003608282a103f9002e023801e8013000c12040078006067a002c105026615b40874003816a000c2a1805b053a001c002800b000200340228129001e00440f880cb047208cc0d5848f00120e342b684030f021e1434b8f5f03121b4c33a80ec802308f4182812e801f06cc11e822c801b000406a800b000a001c02d800d0366088c9368044801b000406a800b000a001c02d829d0006150c02282a7007a003c10f400b8002002c00f805b000a000c004800705ee003400882510302020c7a284a1027602e400e841900ee01b40294011800a001c1398283046e0a5a006c18f032608dc0b6400b803e001400180070352004401480fc800b001c00f80030a86101c0d3800b037e00040878005030e08ec0134005820a002c0df8001021e007c001827f080e016c14e800700d6035400281330ada11f40c082510ba2150c13e8f4508460abc250801d027602e47d78395077e10640c5824b057609c2002c1a7021e076c022812901fe04340e58023255214d411d86950d3618cc36786bd0b3e07e426d80790b760014127875c801704140228e170d2a3d7400080cf021d001e02d8003010e000402280070a56002c0df832100d5002e02d82a7037206ec046925d00620142003c003010e001c059820502ba03f2003c00105f2001c08c811502d600bc01984a1013a081c1cb82b9001a162c2fd8298800f0be400380c9015e04f423885a2800f000c04380fd0006007c2a18597000e183c00581d70116006a005d0bd0076024c0698164800f065400c4003803e000c009862f0536011c00080d50006001c00980450c5e1884153910b0486070404686970d3e00d436d877b00a20c740254003808e000406a800b04a2004c02282e105f2000c08c80371f8217ec2f88015002e183c015803900220c0a015c6d90db63d7434b802a802f0be412880130c5e002c0008017008a000c08c8135006e3f042fd85f1002a3f442ee811105c20104004801103c100568c08014808307ec0c280c703d900e60c381a70072043a01bc0470ede0034295802da1ae1dc43bc8f5d0cee00ae886802c8007002c000825105f246f47cb80370a1646b490d802b0005005e17c83a8801710ac023800105f2002c7cb91bd032e004c31790bd002e00ac041804505c2160c01d860b01b6024c0e6815f027a09e42338471090a03d402683bf0216010401e402b808e183c2c1401781ba160c307803a801709447a280130c5e0be408e811501061284084918d0272002c22f80930cca1a2c0cb813b067e3e7405e400b810604248c6801d002e037409d833f0015005e8c6831f0106094434587692136) (ReplayFast.packedGroup 3 0x18241000600140058007003e003400080090b2e184487a800e8013000c024800b001a000400380450a56010c0074001803e01140058003009200042c8852b25860022000c007000600042b180110402069a008c00b0012000408781db0006080c024804505c204a400580d50c420042004c001007e043a002c00b000e007c001804900020014376803b1c4e40bc2c8852b1f8600b402240058012001c0e8815b0006002c006804901fe000406a8621008a04a4007810f0406069c099800503b6100c008c7810f0a3d7433d86c100420a02007c2a10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28894 : (runProg 6 (evenMask 217) (s28894,get4 s28894 0) p28894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h56 h64 h72 h76 h79 h80 h88 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4313,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1142 u88 88),(R Z5371 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5737 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,(R (R Z6974 u88 88) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z139,(R Z4527 u96 96),Z139,Z139⟩,⟨(R u28 Z1362 28),(R (R Z5456 u96 96) u103 103),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 Z2363 109),(R (R Z5864 u56 56) u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3352,(R Z7363 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z478,(R Z4719 u56 56),Z478,Z478⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5546 u112 112),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2591 49),Z6240,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3689,(R Z7680 u88 88),Z3689,Z3689⟩⟩,⟨⟨Z954,(R (R Z5157 u78 78) u103 103),Z954,Z954⟩,⟨Z1859,(R Z5639 u56 56),Z1859,Z1859⟩,⟨(R Z2834 u103 103),(R Z6600 u64 64),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4367,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1165,(R Z5391 u103 103),Z1165,Z1165⟩,⟨Z2177,(R Z5762 u103 103),Z2177,Z2177⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7061 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z255,(R Z4551 u96 96),Z255,Z255⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z5481 u103 103),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6004 u44 44),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3488,(R Z7500 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5089 u78 78),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1735,Z5570,Z1735,Z1735⟩,⟨(R u113 Z2708 113),Z6367,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3739,(R (R Z7758 u64 64) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z983,(R (R Z5185 u78 78) u112 112),Z983,Z983⟩,⟨Z1931,Z5670,Z1931,Z1931⟩,⟨(R u49 Z2907 49),(R Z6664 u116 116),(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R Z4139 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1212,Z5417,Z1212,Z1212⟩,⟨(R Z2212 u44 44),(R Z5803 u56 56),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3207,(R Z7131 u116 116),Z3207,Z3207⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4608 u56 56),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1490 93),(R Z5505 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),(R Z6076 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3540,Z7537,Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5110 u78 78) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R Z5594 u56 56),Z1765,Z1765⟩,⟨Z2764,(R Z6428 u116 116),Z2764,Z2764⟩,⟨Z3794,(R (R Z7799 u44 44) u104 104),Z3794,Z3794⟩⟩,⟨⟨(R u28 Z1004 28),Z5330,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1973 u104 104),Z5692,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 Z2976 124),(R Z6757 u44 44),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4472 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z1321 28),Z5437,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2302 45),(R (R Z5830 u103 103) u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3301 124),(R (R Z7266 u104 104) u116 116),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z406,(R Z4656 u112 112),Z406,Z406⟩,⟨(R u29 Z1510 29),Z5526,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2554 113),Z6156,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,(R (R Z7572 u88 88) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z923,(R (R Z5133 u78 78) u112 112),Z923,Z923⟩,⟨(R Z1817 u103 103),Z5618,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2785,Z6536,Z2785,Z2785⟩,Z3847⟩,⟨⟨(R u93 Z1077 93),Z5350,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2032,(R (R Z5717 u96 96) u103 103),Z2032,Z2032⟩,⟨Z3015,(R Z6848 u104 104),Z3015,Z3015⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4333,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,Z5376,Z1146,Z1146⟩,⟨Z2144,(R Z5742 u96 96),Z2144,Z2144⟩,⟨Z3051,(R Z7000 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z164 u8 8),(R Z4531 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u28 Z1370 28),(R (R Z5460 u56 56) u96 96),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2384 45),(R Z5922 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3375,(R (R Z7371 u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5073 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5554 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),Z6260,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3703,Z7736,Z3703,Z3703⟩⟩,⟨⟨Z959,(R Z5164 u78 78),Z959,Z959⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5645 u112 112),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2838 u103 103),(R Z6616 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4396,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,(R Z5396 u103 103),Z1172,Z1172⟩,⟨Z2184,(R Z5767 u103 103),Z2184,Z2184⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7086,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z269 u8 8),Z4564,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5486 u103 103),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2495 49),Z6020,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,(R (R Z7505 u44 44) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5094 u78 78) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1750,(R (R Z5577 u56 56) u112 112),Z1750,Z1750⟩,⟨Z2731,(R Z6376 u44 44),Z2731,Z2731⟩,⟨Z3759,(R Z7773 u104 104),Z3759,Z3759⟩⟩,⟨⟨Z989,(R Z5192 u78 78),Z989,Z989⟩,⟨Z1940,(R Z5675 u112 112),Z1940,Z1940⟩,⟨(R u113 Z2928 113),Z6680,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4445,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5423 u103 103),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2224,(R Z5809 u112 112),Z2224,Z2224⟩,⟨(R Z3234 u64 64),(R Z7154 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4624 u103 103),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u93 Z1497 93),Z5512,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,Z6092,Z2522,Z2522⟩,⟨Z3553,(R Z7541 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5115 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R Z5599 u96 96),Z1784,Z1784⟩,⟨Z2771,Z6444,Z2771,Z2771⟩,⟨Z3808,(R (R Z7819 u44 44) u116 116),Z3808,Z3808⟩⟩,⟨⟨Z1008,(R Z5335 u112 112),Z1008,Z1008⟩,⟨Z1978,Z5697,Z1978,Z1978⟩,⟨(R u124 Z2984 124),(R Z6806 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4499 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,Z5442,Z1341,Z1341⟩,⟨(R u109 Z2314 109),(R Z5837 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3323,(R (R Z7277 u44 44) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z434 65),Z4671,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5531,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2558 113),Z6180,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R (R Z7622 u64 64) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z927,(R (R Z5138 u78 78) u96 96),Z927,Z927⟩,⟨Z1822,Z5623,Z1822,Z1822⟩,⟨Z2804,Z6552,Z2804,Z2804⟩,Z3855⟩,⟨⟨Z1095,Z5354,Z1095,Z1095⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5721 u56 56) u96 96),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z3021 u60 60),(R (R Z6856 u44 44) u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩,(R Z4281 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1151,Z5381,Z1151,Z1151⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z5748 u56 56) u96 96),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z3090 124),(R (R Z7010 u104 104) u116 116),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4535 u96 96) u112 112),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1407 u92 92),(R Z5468 u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2396 45),Z5960,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3432,Z7390,Z3432,Z3432⟩⟩,⟨⟨Z512,(R Z5079 u78 78),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5559 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6276,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3710,(R (R Z7741 u44 44) u104 104),Z3710,Z3710⟩⟩,⟨⟨Z968,(R (R Z5170 u78 78) u103 103),Z968,Z968⟩,⟨(R u45 Z1886 45),Z5652,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R Z6632 u44 44) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4416,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),(R Z5404 u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2188,(R (R Z5791 u103 103) u112 112),Z2188,Z2188⟩,⟨(R (R Z3179 u46 46) u64 64),Z7090,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z277 72),Z4584,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1472 29),Z5493,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2507 113),Z6036,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R Z7523 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5100 u78 78),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1755,Z5586,Z1755,Z1755⟩,⟨Z2751,Z6392,Z2751,Z2751⟩,⟨Z3763,(R Z7782 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z996,Z5318,Z996,Z996⟩,⟨(R Z1949 u46 46),(R Z5681 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2946,Z6696,Z2946,Z2946⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4452 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R Z5427 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,Z5816,Z2237,Z2237⟩,⟨Z3258,(R Z7207 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z4631 u103 103) u112 112),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u29 Z1502 29),(R Z5517 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),Z6116,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,(R (R Z7545 u64 64) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z894,(R Z5121 u78 78),Z894,Z894⟩,⟨Z1788,(R (R Z5603 u96 96) u112 112),Z1788,Z1788⟩,⟨Z2775,(R (R Z6464 u88 88) u104 104),Z2775,Z2775⟩,⟨Z3817,Z7846,Z3817,Z3817⟩⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),Z5340,(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1986,(R Z5703 u56 56),Z1986,Z1986⟩,⟨(R u124 Z2988 124),(R (R Z6822 u44 44) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4253⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4516 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,Z5447,Z1353,Z1353⟩,⟨(R u109 Z2319 109),(R Z5848 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,(R Z7312 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4694 u56 56) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1564 29),(R Z5535 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),Z6200,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3645,(R (R Z7652 u88 88) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z931,(R (R Z5142 u78 78) u96 96),Z931,Z931⟩,⟨Z1830,(R (R Z5627 u103 103) u112 112),Z1830,Z1830⟩,⟨(R Z2810 u56 56),(R Z6568 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3873⟩,⟨⟨Z1111,(R Z5359 u56 56),Z1111,Z1111⟩,⟨(R u45 Z2090 45),(R (R Z5726 u96 96) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3029 124),Z6876,(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R Z4296 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4352 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,(R Z5385 u112 112),Z1155,Z1155⟩,⟨Z2166,(R Z5757 u56 56),Z2166,Z2166⟩,⟨(R u124 (R (R Z3102 u92 92) u116 116) 124),(R Z7030 u64 64),(R u124 (R (R Z3102 u92 92) u116 116) 124),(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4540 u56 56) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1411 u92 92),(R Z5476 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z5984 u88 88),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3454,(R Z7493 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5084 u56 56) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1723,(R Z5564 u103 103),Z1723,Z1723⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6292 u64 64),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3733,(R Z7746 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z972,(R (R Z5179 u56 56) u78 78),Z972,Z972⟩,⟨(R Z1920 u103 103),(R (R Z5659 u56 56) u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2893,(R Z6648 u44 44),Z2893,Z2893⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4426 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,(R Z5410 u112 112),Z1200,Z1200⟩,⟨Z2206,Z5796,Z2206,Z2206⟩,⟨Z3195,(R Z7094 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z292,Z4600,Z292,Z292⟩,⟨(R u93 Z1485 93),(R (R Z5499 u56 56) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R Z6056 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,(R Z7532 u44 44),Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z5104 u78 78) u96 96),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1760,(R Z5590 u103 103),Z1760,Z1760⟩,⟨(R Z2756 u56 56),Z6412,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3771,(R (R Z7786 u64 64) u116 116),Z3771,Z3771⟩⟩,⟨⟨(R u28 Z1000 28),Z5325,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1968,(R Z5686 u103 103),Z1968,Z1968⟩,⟨(R Z2968 u60 60),(R Z6712 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩,(R Z4167 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4465,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R Z5432 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 Z2271 124),(R (R Z5824 u56 56) u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3263,(R Z7251 u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4647 u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1506 29),Z5522,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2530 49),Z6136,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,(R Z7555 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z907,(R (R Z5127 u78 78) u96 96),Z907,Z907⟩,⟨(R Z1812 u103 103),(R Z5612 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2780,(R Z6480 u88 88),Z2780,Z2780⟩,Z3824⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z5344 u103 103),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1999,(R (R Z5709 u96 96) u103 103),Z1999,Z1999⟩,⟨Z2992,(R Z6840 u104 104),Z2992,Z2992⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4521 u96 96) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1357 u92 92),Z5452,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2325 109),(R Z5855 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,Z7353,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z470 12),(R Z4704 u112 112),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5540 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2587 49),Z6216,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3672,(R (R Z7662 u88 88) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z936,(R (R Z5147 u78 78) u96 96),Z936,Z936⟩,⟨(R Z1840 u44 44),Z5632,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2820,Z6584,Z2820,Z2820⟩,Z3878⟩,⟨⟨Z1120,(R Z5364 u96 96),Z1120,Z1120⟩,⟨(R u109 Z2110 109),(R (R Z5731 u96 96) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3033 124),(R Z6947 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4325 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1143 u88 88),Z5373,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z5738 u96 96) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,Z6992,Z3042,Z3042⟩⟩,⟨⟨Z141,(R Z4528 u96 96),Z141,Z141⟩,⟨(R u28 Z1364 28),(R Z5457 u96 96),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z5865 u56 56) u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3357,(R Z7364 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z495,(R Z4720 u56 56),Z495,Z495⟩,⟨(R (R Z1630 u16 16) u64 64),Z5549,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z6244,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3690,(R Z7733 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z955,(R Z5159 u78 78),Z955,Z955⟩,⟨(R (R Z1865 u104 104) u116 116),Z5641,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2835,(R (R Z6604 u44 44) u104 104),Z2835,Z2835⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4368,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R (R Z5392 u103 103) u112 112),Z1167,Z1167⟩,⟨Z2178,(R (R Z5763 u103 103) u112 112),Z2178,Z2178⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7082,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z256,(R Z4552 u96 96),Z256,Z256⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z5482 u103 103),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2490 49),(R Z6008 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R Z7502 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5090 u78 78),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1736,Z5571,Z1736,Z1736⟩,⟨(R u113 Z2714 113),Z6368,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3741,Z7761,Z3741,Z3741⟩⟩,⟨⟨Z985,(R (R Z5186 u78 78) u112 112),Z985,Z985⟩,⟨Z1934,Z5671,Z1934,Z1934⟩,⟨(R u49 Z2908 49),(R Z6668 u116 116),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4440 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1223 u56 56),Z5418,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2214 u44 44),Z5805,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3208,(R Z7138 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z4616,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨(R u93 Z1492 93),Z5508,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),(R Z6080 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3545,(R Z7538 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5111 u56 56) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5596,Z1770,Z1770⟩,⟨Z2768,Z6432,Z2768,Z2768⟩,⟨Z3795,(R (R (R Z7807 u64 64) u104 104) u116 116),Z3795,Z3795⟩⟩,⟨⟨Z1005,Z5331,Z1005,Z1005⟩,⟨(R Z1974 u104 104),(R Z5693 u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2979,(R Z6772 u44 44),Z2979,Z2979⟩,(R (R Z4174 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4487,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 Z1322 28),(R Z5438 u112 112),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2306 45),(R (R Z5831 u103 103) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7268 u104 104),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4659 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),(R Z5527 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z6164,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,Z7588,Z3632,Z3632⟩⟩,⟨⟨Z924,(R (R Z5134 u56 56) u78 78),Z924,Z924⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨Z2787,(R Z6540 u104 104),Z2787,Z2787⟩,Z3849⟩,⟨⟨(R u93 Z1082 93),Z5351,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2035,(R Z5718 u96 96),Z2035,Z2035⟩,⟨Z3016,(R Z6849 u44 44),Z3016,Z3016⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4336,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1147 u88 88),(R Z5377 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2145,(R (R (R Z5743 u56 56) u96 96) u112 112),Z2145,Z2145⟩,⟨(R u124 Z3079 124),(R Z7001 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4532 u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1380,(R Z5462 u96 96),Z1380,Z1380⟩,⟨(R u45 Z2385 45),Z5938,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3380,(R (R Z7377 u44 44) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5075 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5555 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6264 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3704,Z7737,Z3704,Z3704⟩⟩,⟨⟨Z960,(R (R Z5166 u78 78) u103 103),Z960,Z960⟩,⟨Z1871,(R Z5646 u112 112),Z1871,Z1871⟩,⟨(R Z2839 u103 103),(R Z6620 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3934⟩⟩,⟨⟨⟨Z35,(R Z4403 u112 112),Z35,Z35⟩,⟨Z1187,(R Z5399 u56 56),Z1187,Z1187⟩,⟨Z2185,Z5777,Z2185,Z2185⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7087 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z270 u8 8),Z4568,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5487 u103 103),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2499 49),Z6024,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3496,(R (R Z7506 u88 88) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z688,(R Z5096 u78 78),Z688,Z688⟩,⟨Z1751,(R Z5579 u112 112),Z1751,Z1751⟩,⟨Z2734,(R Z6380 u116 116),Z2734,Z2734⟩,⟨Z3760,(R (R Z7775 u64 64) u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u28 Z991 28),Z5314,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1943,(R Z5676 u56 56),Z1943,Z1943⟩,⟨(R u113 Z2933 113),Z6681,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4446,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,Z5424,Z1254,Z1254⟩,⟨Z2225,(R Z5810 u112 112),Z2225,Z2225⟩,⟨(R Z3235 u64 64),Z7165,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4627 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5513 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2523 49),Z6096,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3555,(R Z7542 u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5116 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1785,(R (R Z5600 u96 96) u103 103),Z1785,Z1785⟩,⟨Z2772,(R Z6448 u64 64),Z2772,Z2772⟩,⟨Z3811,(R Z7825 u44 44),Z3811,Z3811⟩⟩,⟨⟨(R u28 Z1009 28),(R Z5336 u56 56),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1981,(R (R Z5698 u56 56) u112 112),Z1981,Z1981⟩,⟨(R u124 Z2985 124),Z6808,(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨Z113,(R Z4500 u56 56),Z113,Z113⟩,⟨Z1342,(R Z5443 u96 96),Z1342,Z1342⟩,⟨(R u109 Z2315 109),Z5842,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,Z7285,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z440 65),Z4672,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1554 29),(R Z5532 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2574 u116 116),Z6184,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3641,Z7625,Z3641,Z3641⟩⟩,⟨⟨Z928,(R (R Z5139 u78 78) u96 96),Z928,Z928⟩,⟨Z1824,Z5624,Z1824,Z1824⟩,⟨Z2805,Z6556,Z2805,Z2805⟩,Z3861⟩,⟨⟨Z1105,(R Z5355 u103 103),Z1105,Z1105⟩,⟨Z2083,(R Z5723 u96 96),Z2083,Z2083⟩,⟨(R Z3023 u60 60),(R (R Z6857 u104 104) u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R Z4282 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4349 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1152,(R Z5382 u103 103),Z1152,Z1152⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5749 u56 56) u96 96),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7011 u104 104),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4536 u96 96) u112 112),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1408 u92 92),(R Z5469 u56 56),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2420 109),Z5968,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,(R Z7489 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5080 u78 78) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6280,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3716,(R (R Z7742 u104 104) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z969,(R (R Z5171 u78 78) u103 103),Z969,Z969⟩,⟨(R u109 Z1905 109),(R Z5654 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6636 u44 44),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4420,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),Z5406,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R (R Z5792 u56 56) u103 103),Z2189,Z2189⟩,⟨(R Z3180 u64 64),Z7091,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4588,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1475 29),(R Z5494 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2508 113),Z6040,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,(R Z7524 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5101 u78 78),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1756,(R Z5587 u96 96),Z1756,Z1756⟩,⟨Z2752,Z6396,Z2752,Z2752⟩,⟨Z3764,(R Z7783 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u28 Z997 28),Z5321,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1956,(R (R Z5682 u103 103) u112 112),Z1956,Z1956⟩,⟨Z2952,(R Z6700 u64 64),Z2952,Z2952⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4453 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),Z5429,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,(R (R Z5818 u103 103) u112 112),Z2238,Z2238⟩,⟨Z3259,(R Z7209 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4632 u103 103) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1503 29),Z5519,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),Z6120,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3595,(R (R Z7546 u44 44) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z904,(R (R Z5122 u78 78) u112 112),Z904,Z904⟩,⟨Z1789,(R (R Z5604 u56 56) u96 96),Z1789,Z1789⟩,⟨Z2776,(R (R Z6468 u44 44) u88 88),Z2776,Z2776⟩,Z3818⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z5341 u96 96),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1987,(R Z5704 u56 56),Z1987,Z1987⟩,⟨Z2989,(R (R Z6823 u88 88) u116 116),Z2989,Z2989⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4517 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1354 u92 92),Z5448,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2320 109),(R Z5849 u56 56),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,(R Z7314 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4695 u56 56) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1566 29),(R Z5536 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),(R Z6204 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3649,(R (R Z7654 u88 88) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z932,(R (R (R Z5143 u78 78) u96 96) u112 112),Z932,Z932⟩,⟨Z1831,(R (R Z5628 u56 56) u103 103),Z1831,Z1831⟩,⟨Z2815,(R Z6572 u104 104),Z2815,Z2815⟩,Z3874⟩,⟨⟨Z1114,Z5361,Z1114,Z1114⟩,⟨(R u45 Z2095 45),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3030 124),Z6887,(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4297 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4353 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1156,(R Z5386 u56 56),Z1156,Z1156⟩,⟨Z2173,Z5759,Z2173,Z2173⟩,⟨(R u124 (R (R Z3103 u92 92) u116 116) 124),Z7039,(R u124 (R (R Z3103 u92 92) u116 116) 124),(R u124 (R (R Z3103 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4546 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,(R Z5477 u56 56),Z1412,Z1412⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5992,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3455,(R Z7494 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z556 79),(R Z5086 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1729,(R Z5565 u103 103),Z1729,Z1729⟩,⟨(R (R Z2654 u56 56) u60 60),Z6352,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3735,(R (R Z7747 u64 64) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z979,(R Z5181 u78 78),Z979,Z979⟩,⟨Z1924,(R Z5661 u96 96),Z1924,Z1924⟩,⟨(R u49 Z2895 49),(R (R Z6652 u44 44) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4430,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1202,(R Z5411 u112 112),Z1202,Z1202⟩,⟨Z2209,Z5800,Z2209,Z2209⟩,⟨Z3196,(R (R Z7117 u64 64) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z298 u78 78),(R Z4602 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1486 93),(R Z5501 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z6064,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R Z7533 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z5106 u78 78),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1761,Z5591,Z1761,Z1761⟩,⟨(R Z2757 u56 56),Z6416,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3773,Z7789,Z3773,Z3773⟩⟩,⟨⟨Z1001,Z5326,Z1001,Z1001⟩,⟨Z1969,(R Z5688 u112 112),Z1969,Z1969⟩,⟨(R Z2970 u60 60),Z6754,(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4466,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),Z5433,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 Z2276 124),(R Z5826 u103 103),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3291 124),(R Z7257 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4648 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1507 29),Z5523,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2531 49),(R Z6140 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,(R (R Z7556 u64 64) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z920,(R Z5129 u78 78),Z920,Z920⟩,⟨(R Z1813 u103 103),(R Z5613 u56 56),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2781,(R Z6484 u88 88),Z2781,Z2781⟩,Z3830⟩,⟨⟨(R u29 Z1044 29),Z5346,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2001,(R (R Z5712 u96 96) u112 112),Z2001,Z2001⟩,⟨Z2997,(R Z6841 u44 44),Z2997,Z2997⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4522 u96 96) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,Z5453,Z1358,Z1358⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5858 u56 56),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3340,(R Z7354 u104 104),Z3340,Z3340⟩⟩,⟨⟨(R u12 Z471 12),(R Z4707 u112 112),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1592 93),(R Z5541 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),Z6224,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3675,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z941,(R (R Z5149 u78 78) u103 103),Z941,Z941⟩,⟨Z1846,(R Z5633 u112 112),Z1846,Z1846⟩,⟨Z2822,Z6588,Z2822,Z2822⟩,Z3879⟩,⟨⟨Z1128,(R (R Z5365 u96 96) u103 103),Z1128,Z1128⟩,⟨(R u109 Z2115 109),(R (R Z5733 u96 96) u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3034 124),Z6950,(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4328 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1144 u88 88),(R Z5374 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2133,(R (R Z5739 u56 56) u96 96),Z2133,Z2133⟩,⟨Z3043,(R Z6993 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z149 12),(R Z4529 u96 96),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u28 Z1368 28),(R Z5458 u96 96),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2382,(R Z5868 u112 112),Z2382,Z2382⟩,⟨Z3359,(R Z7369 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z505,Z4731,Z505,Z505⟩,⟨Z1659,(R Z5551 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2613 113),(R Z6248 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3691,(R Z7734 u44 44),Z3691,Z3691⟩⟩,⟨⟨Z957,(R (R Z5161 u56 56) u78 78),Z957,Z957⟩,⟨(R (R Z1867 u104 104) u116 116),Z5642,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2836 u103 103),(R (R Z6608 u104 104) u116 116),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4377 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1169,(R (R Z5393 u56 56) u103 103),Z1169,Z1169⟩,⟨Z2182,(R (R Z5764 u56 56) u103 103),Z2182,Z2182⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7083 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z265,Z4556,Z265,Z265⟩,⟨(R u28 Z1424 28),(R (R Z5483 u103 103) u112 112),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2491 49),Z6012,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3491,(R Z7503 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5091 u78 78) u96 96),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1737,(R Z5573 u56 56),Z1737,Z1737⟩,⟨(R u113 Z2719 113),(R Z6369 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3756,(R (R Z7769 u44 44) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z986,(R (R Z5188 u56 56) u78 78),Z986,Z986⟩,⟨Z1936,Z5673,Z1936,Z1936⟩,⟨(R u113 Z2921 113),(R (R Z6672 u64 64) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5419,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2215,Z5806,Z2215,Z2215⟩,⟨Z3209,(R Z7139 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R Z323 u8 8),Z4619,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1493 93),Z5509,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),Z6084,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,(R (R Z7539 u44 44) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5113 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z5597,Z1782,Z1782⟩,⟨Z2769,Z6436,Z2769,Z2769⟩,⟨Z3799,(R Z7810 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u28 Z1006 28),(R Z5332 u103 103),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1975,(R Z5694 u56 56),Z1975,Z1975⟩,⟨Z2982,(R Z6798 u104 104),Z2982,Z2982⟩,(R (R Z4176 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4495 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 Z1323 28),(R Z5439 u56 56),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z5833 u56 56) u103 103),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3317,(R Z7269 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z414 1),(R Z4660 u56 56),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1533 93),(R Z5528 u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),(R Z6168 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,(R Z7599 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z925,(R Z5136 u78 78),Z925,Z925⟩,⟨Z1819,(R Z5620 u112 112),Z1819,Z1819⟩,⟨Z2801,(R Z6544 u44 44),Z2801,Z2801⟩,Z3850⟩,⟨⟨(R u93 Z1083 93),(R Z5352 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2041,(R Z5719 u96 96),Z2041,Z2041⟩,⟨Z3017,(R Z6850 u116 116),Z3017,Z3017⟩,Z4277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4337 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1148,(R Z5378 u56 56),Z1148,Z1148⟩,⟨Z2146,(R (R Z5745 u96 96) u112 112),Z2146,Z2146⟩,⟨(R u124 Z3081 124),(R Z7003 u116 116),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4533 u96 96) u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1400,(R Z5463 u96 96),Z1400,Z1400⟩,⟨(R u45 Z2393 45),Z5942,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3382,(R Z7379 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R Z509 u76 76),(R Z5076 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5557,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6268 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3706,Z7738,Z3706,Z3706⟩⟩,⟨⟨Z962,(R (R (R Z5167 u78 78) u103 103) u112 112),Z962,Z962⟩,⟨(R u45 Z1873 45),(R Z5648 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2868,(R Z6624 u104 104),Z2868,Z2868⟩,Z3946⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4406 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,Z5401,Z1193,Z1193⟩,⟨Z2186,(R Z5782 u112 112),Z2186,Z2186⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7088 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4572 u112 112),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u29 Z1468 29),(R Z5489 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),(R Z6028 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R (R Z7511 u64 64) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5097 u78 78) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1752,(R Z5580 u112 112),Z1752,Z1752⟩,⟨Z2742,Z6384,Z2742,Z2742⟩,⟨Z3761,(R (R Z7776 u44 44) u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u28 Z994 28),Z5315,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1945 u46 46),Z5678,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2934 113),Z6683,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4147 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4450 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z5425,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,(R Z5812 u56 56),Z2235,Z2235⟩,⟨Z3237,(R Z7181 u44 44),Z3237,Z3237⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4628 u103 103),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1500,Z5514,Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z6100 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3559,(R Z7543 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1786,(R Z5601 u96 96),Z1786,Z1786⟩,⟨Z2773,(R Z6456 u88 88),Z2773,Z2773⟩,⟨Z3813,(R Z7835 u116 116),Z3813,Z3813⟩⟩,⟨⟨Z1018,Z5338,Z1018,Z1018⟩,⟨Z1983,(R Z5700 u112 112),Z1983,Z1983⟩,⟨(R u124 Z2986 124),(R Z6812 u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4187 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4507,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,Z5445,Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R Z5845 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,Z7310,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z441 65),(R Z4675 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1555 29),(R Z5533 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R Z6188 u88 88),Z2575,Z2575⟩,⟨Z3642,(R Z7643 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z929,(R (R (R Z5140 u78 78) u96 96) u103 103),Z929,Z929⟩,⟨Z1825,(R Z5625 u103 103),Z1825,Z1825⟩,⟨Z2807,Z6560,Z2807,Z2807⟩,Z3866⟩,⟨⟨Z1107,Z5357,Z1107,Z1107⟩,⟨(R u45 Z2084 45),(R Z5724 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3026 124),(R (R Z6863 u44 44) u116 116),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4294 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4350 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1153,Z5383,Z1153,Z1153⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5752 u96 96),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),(R Z7017 u44 44),(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4538 u56 56) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1409 u92 92),(R Z5473 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5976,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3451,Z7491,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z550 79),(R Z5082 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5561 u103 103) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2651 u56 56),Z6284,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3719,(R Z7743 u104 104),Z3719,Z3719⟩⟩,⟨⟨Z970,(R (R Z5173 u78 78) u112 112),Z970,Z970⟩,⟨(R u109 Z1906 109),(R (R Z5655 u96 96) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),(R Z6640 u44 44),(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u88 88),Z5407,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2203,(R Z5794 u103 103),Z2203,Z2203⟩,⟨(R (R Z3181 u46 46) u64 64),Z7092,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4592 u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1483 29),(R Z5495 u56 56),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z6048,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,(R Z7525 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5102 u78 78),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1757,Z5588,Z1757,Z1757⟩,⟨Z2754,(R Z6400 u64 64),Z2754,Z2754⟩,⟨Z3765,(R Z7784 u116 116),Z3765,Z3765⟩⟩,⟨⟨(R u28 Z998 28),(R Z5322 u112 112),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1957,(R (R Z5683 u56 56) u103 103),Z1957,Z1957⟩,⟨Z2953,Z6704,Z2953,Z2953⟩,(R (R Z4160 u78 78) u103 103)⟩⟩,⟨⟨⟨Z88,Z4462,Z88,Z88⟩,⟨(R u93 Z1287 93),Z5430,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,(R (R Z5819 u56 56) u103 103),Z2241,Z2241⟩,⟨Z3260,Z7248,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4636 u56 56) u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1504 29),Z5520,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2528 49),(R Z6124 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3596,(R Z7553 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z905,(R (R Z5123 u56 56) u78 78),Z905,Z905⟩,⟨Z1799,(R Z5606 u96 96),Z1799,Z1799⟩,⟨Z2777,(R (R Z6472 u88 88) u116 116),Z2777,Z2777⟩,Z3821⟩,⟨⟨(R (R Z1039 u92 92) u116 116),Z5342,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1996,Z5707,Z1996,Z1996⟩,⟨Z2990,(R (R Z6828 u64 64) u88 88),Z2990,Z2990⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4518 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1355 u92 92),(R Z5449 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2322 109),Z5852,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R Z7324 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z459,(R (R Z4696 u56 56) u112 112),Z459,Z459⟩,⟨(R u29 Z1568 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),(R Z6208 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3651,(R (R Z7659 u64 64) u88 88),Z3651,Z3651⟩⟩,⟨⟨Z933,(R (R (R Z5144 u56 56) u78 78) u96 96),Z933,Z933⟩,⟨Z1834,(R Z5630 u103 103),Z1834,Z1834⟩,⟨Z2817,(R Z6576 u44 44),Z2817,Z2817⟩,Z3875⟩,⟨⟨Z1116,Z5362,Z1116,Z1116⟩,⟨(R u45 Z2096 45),(R (R (R Z5728 u56 56) u96 96) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3031 124),Z6918,(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4298 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,Z5388,Z1158,Z1158⟩,⟨Z2175,Z5760,Z2175,Z2175⟩,⟨(R u124 (R (R Z3104 u92 92) u116 116) 124),(R Z7045 u104 104),(R u124 (R (R Z3104 u92 92) u116 116) 124),(R u124 (R (R Z3104 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4547 u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u28 Z1414 28),Z5479,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5996,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3456,(R Z7495 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z557 79),(R Z5087 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1730,(R Z5567 u112 112),Z1730,Z1730⟩,⟨(R u49 Z2682 49),(R Z6356 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3737,(R (R Z7748 u44 44) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z980,(R Z5182 u78 78),Z980,Z980⟩,⟨Z1925,(R Z5664 u103 103),Z1925,Z1925⟩,⟨(R u49 Z2901 49),(R Z6656 u116 116),(R u49 Z2901 49),(R u49 Z2901 49)⟩,(R Z4137 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1203,(R Z5413 u56 56),Z1203,Z1203⟩,⟨(R Z2210 u44 44),Z5801,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3205,Z7128,Z3205,Z3205⟩⟩,⟨⟨Z300,(R Z4603 u112 112),Z300,Z300⟩,⟨(R u93 Z1488 93),(R Z5502 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),Z6068,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7534,Z3531,Z3531⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5107 u78 78) u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1762,Z5592,Z1762,Z1762⟩,⟨Z2762,(R Z6420 u104 104),Z2762,Z2762⟩,⟨Z3774,(R (R (R Z7797 u44 44) u104 104) u116 116),Z3774,Z3774⟩⟩,⟨⟨Z1002,Z5327,Z1002,Z1002⟩,⟨(R Z1971 u104 104),(R Z5689 u56 56),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z2973 124),Z6755,(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4468,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z5434,Z1307,Z1307⟩,⟨(R u124 Z2282 124),(R Z5827 u103 103),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3292,(R Z7259 u116 116),Z3292,Z3292⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4651,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1508 29),(R Z5524 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2532 49),(R Z6148 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3618,Z7559,Z3618,Z3618⟩⟩,⟨⟨Z921,(R (R Z5130 u78 78) u103 103),Z921,Z921⟩,⟨(R Z1814 u103 103),Z5616,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2782,(R Z6488 u88 88),Z2782,Z2782⟩,Z3842⟩,⟨⟨(R u93 Z1070 93),(R Z5347 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2003,(R (R Z5713 u56 56) u96 96),Z2003,Z2003⟩,⟨Z2999,(R Z6842 u116 116),Z2999,Z2999⟩,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4524 u96 96) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1359 u92 92),(R Z5454 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2360 109),(R Z5859 u56 56),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3341,(R Z7356 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z472 12),(R Z4715 u56 56),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5542,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2589 49),Z6228,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3680,(R (R (R Z7667 u44 44) u88 88) u116 116),Z3680,Z3680⟩⟩,⟨⟨Z946,(R Z5151 u78 78),Z946,Z946⟩,⟨Z1848,(R Z5634 u56 56),Z1848,Z1848⟩,⟨Z2828,Z6592,Z2828,Z2828⟩,Z3880⟩,⟨⟨Z1139,(R (R Z5368 u96 96) u112 112),Z1139,Z1139⟩,⟨(R u109 Z2116 109),(R (R Z5734 u56 56) u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3035 124),(R Z6951 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4332,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1145 u88 88),Z5375,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2136,(R Z5741 u96 96),Z2136,Z2136⟩,⟨Z3044,(R Z6994 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z161 12),(R Z4530 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u28 Z1369 28),(R (R Z5459 u96 96) u112 112),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2383 45),Z5886,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3373,(R (R Z7370 u44 44) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4732,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5552,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),Z6256,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3697,(R Z7735 u116 116),Z3697,Z3697⟩⟩,⟨⟨Z958,(R Z5163 u78 78),Z958,Z958⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5643 u56 56) u112 112),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2837 u103 103),(R Z6612 u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4380 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1170,(R Z5395 u103 103),Z1170,Z1170⟩,⟨Z2183,(R Z5766 u103 103),Z2183,Z2183⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7085,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z267,(R Z4560 u103 103),Z267,Z267⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5484 u56 56) u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2492 49),Z6016,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3493,(R (R Z7504 u88 88) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5093 u78 78),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1749,Z5575,Z1749,Z1749⟩,⟨(R u113 Z2720 113),(R Z6371 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3758,(R (R Z7770 u104 104) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z988,(R (R Z5189 u56 56) u78 78),Z988,Z988⟩,⟨Z1937,Z5674,Z1937,Z1937⟩,⟨(R u113 Z2927 113),Z6676,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4143 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4444,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5420 u96 96),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2223,(R (R Z5807 u56 56) u112 112),Z2223,Z2223⟩,⟨(R Z3232 u64 64),(R (R Z7151 u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z4620,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u93 Z1495 93),(R Z5510 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),Z6088,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3547,(R (R Z7540 u104 104) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5114 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1783,(R Z5598 u96 96),Z1783,Z1783⟩,⟨Z2770,Z6440,Z2770,Z2770⟩,⟨Z3800,(R (R Z7814 u64 64) u104 104),Z3800,Z3800⟩⟩,⟨⟨(R u28 Z1007 28),Z5334,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R Z1976 u104 104),Z5696,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u124 Z2983 124),(R Z6805 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4496 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z5441,Z1327,Z1327⟩,⟨(R u109 Z2313 109),(R (R Z5834 u56 56) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R (R Z7271 u64 64) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z415 1),Z4668,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1535 93),Z5530,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),Z6172,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,(R (R Z7611 u64 64) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z926,(R Z5137 u78 78),Z926,Z926⟩,⟨Z1821,(R Z5621 u56 56),Z1821,Z1821⟩,⟨Z2802,(R Z6548 u116 116),Z2802,Z2802⟩,Z3854⟩,⟨⟨(R u93 Z1088 93),Z5353,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5720 u96 96) u112 112),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3018,(R Z6855 u64 64),Z3018,Z3018⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4340 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1149,Z5380,Z1149,Z1149⟩,⟨Z2156,(R (R Z5746 u96 96) u112 112),Z2156,Z2156⟩,⟨(R u124 Z3084 124),(R (R Z7009 u44 44) u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4534 u96 96) u112 112),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1406,(R Z5465 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2394 45),Z5956,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,(R Z7380 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5077 u78 78) u96 96),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2626 u116 116),(R Z6272 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3708,(R Z7740 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z967,(R (R (R Z5168 u56 56) u78 78) u103 103),Z967,Z967⟩,⟨(R u45 Z1885 45),(R Z5649 u56 56),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2888 u88 88) u116 116),(R (R Z6628 u64 64) u104 104),(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩,(R Z4125 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4414,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1195 u88 88),(R Z5403 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2187,(R Z5789 u103 103),Z2187,Z2187⟩,⟨Z3158,(R Z7089 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z276 72),(R Z4576 u56 56),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1470 29),(R Z5490 u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),Z6032,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,Z7522,Z3500,Z3500⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5098 u56 56) u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1753,(R Z5582 u56 56),Z1753,Z1753⟩,⟨Z2743,Z6388,Z2743,Z2743⟩,⟨Z3762,(R Z7778 u44 44),Z3762,Z3762⟩⟩,⟨⟨Z995,Z5317,Z995,Z995⟩,⟨(R Z1946 u46 46),Z5679,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2942,(R Z6688 u64 64),Z2942,Z2942⟩,(R (R Z4148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4451 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1278,(R Z5426 u112 112),Z1278,Z1278⟩,⟨Z2236,(R Z5813 u56 56),Z2236,Z2236⟩,⟨Z3242,Z7206,Z3242,Z3242⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4629 u103 103) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1501 29),(R Z5516 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),Z6108,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,(R Z7544 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z883,(R (R Z5119 u78 78) u103 103),Z883,Z883⟩,⟨Z1787,(R Z5602 u96 96),Z1787,Z1787⟩,⟨Z2774,(R Z6460 u88 88),Z2774,Z2774⟩,⟨Z3816,Z7844,Z3816,Z3816⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5339,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1984,(R Z5701 u112 112),Z1984,Z1984⟩,⟨(R u124 Z2987 124),(R Z6817 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4508,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1351,(R Z5446 u103 103),Z1351,Z1351⟩,⟨(R u109 Z2318 109),(R Z5846 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,Z7311,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z446 65),(R Z4676 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1557 29),(R (R Z5534 u96 96) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),Z6196,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3644,(R (R Z7644 u88 88) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z930,(R (R Z5141 u78 78) u96 96),Z930,Z930⟩,⟨Z1828,(R Z5626 u103 103),Z1828,Z1828⟩,⟨(R Z2808 u56 56),Z6564,(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3868⟩,⟨⟨Z1108,(R Z5358 u112 112),Z1108,Z1108⟩,⟨(R u45 Z2089 45),(R (R Z5725 u96 96) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z3028 124),(R (R Z6873 u64 64) u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4295 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4351 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,Z5384,Z1154,Z1154⟩,⟨Z2164,Z5754,Z2164,Z2164⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7029,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4539 u56 56) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1410 u92 92),Z5475,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5980,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3452,Z7492,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5083 u78 78) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,(R (R Z5562 u56 56) u103 103),Z1712,Z1712⟩,⟨(R Z2652 u60 60),Z6288,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3722,(R Z7744 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z971,(R Z5176 u78 78),Z971,Z971⟩,⟨(R u109 Z1917 109),(R (R Z5658 u96 96) u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),(R Z6644 u44 44),(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4425 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u88 88),(R (R Z5408 u56 56) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2204,(R Z5795 u103 103),Z2204,Z2204⟩,⟨(R (R Z3182 u46 46) u64 64),Z7093,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),Z4596,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1484 93),Z5498,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6052,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R Z7531 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z5103 u78 78),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1758,Z5589,Z1758,Z1758⟩,⟨(R Z2755 u56 56),(R Z6404 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3767,(R Z7785 u116 116),Z3767,Z3767⟩⟩,⟨⟨Z999,(R Z5323 u56 56),Z999,Z999⟩,⟨Z1967,(R Z5685 u103 103),Z1967,Z1967⟩,⟨Z2965,(R Z6708 u64 64),Z2965,Z2965⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4464,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),Z5431,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2270,(R Z5822 u103 103),Z2270,Z2270⟩,⟨Z3261,(R Z7249 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u72 Z380 72),(R Z4644 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1505 29),(R Z5521 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),Z6132,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,(R Z7554 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z906,(R Z5126 u78 78),Z906,Z906⟩,⟨Z1811,(R Z5607 u96 96),Z1811,Z1811⟩,⟨Z2778,(R Z6476 u88 88),Z2778,Z2778⟩,Z3823⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),Z5343,(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1998,(R Z5708 u96 96),Z1998,Z1998⟩,⟨Z2991,Z6839,Z2991,Z2991⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4520 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1356 u92 92),(R Z5450 u56 56),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z5853 u56 56) u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R (R Z7335 u88 88) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z460 12),(R Z4703 u112 112),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1590 93),(R (R Z5538 u56 56) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),(R Z6212 u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3656,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z934,(R (R Z5146 u78 78) u96 96),Z934,Z934⟩,⟨Z1837,(R Z5631 u103 103),Z1837,Z1837⟩,⟨Z2818,(R Z6580 u116 116),Z2818,Z2818⟩,Z3876⟩,⟨⟨Z1119,(R Z5363 u96 96),Z1119,Z1119⟩,⟨Z2107,(R (R Z5730 u96 96) u103 103),Z2107,Z2107⟩,⟨(R u124 Z3032 124),Z6946,(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z4300 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4365,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1160,Z5389,Z1160,Z1160⟩,⟨Z2176,(R Z5761 u103 103),Z2176,Z2176⟩,⟨Z3105,Z7054,Z3105,Z3105⟩⟩,⟨⟨Z247,(R Z4548 u96 96),Z247,Z247⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5480,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6000 u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3458,Z7497,Z3458,Z3458⟩⟩,⟨⟨(R Z562 u76 76),(R Z5088 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1733,(R Z5568 u56 56),Z1733,Z1733⟩,⟨Z2705,Z6365,Z2705,Z2705⟩,⟨Z3738,(R Z7749 u44 44),Z3738,Z3738⟩⟩,⟨⟨Z981,(R (R (R Z5183 u56 56) u78 78) u112 112),Z981,Z981⟩,⟨Z1930,(R Z5667 u112 112),Z1930,Z1930⟩,⟨(R u49 Z2902 49),(R Z6660 u116 116),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1206,(R Z5414 u56 56),Z1206,Z1206⟩,⟨(R Z2211 u44 44),(R Z5802 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3206,(R Z7129 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z319,(R Z4604 u112 112),Z319,Z319⟩,⟨(R u93 Z1489 93),(R Z5504 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),(R Z6072 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,Z7536,Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5109 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,(R Z5593 u112 112),Z1763,Z1763⟩,⟨Z2763,(R Z6424 u44 44),Z2763,Z2763⟩,⟨Z3793,(R (R Z7798 u44 44) u104 104),Z3793,Z3793⟩⟩,⟨⟨(R u28 Z1003 28),Z5328,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1972 u104 104),Z5691,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 Z2975 124),(R Z6756 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4470 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u28 Z1310 28),(R Z5435 u103 103),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R (R Z5828 u56 56) u103 103) u112 112),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R u124 Z3295 124),(R (R Z7265 u44 44) u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4655 u112 112),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),Z5525,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2553 113),Z6152,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,(R (R Z7571 u44 44) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z922,(R Z5132 u78 78),Z922,Z922⟩,⟨Z1815,(R Z5617 u103 103),Z1815,Z1815⟩,⟨Z2783,(R (R Z6492 u64 64) u88 88),Z2783,Z2783⟩,Z3843⟩,⟨⟨(R u93 Z1076 93),(R Z5348 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2031,(R Z5716 u96 96),Z2031,Z2031⟩,⟨Z3011,(R Z6847 u64 64),Z3011,Z3011⟩,Z4273⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4526 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R Z5455 u96 96),Z1360,Z1360⟩,⟨(R u109 Z2361 109),Z5862,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,(R Z7362 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z475 12),(R Z4716 u56 56),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1594 93),(R Z5543 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),(R Z6232 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3684,(R (R (R Z7677 u64 64) u88 88) u116 116),Z3684,Z3684⟩⟩,⟨⟨Z953,(R Z5156 u78 78),Z953,Z953⟩,⟨Z1853,Z5637,Z1853,Z1853⟩,⟨Z2831,Z6596,Z2831,Z2831⟩,Z3881⟩,⟨⟨Z1140,(R (R Z5369 u56 56) u96 96),Z1140,Z1140⟩,⟨(R u109 Z2121 109),(R Z5736 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3037,(R Z6953 u116 116),Z3037,Z3037⟩,Z4312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28894 ok28894)
