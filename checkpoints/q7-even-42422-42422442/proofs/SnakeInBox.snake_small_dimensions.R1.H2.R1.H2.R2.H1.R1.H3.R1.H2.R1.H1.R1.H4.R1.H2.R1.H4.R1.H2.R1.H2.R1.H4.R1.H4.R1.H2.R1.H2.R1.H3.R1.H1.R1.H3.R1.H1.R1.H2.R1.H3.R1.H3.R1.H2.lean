import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s35451 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 134154378182736) (lf 77978150488493595035746308)) (node (lf 11142328850567662002214) (lf 6641611587432091074604) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1035937878814244998) (lf 1080973869248512072) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 1044913188271620108) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412517) (lf 9372026947921477763116) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 9150666042126304673878) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946225) (lf 936849887092932664) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 153937533648916) (lf 1008913531129298998) (lf 153937533648916) (lf 153937533648916)) (node (lf 466999) (lf 7896026217641687826484) (lf 466999) (lf 466999)) (node (lf 135804116066455) (lf 16845766704) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511255) (lf 129752439291926) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3288653861) (lf 9150359765465805717532) (lf 3288653861) (lf 3288653861)) (node (lf 16980091061) (lf 9371846809433940754486) (lf 16980091061) (lf 16980091061)) (node (lf 139653010940118) (lf 792723703497883684) (lf 139653010940118) (lf 139653010940118)) (node (lf 1139548161054572732) (lf 8707746005082144538672) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 7010555477762724118670) (lf 9150395803058917769260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12101532535098593321028) (lf 9150593976835685220424) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040943819) (lf 91268860657676) (lf 16040943819) (lf 16040943819))) (node (node (lf 18254266380) (lf 3391869) (lf 18254266380) (lf 18254266380)) (node (lf 101716973625493) (lf 8264961095818015064110) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 85221547507724) (lf 5704933395) (lf 5704933395)) (node (lf 1085498367919587504) (lf 130851414065240) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 103914386137229) (lf 1008916274136809539) (lf 103914386137229) (lf 103914386137229)) (node (lf 136902151184565) (lf 7896107282434980642868) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287332425) (lf 666609719791747084) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805995245751) (lf 828752497295687716) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3154468875) (lf 8855247889082935050268) (lf 3154468875) (lf 3154468875)) (node (lf 12953575599) (lf 8855446061760190873654) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 828759097586679856) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 882806687940509752) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3375445) (lf 2617434119) (lf 2617434119)) (node (lf 4362477613) (lf 8855301941074556616748) (lf 4362477613) (lf 4362477613)) (node (lf 1044949476249731208) (lf 1080981565829988428) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823917) (lf 9003056020057410568204) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704687637) (lf 900805692213452828) (lf 5704687637) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 7896107279136445759534) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 828747552983023628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 828743701202665492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 417827) (lf 1144030862041055299) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 9298113875234985246772) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 96766553817136) (lf 2056413) (lf 2056413)) (node (lf 66528440164409) (lf 11006574628) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 59926403915789) (lf 9371810766343270563868) (lf 59926403915789) (lf 59926403915789)) (node (lf 12953526449) (lf 9371846814931498893376) (lf 12953526449) (lf 12953526449)) (node (lf 15638241477) (lf 891820487486259268) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 1098979471933505592) (lf 3375389) (lf 3375389)))) (node (node (node (lf 109960357789828) (lf 3473755) (lf 109960357789828) (lf 109960357789828)) (node (lf 1080969475564880044) (lf 1116987273641558060) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 183625824469066) (lf 9150548947436481200212) (lf 183625824469066) (lf 183625824469066)) (node (lf 8523735087) (lf 792723703900536868) (lf 8523735087) (lf 8523735087))) (node (node (lf 450583) (lf 963865983540813870) (lf 450583) (lf 450583)) (node (lf 135802505322647) (lf 8265105211006091182126) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 10403102742) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028021) (lf 96767089967126) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1026919682161262724) (lf 1144037463741677664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362575925) (lf 7379562420672666271798) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 936830095480979476) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 9002902911963730853926) (lf 1024123) (lf 1024123))) (node (node (lf 130304007577741) (lf 7896161312436369653788) (lf 130304007577741) (lf 130304007577741)) (node (lf 125908377215173) (lf 9150548936441364922432) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 127552476479576) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 129755526299716) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1108019656671527000) (lf 1335429)) (node (lf 105015240155303) (lf 783720898263105580) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535120453701) (lf 7896161336625625464904) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 6493920523659648335884) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 85771370446980) (lf 3457393) (lf 85771370446980) (lf 85771370446980)) (node (lf 64324987297813) (lf 6715425586424339398702) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 9372062999808240975958) (lf 7583965257) (lf 7583965257)) (node (lf 13577312604388730732592) (lf 12349194296) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1286299) (lf 900825483422752832) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 9297978767246163886132) (lf 4362543157) (lf 4362543157)) (node (lf 1108003719927611542) (lf 1044936279022436408) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113038991888536552793096246) (lf 135249997512726) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7046832167) (lf 6715398554930970476572) (lf 7046832167) (lf 7046832167)) (node (lf 1564735) (lf 1080963973643862070) (lf 1564735) (lf 1564735)) (node (lf 193520556802136) (lf 1044925282631090212) (lf 193520556802136) (lf 193520556802136)) (node (lf 1720444884832141374) (lf 9002902917461288992816) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715618958) (lf 7379517379178834346028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035271) (lf 9298239987019668127816) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 9002803818478277361676) (lf 1941613) (lf 1941613))) (node (node (lf 5570224147) (lf 3506557) (lf 5570224147) (lf 5570224147)) (node (lf 134702322458773) (lf 9371765740242601426990) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 91269868093478) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 15838855276) (lf 7986913395) (lf 7986913395))) (node (node (lf 19193643030) (lf 116553870311491) (lf 19193643030) (lf 19193643030)) (node (lf 136352328261814) (lf 9371846808334429126708) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901717) (lf 792710509358350348) (lf 8120901717) (lf 8120901717)) (node (lf 135805189939383) (lf 101166076067876) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15772000427) (lf 819740899189112860) (lf 15772000427) (lf 15772000427)) (node (lf 17114325167) (lf 9150666024534118629430) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 96766150770736) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 7674737348549831868472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446957) (lf 900814488574951468) (lf 62126769446957) (lf 62126769446957)) (node (lf 128656485138570) (lf 1080987063388209228) (lf 128656485138570) (lf 128656485138570)) (node (lf 9298240007368016167084) (lf 936830095883632660) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339626117) (lf 1008892084880957468) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 9298059828740921819182) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 96767426281520) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 9932832788) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1466531) (lf 1135024762163740739) (lf 1466531) (lf 1466531)) (node (lf 2056381) (lf 9298122882434240004148) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 114358739861584) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466033208) (lf 134151425392676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 90673421238059478307651596) (lf 8265042150715703230492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 614467) (lf 1080969471202000960) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1107993269600436292) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 9003074058645175894072) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 8265096202707324796972) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 9150593983432754987092) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 936839991488282662) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 98961147322420) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 9371909855430677545006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 90170356072484) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 9076626829067826954262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154436103) (lf 1144050653250650179) (lf 3154436103) (lf 3154436103)) (node (lf 4094074925) (lf 8265006136212335362102) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 747680010642702358) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 11140792358) (lf 2056435) (lf 2056435))) (node (node (lf 8707709976289488486564) (lf 8855401011470265925660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1026930679425286276) (lf 9150593972437638709312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 15570370664) (lf 16577847527) (lf 16577847527)) (node (lf 3391789) (lf 13288276038) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 134156257230956) (lf 1335431)) (node (lf 131404458762415) (lf 9150368781461153497132) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729796874311) (lf 9298113886230101524552) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 82472767504396) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 94568470126724) (lf 3309941) (lf 94568470126724) (lf 94568470126724)) (node (lf 93091568025198314593222676) (lf 8264952088618760306734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15034097864) (lf 9372026976508780085344) (lf 15034097864) (lf 15034097864)) (node (lf 132507192074449) (lf 1044943974731415622) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1279055281468375052) (lf 1008911876090257472) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8120639541) (lf 7896071253637961613364) (lf 8120639541) (lf 8120639541)) (node (lf 48934106603593) (lf 13154345028) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204444672231) (lf 8560036937906308562980) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7046897701) (lf 7895990175650529263644) (lf 7046897701) (lf 7046897701)) (node (lf 8523358271) (lf 7896161326730020814902) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 828753600028540966) (lf 15101305041) (lf 15101305041)) (node (lf 1148555360443678942) (lf 1044931877553242160) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 8855256905078282829868) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912455598217) (lf 9372081006510169096264) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 8707691942095406694412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 7896071250339426730030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 107762542510148) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 82473304375316) (lf 16443662515) (lf 16443662515))) (node (node (lf 1573020) (lf 131948912148547) (lf 1573020) (lf 1573020)) (node (lf 499755) (lf 1080962874132234292) (lf 499755) (lf 499755)) (node (lf 103972048137830297584173128) (lf 1044912088491556876) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9150697582724241866934) (lf 891802892078989348) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1417261) (lf 9150404801462079504412) (lf 1417261) (lf 1417261)) (node (lf 1441187619047702584) (lf 9372080996614564446262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 11812274224) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 108863999754296) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 11208351879) (lf 11208351879)) (node (lf 925745) (lf 8855337969871575646252) (lf 925745) (lf 925745)) (node (lf 59928820162573) (lf 1117024657037197388) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399366828) (lf 828744804338171926) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 810733704834072708) (lf 1144000075715338268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505339063) (lf 1008901980485681198) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 2056334) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028083) (lf 7305649325995941199894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3557072901) (lf 1080987068958376032) (lf 3557072901) (lf 3557072901)) (node (lf 2056383) (lf 9298167918430513791028) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 134149949161588) (lf 1728667) (lf 1728667)) (node (lf 136905775456441) (lf 8560081975002093977638) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 130304007577771) (lf 9371846795140289593372) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663171) (lf 7896161332227578953792) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1044943974328762438) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440927) (lf 891820484265033796) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13624500363) (lf 3490145) (lf 13624500363) (lf 13624500363)) (node (lf 12282405043) (lf 9150548925446248644652) (lf 12282405043) (lf 12282405043)) (node (lf 7583965257) (lf 9298239993616737894484) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374758) (lf 891809492772634672) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117659959222418) (lf 1135006070465912884) (lf 117659959222418) (lf 117659959222418)) (node (lf 1515577) (lf 9371954891426951331886) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 828753601303609382) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9298276040563618513108) (lf 9002902903167637831702) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 100617059360903) (lf 6715389547731715719196) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389107757) (lf 9371810780636921724982) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 891795198718820374) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 135251071254566) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8707709976289488437388) (lf 9150593952646429409308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839069255) (lf 9298239982621621616704) (lf 5839069255) (lf 5839069255)) (node (lf 16577781927) (lf 666610819571810316) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 9076897071433748742214) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 810742496027377708) (lf 131403384971407) (lf 131403384971407)) (node (lf 57730333745221) (lf 9150548940839411433544) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939))) (node (node (lf 11678113930) (lf 3449251) (lf 11678113930) (lf 11678113930)) (node (lf 99517816152213) (lf 7379517380278345973806) (lf 99517816152213) (lf 99517816152213)) (node (lf 131956429430984) (lf 9298276037806919712880) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856689) (lf 1071971070053826640) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10537312397) (lf 1144019866924638272) (lf 10537312397) (lf 10537312397)) (node (lf 991289) (lf 9298023803242437673012) (lf 991289) (lf 991289)) (node (lf 66526963769431) (lf 16846225512) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775440055) (lf 8560081973902582349860) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1400875) (lf 9371729701549977747484) (lf 1400875) (lf 1400875)) (node (lf 516143) (lf 8855401025763917086774) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 91268592631846) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 127555160834096) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 13221666949) (lf 13221666949)) (node (lf 7583703087) (lf 864785691555921964) (lf 7583703087) (lf 7583703087)) (node (lf 936859236700815496) (lf 1117009263874179148) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091627) (lf 8560172032700990390284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3556941843) (lf 3539327) (lf 3556941843) (lf 3556941843)) (node (lf 31339772796967) (lf 9298023799943902789678) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610181) (lf 127553751810152) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 6789149498030877360148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033958556) (lf 963886874261880899) (lf 15033958556) (lf 15033958556)) (node (lf 1007679) (lf 7896161325630509187124) (lf 1007679) (lf 1007679)) (node (lf 1558312547454173258) (lf 81373391028244) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 66528440393833) (lf 114360215797796) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 59926403964941) (lf 7822284264148849655836) (lf 59926403964941) (lf 59926403964941)) (node (lf 12953575609) (lf 8265042170506912530496) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 101164197281848) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 8781587028970692018232) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607919) (lf 954857684640301100) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947084) (lf 1144050653250650188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 1044917586452348950) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957683957892) (lf 1008913530458210348) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 1144009971320061998) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 747682760361295894) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576181) (lf 6494001593950499291158) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229436549) (lf 1135030259721961539) (lf 125906229436549) (lf 125906229436549)) (node (lf 1400987) (lf 9372026952319524274228) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 747678911131074580) (lf 1810525) (lf 1810525)) (node (lf 136905708437688) (lf 828753596807315494) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103915728511141) (lf 1080949679992700956) (lf 103915728511141) (lf 103915728511141)) (node (lf 97926681115943860034904130) (lf 9298113881832055013440) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 13288669254) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 1062957271447437380) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5167489029) (lf 3195235) (lf 5167489029) (lf 5167489029)) (node (lf 16308953267) (lf 9150593961442522431532) (lf 16308953267) (lf 16308953267)) (node (lf 925777) (lf 8855446079352376918102) (lf 925777) (lf 925777)) (node (lf 1144046262788341934) (lf 1071953477867782192) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972877333) (lf 100060658950198) (lf 5972877333) (lf 5972877333)) (node (lf 66524279136309) (lf 9372080992216517935150) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104419007622332438) (lf 828759098861748272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9298262528114529304756) (lf 114359276273686) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1035927981531652258) (lf 7822194192156302082076) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953559197) (lf 8265042165009354391606) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 1098960781578240022) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 8560118009296671146032) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 61027123601455) (lf 9372026939125384740892) (lf 61027123601455) (lf 61027123601455)) (node (lf 118210990497927) (lf 9372081002112122585152) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 828740406157443084) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 13959364688) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 135253889826896) (lf 1106053)) (node (lf 97318524510375) (lf 6715398563727063498796) (lf 97318524510375) (lf 97318524510375)) (node (lf 8486466154191170060422) (lf 1117002666804346952) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 9530605580) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293049483) (lf 3285391) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 9298276000423524368428) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965261) (lf 9298239994716249522262) (lf 7583965261) (lf 7583965261)) (node (lf 111225344864161882050265136) (lf 1062950676659535928) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1261056277933637652) (lf 1116992771199623222) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8120639543) (lf 8264961099116549947444) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568553951430) (lf 1130512370469748792) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511223) (lf 130851950936086) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3825524773) (lf 9297933718055750565916) (lf 3825524773) (lf 3825524773)) (node (lf 12684992669) (lf 954863182198439990) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 828752500516913188) (lf 1843297) (lf 1843297)) (node (lf 1139548160517701820) (lf 107763951239216) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 9297969755648862617644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614661) (lf 9298167929425630068808) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 6789194529629104635916) (lf 16040943787) (lf 16040943787))) (node (node (lf 149538950479884) (lf 3416479) (lf 149538950479884) (lf 149538950479884)) (node (lf 134702591025317) (lf 8855256906177794457646) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 10403037320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1085498367919390896) (lf 134149948997720) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8117414155484147122316) (lf 1117002666804314179) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565532897460) (lf 8265042163909842763828) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526963769429) (lf 675616919046504460) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310323415) (lf 8560118002699601379364) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7181033515) (lf 9150395794262824747036) (lf 7181033515) (lf 7181033515)) (node (lf 17114341567) (lf 9150593966940080570422) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 882802293115224112) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 8707746009480191049784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 4764917767) (lf 4764917767)) (node (lf 401453) (lf 9150449846254446313516) (lf 401453) (lf 401453)) (node (lf 1663051) (lf 1117010363385823308) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 127552744914956) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 85767007789084) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 8265042160611307880494) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 85222084427796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 101165002326036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1351843) (lf 1008923970718318659) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 8265105214304626065460) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 101164600328248) (lf 1810587) (lf 1810587)) (node (lf 66528306077785) (lf 127554355527716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 90671650296583557193433100) (lf 900805692481929244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 869299194305118384) (lf 954868679756578880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 936856483760046148) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 1107986671322464312) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13422895238) (lf 3490139) (lf 13422895238) (lf 13422895238)) (node (lf 131954281685166) (lf 1135001672419475500) (lf 131954281685166) (lf 131954281685166)) (node (lf 183625824469062) (lf 9298122900026426048596) (lf 183625824469062) (lf 183625824469062)) (node (lf 140203907735787) (lf 11007016996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 712727) (lf 1008901980485607470) (lf 712727) (lf 712727)) (node (lf 135801968320663) (lf 8855401021365870575662) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 747687708499165220) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641205973) (lf 7231952421693516349462) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8412526040113556504708) (lf 1135039055815114819) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575917) (lf 864791189114060854) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 81372987981844) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 108862791794726) (lf 1040507) (lf 1040507))) (node (node (lf 130304812884133) (lf 8855392004271011168284) (lf 130304812884133) (lf 130304812884133)) (node (lf 125907571875973) (lf 9298122889031309770816) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 134149546344536) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 936857580050448454) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 16375513176) (lf 1597573)) (node (lf 97318524477583) (lf 7822203208151649861676) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803273) (lf 666609716570521612) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 94567463469188) (lf 3482023) (lf 94567463469188) (lf 94567463469188)) (node (lf 93089501971846011145191444) (lf 7379508373079091216430) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7584096337) (lf 9372081014206750490710) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107241) (lf 13154500676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269907) (lf 105558217089088) (lf 1269907) (lf 1269907)) (node (lf 66524816023605) (lf 7379562419573154644020) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568553853078) (lf 12349300792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204444672243) (lf 6494001601647080685604) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7046897703) (lf 7084333436405832597532) (lf 7046897703) (lf 7046897703)) (node (lf 4362592311) (lf 1116992771199696950) (lf 4362592311) (lf 4362592311)) (node (lf 193520556802128) (lf 1098968478159634468) (lf 193520556802128) (lf 193520556802128)) (node (lf 1720444884832075838) (lf 8707800048277673082928) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 819749695282135084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912455614601) (lf 9372026963314640552008) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930667) (lf 96766418878476) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 7379562416274619760686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 96767426232368) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 15973073006) (lf 7852679251) (lf 7852679251))) (node (node (lf 2342974) (lf 117653516156995) (lf 2342974) (lf 2342974)) (node (lf 136352328261812) (lf 954862082686812212) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510288969) (lf 828739306377379852) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968363734) (lf 882795692824231972) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11745452171) (lf 7896026204447548293148) (lf 11745452171) (lf 11745452171)) (node (lf 1581121) (lf 9298239977124063477814) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1044931879700856880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 891813887195267128) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 7583703085) (lf 7822320301741961707564) (lf 7583703085) (lf 7583703085)) (node (lf 59928551710789) (lf 1117015860944044108) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152620) (lf 1071938084704993300) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108525670533) (lf 1080949679992627228) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669491) (lf 9371846805035894243374) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 10403037272) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187077582258228) (lf 134150351650836) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1351717) (lf 1144031961552699459) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 9371909858729212428340) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 9530572888) (lf 1826971) (lf 1826971)) (node (lf 13872496542763149099064) (lf 6789194543922755797030) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 90673421238059478307602444) (lf 8855337961075482624028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 680003) (lf 1116998268757835840) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 13154451524) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 129754720993336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 3691405331) (lf 8855392013067104190508) (lf 3691405331) (lf 3691405331)) (node (lf 6510223437) (lf 9298167936022699835476) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735727) (lf 11141234726) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782145159) (lf 963869282075697204) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 8855446057362144362542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 1044925283906158628) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 101165136543766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6912598055) (lf 1144052852273938499) (lf 6912598055) (lf 6912598055)) (node (lf 4094074909) (lf 8855301946572114755638) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 792716006916489238) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 127554489745446) (lf 2056427) (lf 2056427))) (node (node (lf 8707655931444491223180) (lf 9150548916650155622428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8412670170696942895236) (lf 9298167925027583557696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 15838806124) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 127556637229126) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 134156391448686) (lf 1597575)) (node (lf 131403519221903) (lf 9371729710346070769708) (lf 131403519221903) (lf 131403519221903)) (node (lf 57730333745223) (lf 9371900862525073948744) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621465800) (lf 6493992581253686394892) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 95667109314694) (lf 3211639) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740197) (lf 8855247898978539700270) (lf 101716973740197) (lf 101716973740197)) (node (lf 16107839688) (lf 9298276029010826690656) (lf 16107839688) (lf 16107839688)) (node (lf 132507192074417) (lf 114358739468368) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1279072873654419468) (lf 1080969471201927232) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 532537) (lf 8265006135112823734324) (lf 532537) (lf 532537)) (node (lf 66526426882133) (lf 16845946950) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204444672215) (lf 91270471270436) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7046897713) (lf 8855220867485170778140) (lf 7046897713) (lf 7046897713)) (node (lf 4228309039) (lf 8265096208204882935862) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 882796795557085222) (lf 123709958095056) (lf 123709958095056)) (node (lf 1148555360443678910) (lf 1062946276331159600) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 3288719405) (lf 9297978762848117375020) (lf 3288719405) (lf 3288719405)) (node (lf 128106595131529) (lf 963886874261880908) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 9002839847275296391180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8265006131814288850990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610195) (lf 108862054137926) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 6789140490831622602772) (lf 16577880275) (lf 16577880275))) (node (node (lf 1835164) (lf 136347495530563) (lf 1835164) (lf 1835164)) (node (lf 1007677) (lf 1116991671688069172) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 1062926487001071628) (lf 761939) (lf 761939)) (node (lf 9372063017957162926262) (lf 9002902910864219226148) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 26941055131685) (lf 9371765730346996776988) (lf 26941055131685) (lf 26941055131685)) (node (lf 1441187619047702576) (lf 900825483691229248) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 882806691161735224) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 936849883469054008) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 9150485875051465343020) (lf 7583834161) (lf 7583834161)) (node (lf 59928551661581) (lf 1135039055815114828) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 891795199121473558) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 963864884029186092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 1080959575597350958) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 747682760227078164) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320661) (lf 738672808166719510) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88255274414894044026257412) (lf 1117015860944044099) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466539) (lf 9371954894725486215220) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1163400) (lf 2056395) (lf 2056395)) (node (lf 136905641238713) (lf 8707655927592038826022) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 95119232770189) (lf 954848888547278876) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1071965572093034566) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 8707800059272789360708) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9298122878036193493036) (lf 12148170899) (lf 12148170899)) (node (lf 663625) (lf 9372026969911710318676) (lf 663625) (lf 663625)) (node (lf 9372026984762366017710) (lf 936845489046421552) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870385950048390) (lf 1144013269854871604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 9150666020136072118318) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617969311018801217558) (lf 91269867700262) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9298276040563618513076) (lf 108861718052886) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127005875364007) (lf 7084324429206577840156) (lf 127005875364007) (lf 127005875364007)) (node (lf 8389107741) (lf 900819986133090358) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 936831194992607254) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347516) (lf 7231952435987167510576) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 4899528711) (lf 9372026958916594040896) (lf 4899528711) (lf 4899528711)) (node (lf 15503777959) (lf 675618018826567692) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 134153707094086) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 105015105872015) (lf 7822230229749414133804) (lf 105015105872015) (lf 105015105872015)) (node (lf 57730333810761) (lf 9298122893429356281928) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235))) (node (node (lf 11678113926) (lf 3187075) (lf 11678113926) (lf 11678113926)) (node (lf 134702322573461) (lf 819750794793762862) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 9372063014101892137072) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 1098992667818098768) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684861589) (lf 109956263641155) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719541) (lf 9371810779537410097204) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 15838961772) (lf 6510288983) (lf 6510288983)) (node (lf 136905775308983) (lf 96768029491236) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3154485291) (lf 7379508363183486566428) (lf 3154485291) (lf 3154485291)) (node (lf 8523341871) (lf 9150548930943806783542) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 1044926382142717990) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 129754184122416) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 4362477615) (lf 7822284272944942678060) (lf 4362477615) (lf 4362477615)) (node (lf 8560226109437932765320) (lf 1135023662652096588) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 114358605185036) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3557007381) (lf 774704900767768604) (lf 3557007381) (lf 3557007381)) (node (lf 65424633159703) (lf 9371810776238875213870) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 135250333204598) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 6789194534027151147028) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 1008922871206674499) (lf 303139) (lf 303139)) (node (lf 417835) (lf 8265096207105371308084) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 82472902656022) (lf 1827037) (lf 1827037)) (node (lf 66528440393817) (lf 1044925280483475492) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 26941055082509) (lf 7896071240443822080028) (lf 26941055082509) (lf 26941055082509)) (node (lf 12953575601) (lf 8855337980866691924032) (lf 12953575601) (lf 12953575601)) (node (lf 6778560549) (lf 1044936277747367992) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 9002947957855609290808) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9195012228) (lf 3359067) (lf 9195012228) (lf 9195012228)) (node (lf 132504104607917) (lf 963864884029259820) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939107644646129676) (lf 1144052852273938508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 1071939184216621078) (lf 7584210991) (lf 7584210991))) (node (node (lf 954862087519248516) (lf 1144008871808360492) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968418983) (lf 7896161322331974303790) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 792718756635082774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 6789149499130388987926) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 810742502000967812) (lf 1135030264486920288) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 2056363) (lf 9298276004821570879540) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 792714907404861460) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 8560118003799113007142) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 97318390243469) (lf 1116978477548535836) (lf 97318390243469) (lf 97318390243469)) (node (lf 97926681079912863791333380) (lf 9371900858127027437632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 114358336815184) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 1098986069003272260) (lf 3260709) (lf 3260709)))) (node (node (node (lf 3020136461) (lf 3260771) (lf 3020136461) (lf 3020136461)) (node (lf 8929043885775664726162) (lf 9298167914032467279916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 9150593984532266614870) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144045712696983726) (lf 1098975075632054320) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5973155863) (lf 954863182198366262) (lf 5973155863) (lf 5973155863)) (node (lf 4362543159) (lf 7084369478396991160372) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 96767425839152) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040562678857908) (lf 1098960780235833366) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1035923583015338118) (lf 7895981168451274506268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16980123837) (lf 8855337975369133785142) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1107967980832997398) (lf 15101321431) (lf 15101321431)) (node (lf 139104664527037) (lf 8707691961886615994416) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11142112670088899674150) (lf 9298275991627431346204) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 127008023044231) (lf 954873077803089992) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121098345) (lf 891790800940744716) (lf 8121098345) (lf 8121098345)) (node (lf 3391797) (lf 9076843033735778336848) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1138821) (lf 3359035) (lf 15838576728) (lf 1138821)) (node (lf 97318524510351) (lf 7084333445201925619756) (lf 97318524510351) (lf 97318524510351)) (node (lf 1035945575395639430) (lf 1135017065582264392) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 5534689831825006821388) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 9372062976718496792620) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 9372026971011221946454) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 1071957875914293304) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 153937533927446) (lf 1135007169977540662) (lf 153937533927446) (lf 153937533927446)) (node (lf 8120639543) (lf 8855256909476329340980) (lf 8120639543) (lf 8120639543)) (node (lf 999917328870719638) (lf 101165472350264) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440148023) (lf 9076897045045469675542) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7046750245) (lf 9371720694350722990108) (lf 7046750245) (lf 7046750245)) (node (lf 16980091053) (lf 963870381587398710) (lf 16980091053) (lf 16980091053)) (node (lf 53332555800657) (lf 882795696045457444) (lf 53332555800657) (lf 53332555800657)) (node (lf 9335178535360133824700) (lf 891809489148756016) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 9371756731943835041836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 9371954905720602493000) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 7231916387398939181068) (lf 15772246187) (lf 15772246187))) (node (node (lf 18254266416) (lf 3441021) (lf 18254266416) (lf 18254266416)) (node (lf 134702591025301) (lf 9150404811357684154414) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 85222218596374) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 1163352) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 19193643030) (lf 1135017065582231619) (lf 19193643030) (lf 19193643030)) (node (lf 1116998273120780468) (lf 8855337974269622157364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510288981) (lf 738667313829806092) (lf 6510288981) (lf 6510288981)) (node (lf 140204310323383) (lf 8707691955289546227748) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11745468587) (lf 9371756723147742019612) (lf 11745468587) (lf 11745468587)) (node (lf 12819292335) (lf 9298167919530025418806) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 891809492369981488) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 9002893914660080746552) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 4765048839) (lf 4765048839)) (node (lf 7583703085) (lf 9298023798844391161900) (lf 7583703085) (lf 7583703085)) (node (lf 630859) (lf 1135024762163740748) (lf 630859) (lf 630859)) (node (lf 139104127590573) (lf 129751768203276) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 954848888547205148) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 8855337970971087274030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 85222218645526) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528305913909) (lf 936830092259754004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1368227) (lf 1080981565829988419) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 8855401024664405458996) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 107761670094916) (lf 1827027) (lf 1827027)) (node (lf 66528305946681) (lf 129753378816036) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 90673421238059478307651620) (lf 7822320292945868685340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 565315) (lf 963875879145537600) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 107761267048516) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 12348751928) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13422895236) (lf 3539291) (lf 13422895236) (lf 13422895236)) (node (lf 131954281685164) (lf 1144008871808434220) (lf 131954281685164) (lf 131954281685164)) (node (lf 183625824419910) (lf 9371909876321398472788) (lf 183625824419910) (lf 183625824419910)) (node (lf 132507192090799) (lf 792724803412164646) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838921751) (lf 1008913530592428078) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 9150548926545760272430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 792723704772952100) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205941) (lf 7305739397988488773654) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1368103) (lf 1144046255204073539) (lf 1368103) (lf 1368103)) (node (lf 4362575901) (lf 7822284278442500816950) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 1044916486538067988) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 114360350015526) (lf 2072827) (lf 2072827))) (node (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 1026937276696404162) (lf 9371909865326282195008) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257863) (lf 135249057988696) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 9076734941847163109446) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 16509747288) (lf 1138823)) (node (lf 131403519221927) (lf 7895990184446622285868) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259987013) (lf 8855392028460266979400) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 6051207673089068548108) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 94568470126730) (lf 3539313) (lf 94568470126730) (lf 94568470126730)) (node (lf 93091568025198314593337380) (lf 810743595539005486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 9150666047623862812768) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 936857583674327110) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269899) (lf 954868679756505152) (lf 1269899) (lf 1269899)) (node (lf 466997) (lf 864790089602433076) (lf 466997) (lf 466997)) (node (lf 9076798001593970114710) (lf 16845832248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538391) (lf 6789149506826970382372) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3825606693) (lf 7379481341585722294300) (lf 3825606693) (lf 3825606693)) (node (lf 4362592303) (lf 1135007169977614390) (lf 4362592303) (lf 4362592303)) (node (lf 193520556769360) (lf 11006967844) (lf 193520556769360) (lf 193520556769360)) (node (lf 14093884496544902529086) (lf 9002947953457562779696) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 7896026213243641315372) (lf 1450033) (lf 1450033)) (node (lf 128106595147913) (lf 9298276015816687157320) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 7231952416195958210572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 864786791067549742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 138000521560112) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 16375726196) (lf 16577896691) (lf 16577896691))) (node (node (lf 19193643030) (lf 123151745384515) (lf 19193643030) (lf 19193643030)) (node (lf 516157) (lf 963869282075770932) (lf 516157) (lf 516157)) (node (lf 8120967257) (lf 882782501905924108) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363702) (lf 8707745998485074772004) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15772016811) (lf 8264961085922410414108) (lf 15772016811) (lf 15772016811)) (node (lf 11806208975238779568176) (lf 9372026953419035902006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 1062946278210371632) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 9002902921859335503928) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 532529) (lf 7896107278036934131756) (lf 532529) (lf 532529)) (node (lf 59928820162629) (lf 1135030259721961548) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399415980) (lf 747680011045355542) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 117110136348821) (lf 1116978477548462108) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 954858784151928878) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 1269902) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434528969722038816768052) (lf 6493992586751244533782) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3557138469) (lf 1080987066810892384) (lf 3557138469) (lf 3557138469)) (node (lf 1564843) (lf 8855446060660679245876) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 127552879394920) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 7231916401692590342182) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 97318390292645) (lf 9150485866255372320796) (lf 97318390292645) (lf 97318390292645)) (node (lf 1614019) (lf 1135012667535753280) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 936857583271673926) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 130854232637496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 8265105209906579554348) (lf 7717969971) (lf 7717969971)) (node (lf 7583965261) (lf 9371954912317672259668) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 828759097989333040) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100065692762246) (lf 1008905279020490804) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 9150593962542034059310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 16845668388) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 107762206408726) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691307015) (lf 6420241642551826022428) (lf 3691307015) (lf 3691307015)) (node (lf 8389107765) (lf 9150449851752004452406) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 828744803935518742) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 129753513033766) (lf 2072701) (lf 2072701))) (node (node (lf 8707709976289488486540) (lf 9298122869240100470812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1026937276495052932) (lf 9371954901322555981888) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 16375677044) (lf 16040911015) (lf 16040911015)) (node (lf 3506477) (lf 129755660517446) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 7084360466799689891884) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933703852101) (lf 8265105225299742343240) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664621449416) (lf 6789140486433576091660) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9597698182) (lf 3375481) (lf 9597698182) (lf 9597698182)) (node (lf 101716973740181) (lf 9150395804158429397038) (lf 101716973740181) (lf 101716973740181)) (node (lf 16107962577) (lf 9372063005305799114848) (lf 16107962577) (lf 16107962577)) (node (lf 132507191877809) (lf 1044949472289554512) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1279072875734867988) (lf 1116998268757762112) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8120705081) (lf 8855301945472603127860) (lf 8120705081) (lf 8120705081)) (node (lf 5973401685) (lf 16846028880) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672183) (lf 6789194542823244169252) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1333122668064800806) (lf 9150368772665060474908) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 516151) (lf 8855392018564662329398) (lf 516151) (lf 516151)) (node (lf 942181) (lf 891803994811842598) (lf 942181) (lf 942181)) (node (lf 1148555360443547838) (lf 1098975073886994480) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688749) (lf 9371765739143089799212) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035209) (lf 1008922871206674508) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 9076626823570268815372) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 8855301942174068244526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 114359612276816) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 8707601874500905631764) (lf 16577880243) (lf 16577880243))) (node (node (lf 15033958556) (lf 138546787221571) (lf 15033958556) (lf 15033958556)) (node (lf 516147) (lf 1135006070465986612) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1107962483274858508) (lf 761931) (lf 761931)) (node (lf 9372058511608756486326) (lf 9076689887159191650340) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 59926672416811) (lf 7379562406379015110684) (lf 59926672416811) (lf 59926672416811)) (node (lf 1441187619047669808) (lf 7822320312737077985344) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 891813890416492600) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 8560226100085774745656) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 11208417415) (lf 11208417415)) (node (lf 106114751783085) (lf 9298059827641410191404) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 1144046255204073548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574823) (lf 936831195395260438) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087519248530) (lf 1008900885470511148) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669479) (lf 1116988373153185838) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 828747553519894548) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641320629) (lf 9076536757075279380502) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99517413499013) (lf 1117015865977405536) (lf 99517413499013) (lf 99517413499013)) (node (lf 1466523) (lf 9150666023434607001652) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 675621317093015572) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 96768163708966) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 130303739125925) (lf 963856087936237596) (lf 130303739125925) (lf 130303739125925)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1098987169857306694) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 114362363281476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 9371909854331165917228) (lf 16308936883) (lf 16308936883)) (node (lf 7584096337) (lf 9298276022413756923988) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 96766553423920) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117659959222406) (lf 864791188308672547) (lf 117659959222406) (lf 117659959222406)) (node (lf 3825655861) (lf 9298276001523035996206) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419557713788950) (lf 1044926383417786406) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9298276040563618382004) (lf 936831191771381782) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 127005338427527) (lf 7379472334386467536924) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953559221) (lf 7822320307239519846454) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 82472499609622) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675216444) (lf 7674674293757002055728) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 26941189349415) (lf 9150666010240467468316) (lf 26941189349415) (lf 26941189349415)) (node (lf 98531217821732469624815622) (lf 9298276011418640646208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 738668413609869324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 1044949469739286608) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 7896017206044386557996) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135754527527676485877828) (lf 9371909869724328706120) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 90169349013516) (lf 15906726091) (lf 15906726091))) (node (node (lf 5436219405) (lf 3219847) (lf 5436219405) (lf 5436219405)) (node (lf 103916265447589) (lf 7822239238048180518958) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 9372081028500401651824) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 13959807056) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684861581) (lf 954873077803057219) (lf 12684861581) (lf 12684861581)) (node (lf 136901614297269) (lf 900818886621462580) (lf 136901614297269) (lf 136901614297269)) (node (lf 5973401673) (lf 16846274670) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 7231952429390097743908) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3020251147) (lf 810733699934355484) (lf 3020251147) (lf 3020251147)) (node (lf 1040447) (lf 9298122883533751631926) (lf 1040447) (lf 1040447)) (node (lf 1990885) (lf 1098969577671262246) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 134152230699056) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3539279) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446959) (lf 7896071249239915102252) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044945627757707400) (lf 1144030862041055308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 1044912086343942156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704491029) (lf 819740898585133084) (lf 5704491029) (lf 5704491029)) (node (lf 93694038668630720082395158) (lf 900815588086579246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1269896) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 96766955749396) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 1117009263874179139) (lf 319523) (lf 319523)) (node (lf 1007659) (lf 8855392017465150701620) (lf 1007659) (lf 1007659)) (node (lf 1810643) (lf 90169484050468) (lf 1810643) (lf 1810643)) (node (lf 66528440295513) (lf 1062939679261392932) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 59926672416805) (lf 8855301932278463594524) (lf 59926672416805) (lf 59926672416805)) (node (lf 12953559225) (lf 9150485886046581620800) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 1098979473275912248) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 9076734934150581715000) (lf 3424537) (lf 3424537)))) (node (node (node (lf 109960357789828) (lf 3391835) (lf 109960357789828) (lf 109960357789828)) (node (lf 105564995961004) (lf 1008900880974053420) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449747527) (lf 8265105231896812109908) (lf 7449747527) (lf 7449747527)) (node (lf 8523735147) (lf 1107967981235650582) (lf 8523735147) (lf 8523735147))) (node (node (lf 1237015) (lf 864786790463569966) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 8265096203806836424750) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653250196) (lf 828747553654112278) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028069) (lf 91269531746326) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1026919682631049378) (lf 1144037461594194016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9224227824150015983770) (lf 9372062981116543303732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 828743704423890964) (lf 6510321741) (lf 6510321741)) (node (lf 136905708339384) (lf 101166210285606) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 130304007577765) (lf 1134992876326453276) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926681115941660810297348) (lf 8265105220901695832128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1044949471886901328) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 13154058308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5167620109) (lf 3309923) (lf 5167620109) (lf 5167620109)) (node (lf 1482805) (lf 9371954890327439704108) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 9298167937122211463254) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 11812323376) (lf 1974385) (lf 1974385))) (node (node (lf 5973155861) (lf 963870381587324982) (lf 5973155861) (lf 5973155861)) (node (lf 4362543159) (lf 7379517383576880857140) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 1044931880975925296) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 10067050518) (lf 2023543) (lf 2023543))) (node (node (lf 1035927981061849222) (lf 8264916049926136627228) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12685058221) (lf 9150485880549023481910) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 10067443734) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703836) (lf 101166881374256) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11142328842871013457958) (lf 9372062967922403770396) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1035945575462789314) (lf 963880277192048712) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108807751488355205487820872) (lf 936826797214531596) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424565) (lf 127557308317776) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1204357) (lf 3391803) (lf 15972810840) (lf 1204357)) (node (lf 131403519221931) (lf 7379481350381815316524) (lf 131403519221931) (lf 131403519221931)) (node (lf 1646665) (lf 1144024264971223112) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 6051198665889813790732) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 774704907278172292) (lf 3408241) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 9372080991117006307372) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 9298276023513268551766) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488242360368) (lf 1107986672933322808) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 153937533927444) (lf 900825483422728227) (lf 153937533927444) (lf 153937533927444)) (node (lf 4362543157) (lf 9150404814656219037748) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 138001058037816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975031351) (lf 134150485868566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825606695) (lf 6641611578635998052380) (lf 3825606695) (lf 3825606695)) (node (lf 16980091037) (lf 1008906378532192310) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401323098192) (lf 90169081004068) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089087) (lf 8707755012281399296048) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 7084369473998944649260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 9150666034429723279432) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 792710506137124876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 149538950479884) (lf 3473789) (lf 149538950479884) (lf 149538950479884)) (node (lf 103915996881045) (lf 9297978763947629002798) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 90170356465700) (lf 16309199059) (lf 16309199059)) (node (lf 1085497268139327664) (lf 15570419816) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2342934) (lf 1144024264971190339) (lf 2342934) (lf 2342934)) (node (lf 136351858475188) (lf 9298059832039456702516) (lf 136351858475188) (lf 136351858475188)) (node (lf 5973385289) (lf 747674513084563468) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 9002839860469435924516) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11611234443) (lf 7379517370382741323804) (lf 11611234443) (lf 11611234443)) (node (lf 17114325175) (lf 9371954895824997842998) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 936845488643768368) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 107764488110136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (node (lf 4362477613) (lf 9371810775139363586092) (lf 4362477613) (lf 4362477613)) (node (lf 15772246155) (lf 1144031961552699468) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399416036) (lf 675621317495668756) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117108525670547) (lf 963856087936163868) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 9150485876150976970798) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 91269868142630) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329300533) (lf 8781587009179482718228) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1400995) (lf 1117010363385823299) (lf 1400995) (lf 1400995)) (node (lf 1548443) (lf 9150548929844295155764) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 108861181722694) (lf 1827019) (lf 1827019)) (node (lf 66527500640313) (lf 130852890460196) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 90673421184014633310388236) (lf 7896107269240841109532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 581699) (lf 1008911876090331200) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1044942874817134660) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 127555697705016) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 7896161321232462676012) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 8855446078252865290324) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 828753600431194150) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838921751) (lf 1135002771931029550) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 9298122879135705120814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 828752501791981604) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641074869) (lf 828744800714293270) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3691372583) (lf 1135043453861691459) (lf 3691372583) (lf 3691372583)) (node (lf 8389140541) (lf 7896071254737473241142) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 9933226004) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 1044926379995103270) (lf 2089211) (lf 2089211))) (node (node (lf 6936768500368374268044) (lf 9298113862040845713436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 954873085387358340) (lf 8855446067257749012544) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257831) (lf 1114200) (lf 15638257831) (lf 15638257831)) (node (lf 3375405) (lf 1098987168514900038) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 135255500439656) (lf 1204359)) (node (lf 105015240155279) (lf 8264925065921484406828) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933703852103) (lf 9150539933640156676168) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117024664621465828) (lf 6493929530858903093260) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 774704907278172292) (lf 3277173) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 7896017207143898185774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430984) (lf 9298240000213807661152) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107185) (lf 108861181329478) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286173) (lf 963875879145463872) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 7822284277342989189172) (lf 8120639541) (lf 8120639541)) (node (lf 53332287348821) (lf 891820486613844036) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775538359) (lf 747687704002871332) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7046832165) (lf 783712102170083356) (lf 7046832165) (lf 7046832165)) (node (lf 532543) (lf 1144014369366573110) (lf 532543) (lf 532543)) (node (lf 15101321425) (lf 792724803009511462) (lf 15101321425) (lf 15101321425)) (node (lf 140204310388927) (lf 114361021104176) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 3288719405) (lf 8264961094718503436332) (lf 3288719405) (lf 3288719405)) (node (lf 128107132035269) (lf 9372062992111659581512) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 7674674273965792755724) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 7822284274044454305838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 101165472743480) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 7674521155976508391444) (lf 16443662547) (lf 16443662547))) (node (node (lf 15101075613) (lf 123158389325900) (lf 15101075613) (lf 15101075613)) (node (lf 499763) (lf 1008905279020564532) (lf 499763) (lf 499763)) (node (lf 8120901705) (lf 76974941470732) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968232630) (lf 107763145932836) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8633859947400709554314) (lf 8855256896282189807644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11806208975238779568176) (lf 9298276005921082507318) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 1098975075229401136) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 9076689898154307928120) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 7583834161) (lf 8265042159511796252716) (lf 7583834161) (lf 7583834161)) (node (lf 44535388872717) (lf 1144037459110920268) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 792716007319142422) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283269) (lf 1134992876326379548) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 963865983540887598) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 1163387) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187076642734132) (lf 6789140491931134230550) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3020201989) (lf 1080987063388209219) (lf 3020201989) (lf 3020201989)) (node (lf 1564827) (lf 9150593965840568942644) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 130851414278254) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 792724799788285990) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 97318390292621) (lf 9298059818845317169180) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630403) (lf 1144019866924712000) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 108860778676294) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 134152767569976) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 8855401020266358947884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 663629) (lf 9150666041026793046100) (lf 663629) (lf 663629)) (node (lf 140203773452463) (lf 882802293517877296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117657878806662) (lf 1116991671687995444) (lf 117657878806662) (lf 117657878806662)) (node (lf 9076653868811560468630) (lf 9298167915131978907694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 792724804284579878) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 7674737329858134196246) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88859811120685952352403462) (lf 6641602571436743295004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094009373) (lf 9298023804341949300790) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 882787999464062998) (lf 15101305045) (lf 15101305045)) (node (lf 68727329366109) (lf 134151559610406) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8707709974640019669132) (lf 9371909845535072895004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1630279) (lf 9150666030031676768320) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 16509894774) (lf 16577781959) (lf 16577781959)) (node (lf 3522861) (lf 9076870049835984470086) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 131403384971431) (lf 7379508371979579588652) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729796874309) (lf 8855401035659521736776) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 738667310608580620) (lf 1925227) (lf 1925227))) (node (node (lf 95667109314694) (lf 3424633) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025331) (lf 7084369475098456277038) (lf 134702591025331) (lf 134702591025331)) (node (lf 131956429430984) (lf 9372081019704308629600) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856721) (lf 1062963870799069264) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1279072875734867980) (lf 1135012667535679552) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8120705081) (lf 9150449850652492824628) (lf 8120705081) (lf 8120705081)) (node (lf 53332287348809) (lf 1007704) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775440087) (lf 792723700276658212) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1333122668064800804) (lf 9297942725255005323292) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 8523341879) (lf 8265105215404137693238) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 936839991085629478) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555359906676926) (lf 11811881008) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 11074183301) (lf 11074183301)) (node (lf 401455) (lf 7379562415175108132908) (lf 401455) (lf 401455)) (node (lf 1044949476249747652) (lf 1080980466318344268) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792233005) (lf 101164465455116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9150449847353957941294) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 10402988120) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 6494001592850987663380) (lf 16309182643) (lf 16309182643))) (node (node (lf 1835200) (lf 139646433067075) (lf 1835200) (lf 1835200)) (node (lf 516139) (lf 1144013269854945332) (lf 516139) (lf 516139)) (node (lf 680011) (lf 9396355084) (lf 680011) (lf 680011)) (node (lf 2039929) (lf 108862657576996) (lf 2039929) (lf 2039929))) (node (node (lf 24741897609229) (lf 864776895462899740) (lf 24741897609229) (lf 24741897609229)) (node (lf 1441187618913452080) (lf 7896107289032050409536) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564549) (lf 936849886690279480) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 8707800052675719594040) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849709) (lf 9371846803936382615596) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344237589254090412032012) (lf 1135043453861691468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523751535) (lf 82472902262806) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087049461892) (lf 1008900880973979692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 1135002771931103278) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 738675561106538518) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576213) (lf 90170020102166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229502117) (lf 1135030262339436640) (lf 125906229502117) (lf 125906229502117)) (node (lf 2056371) (lf 9298239976024551850036) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 738671711876317204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933496) (lf 7231952430489609371686) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 130303739125901) (lf 1008892084881031196) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734412161093) (lf 9150539929242110165056) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 1107994369112064070) (lf 7986864231) (lf 7986864231)) (node (lf 3522847) (lf 1044942872669519940) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5167489035) (lf 3162467) (lf 5167489035) (lf 5167489035)) (node (lf 12282388627) (lf 8855446056262632734764) (lf 12282388627) (lf 12282388627)) (node (lf 794705) (lf 9372062998708729348180) (lf 794705) (lf 794705)) (node (lf 1144046262788374702) (lf 1044931880103510064) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3825393685) (lf 864791188510081078) (lf 3825393685) (lf 3825393685)) (node (lf 3825655861) (lf 9372062977818008420398) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419557713690646) (lf 16845684774) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9150688575524852891828) (lf 9076734915458884042774) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 819750800901554310) (lf 774704902915325980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559213) (lf 7896107283534492270646) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1044917586049695766) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050138345532) (lf 828759094365454384) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 61026184060967) (lf 9298239962830412316700) (lf 61026184060967) (lf 61026184060967)) (node (lf 127008023060679) (lf 9372062987713613070400) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 747675612864626700) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 1107999865461997648) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 131404458745999) (lf 8264952087519248678956) (lf 131404458745999) (lf 131404458745999)) (node (lf 12101460473106039095364) (lf 8855446071655795523656) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726059) (lf 8707610877302113878028) (lf 15906726059) (lf 15906726059))) (node (node (lf 18254004236) (lf 3375485) (lf 18254004236) (lf 18254004236)) (node (lf 103916265447573) (lf 7896026214343152943150) (lf 103916265447573) (lf 103916265447573)) (node (lf 7718215763) (lf 9372081032898448162936) (lf 7718215763) (lf 7718215763)) (node (lf 1085498367919587536) (lf 127552879132760) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832345229) (lf 963880277192015939) (lf 14832345229) (lf 14832345229)) (node (lf 136902151184567) (lf 7822320306140008218676) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901719) (lf 78074721927180) (lf 8120901719) (lf 8120901719)) (node (lf 140204310421687) (lf 7305739405685070168100) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7181017131) (lf 7896017197248293535772) (lf 7181017131) (lf 7181017131)) (node (lf 12953575607) (lf 9371909859828724056118) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 11141185574) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 7674728341350577111096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3195219) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 8265006130714777223212) (lf 7583703087) (lf 7583703087)) (node (lf 1044949476249747592) (lf 1008923970718318668) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091621) (lf 8707908114877520871436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3556941829) (lf 864776894858919964) (lf 3556941829) (lf 3556941829)) (node (lf 93696104730989123407855638) (lf 7822320302841473335342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 2056328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415221) (lf 7305739396888977145876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 352291) (lf 1135023662652096579) (lf 352291) (lf 352291)) (node (lf 11585104751533025017898) (lf 9150539922645040398388) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810635) (lf 91268995678246) (lf 1810635) (lf 1810635)) (node (lf 66528440295481) (lf 1107975676206186532) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 59926672416781) (lf 9298023790048298139676) (lf 59926672416781) (lf 59926672416781)) (node (lf 12953559217) (lf 9298059838636526469184) (lf 12953559217) (lf 12953559217)) (node (lf 16443580645) (lf 12349145144) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 114361557975096) (lf 3522841) (lf 3522841)))) (node (node (node (lf 109960357789828) (lf 3440987) (lf 109960357789828) (lf 109960357789828)) (node (lf 131953275027628) (lf 1080958476085723180) (lf 131953275027628) (lf 131953275027628)) (node (lf 183623811153990) (lf 8855401042256591503444) (lf 183623811153990) (lf 183623811153990)) (node (lf 8523735143) (lf 10067492886) (lf 8523735143) (lf 8523735143))) (node (node (lf 188435) (lf 963865983540641827) (lf 188435) (lf 188435)) (node (lf 135802505322663) (lf 9150539919346505515054) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 1130504671606538262) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 6789194535126662774806) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1026915284114751620) (lf 1144037459110920259) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1548349) (lf 9372080995515052818484) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 882786899952435220) (lf 8389402717) (lf 8389402717)) (node (lf 136905574121656) (lf 107763280150566) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 130304812916909) (lf 1144000075715411996) (lf 130304812916909) (lf 130304812916909)) (node (lf 97926681115943859833552900) (lf 8855401031261475225664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 13959757904) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 8707908145663846449220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5167751181) (lf 3342691) (lf 5167751181) (lf 5167751181)) (node (lf 29140480991253) (lf 9150666019036560490540) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 9371954913417183887446) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 891813890819145784) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 153935386165268) (lf 1008906378532118582) (lf 153935386165268) (lf 153935386165268)) (node (lf 66524816023607) (lf 819754093328646196) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068487) (lf 11812429872) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511283) (lf 127553416003606) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 8486322024707295297670) (lf 8855211860285916020764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685058205) (lf 9298059833138968330294) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 747687707224096804) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054703804) (lf 7674728336952530599984) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11142328850567662002218) (lf 9372080982320913285148) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 963880284776317062) (lf 1008916274136842312) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803303) (lf 78074721533964) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522869) (lf 129756331606096) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p35451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45be2d2867aa2db1694378516b878a16dc25c83dc8a171cb433685aa8a1314242a2850aa173016485c5169894a141a8b3c6ad0b9616aa8b2c4bb07b919de1e68676a2c700c408c912e85db0f0409842eb85d60d2c1765161800e000c076515f800603ba8aec6ad0e9e1cc21fec3cf07f9456e0298400856b1c4c38a80f085630ad41a182b0a2b340b4094509d80b24272511c36706c20d8c51151578a8214ec1d3879481eb00a402d800d011503c607a800f01e1455638a84cca2a7050c019815a8df70c641898b168deb02ac06846518df6167437a464d8ca2166c32651518ec215a403f90ff0c6e07248a7c8a70fd7222c3f5514d8d861b145ec47ef90321fba8a5c19b03fd45262648556910f11e41258886810f019c04351478d5a1bca8a2c6ad0b961bca8a1c2d105960d728a0c3a505c944fe05580eea08b07fc3b19044a27b0a6c068513b8156035a89cc0cd055d024e0338092a26f019c0454733a0ea0d7435a827a8e5f1cbc2d08732a1ef0e8487b5135879a15bc1f65133857e22cc401c899100544c60f481f1034e0222897c067011144b60868109011144ae25386b8a253019c04a5127828e069c00e5125802216aa3edc7db111f220c447512384e20d72890c1450bda16aa88fc047222144760d28220a2372294422c8991089424e2f0860e91430c1418b8b60913704ec8498152912f0e341d747a391421e8c43585888f4b1e9444b43db878a0f6a411c89b10451dce3b08772a233012402e51178ec20db43b951138ed2444a88ac1d106b9444e3578556a22306940368092a21f1bb43c040918156034a046c08d000a0242886c4810145442e3b3857f0e4e1e52884c79305aa08a2883c395220b03840945103873204aa3a0c38d0e81440637486d70b5543fe1b886370eed43f62c583b321f721c443988148f071d9c1d1857d0f2a17a41bd85710f06186c06a50f98afa43d287bc1a504aa089a87ac76707461e5a879c0e3024e13d627a80dba12a1f4206ac7650f021e0c35685c50b55019606a800701b5018e032800300c543c601c83e6a1df00540078094a1db1884224440580ae1012875c7670e161e542a286b8a1d3162c3c590e7a05621a2872c86d0f7b22643de4405879e14042f78404a1c717041f250e18b86184286fc14505a605f2266c3a70f25131e26384cd0aad43760a285e702f5436e0368215012543661bc8132a1af04dc2b98130a1ab09e41ae4ffb879e10a42f284029feb09c41734fb5a1aa024a7d9c03901ad1d061b383b28e7f1cfc7d98fb50e7a3ef239fc73f1fea1d047fd473f8e8e1cfc7fb50d5802a03ba80ed01d13b601fc4c047998ece1e62448c5c707d91e7e3cf8890a1a7173c01d83e8a1a3219c41050cf81da005404950cd8852432e2f290c4a19302b41ae4073821a01ca84bc20904060d7242cc88310b11f3684b87cc87ff0f3c1ff50c7a14a10f2862c3cf0801430e2f585f3044542e61e790b8a15f42bc3e650c188be42fe3d387d28f5b1eb43e647718ec21dc285ec095208f0054076483ba08e20ea85dc61b0ce142e62f98400a16f17c40be50b5816203b2859c0ab01d942c60878138906f20dc857c8af10d142b606580c7003942ae0878132a153069411350a78bde42961e78404a14742642c550a1879e17cc202417f828a17cc0bf47ff915e20da3d5c7ab0ffd427e3b28782903b227440e509d8be605f284dc7c310d51e9e3d3883a8fd3228c3f447ad8f5a21a42c55099a07e21aa84bc8af113d214e4398852a12b1e9442750939042219c3ee509186ee41ca42bc81d113a215a847c7fd11321f123c9c7670f25220640e889d110142360868094a1171b0c1b68774915b22b434250898ffa226445250878bd219c2842c1a50445185626585568c27184c2cc8614a10716842d28670a10316642cd8670a0ff1f24454507d80ea18a4839507b8bd21cb2456c8ad115e2212444c7a7111141561b79054a0d30dac834507985de41de1a9822aa0eb051c0a4835ca0e706940f650258ec6195c812507184a6091c52846798ec219e2837c005012941b60278094a0d71eb440082bea0d31d842b686c30ee941261c59048a0cf409c1d850658f4e1ecc0515063901e1f0e45187c28f6b409c1d747a98f521ed2830c36706c629523fdc8a30ff5417e1e883d30aad417624e84f4a0b70a4c8275041a0821a2282cc2530765415e1e785eb00ae100282ac56d0c621dda829c271209d41461b38365139d413e0d2837d06b941362b68114a04f40fc40748878ec20dc43188685110a221c3d687a3106e2284813484b8f5a212c27a504b83fe0cec15f504984d20afa33cc56d0ee919de2e583ea813719dc2cf867881330264006809a90ef20341d748178f56205a3fbc7ab0fed1e6e3cd88770b2d4116822878aa08f222c45a5045916a1fce44587f28fe322bc3f85043894a135a820c887207f228c450503d808e0252818c763206140ee129838f20730ecc81bc12b206b2034819c8af0f9940c632b839d0f1640be095902d916e1f5643987d4a05722bc4565029915a22d43d687a7113e20ec813c7770a6a1182812c3910f160ecc811c8ad115e20323e4c7a90f914086051901f8f86228c3d8501d80f601f453043b788ea162a1dac3b7065a0ed280dc56106ca045280cc38f0251405e17e838b0769405631383590aad) (ReplayFast.packedGroup 6 0x496e2dd83daa49f179492752598bca184292bc27105d149560279128a4a7014c86552518d3a0992927c42921c549362f9817aa497130c422885aa49317340b0524784e20e9417452458a76141a921c02d00c149061be9072a47f170c0af523d89760f7291dc4e5081e0fd291cc02d03d548de2f385c3246b05f40bd816120a6057a919c5cf02c148c61a681eca45f173c0af4401809a1002916c02d02b548ae02690ca80bf0134216805ea45300b402d522783620992912c01501ad3b56215805c9da73b4c2728ed4a4471f2c08b5221878204da90fc1d7243b187c768521b873e0f0a90cc589242f1fe4435521584e20aaa909c27921b548460d685aaa41f0dd4156520d8b8a1d7a905c6e70dca0fb2904c4d107d9481e2cf86469e6b188c768c069028d220679a8ed08bfb206444085fca40714b49014f198bd23c62902c6e709a5480e28d8c80a40317842de868b0c1d47fe2de860ea3fb078434f51fb8d26424a8fcc5bf0bc61d3430750b7809242da8fbc3a706b947d62c18132a3e7420c39a51f18ae212ba8f7c583026d47b63e1901aa3d717ac85251e98706048a8f3c2a509a5479640487c0a16f42dc02d51e38ade13528b3c56f0aad459607180e116ed456e1a082eea2a300bc89ec5c107d144ae13882aca21f00bc79fc04d00b93b562778f3e9da73b4c2718ed4a213012c02f4f238bc61d348d44f1184ee02d2786cf111e463c340c48f14a1ff012c8144f3589ca139c79a50cf8492409233bc4d10ced42f602683fe9f6b01347da5079874a41e285bc00701dd422e40683b0a0ab1d7c356875ca093171c1f44f19a1061caa788d0491e32061c78850498316064c7855029841a17b40bd50158be6100a7dac5e5080520862e28820915f1d84814450b8bd2142a451c5e9216d22761d3910891330dc48a8488b809e433a441c04f1f6921fe02790bc90fb1dac80a487b808e016a439c3cd22cd21c6056913c90cf1d8487f48658eca443a3c1c78321f11de63b0877882a704ec0a943d9878a0f621efc3c507bd05be1799048827b04f40b743f5878e0fd23c6c7630f191e263b1878890c71d8482a48618ec2422a3bac7610ee91dde3b087768f171d8c3c54819883245923ebc8190fad1f2e40c87ca8f7f20643df47b790321eda403c873100d20ce4398870901721cc41947a190161e82000c8670001209e43388269063222c418482b911620aa3f2c88b0fc91ece44587b28ffb22643fe47f991461fe23cec8a30f3920be451882e901322bc4044801915e2002137c88304dd128e44e84a28b2f21fc2cb485f90fa165a42ec87b0b2d14e6432853890b7217c29c483f90c214e2404c85b0a71201e43185388ff3217429c44a3907e128a19fc809067d1e76403833e84df1fe413740018f3a00023d0c7a1000143c62f583fca1db01248c950e3879e456a86dc76922550f461e890ec91230f348784797879a22423cac3cd21c51ae602890da816b042c05a41af8ed21ae20a3c147035d1e463b387908f031d9c3ca44498ece1e5a0bdc14502f505e60a2817882c70f4422441238212048a0a1c14302c505860a1816082bb050c0ae415f8286057a0bbc14502ed0f9e1e683e687db0f341f646278ed6189a3bfc7650f011df63b2877e895f1d943be4403879e100a13dc14904f50f4e1e984ae82b7050c0ad47858eca1e1233cc3730cf10fa61e683e887cb0f341f242e380aa0b8a280c5ef0a01437e02a90de80db051c036518780a2461a885c3a7221505fe02c817ea1a70f3486951e186a60d3417351df894a140a8eec6ad0e6907c60258145041605ea0f5c1eb068a07c28edc04d218945960129164a3b301348ebc5eb2189475630d8646a3a7012c02d42e185c203b28c6c5c723194746131904f04c9473e024805aa0a70e9482951cd809645fa3f1c80b0fc5472e0159118a3930b1c1ae51c780b6001404b51c58bd2186c2d550b7879a1ab48b3866d0e690b8e0a282e3216d41be837805aa387051416a85f102f145fe0a2917e9087228c42151838e9e460a8b2c3c50b6645928e0d063075946fe2f882d522b945260f08264899f133c8a443dd878a0f72036c61f00d946f61c0835c909f13c429c884f1132217a8ddc0532149460e35685cb230545fe2f8917ea37318742ab51b783ae0d72850c059214114061e780570a02100a8dac6930c2146ce8ce8610a363043c8d7c3ab026120164578805067d46b61e08264884b179421251ab840e0d728d4c6ad0e55469e2de861b0d16192a8d2c5a50ce9468e015805c88030f3c2f2842d080142760a2909c89bb1c6c17544d989b214f426e51a18e3614221f5c3cd07d5467e015805aa33b166c33a519b8bc6183a8ccc54d0a8e140a8cbc3530441465630785ab035a199411351938052016a8c8c3450441463e014805ca31b0f3401a83e8a3170a7c14a835ca3130464098518784164372212c5c10849461608c8031011101b610281d100da06ba16fc70b0b550b6e16d82df06b90b3e16482cf06b921e644e88790b2d2086323864b0ef644520bec14502f91e7e3cf8820a307134415286f6811f005404751818c36192a212c4250c1945fe16a817ca2fb186c33a517b8d16178433a51798d1642ea8b6d16d0c8d45de3e187cea2eb06b41ae40d98242036286fc5e721bd45ce39787310bd243e28b8c5e90e6a)) (q (ReplayFast.packedGroup 6 0x332c6794cd38b9a49a2661c213013132ee2b683730eed32ce8818cb1a06a0ec2655c05924993296084813099474ac4414d02d220d1f8e2de8610807f330c6508cc319564ed401f834702120d3c04e8cb51946014c028804f196632a465285df02620f0c65b84e5196220a43f1823719a604f415d8cba996332a42ef8359069e0fd420384130816026465c8cb10446170434892aa99a7330c6548cab276a000c1ac83472772062465c85c3247e1d442f181ed0d2e183a661d3b50092011c662810902620d3c1a38cc30785332e07c8cd299874ed400181090266150c2a5859327c6011c66580f919854f8e8f3843100c532ae9da8cc9008e32aa9bec0c126f945ee30d917a879b042c08683cd005e00729f0c59302654f7e36881aea7bb1b443bf53db821204ca9ecc31d055d4dde01b9376a7af02ec54653d58b4a193a9e9c0390de94f4630d912099cb061467251e7821604242a1855101a6479c06853cf82aa079a9e6c6df0efd4f2e18f8130a793167c32743db91360f6a9e3c97500fa29229e2ca59017a25da9e1c69109254f0604a8226a77f157c9c153bd83023ce29ddc38f07614ede9db84332773329c0c08ca8a76f4edc0c7818919c54ede675818119e94ed68468ccca767038c09348658aea0e0443253b1819a0c8a9d7c2a302b94eb60408116a757171c2e284d2a7530e1c2bc937b213e1b449cd53a78ed64e963108556a747158496553a1819e1b9c26c539f894a13529bbc2a926ed4e760d58226a73718fc31c85aaa7331b6437585aaa72f4ac48738588a72b090c0535045833641129c9c5a10b321bda9c8c44108721794852504584660e6c3309044a71f426c2c5538d88ee04ac9c5d0af0b194e262c6938781461edc43a53858a9a151c28353838256072e8578588838f072c19881c6a7030dbc03d8116a3031a348c0537f8aee1b7c9bd537d8aca1b243bc911b26f14dee1c3877ea6f3127428a84c2a53b15a494e9324a64715e4991537186c608c49b853778b9a050a9bac3a926e71c4c114c57f0f010896114834d04494dc60cd81c8a6df19ac9b3536d8dfa1e029b5c46d26354da62be936787521122997c66103fd229636183710c621dcc45288a70ffa1fac9975365875e408e8118788a553066495453638d861b14608536184d24c029afc571213d4d762f88178a6b7157c4305359833608cc44c5357895a02d29aac07f1c8922be1ce8479115d4d4e1bd909ea6a314f4283534f80a205da3c5c39d0f154d362fd82451f314d2e2bf90f4915f195c45792eca69317240af52a783fe4a9c23052e1816e4b829a3c77f213e4a062e292810c954d162b48776a68714a4802534182e20c9a99fc6b307a54a2635a9288a67b0304765533b900a1f9c0e247f58fea07fa99ccf1b1f364cde2e4815ca66b1c543c053338ec61d8461847f58faa1fd2998c16703f54cbe122814d038a4cb619d828ca657018c2fd8de8a6530574993c5cd0b921e12992c6370ad21de2991c387213d219e2b4886683670cec0d9828ca64319ac8aa531f888a116298ec6e10efd4c6e1c8865711594c66320863b0b554c5e1c88788a57722ac95d531586da1b243ba52f9870a4be2989c39d25d94c46183824f075d4c3e3d38460a61b1b7c98347b58f6a1dd23d5c28f0f562122985c0dd05d54a962b28749254a1dd2984d0270eed4c1e1c293058ae21dfa981c44508a942261b690890ee94c061ca80e70e0a4bfe09692fd857e4bee40187d0a5f315c496b52f78b960fa297ac5ed02f14bce33583a90446014411352f1a0561e2a977c7cb10914bb632b878aa5d71c043c452e983da4b9e0f392e58b920582344c5fb04a21a22971c4a50a094b8635d82aea5bf0d2c15752dd888a118296dc05100394a560eb835d04f6167494a52d98d821b0c58f52d78c86427a459c70325621b0429488b2915b22b43c552d5a17e11828f9c5e923e54b4e28c858ca5a30e748178788916b17bc1fe44ed8ec619842308839107a1e9c3fc87d7116a04b4276878ca59f111496252cd8cc21e2a965c0bb02294226844828ea59322c4963d03f10c14b163c5883b08c14b0e159835303d14b0625284d2a57f0d340f452bd8aca1b043ba52bb8d8219e295cc63713ed22ce3a487a511654ade40388b6a56b211425f52b38e0e1e22958c3970e061e22957d2a308ad4ab684092ab8bc21842954c16504454a9e3fb883ca54b1e9445252a390621f1a429c853116d202e40588a8a54317340ae529f82c6155a94ec8a7106211623ddc7c30f754a6e869929703d54a6626b84d3252f00e482452958b4a191a949c03702b54a4606e86fd05d14a3e3d3845ea51b170c0ae510d82ba056c2cc800302f5365603f8233025644346b4c7b30fa501060208045008635a2020cd95008235c2945c5c3005a057a7dac42d1f6946f637b86f104e246f2944c0ad04f549b6936835ca50f013c07752858afa1e028ebc05323ad4a0e3d3883ea503169437b51a58b42469293fc03302bd49f640683b2a4cf173c933525f806e497a93dc6b104f5036601880d8a4f305ec829817ca4ef00dc2e682a902c149d601a83e6a4e7173c01d83eca4e301ac1e8526f828e0d72936c623028d49ae2d2859b0ded49a61518160a4cf00ec1f5526586f2048a33bc0390ced498e22c9261906220fa92fc5c30542058292ec0572195) (q (ReplayFast.packedGroup 6 0x1fb2a61d4c107e214dc27c54c188e60fc422f54a1a9420eb2a5fc267057d0b160fd833b058952f628f94bb893a43ca952c6c10a524a92405c867101651daa5cc30102ce39b49a78f4aa96f41fc33c5371a6e252d63f587c6a96726b49268b86a963055489740938126000c89b541586fa074ca0a54af86fa19040ab81eea95b01540bd54ab8a2a31a2a54c6f1055d1fc63f887c0a94f0314064801ca94b15949bc54a38a76048aa50d0350249527e83183b2a93b40d41d9549b871e0c5c65893f0a9331aec89cc37f227151de2b48637287d4fae24e93eaa33b16648ce5449a68a2974a249476a92f0d4c1a283592421525623c80a4a9270d4c1a282aca923038c5cb548f84ea06baa46c2ad055e00dc0af548b8c622972a44d45328f20fb2a43c6e50ead413e1be904f20ea09d42d55485a2060e643fa548380ea048aa40c0cd273d51fe66282b2a8fb19ac352547b8f7a0412a21c725288551e6a298003005e429421f5477986a219c5345475844651ac1135473835608aa908d07524220d72a38d44114b951be04c8e7ca8db014c21e546b80a205f2a17c247285d51a697d82c0a8ab08dca2a54678c161a92854c3a921514bce3b3809907520694a2792f32251519613a835ca8c70f8437785d0a8c30d7483a81a90b5551361be944ca8bf11bc625545d82ae07aaa2dccb1220d516681a83aca8af00d41f6545582ce3d523dfc7bf10a9514e2208437009a4292a28c04b02ed513e0d2837d007e416c0f3544d83d2512e149835ca89315943188776a88f033409154458cde16aa3a0c23b0e81510e38f85aaa88311bc052543f80fe50f6237931ea877129c26954178c6e505aa1cc07f014550de1c59066a86b205c1d85433871e04aaa18c7c3249950be1b38867113222ac19b8817076550b60d48626a8571f5c9f5542981ce04a2820c62f090641049a2c62f2689509e1269420a84b15b49c0542390c615b483f9380a8430c4c1da541f8b5650640b982e6a83b18c47cd541b83d607bc0d28262a8331c3c38c85aaa82f01fc0e4541582320aaaa05c37d2815504e23793fca817095c0ab81a503d14ff603f9394a7d3199433485aa9b2b0e646ca50e98ec643a29ecc577281506ce1b481b2a6fb1b9c9ec52cb8aee4ff291ec36d26f9229618788a4a4770dac9654043808648ea012c0252479128e1e584a284df050413753ad86de4eb2959c39725654ebe1c093e8a6930dcc9a44d1b809a346a92dc02724b54dee2e693aea62b159498a532586e24c928b6c5c922d9449614d91249a13172c684522f807648ba9afc37b26bd45462bc937a886710cc8a8501580b240528e2c3a321ea47143c05411873a40cc8159410a1cf4c4c87383b6a823501c09486fd01ba141aa07c55d08fe162a996d32d03854eb62b593aca81b15ac8e093aca13715841b5852d0b12426c9d1518da1a646340f3540b998a17240b094098196048a9ecc271019a4f62a03c39d0f114b861b9856d0f8640fc08a92e10cf150162b280bd06e60452a01c57d074e1e02a00c363048e0eb29ffc567270149362b5924ca7fb03349fdc6e709ad4fe62a08122a7ef15842c453f5862e0ed2825c395060a038409287d30fa21fcc401904a89eb13d409453f3825635a405253f181c604a29f7c58b276e21a29f6c58921ce1e229f5c4450ac614e29f4c6e10ef94b6e111822700ce4b6a9f3c36725794d262b681169cbb0e8c9a48bb91cba0e8c1d4918f846e2aaa72ec3a307522aac88187d110061f4c3f9857d074e0e248c7820103f6194c3c883a306761bf41d38b61071203841624e579cba138c72b53e58cb63aaa9f1c07d27c3028c9dcc7af276f40cc0955349874647ba926c07d022d48261d4866b0f25479e3c087910712194c96a812a85bf1c4416f519b86760e2c1d682b9857207ea8c7caab02ce2d828b6c03303ca050a161c5c527a10b061618335058144b61d480988243430409340d9866620fa047c0310242023c06c5125815a49ea68dc42b231d342601c92089a0b34fc0c08d3c99fb14bc296851f182933ee11b839b03fd33e630d8cf58bd619c2678c5c522d933be00190c499d7014c89442ed80a244a201fc03f05da44b2674c0132249339e2f3861099c7152c1a7844899bb108c8244cdba1461dda662c033198905160a28d1a99b300dc6794145828a32f266bc1dd251933563478cd4995332e4654818b195d329e6538ca9030632ba66ac5ed041a45f2665c6990bce1f8a662c5c903ca057a0a2c14500924ed20a2c145199600ac66281090a96150c66e80629997051466a8ce319ae332c0c3818301f633ec6648ce899af33640c3818319b6332466b4cdd886a4f8266accdd19aa03e46824cc5998a34246738cc919d6060c8e98cf499cf05146848ce319fa061c67a4cc5828a33146718ce719de062c67c4ce7832606246784ce380964ed2662c145199233140c8818523a633c2662cce70316474c6714145828a4ed40238049198933963a8919a999300b46794cc78d3216f432543cd8d3216f492c4145828a0bb600193b4828b051408482ec828b49340a2805b008e012c1e691e71996060473143cd808e33220a2d24d198e01841e6814519c9331e023804b1cc633240c08cc699cb10cc9db8cfd19ca33ba926c5c919e649340af52698bd219d2926c1e5007d33ce0ee93489997) (ReplayFast.packedGroup 6 0x7c09b417b873a45643c5401f803e06941be82551cae05ec0998109209e17b40ba90f72252079c893944ea09f0c6c1908255034a0df40be94750026012caa0904f02ae07a4900952eaa831dac9dc552faa864f3e6f4818f1b194ee630d944ca2230c046db504fa09e448282dd0311741395e00f825502f6007c0d281330212088482d80471cad416e0998109034a32b472b4f0b873a54ba72bc025197e416a656c37d279d09ce13882e482f7007c12a8e56803f05ecaa0801f026e0c8418d945123864bd4aa48aa115da328c3c98af0803f04dcaa0817b06420c6c00f8133195a09cc550823711cb36c40238e7c84e70df408494cb001a0bc4472827301c20e546518af10ece04943e887bd020a14a428f8add15c215dc252857f253d32b618d837d06a60a4c0f38075195a2a8411b8eb7873235469dc809e995b038401280491dc23b740c08ed691cb2bb4139c23702ce55740238e6482931bf411440259b3e36340c08db0803f550418d832102f642a41be8133021200940a4801f154208dc4728cad04e63502472c37d2326079c8888e7c803f42a40bd954106fa0c6c0998109004a0c840a482f1036209f400f88e5197e0d748888d059a0a3502472c0e115da0df48c9944715ba14a408287b90b7740cc8834273a2220d720a4c10906fa0554151805b1b6208dc5768cbf06ba44440e9944715ba1b046a8402586fa06c413e814906a609cc14981e70106021400e88e51202007e11b81672aba3c2c8cf806300b63adc203801f005e3d342dd81530fba43440128f4ea99b0dcc2b694ccaabb08dc0b38d8eaaa303e46b3554b83aa0d72aa4c2371b6132b611b8cacaa8304dc0bd8e5786fa0f0a729ce571ca5544602480ec911703841828e6d11163b7aa49c319174550561a981e6a7f30c6c09b5221aa22367a0bdd22102f5449e15093f882f75054a498271224e0ba42f8817b00a2012c6a955079a7a350c0c88d4ca24f5054a49827106fa01540bd85a32a9204cc0849547197e0d740e69507224d524ea0a9451269e354aa0ac37d2aba09c4aa8813302120b94a8582e70dfa552c3b3871f06ba50540e69493288e1bc42df95532a81552e968954b1929554613882e705ca1c3c38d871904e253241be950b02660424a658ce901de554400d9418aabb5584aae8ba32ad30c64ab3ce89238e36faab2c60f2126178c3c9556386e6413495dc7cb25755586ab0937301e2558c5cb809901c6397aab1c30101c23baaab0c13704b6557eaab955d8602038477595231b7d555eaab8aa0a9771454a5d555ba692407c04f5559873a4acc0739158aaaf2e845d39531873254c2aaacfc72aa7367c0c58de8aaa332fc83a554f8b3a183a14cc29906b9553640087c0aa170df4024950b00b5552e18c8dbeaa930df48e9950b82aa542aaa3c37d02aa032415551c7808e471aa9dc2710e2a0b9aa92c653089151a602480f2a15354cc5f5953b07725494a998beb2a760c6c1908c9307822e9417880e1072a551c1288c8f2152325ca9791070e060594a345547aa662faca9d9525034a0f04aa1953317d654ec18d8ba5072a0384a9283c12a5e325c09290a90fa6323caa2c7b32929550e1be8db100964f3e9e7805aaa4b54cc5f5953b06360f04a9254c582561964a6287d2aa7754cc5f5837d2a760e7c1e1953317d654ec1cf827104aa096c5778c8f073254c464b95430e2a455417482e700aa40a2aa1cc932a662fac12a8aef0732096c6479531192e5364116953b073e09c41be91030fa61fccaa18165040207ec32981990892152c1ae554384e20df417283192a83342c744835d009e4442a9dd53317d60df4a9d95252a7f0e841e1552fa10a194ca97552595de4bcc11b9524aa772e941ca953317d6095412d8aef191e54c464b83a325e654eca9ed2f526ba1e4aa9dc0991cd554e611382210bda54de025817ca79f464c9e746738bf60c647e38fcd0bc219ca827c769209d54d60068088aa670eac09b55318cb254be095902d0f1554b640087b8aa5712e47d3552995a2059c5c3552795d62e840b395259b6251447aa5523a2c2473aa05c6412815548604281e6a0bb145482e551f8fa61fcc0fd5291a5220412a8ec0e1057d546e32981feaa3314bc2938c68a88f15dca2355178ad211443bb551580c636faa89d35d02fe05dc02a8508aa2336340c28de8a9ef09c4a6490530ed253daa87c38b05fa0ec2a86c1fb06760af2a85c02b055554260708ba4a20b44145d2550784e602ac15552f3a5e62e92a82c3530565540e1b38774aa031c9c3cc54ff8dc245423fac6590fe95056084941506b953f637e92d0a9f7190c9d754f9a3820442a7bc27120a60e943b5941ea9eb0cc41d651578e2a455c3bf54f38c663132a78c07f189953be3d787b10ffe1f0c2308535022d53b63c9857f0e6153ae23c93e0a9d311e4a73c46f18915396417943ca9c7527c92654e1a2ee493282fd05f01a9537e8bb812aa9bb2b740b38b92a04301f481054db88f2028aa6cc7670eca325aa6bc36524994bce0b38aeea153095c33592f3215150d6a1a88b8a98f531c51754d5a2b2501aa69d407252204a2a68c257034a0ea4335920928ea17c484254cf88a63e7aa66c77720fe4d22a65c76b03520d72a64c37d02ae1b9415654c7a56229e2a62c7f30401419634681e88fdb41943e947a98f52)))) (q (q (ReplayFast.packedGroup 6 0x523401b81190b86052c56840ff82660dfc61a8cd901fe56a400f85f704ce0d2c13883c30d3234cc70fc19b073204ac88287cf0ec20dc43ce4d338ebe513a2fbc2ad0b9252320a5c07f0c6e38fc7188d330316474c70f40ff81fe04cc1bf839919b2066c61a801f2af604ac3e787d30fa21ecc3f9880303fe194c0a58271055a52342e195be82971fa40cd910506e2505cac640ff986a336400f957b15de2bc41b8813306fe3f7c89c87cf0fa61f443f487e50f7a03fc13882ad02962b4403f8637038d03fe550944f01c20c0407f80b705621d7c0a585f7032d44e61ce910702524fc455080dd15c209c417491390dfa1c6c56e8aed245f0c649524fdf86960e7c1578aa1016e038488383011d6f1f443de80fe99f722dc3c64cd9803e04cc61a8a0f06fe0e6409587d30fa21fcc4018cfb2b520e64a868a2f04e20e7c15682af19b20f0a67dc01f186a55ec00f8a0f073204ac3e888030fa61fcc099837f1d6e54349f98a2f08ce09c4156948d245e170c34f8a5d0ca6114422782011f46062c7ef4c3582660dfc35d95ad19f656cca63822d0d1e43d429d857f294a0dfc31486bb276e1ebc44f809f00ea01fca238c34a94b0dfc00f8a7b1d6e29b41cc812b00ea1f3ca238123108629a405b94a4986b30d4626856506e21de2ad9c13306fe1aecad68cfb0c5256ccadd8075288e01fc0cd823307321714ae08271073e440c3e987d10fe642540fd816505ce09cc37e86ad01ba1bc438d95c2ab8b048c674913eab8730d482e8c3eab83066c1198399025644143e787d306e240fc3f9877903f61594a6e55bb84663adaad9d5ad02660dfc1cc8cfb0c52007c35d8a7b02561f3c81f95bb00ea511cad955bd8a4e0f5c25f853708a956eead68eb72b5a04cc1bf8399003e04ac3e7903f14f633ec31486bb045a0f0c1cf902d0dce56cea858a6899f756cc099837f2b5a01d467d83a3298e08b4add819b288e0e64a4293f30ca6119c3c9869f2b0a1ab43a686f0ab77007c88187d30f6651c267dd5b319f601fcad6819b2b5204cc1bf839900ea511cadd95c104e20e7c88187d30f661fcc0fd81ff02ca194c17386ad0de256f4ac255c183360e6409587d30fa21fcc401950d265e2e9aaddc3992b7609c41cf91030fa61ecc3f981fb03fe059432982e70e9a56fe34f95bd88ce0292addc12b0fa61f443f988032b1b54345c34cfbab5204ccad6837f073256cc03a94470d76007c53d8a7d14d204ac2b287cf0fa640fc3f98cfb205a0e7c3ba94d50662563267dc01f02660dfc09587d110061f4c3f987b30f9e40fc03a944714d2159435d95bb014a119c1dd950d145e09c4ade81fb19f6059432982e70e9a1a7aadec3310ef2114452e550d81c2059c180950cab770f0c1cf94b9145d56e61168eb6ab6f4edc3d7551f8fa653543f9958ca20b4414979951eab6756ccad655b5989e2e1c6518c4aab6756a475b55b1a9722e1aad7d21d06b956b600f8a0f2b5a01fc56855adab5256b46a8809f072a1ebc550903322164ecc57055ad95e20e74ad48d50ab5735a404f55a9803e55eaad3c16505cd56961c883b2ab47013c07655a18632041aacfc71505d15676305875eab37409c1d9532f87364cbaacccc95191a0e6c32c81feab2f1f143de8100ab2b188c1ae5563817a558aac9c3190209453e1b89325229e505aac8c39307362e9aac7c65b29094ede1cc93b6ab1b05940fd558b94fa54c453b5589847e08cc53b54c787460f0a816ca7d025640b4a6342b98f9e1f4c3ce87f305713d460c88f50ab0f01ecaad55858b8a16fc34f55839b2235fc0c88d9aab0314ec26a557f8f8e1fac0e3557d8f820e6c9db557b846e090c50755798c864c8aabbc46f014555d683183b08f771eec083556f8ace55baa9ad193005254d2ab6d56d1b554b3e330846f259d55ce1ca93f2aae3159c1b2956f817a045225bc4b70ff1557e023804b0441007e00f8136a57f07940914303a57e0f0a00fd55f0606007c9ed8133236f1d941be857922a246dc991554b8bf63e628dbc2a5052e46dc091429386fa0a4caa5556d9b0206146c7556b8c8655869918132aabf0ee4181554f87da49cc01a81e686070df41819521874209541e1534f86fa0554a90430386060df41d1934f078555268cf802b001e034aa49c30129250c0e181934f84b6007c3b2837d077604cc084857922a24c8c31e81e110420a6c091430386fa0f0c1cf801f0266454499186e10c86555c1818cad02ce0c049a78f4a86072bc41818aa0aa8f0df437586450ef953561ce827105ce09cc37e80dd29a94d3e00f817925ea4d3ca2885e72a8e32b46a055478c861a82aa1c5e32a9e1cb2181ccad2a860c0c7be5543995a0e546468aed2a83059ca6253e389064f8aa97c07d022532b611b825115d5007e00f8cad074204daa85c5650ee152ce1b9924ca8f751ec3e84cad803e32b41d18136a95f1c04968504d86e64132656c137003e0ee4656544f95e22a846518aeca2b3038472f50a9846e3502656d44f22b2007c1cf8389069642a4a858aa1046e04ac3e787d30f861ecca59954707120d341be93f3013e01d4a57944707da2e1c2278da31cde011c65654b3935a0dcca59548f89561c3436a948eaa17007c1a5830101c23baca858dbea89f007c1cf955ea2b30eec00f5127893a13d2827c3011ef9395e2bf9366803f) (ReplayFast.packedGroup 6 0x4cc08495c911aa25343b3909706ba0b9c0cc86fd12a20dc444c922f0c62193462583191f9548be646922f18cd254653c8a69063214a47e2494d821203fc4a880ff074a09c400f95c9129a4a424a8c3a504e2323464888d986325354686909691ab04cc08488af06360dd407f83a504e21924a4988af063604cc07f83a504e2007c32495c904b20dd446a88d9129b08b41b89449113e229c90e87b32872313a46cc0ff04e20e940849175003e25444a694e71921235607f8271074a04248ba801f11b2235453e94e7ab625354a4680c9212e474c65f54938ece425ca9d545f8c6e3122457c8af026d50e62419438a83b0fdc21f4c1f8116048a457c649045a03fc12c945f0c9208b41e080ff04b222bca0e801f183e18c4a49864d1f955076a0e8ba0915f03fc3248259045a22bca2fcba5232a323a457c0ff0c9209641d0822d183e0dc4a2f8ba10c6222bca4a8ba70f5e4dcc81995c0a8bf08b407f825928ab4654a0ed4e72ae5307e00f8c1ea7f316f4ab2503d8b8616fc1584c1f945e465453b4649a8aa4fe4324813691cb1934a0e8c488c93515432483b9183e0c8400f88e5207a36c403195231dc203845178ba1269a513e23c84351f1d465623c9572a07b307c07f92090cd636c48e68955844608940d5903c920335a49d948e59746517cab94649a8aa307c3248ba5192e0e74070944f2bb1192600f9455064256ec60f95d311ca2404318934d0c923e6a480cba119463242472d455077a0c840998c1f003e56ecae989011f3a1b0447294472b8d23966d888e52325240607f9455077a0c841dc93db183e007cadd837112021aec15195b51a023c6c7158db120ea464c023804b044a3d543298669030a570c4aa8f990dde1b6c8ca55d9813e35a409255d39746441c3e987b32b6a027a60fc32105e203fc00f958b183e19ac87a857f2ba65742aebc5a50b3e1cc2ae9c2432ba557563de87d0aba728bc53680e1220e147ca3d55d1848629e260fc2432b7505662398c1e819303240ac82b0ab9f17c439855a980aa0892a2ad5a9026d4a4600f8a7928aa4a42ae6c22303560252948c271003e29f453c921d0f722254ae4831914d214a49488748ab9715fc3cc4e239ef63c540e08e22ab930dfca2380cd26694bee97d82bcab872e9c817c78b073a40ba4aac5bb113e1dd42b295c318d10bb611382ed0445057e155912702bd24064aa896119462402adac07f2b69571e5c995c3994631b2ae0d3b3172d56fe0239128ab7728bc53e8ca314f156ce383878cab6309c437286d5283d45d63b59174915b195c23c88ac8c9316f4307859f0c9156beac48055044156b61d08375078556a61ba953f01fd51963b49464ab3300c401982b0ab1f29f48188a76ab1b44a4ac4558b8486094453b5589844e0884abdc5ed02f9555e1c0931ca8ab1b0453440ff81fe04da816c52918b903fe81683810eca03fc00f83b927b604cc2bc932322a20a9414b95af0245513e00f94f114f544168cf9193024540b607f801f026e0c6c1dc83c12af640b4a9e944f2aae066ca2a8399220951560cd801f01fe04dcabd831b06e251549db87e7282e2e1aa2ac0ff026e0ee418d953d026e0f04a2a5557826e0f0418d9556a89f55ec55080e101323504a918e4ea05b007c07f81372af60c6c190902d289e066c1cc9105113256d2816d02d141d555ea2a8a2ea9a712b42ab54bd86c60ecaa5cc7d1294b1ef408154718dce33662bb8cd8a66b449c93f82aaa65f441c550521d873a40cc81594d2a05b0e6481651bd874e4cd2893c2ab0b9a0aba445c39b0cc211bc22292a681ff04dc099837f003e222c1d183c301fe097a7efc57f1c3f194c87a492f8336563a07fc13306fe222c1d183c3045a042407f876520ea454499185c510ca18e434790f50f2615fc37e86e1003e387c88183990fa61f443d987f3100651c489c892f2886563270fcadd15da52f4570488b803e3f7c893958901fe04cc8a886e106fe562c0cd8e1f07320e7c09587d30fe65664aab83bb1115449e099837f1fbe03fc8a886d90dc215e499188650eca042400f8639224e4cbc1e186990212449c1cc85c5294a46f490e806d028e048c0069377233e541aa52c23302561f4c3e887b30fe6200c89c958ca65f0e7c1cc812b0fa61ecc1dd82332b6244e603f809ea24f0e642e28a7d14d229e409585290fa61f443f987bd224e0e7c8de83c3033208b49975127945e0384827c30502093f7e07f813322a21b84432837f003e283c5788add15da14a47ef83c3045a0e745688d5180fe35427efc39f15423a0e0709107060a51ea0a5d033276503fe07f813306fe007c0a583a31c3f097c1e14d338a2a449a3fac3990fe9052e00f813306fe03fc0a54cd9819a410a61ac5690c5e1de23fac7f50255052eabd825f07860e7c0a5904f1541052ea5c955681ff04cc1bf80ff0132531c1168cd9186a007c0a5868f0bee43d413382710afe03c470f8aa101c20c04728414b82660dfc07f83a3298e08b43b38cd9186a007c0a5819b073234cc8828271290a4fcc156948d0ca6119c2e1869e9a670e640cd80990266007c3b083711a66099c71fc33f0faa04aa699c37f02120abca46835d0b36051c006919f1aa5052e04c822d0266007c577876106e2052c133827115420e5488383011aa21f3c74181b90f39052e1bf82ad055e)) (q (ReplayFast.packedGroup 6 0x4cc00d826517ce28fc0a693390c5218c49918bea8037562c00f837911ca4c8c917862900361fd40a68a77145e0e5c45647f5a6720f04a2a8f28803723948a886d10dba007c1bc922f279a1d943b68109073e0c7c76796710fea006c13b933b14d203041868ec31b7e00ac06b533b829a0c3479448e5a676563cac5801f029a5354a78807f0782239462654f18782577aa6ac14d003e5154a2fd4d5265e517ca78533bab1e0c7c00f814d26760c34a7894d4a677053418f801f1d9e18c4186932f9f964cdc794522fa5424cdc3be51e1a33e00ac00780d6a2a70e5c0708eb79d6e04a200dd07522ea0d7484b941f23c24504009801b0e3603ba3fac3792b16097cb379591245e454499193cd0d7618a43fa8a0f2a8228ba3fac7f52b221d8c1b4814d2676066c9974ecf94ee053418f830d1d9e01fc6244ecf9d9e454c0ad802d1a553b3e6c18e150052474c8768ecf09ba038c63c46838ca61a0ab38c37b2cdf0e7cb0a566d84d25122b35c37b279959a61b0828eaccf00dc0f354f3a8be53cc53d426183c20982b32c44d1801598e38684ab0a05598635d8754acbf1c3438b931883eb07d415e565d81824de2b2dd1070e0659663e888032a39595e2978106acab0e541ce8ba6aca7066c1b4879caca315a4430477386da1b0c3b9551d84d20bdca8e564f8cc2584ab26c36d0ef1592e2d0916ea5fb1c0c07092fc8f531ea40e4532f9542283c56e932f06d2030417b87cf0ff60a3ab24c2f7051d489600292248feb0cec13487f51541591e1e985810aad59160428122850340fc3b987e90f3a0a040e2564381c63baab20c71b0eb1569e3e787d30f3a1fcc13395a703f558fe84091d4ac7b444c37c548ba8be313453d8633191d517ea2f862f2915517ea2f8a76ac77200c15e54e1a9c204aa9eec38527b958e61799458ac6f0e141ae563583ce186c2e48646a8930daca249518ac6745dc881406f80de058a04bc015001e025ab18c71322d158be17b82beac5b1b14635508fa11e48eaa6cc37329b11ade35b84ad04f5561e12a83772b0d58ae1ce945aac5309e4173562784d20a32899c3972b661c1c0729132ac4b588c6d851dd8eba47743af56239bbe027469b562184a640922d4c5a9003609eab0fc01501114226364856501824222b0ecb8717424d145d2560b86c2582a73cc6590132026c73c47f5847e1fd2a71c36529c5586e1b69344ac331ffcb0956178e361d72b0ac31f07854f362ba93ccac2711142378460a893030ca2456118cc2195c575560f89960192959c0e525655836aec880cac170e44b04c30b076157d681995f4894f129c39a5607962640945a656058d5a1cb2b01c56b287958063149352abff0dec3bf55fd8dba12baa80c3a72a0157ee2f285aaabf31b7c25755f78006025aac8d59115420e5c57855f5901a5002af9c6530c521a82af8d03302495296a5287c4895312a4253827aabdf570ca9f52b3872e1c1c89992b2ab8b0534ae255ed83ce576e2e495daabd70b6411055e9834a41ccaf3c1e92bcb00ccaf1c5c302c1578613c86d321b5080e10191e0abbf38ac8a98f1aabbb1d642df875cabb700b40b055d9a0662542ac3d07d0f9e2542100c2432b0d07f6100833703f9574e64880990136198474255d18b8607aa33fc67f0eed571e3e68860ab8b36849168f14ab871f2c4559068ab830c3418c8b4eab771b8c3698648ab6b16fc37c553f8ada48eaa9dc6e30ebd54661b5856701860452a76c38b076141f61b9856d0f8640fc83e54e780560342a6cd4b320fe4d12a14c39528514b2644f8860a0fb4d2483e8776a5634b2495854d59c6e454c79454c5816209ea919c03b24654bfe07392fea9770964a9f54938ffa1f42a39c14d1e515156180830d16055126847828ea88b001c007805aa5db1b8c2d5522f95de325c1cd8cad15de4bcc64b94c5191d46ae0f681e900664922367c03300620aaa365d2ed14ed165636785950d95416e1c892ec929b0d8c0e246498cda511200fc01f026d169e1b181c881ff09947be401f8c920e0407f801f074225342d393db02664c8c8a886eb052e45d4325472581c23b822d3c0ff074219241c08765003e4f6c82d83c30b4e09c488591ab22ea425c099877f04e60b9c91786d90dd61c94ae245a781fe0e84324838120b61d949ed9075129a007c09994ff2646454436c86eb0b4e192aa1cd12900a6011c21d53358006034a82dd05b0c92007c07f894d026615e49ed932307020e841389175266a1bac3255335870217dc3c25291855e00dc156522f82324cd282dc0ff074219241c083c3045a2534a2a905aa38b0034001808aa0b7416c5d345a78742169c2cf866d29da47128d5c3a10a76150c8d590f492b70e74094495787021bb42ba878492a30e74095494d81fe0e84324838104b20f0c190831b0c920bc4432801f0266253400f8649070215e48a882a5024603d46d8494daba2090c5178a69220e0384294947a82b311e40ac48d982be00b415548d5aa32302c2948c20915f458488c489986260c045b44649826e226407f88af074a09c4324801f06ea0c6c9ed81332b9231ac46a94d9192e425c88582e718fa1bf4a5d48d584e20e948ba88d511b2324a46ac95b12ae0e9413895b1291a0ab42e1875e8b47168c2f494730039226609b80ff115e0e941388649045a007c1ba831b04b2) (q (ReplayFast.packedGroup 6 0x534589411f829a3b32058c1370037007c00d83a30162047c0ac832726e603c499c873304a2393c09983790162047c0ac801b07460c9c9b981b903620bc40848767013243bc0d287f506ba1e4c94985a903ce4a540f447338162006c1d18b3b26761f4c37e87a70f26194c9f141b9a67203c4ac58ee082b30f0408fc0b1003604cc1d183790786042408f94551d11047e3b380991986081487787330f2502c600d83a302660de40848767016206e45f6811f02b20694656c35d058e08820accbed023e562c73e411f80360e8c5f6910b01620bc418f8159023e4fe465682512a9533563d39612995b094463d89012929047e099837900360e8c5f680b1063e06e40848767195a0694af4907306ba46ac0f480850232047c16581610b9e53a424a87812872151426d88d51ff132b6099932300362fb488580b105e20c7c0ac958b1f152fb61e080b0837302c465683c128dd02c605895c10371125e0718d6c82b3323463c9409276502c6099837900360e8c1e180b104aa442c3b381090e2a4554101866d0cde330c106835d05d658a413b80ef00060124674815b0eae4c8ca838609092e0564a458e968eaf16f42e287568163026405895c11d1102c609983790036442c1d183c301321c548aa8bed19aa0bac17380b101de0124a7484951a91335612f902919aa17b400180550cea166c311816103de0464a7484951c9203dc72a4bed81322fb2a04c51f01c651ea9f1d61318911fd637e83a30ece43bc446835d0432069487a8a2f143e15fc13487f514d94cee59d8ba1265e2d3299cc0e129214cbe1ca96589d4f0d9c81d48ad915a58b45a848ad8d8622b23a2cea51d121d1475647479d4a3a9c3a38e88a0eb139473845a9875204243b3838722a21b74368907506ba16a43244c1f802a001c60f526d802a09dc93652ff8aee13527c5c64d29e61254a748f8a92c30b744b0506f808e41ba96dc0052bed4a4e94990730b920584950c00500060252949c033225248be0b0800f0b3a09ea844c39927c54106877827a9eeb1914633c6dd0ef92fb624a94e91d012cee8838ba092c302c4446495d967614545a1488d8d6a09ea3fac39525fd1a0e2e286f88037007c00d8b53192209443418bed0f6f0d841c783070d9740dc1d646838036324409986cb0fea313c24193230c5245442bc876506f20424128895d12c2319c0d2825507420d7475d8075010a029c3d787b7111a16ec5d3961504ee325496d85fb0d05319e241825115e22fa61cc93f28feb006c64b86cb02660de40848c9104a2007c5a9830d0fea069412a83a11a0236c41ae8267211231b40bb88a5aabe016a3fac01f16a60c341b6825115e20e643fa9567063e32542fd9041189d1fd600f8b53061a2e9c095826901c2059c97d46cb8266006c64886cb264618a400f8379245e2d4c53e814d04a20c3478d83c1265d1b2e00f801b16a629f40a68c9104a20c3436594f128bd1b2e00d8a7d00fe313a339d22f1e35006e00f801b0fe906e624a88a48037006c09b41778aee0e0c04294088037006c365876506ee007c099810902ee06e40d283a104aa0d747ba83c2837305dc00d86cb037204cc991863d003e32b463395c10bf619cc1e08db11f32513c03146738bf619cc6df8fc70cb2018c21a8ad109063efa0bbc01b0d9604cc8a8857902121d941bb801f02ee06941d0825506ba59c475d8be924f505de00d83770d964f340dc8133264615e40848765003e05dc0e881e107820eec1ae8123015a035c015830d1b7d2296a748fbe8d9706e400d83770266042436583a104aa0f0c4528251003e0c9c0d28d0106ba0b1c78548a586ee0954b3782511149239602a90b4914b36c4a918ee12a120db4aec889f01c25872365c09b2c22026475541b983721d9400d8377003e04cc08488e50d9632b40d283a106ba0f0c4528f759e160b1c19341b9991e06e464695d9113e21842b48c489d9f0e6c09587d5116e4b320dcc30d00360ddc0dc83a104aa59bc5d08269072e441c78580e10fa20594b1d41b980360ddc65681b92cde549a75dc12324ee079a73cc3972b65319e625848304a22bb41cd93f297d3003cac64177995a006c99191510dba15e41bb93cd0eca59bc00f945517d21d4c1dc8cad0212006c1bb801f18ce048c0eb81e506ba49ec0078177232655b2633c01f28aa02dc63391531541319e6568e7897d30ddc1e18da1069a018ca28954f1e963dcca6e952909063dd421a8f771ef212ec0c28ebb24ee3c52575c39b025529de85f961291cb1b2c8a8857900360ddc1ce8c4902564fcc3e987b3013e01d4227812324ee34240f38da3223e39ba452d3cd2ce2319c5d082f50182454a365c01b04aa2bac1e0830d2ba506e600d825515d60e6c09587d3045a1f4440187f3061a54345d0831f2ba5006e00f958b00360eac0dc8a1f06c6581a0dcc01b06c2562c1c883b3101e203481583ab04ca1d8c00f81b88507053453b41b98d96053478d93392bbe4a8494981b91f3a3af4141879c8037006c45248ad8d822cea452c01f0feb40c45a6401bab16007c00d81330fea09945f38a3f17d205349a6928d1e351fd6ac783792b16007c452922f0fea05348d68f1a8feb007c1bc88a5245e05343fa48a5ab16007c456814d29e201fc6248c4b114a3132456c01f029a5704a2f47f5ab823ca200dd58b003e) (ReplayFast.packedGroup 6 0x1c546158e33872250d498b4d918dfa1cdcb4d853128724c5a0b7c38b060e0db412683af101a2004072816e97cf0c1c7e545178e9a1d4430285bd0b82006c6c885170ea2170c2e086091b7a178c5f3860500360bd41428b6b0e36323a6decfa7050a3cba28bc30d0a2e2f226c8c7510c1217041838a6b9f8a178c5358fa6991f17042e18f411e6e3ed46c64be79f8a29ae2058dbf23b63ec2229c4531b7e3efc7d88d1b1c6d145e7e48fc11f4a105420584531f763eb46de8d1b1c650a0e99193af1f163dd43be84af0ae20a0c5f38bc9162a29045dd8bd507ae05342908f2a85070a0c4e58b25181a29446008307018605340408eb3011e3852141c283060e2d3459e8e492d250a0e28b838b1e3e29ac64782830a422cf2535cf271e3a12e44f18a6b1b2230da78fcfa11e4239240a68a6b07ae297a724cb3d07ae2cc228bc5171f890a0e1418b4c8a2f145c5ca85211741145e38d85011e3e323c5a285171699323e0a682830a4229aa280c3410686140480a82e489f7006c2e086050c121d443a684fb17e131c66d984b91b7913ee614831309f6018c6dc44fb8a5614742938c8f19064b04638401b8b8216f430285c30c121d443a69691003639246148063225636e4b4f852b0a3a149c6478c8309f631c2895c30d06022d5c9078baa89f713ec2b784d29c93182472496989d7f102c7d68ebf097244aa78fcf1d08163c7ab4ecf6308163d7a724c7510c12170c2e0874d0b7a006cb4e8e48ad3f36cc2058db4a2570a245a04e49ad2244ac18196a114aa3924593512b877e5a440318dbf061a0c04593912b16fd006e3a686090b82006c03183d99bce372c25c8dec80370f642e086050c121d443a696a50035599620a96648037379c00d969ead3730ac3898c16a22344446c681831b7d44466cf8dcb202a102c6ec401ba2225a6c26c80b7182e146c00d812f1396038c8bb839d072a30ac38a8b7aa2231c6c25284d30ade006c24c9695222214ac7fc5111a2222deab4fd69f1819483e138920ead5715ec97156a98ade134cb53c5450b255a56243848118014046b4a9010ad4b182403156a186ea57041e14f6f804e060cb508f6f0fba12e486883dead43054c0c182851edd3db679b8f6303063ec244dc02709720a14b5343d9ad4217042e186090b5a1d443a68f6d00c65a74318862f1b9636346df8ded004e12e41ec830d11353f5679c8fd520025a9401384b92d4f226c1ef56a59e7240041428fbe9edb16f430496a49e8b3f2c7a281831ed95a960318deaad471c6c84e56a18c125a6299ac00f26695a7eb4d8de686070ddc181569d80c65a6e6e58dbf081603ec6ec85011af95a660318de6ad2f12647fc5695a00a12e47f056938a423f72960c56f25813cde79b840b1e5d5a461bd877cad1f03841ca948aad1b15cc091568b8ade410a8dcd3ab0c8e1dac8dc5177a09a45dc0945689a47645dc9f8568784d24acab42d60d07695a0e296858cad030ea43c9567f8bca0ff2b3ec39d25d558261b09608acf714642c45679902e0ed26d5c109052615046d5552f8ad654ba7bac3851ee94b361cd92cca6fb0dfc9be53a386d64e8ab3bc39d27dd4d1e2b89346a65b0da499644ed873a13b2a06c36f2819336e2af8cdaaaeb0d94aba56758e36140a978d2f10b1159ce2dd8868acb31494604563b9bb6371420b8de0ac5b14b428d8a70ac3b0d0417456158bde1cd2abad575022d58463e19404ac0f172c1f6507fa0fe219ab00c38f27e157e602a913eabef027468f55f1a922162a95fc2e30a0536ae1be82a1257d36966d58da3081a3692a1cd439116d4bc69788868abbf08cc52355d38476091c50955c186960d04156529d80fe4a72ad9c58d21f60ed2ad2c015000e022a057c0af01a5365e0c08d96a9630df40f494b103d956662bc87848d9f566489740878d9e021aa23c35304e251d26c7c37f288d064e0c98d8eab370d9408b55918aba156c5e1558f8aba156c566558b86ce5692ac1c23b141155fe2968c02aaab16fc2e182acaa97027469743eb8b820faaaa0c7030e0e2f82a94c5610aba156c4e955278e0626aaa86cd2b1b4202746db4d9186de0904a064193aa1a06240c98d90aa1b366c0c38dbaa7ab16749ea55098c7e0fb2a82cd990302361aa79c7ad024d53c60a58868a79316649e441cb8396049a154d0d30551513e150944ea9d3157c2b0855d13b93066296851b0a563062154c4d50552134a8c7c24d231d51861be9460a99f533c7db52c386fa4b0aa6ec5c707c9515e2e39456a9ab0d2c1a082b2a9530d9c1d85491a15e04a2a45c1cb0251512e1c79036853b0a74a2551f78ece09c48fb4d83aaaa554c6c181852b05363e6c78dab03163682898c5c30b7e44c40f581e900625412607c52d0a4a14ac607545f8abe157462b545584662ac2a04c24d2811513e86982a309b151262af855d179950e6419858aa81308dc1218a04a7cf0d9cacd9502a0cf4f9c1b39066a7f30e649c14c3b8abe15742ad8c3aa7c70abc356912729514cee28d852d0a4a318294ec63706e24a72976d51922ee50a294ac3992be14a4e36992ec9f1715d4afc4ecd810218ccabf93ac9d2f171432541458a8658040a24e49829a091478d4bed8aea44043bf4b3b8176454a2d4c39d01c216a23fac51f01c652e49f847338d8a51222d4d2fb220d06e6134965282b3))))) (q (q (q (ReplayFast.packedGroup 6 0x13fe2f8872a897b43bc94343cf8ed61da41e795fa891f0bf45f744858d220234721808d1a6e0234242848f011a0624710448f891a0234242848f031e3872247c04b2485121634a8e2a88f7172cb4543df864252ea1edc38f06c20eb494a880c87b30e6c88186610faa33ea1d7c3532bd50bee245828285630e3c87e428586e218c466d42838abe4fba122c3810ae24c720b7c2ff29d905661d1878082a7038488382f7297105462c88556829f13fc45a40ff9bce03f46b3408f9b3e060c6c6406181f635f200dc08f0b82170c30487510bc60ebc00d8dcb1bce102c8888d8d0e36060c6cf8dd900b205f200dc74d0b7a170400d80ff1fba0f141d780610b8616b42f18f412016401409d818d0306009c142862f0c5618c47cb8f6902a643fca9b87d90fba401c38d90d11f6a0f7c7f486bd0bb21e6a07fc3af0b82170c07f8f2f031a060c7c18f5f230e3a2a07fc01b00c203fc318862f075e023c2e085c30b5a1d443a685e3082a102c7ea814f0e3654dc7b68f6f249e398a0a7c40b0b5a3ed4647889b1fe503fe04785c10b7a170c3a885e31fc23d14205804b02fa3fb438d8fb480371d44b528dbf2d4a053c07f808f0036379c180851d17c61c6c5b7414f8e9a1d4430485c30b82023c07f814f07b20a0c0b78159060e0bec0c1815100564424b4e8f6882a3023c2e087510e9a40f4584871b169214447ee900b097a3b220a7c74d0ea2170c2e0814f0b5a1cdc122874d0ea2182404780ff029e1cdc14185c10b8616b40a88f37056200ac8848f6d2d3a102c0c18fa68563170c2e08f37207a13645a083071d7e3e9a141c609245505467a08fdd20163f14013828502a109166e58d8d1b7e37b4013830702a316543ed8152829f0184127801b0c0a170c0d88151048a099404780610b8216f430485ad0ea21d3439b814f1f263e047bd840b030636b47c38f532d463ed20a7c14f029a18cc0e083db05060ac47c184151f2d0ac67c682b11efd0f6e6d18daf05630f7c3cf859485070ac41ef8283103e3e54447859485633dcc7128183005244247a6428388160f7c40f888f0b2a3e2468d8e28848b093c1328f1a82b33cbc7a484b91e810546030824f00361704302874d244e3e5c7ce84b91f0503fe0478061003617042de86050b8618243a8874d26464ebc7c58f75095e15c40a8824f01fe05641228283060e0ac2141cb2f08f60f5c3198fd324a23e02122c4850a425a5a0acc24f02b22cac23d86331ffe49447cd4159860e51ca07fc24f02b2286c18380fe82b3056452e8a190a420c1c7e2415987ae05641839693143d05661eb847b091e3e7a0a8c151142a28ec51f8a390a420f5c7ed8fa1050a3caa0a8c24502a22c3c5e189b9029a3b320a8c1510c662c345e3814d090a123c79c415182a20f5c5868bc7029a148479e41519fb23cb42908158811f018400d85bd0b8618243a6815105062efc99193af1f163dd43be89b516162ed451b8bb30186053404086331d6a023c70d42838e9a1d4430485c30b7a1704030815105060c1c1d7c6090ea25452158c14d1e4e3c7425c8f20850716b439b82b1075e093c17d83db05050ebe7e28fcf1f4e3ca41d780270b2a1e7c1ee43dba75e1bf438a827118625324189839120c24d92158cb271f163dd458f8a17163a18cc808428396fe4ebc57e415180c2006c2e085bd0c0a170c30485ad0ea21d342f182b107b60544280828305f62bf20a8c71500c2178c3a687510c12170c30285bd0b82006c15883db0dfa14040a88b288a0318242f1874d0ea2170c30285bd0b82006c03082b107b6093c3db44fb871e114e81b83b482a3093c0a843db96160f6c38a859b0b5a114c5e090810cae3d1c142901288a72f0448489071f4e3f3c7e58f290d7e18bc315925b10361e6c32a86711f990f6e5858b6105ea3f2c3178bb2856316b415883db16c209f4180828287b71c6c1388bb729920ab451b85010c6240147f68f4509ca0b8c78042b184fa16b418982839f4e3f2c794862f0c62009c1ed4273a93e406a0b7c3af1f8905461c890232b15018600d86050c1205bc0308313177501863a687510b8618142e0801b0c1205440b782731fba0c4c293806084e705bc3a885c30e9a054415886090b8209cc141840b0972114c6ea8d8b2222060c38d909d1b39114e8d1804b009a3d840c18f32850705bc0a8874d0ea2170c302801b0bc60a0c13882ad06920d1cae08f41031a47447cb42839e82379c0c195371ed109ce3a687510c12170c30285c1003605440b7831300c357045ea93a106022dac38d8bdf0a3a379c0308049009609ca0b7c2830e9a1d442e086090c0a006c7e28bbb02de30341d7d52b1f9d0a0e3a886090b8229aa0b7c5c102a24e843a687510b860ac406685bd0c12181400d828309f63f142f18fa706ce0ac405b83af139605bca769063209905be0b78b7b0e36305a1d7c40b1f623cfc6df416f82de0ebc38a851d16f50ebe28e8c2a82df137c2ce86fd0f0e0e4439a931704e222e4a6482ad102e14041d78fb10482102c52841518c0a006c0a88b1506261704302860902a22c943a885bd1f8a3e9c20a840b1f96114c59841518e9a1d4430485c30c0a16f42e0801b050613ec28b8bbb060e054460686c91f9d05461838fcf09620c1c7e2836d0dfa36f45f3876f2cca3ca40a8916b103e21646c8816f16f6) (ReplayFast.packedGroup 6 0x567e6b98d6101ee36da5f3c22724a20882592d63b164a2f9c6e05581801a000c0444cb1996204a2ab8c56b00fa55d2a95c7610aca1fe2a4ec38f047652748814dbd9b7a4932a87c47307e2118aa42c7c32ae12a8e5519485026d527e11d80a2a90b2a8c5b5949f160a0e3c81b9485175609145d48aa3062a2daaa7bc5632b7952e6a08880ca94f1b249bc549f95462daca4bc38f292340dc78e548595462dac5d6c38f02560d9c819880d06264eea5d0d0352205225e1188896972b25448578fc895472e8423b8b9510d240cc3ff910315460e844a893b3175a2e642bf84490ca6584c5c454738a3616225d0c12f174151869b18780a887194c87c4b958b1a162c292944317295166391871d0b554fde28d93f6a6130d9c98483b2a88715844d7855f17560e1c29693cd17514de69bc81e327e150e61c88f1ca86b0d74358877ea0b30694110907320b2079aa0fc57d02b14f4e26b93d309a5506681990189ea73d4c22a53e98afe1e4274bc579264645449b28e96a7a30ce49f853a9871e4e86a5c8128a73743bc93d53998afa15c43c0936308914b5696a91028987159c06184c2a71f0e64699c0e31a65078e42287d083ab07540f1835ca46b167c18e82710b42166491a5365870a4f747ba909f0c7a16aa9b1c5e9213e186c06a531f8e2a500a98ec05307fd407e30d85eb0b55336e04f901f022d0a0e141832d19b54c663058754a62f4f347c58343068243ac3c98667241d409e2ad85889c3b0d9c95e90271c394c46222846f0241477e2bd91dea60352442c345178b7a145a398c73123ee1caa977c03528ae0fb42e5878480d7187403581628017002ca304bed80162fb296cc00b294d4a4e0059292a5af002cb2f52c7801656c2324c00b0c914abe00595baa423002c90852958016525a932c00b29ed496e005944285bf002c16f525180164f42161c00b0585490e0059318a46b002ca0f522b80164fa2913c00b2831486e00593a8a41f002c9cd51ed80164e62856c00b2159142e005850aa243002c8905101801644023c1c00b0f05035600580d48b57002c2d5401d8016007289bc1e1226d476e862859f02c5452634c9148a3a315fc3898790a3930c747fa47a38abe1e8a8d1c02f07cd45ae3b587650b7a191a8afc2fd2c5544aeab18c12a23b4474571865715d14476330865b190944463b487670bc61caa884c5990e5543fe9b192d9164d43f61848f68822702f408950fb8e8240d457550d1807e414a848c3a32b9541fe1a983450555418e30985e320c3006c30841c7829a071a82cc00b0b924f4281ec00722bd0c5618a9023849a0ed280ac3612621404e12394bc82df0d940b7501184e24872803c48b04a656ca7f9d1ed10d53c761b08f1c9fdb15f43c84fe1874e11227edc55d2ced3f6612880a49ea30e7c7a84fd586363fd27b9c3a31ee53d6e1d0825521093d4618d92569e970e749f84f0d84864fca0c6cf0d1e9606340c781811eb53d2e7a581831ea13f4e305875c9c7f1d8c1ce8e3e9f9f0e8c3c94fcd873a4e327e5c55f1f9311dc2c54fc190de3eee3d980a09f1311147bcc39b0cc24b123d1c7a30eed369e1ad8f889b2f3ce46cb8da69b3706040c78d9a9e973d2c0c28f789f6b29dc8814fb187220c5caba4fada8b258027d3d6730b153ace1ba8eb29f4b3d0c0c48f129f4314940608ec89f3f090c0a68e129f37372c6ec840d1bd13e561c683b29f2751341e14f8d866e0cb40e44f898b2a07a27c3c39d25e13e0e1b781bf022d3e060718efc9eff16541ad834904aa07a27b9c37b0785346e12a8d1a9edf0e3c1b290589edb0d8418494ec9ed3580481a93ba9e6f0dd479b4f67a71e48ea158c56106ca0ac27b0c27102bd3d7e24596948f7755bc05e87ba9ea720c44374f4d8a36038ca454f49875647ba766c3a91d99006687d83b080274b1c435400b8026006404a800b1e8f016c6a94f45868a531a7a0c0c102a53cfe296968e9e7b146cb474f3786420f0a5e3c31b178d3cce05d81029e5f09446d84f2d8b2a48d2795c3850c861df2793c38525ad130ea8c92ef09853c8608387bd10220ec278fd60101c652e278ec30907613c060cd94849df70f046c04ed588da4c7a497c64326a508d611a892e9d9b19ac1134ebfa04e4eea75ac38702453ace18d921a9c930d9ca4d4e2186ea3882721c271074e567a71bc26905f24c023dac3670f6938a62778efa9c4b15d426a4e2184e20c6c1574e1d86ce543a70dc27106360e7c1724dd58c161a9a6ded6130ffe1f026d7c4810b1536b69af813089db111423784ec9b4715c46cfc57d0b25367612a90909b2311bc74e4d8b8af6140a6b3c39d258934de0c781811ecd34762bd85049a370e8488e4d138ae233ee2bd8592991f15fc2ab4be78816104c6e34bc786ea531a5a0c3952be12c9620a840b1b992c2683f93ac94d72854a594a3f827e05043ce42fb87320bea50dc25724810f7e1ba83de942b01f495749b9ac2221aa483c0b7209922e641884548bfb174c20c85b30e7a17f2166c2cd2391192e2cc859f0c95226e252958125c521666f08d87031e36a240fd4571a12048a3eed265026d1f6e26a92f709ad1f6684f93230ae204d23dbc5712bfd1e7e38b85028f37018c65f476f8dce1d7a35ecd1d08ba344a32ac04d1da916566688cbf0a4300b443d45178d2e1842280c7690ece)) (q (ReplayFast.packedGroup 6 0x425440688b709f21bf432b92cd12c6239cb49860b04b21d7448b82f120455c8eb00851f2e431f4484a9700ad5f4eec4069033071e32c488380dd2d5e2412b8fc0cd2d155c761e3851f09e25c5ab8dd37d11f15c661b393baae2f0f2c1e4851f0ff25c5642697008023094c00857138ec20f141e583c90ad2202441684550c5e244c41fc12f107d5c463eb812a907f20fcb87c56d0ad2230a41fc76107960f2441f87a72e1b0f1c1e4845ea51f4a3c41f558b8c5e32ea486c941121a0934ac5485387960f1c07384f310aa1f5ca1444f189e2214cb3e570b817a1302b84d70110aa1f5c1c3939907124fc2b83c12f11a15c16b8088550fae3d2a9e8d70110aa1f5c9e896f0ae0704bc46352b5874e4e6242dc3c507960f243b086c1256a216ab80c3cb078e038c27956ff8d761edab7ec3c70792119c22f883d0fae440ab7dc30d020d5be61ba9122accf0e0437091569e1f0464b3380d69a6f34dc787547f9b1e03341bf95c903a60aaa3a5c6bb0e95255e4ab86ed28fd49fe138927f05655bde0d2834304ee07a4acc803300395bd603e92d3a20608fc3f650af824e42bc96950e9a1d214d47bc5441846e5102b79c39302ce08dc0fd554da4765534af556f187920f2c3fc44f18a661c0427856efa62a22a44199698addb04ac7ddcfbb0fa55bae17b82fd162d5ba62b8878498d322b45a78c690d92324a018c0312c3e034a0cbc24b11121f943d985fb272a0c6434481c1032d43a61cd84770cc243a2b73c55d1b5d222e0cd823311150ac612482b0adcb0c84b3580649dcb139c2718ee4adc7007c59156e181fa356a6c3cdb90306361a83bc0372bc53ba61a59076802318bc0084ee79dca3ba42718ee6ad975b2c05d80c113895b2e4cd80bd163d436e2e2861d0b55002600490daa62f002498b546180125182b64c0092d9158e600496ca899b0024266501f8012407aa2cc00928b14d8e0049362a6cb00249b24e9780123a5a9ccc0092731089e0048226a46b002491a43cf80120f3a5f6c00917d94b6600492d8a527002494952d780124b5a2d1c0090b454b1e00492c68c93002432452af80124aba932c00924c9496e004925aa0bf002482f42df80120b7a921c009248548ae004922aa44f0024913521b8012486a907c009241d47b600491eca15b002485648a38012228a285c0090a1521ce0048872a2030024880478380121e0a06ac00901a916ae00485aa803b002400e54c1888a53029b8c6611e014c264349698a06b576443450178d324c8a7e3d107206a405a7b5c3612c713d7604093712759023e0478dbe9e8f060c7b540179f8e3d740c28f28802315a498440098012004400b80951e8d52f681b94bcadbf0c4cb424f318ade3cc2b6ed10320663f2e4348fcaadb75834ac5428589160a12b6cc2690f395b5e1b3915ea57f427495f56d5a5ea4d743c856d38d4a186c35356d1854645b29abc27726ad436e2ba86df1f1618fc31c877f0eaa0d0c2ff90db0b5554ee00d953aab9715a42228538ab33095c83942c7870e5662079c007000603ca05ac2d3058e02d28dac5e10b8646d298bd5cb0dbe4c5a80cc365101a203c81987c3203203e408a52c7863a4b1a0eac59503a943f61b090fc8227159c08943af86960eba91bc595246d33ee2b78cfaac2315d4b0856cf8056473aa90c3772a411e661d487989fab0e7c7ea4e43863a390a94ac34d252926be55189ae9b4f0d246d351d988564762676c59519d95b3614f811b00c90ae61c982b8a0bf1d9482f4cad874a32b22d1c5f10b450b161c982c4a3370cbc8cd534786f64d1a936c10b24d93aee1c18ebaa58f0e9496354478696511ab2dc3952cb546de08491b685271654149541786e2505a932c31d24c90a762ca829caa3b0e54a8e529586b64a52b65c57f28b21e02b64c57f28c30dec1d1946121e9404e1c79012ad8f0e8c9b94019803216220fbc1f71d555b161b68776ac6f1d94b1b54cd80fa5332b61c3a906b95b060c0818f1ed558e61c7963928515afe17982692cd15af61b5924c88a7094c22956bb8ae2164ab5cc23b09f55ade1528324ad6b20c4a1e502189064084a6b56b3874a0bba363c68d0d36089235fc7ed22050ac623a82b08b2f1b1c35f8596ad3b1aecb4e5351a6a2164ab58c49d09855abe3938506ad5b15f49b7543786ce50dc3ba56a58abe3afe1b3830b1d7e2182b51d0992cf5409e2919026ad4314b4b4fc55f0b115a7605b968aad3701ec08856998a4a409ab4bc50907a53f361bf968c9d6b15e475a4e6b829a3c6a0fbce7d03ee39aa7bdc5bb0f813cee2968fcc9e4b4ed41ae4edb82ce3b6a6c4c1891b113c3e78781891e7506ee7928f7b037638c2b4ac03f06b95a4e2469466ace71c1caf5566d8d760a3ab32c25309f557ee1c895faacbf0e3cafdd5fb2629528611d94a0abeb15bc2c94b3b861a2cea798c48d0b253b4eafa812a91033b4c4408f30ac631114931562f84a653aab15d1510f6e04c2b08c6df208557ee45588171e3957de2bf9630abe30d0417255eb84d258baae5c7110e16483c7c5453f8c7214fc224853b0a8e427c1a286268a7f0d041a6909f0a7e189a266d25b0999570639193e8ab7b0bccb364227874a0694113810907060d7413b827920b2020c042801ca5bb11b496e47998cd61e62addc5e5237556ce6a095f71a9156c603f807d1309) (q (ReplayFast.packedGroup 6 0x36c48c883f12121474b80885110aa20ac3eb93f1220e0e6447b88dd263e5ab448a841d1225107e06d80d9107e0f2c1e3812f09f2252c49380e30a3a13cc428882b08e6107a27cd41f0dfa1e0c06c883f079613e44a4973d21e513e606c876109f2231c2b683cb079214e43eb87cb220e440c91d938111fa238447588d3109f095475944f9a83e1bf41e583c701c613e4278d71510a9036e06c8a15107e0f2c1e384f11212243c1ce80e30a3a036c9f844f1873a213c27880d9107e038c09487d1212a5c04097973a909f13c406c970289e3213c27880d9107e239c4608939123a5cd4b8248e781b220fc49189472e5a5c12460d66b107e22f42b68925073a5cda45ec76307960f24486484f8ec6285441f8909117a242a278c8c10a3e0f1c278884e9183230406c892a918315ac460851f109f1d8c1e583c707921c0442748c18ec6036441f88bd123d11f61cc90c081b311f406c8a15118224648608395221623da465c3cb078e0f248608339251d11f606c8a151216036450a883f08fa2422460ca15107e0364484890b08fa5d0a45ec47d0ad6232a06cc12f1236239c46088bd01b25d0c46848bda21622f2460c8e71236230406cc56b078a0f2c1e4807d08ae20d441887cb01b24932460c8e7123620fc460970f12c6233c7f4852f0a4e2334b3588c492c70f141e583c90ec215a4930845491cf11bc48d48cb878a0f2c1e4807d24c522f623787832dfa22f44b18a6b119522f63c196fd2d5a22f4860839911cd22f65359745117929ae1e283c914d55d161ca90c0923715ec41f812f12354796826856d23c9246e48d88c31fd214bc293893312525b1c252966b126e24d4b7e8763073a50449e887c101f24132ba1c39d21815c3e314862f26be233ab7ed70f119e15ac49a569d87960f1cb7e4471a07e1f0c826969d0cf110761e283c70bf211c420e57418af645a2b9fc3172e315cf64a4851d12495cee463851d1181036e06d84f2ae731b44915573788e64302b8ed3d109ce501a50aca15107e246c239971c9fd30f141e38fe887ff0ff41ff859900060fa2b89c3e92581285641f971314295cbe28a891eae275cbc2be838f0ae65c4c2c957358a4e147449c5729912249d4b46572787fa22d4b934a15871e5ca450a88c0ae6715bc2c985450dbe3e2cb54929709ad3fa66f38fdd221e3fa2b97c83f2e5e249c1c8973188de4302b97c47d2e395cb628e852f128d5cae2f790e2ae5311f486057278cce3fb220fc3c5078e107ab92c573021215ec8a893230b8a18e4a2c8fed0cce483c8f6911300d6058c9128eb4a3830d9418491c124755c5e12994e2ae230ea49cc4a1588de2852261c6bb09855c1e36284c2a90b521440756fdade2213427950239062116a42dc7c3296520fe41f97112e4a119c246885b0f06242cb7e88dd21820ea419c93992e2e0e1c45f485bae4a119c41f885b2e225c4c48c893706724d7c31490232e0d5c9641f885b0ae20f1c6d185930af6252c0719311126d5c4641f97111b46119cb8e5721870e4e62b8ec38f218128561e283c929ae15ac50a50c1878e0f248605711871e216c09587d30f4e5c4449b5713878e0f2423390c1a18204aa498c10f0261216e1e383c91262119c42d4931907e15c4b8985930af624c4495905b873a416a498c83f0ae2164c2bd9713073a04ac3e887d5212a22dc495892912625c04b35851f1265416e9f885152e4124c61e583c71256242c49480e32e46416c27c893312621bf40045717878a0f2c1e4856b00fa20243e0882d29ae115c2418912ae2725443e987a72e230f1c1e4846f08bd216e22f885b1079498e9308456a0470f2c1e4856b00fa498a486c53910b71f5c4a8483f90b612342339023121a24c4753883f1215243642d848d08ce408c2b4876107960f24b8988fb8a720e3cb88485ba046216c48688fb0ade164c2be97170ad224dab8bc85b121a408c47d856f0b2615f44a5876107960f2429c97158fae4eca47dc76107960f24b8e88fb1272231c2b291e5280923ee3b083cb0792038ca958941118a15b4b8b880927a224f43e08395263e23eaa95c3cb07921454a959714ae3b1d842b9812f0b2615f44a0894b12321594071838f27a1243642d890d01c60e748118761079624acb8895ca921b0e74811876127a215b42b4890d11855c6e0269192921b256c3e8909510b6408c3b0839d27a215a4486892b2e3a1f5445b92eb025e5c6c485571d87960f1c38384f8ae3743f4499971b11d124368118761073a4f444ad9033101a15942b68787118a04bc486485b8af6164c2b985590a7a33ec811971d0ec20f2c1e488090a721f0444f87d7220e23ec885885b118a25044948373209a4d244ad80f92a2e3fe242dc76107960f2440487c1280a2334294885aae3b15ec811876107960f24b8e88090a721f043eb910711f61c6c28380dd12b62504a0288d091f722f4a0288faae3b15ec811876126e61c4c1c4850701ba4f461e583c90a721f5c0945023a04625242bd93d10b2633ec2b9893f126a233c05e8559078a0f2403e952f0f8e20c42378456a7a3408c4a483c70792119c49a931108be038441e89050fae442c4a8896aa0470f1c1e480e3204625ac2be93d10b26119c09053d18ab215bc49f85152e024f4442650238ec65c744b3839d01c60f2c1e393f102f61f4481987d50ca6) (ReplayFast.packedGroup 6 0x4134881807511c6540c9dd877707660a1c314822d1f0623b492088d689f30ea406e838f01b24dcc4a180e711fe1c54721920911da40544a744f181b615b43b080d907960f2427889532d8e250c40487f90f821f3ca14910311fe238c18f952111ae4eb449644c581b60f141e580c3098913c606c84f10d861072278c0db296e036406d856d066748ec20e40db81b2036c27884f912a6148c27880d909f2254c06d88bf01b213c4199895f2216231427880d9119215dc199895f2d9214644ac48c589e2036427c895311fe0c144648911118e11ac35d88c512b2238406c84f1122213e44a988ff060a03841ca88ed06c232c2463c0d909e213e44a988ff060a038406d852f12420ccc4af857f119204242bb8767094a155c1e283c7019a0c9446390ad07f24b8c0248db4918f15fc0068447216645a477183e128b1231647b9436917f147c4a14847a07e4c92199c0d909e20cca291c52912751466278884689f313c406c84f912b2148c49d851911da0364278801e8a331594060851889f303642788523127623241e283cb078e0f2449688eb0a2223144a184f912be454499188bf0da21b7481988091a1e407c8aa942911fd13e606c84f10a46036c462894311d61d8c27c48c58a4623ac27880d9125a24ec4649323117e1ffc462895f12064744461865325ba253a462c3cb07921d8c40448bfa64618a48a886bb078a0f2c1e4882d1082116c2628075016e3ad2291c4f101b2148c4238958917b0c241c78ed2908f036449688f708de232a232d0bf08c916160d481a7253d148e06c84f126fe2322278c4f101b61494296851b118a233446384a509822344b6395f7117e161429188ce8b0b15d436f955727a513c606d84f1117a1614ba1450f91de183a278c84701b613c4292894089e3036c27888470a1e239a48dd1d1264617ac48149158a4a146c49c4903a3a2486c30d8e9690a35164b1c93e9075217ac33a450f81b221442878811026d21462bc96c910a123be2df85bd058d239e292893e908f13c406d884709824dfc4b5851b1292244c25294710afe23c41b083092d5d11fe1e283c90aba11fc7a9940e917314b44b3484781b613c442388b9126615743b18daf07960f2490b48b98a5a036a424c51b128d211e2bb852d0a36259c4b4894711c25b24477891506c20c242bf838f1962037407091690e4e240a41bc5250a5a24f2408c5250a362504b6389388a47157c3b083cb07920e3c40493d1101a03ecb8c4519878a0f2c364931522361312287c50f128e148c49c450f8a32143c49e44f987960f2495b839d2e3913c62af876107960f2423b92170b1511ae2bb904281b7036c23584c1873a239a235c0db01b20cce1ce97311259036e27c84f101b211ac45c883712b2250c4af80d90af25b24488895301b60ccc47580b7062e15fc06c80cd11da054c48d93a8866703644a98923129e15e4b6489111d6a01d41c7962e81b703642bc96c912220e3c18b857f078a0f2c19980db11da0d841d888110f7a1304423893b0d8a12fa423c38f076220443d284a5108e1aec3a486fd0a0e037465848478af2410a260c57f01b20f141e580b7098224ec08180dd01c2211a199c3cb07922104424881706664eea491c0d90af25b24488857f078a0f2cabc891f26de23ac46b9151221624ec47186bb11fe08c425f82ff2cf2212248fd32322a218e488086672b8124361e583c9121923862bc84a50dda033426b483788ee20dcb8648b981b222e447080d912be03644a9891f12220d9c1c780d9003e04ac47690330616422a48fc57f01b243d4885865311fe0f1c1e48465123b20f43eb910692370374423c8ff0e4e45a2235c4f909e2036423588471182244c47089432d8e2442489c9492d8e245a484c3c7079247441c7865308ca23f685f812a91830eac42848b991c2250a423c4f109f211ac4b580d911c2257a235c46b126e11ac4958387279a4544991851111f911ae23583870af203649919151279a18a435d881f11d6211c47e88c11285211e47580d9078a0f2c1e4895f1282259425f847f1172211a47ec6d10b8a0f141e391d1203e3f42235c0d9078a0f2c1e4932326fe454490d862911d61aec47e84bf108e20c422a846b1286230c4af48fd92722504461c66723a113e606c88c909f2157446144f981b2232427c84f1118e036446483cb079223442bf88fd117e2424486cd172431242606c88c90ab2157ca3088ce91fb0e3c06c938d119120de41b858c91ef03642af8569125923ae06c88eb1276158c49648eb8ab6157449448e788ee4302470c3c907961d842af87f910d65a7a199c333101123762af96a310c123061e283cb0792344490c485181b204da426d19b057d20fe2ba946089e313c4b804511870e15e49778eb5007234241f685c7058d13e63b1841f87960f2490c441d91da036e00f80d981b2036c20e812f09f2144420f88c720b62342288c0db0962036441f97352e5d107e20f80db0ace0f141e583c90ec62024420970a883f13e406c894b01c6107a27cc41d025e13e220fc0db0ace10741e283cb078e13ccb4e884d0ec2210c4b596ff097d107606d80d9142a243c41f89090a220f141e5841d117e159c05e84c11082212481987cb022a0cb49f8441d81b6036450a890f107e2424288905b2a562464b84891681b7036450a841f121e)))) (q (q (ReplayFast.packedGroup 6 0x18d41ce881101e23b840708837173520461ce8811106e3acc6d88b47245a39aa41bc52d271918d631a8243106d21262969382907f321c6518b9c906f28b46518a708c6b004c18d82712bb25724434933b2d3216242af8c628027090c5398a71143a157c00996a08a4359bc1ef80f10c6a3b8429080e11602201e0a688059e361bfe9168db08c6b03c41218521945a29cc070855f02f62d046be865308ce519c031426f826614841378ae515ce14b4651839d0abe5a84a4593ed153e21ac06e86fd207e3d44316c861151d09be099852101be09bc0788ee115d603848198b9d100e2e6a137c1330a420e6c0da80df073e066c1cd87631d662bac3e787d325a239f43f986fd110607ec0b282ef04ce38fcb298371169106d6539962d277d037e0618763073a20dc46f8ae515ce2834b50852d0abe0dc4434886b29164bc49f687a3207e037c2eb86ff0c5a06d431a886110ba2014651826e906f08cc408d5d914e629c4403c8692d4114861bc966f0f7e3df419080f11dc203845168b01029a39f46d885211e351efe11b824314191eae7a895f91fa91e6618288b28efb490cb7b45a78af224ba29cc7111fd907d63e787d10f3a200c0fa4519870a4e62261c65b2206130685f92dc88ff4cbc883445b866e52d42d3441f86560baa20ed2bd2132409a1e5c3212b590f260d283a90cd6095c904908505da1ad42f892432b310ce61ba827125c208d2158cfd30c161a9c82a86a50bd2490a139c1a5074a414c78594651b4e05cc92142358f9e22c4a03895b01b71bf406e8f5081b3096cb3740c381b6030c2b080d904e608d420f85890ec20ce4434886b291640cc3e180dd1182245c071923b220e252447889050e4e3d4211ac0d9018608d43b082b1117203644a482731212244a158c51b018508d606c80db07920f2c0618561100e22a411a82b10d7619e4b78886b083908d606d80c30ac25bc443583c9079614e43e5827301b202dc11a901b27ee14b448989668563036c061856107920f2c29c87d701b20ac41b2836b06e6245c4788e21220e2412158c0db018615841e483cb2de221ac40388a901b20ac465d841d9b5e24d2158c0db018615841e483cb0a721f2c08b96f110d6162c22882b1121610741ca88f91c424e8c474441d81b6030c2b083c9079614e43e5811501f24f42158c0db07920f2c061856111f509ce06c80c30982036c2b083cb079225ac3b083730a72201cb7887cb115221ac08b858b2a2e24da06cc2b101b212942ba82730afe0f149d5841d0efe1b5c23e93e92b82116a23ed363203e140a20ec57f06820d1c22493a72c710f162bf84a50aea1d94257909f0dd20d041a39639274a1122139c0d910ca15d426080db11e609cc4b48937078a4d4c84f8919070a0c2c23e88da878b13040618629078a11fc4b2427381b6130406c886511e60dac25882b10eda030cb359611083a4f3448c80b7070a0e3c139824911b5036606180db0ac2243406d810f01b204d426080c3102220da158c0c30a32245428c84c30186212406184c101b615841e583c92cd60ac429c87d70f961df448c960112951df636f857501b6030c2b093cd1f160d041af8115016e136426b85c70a8a1e04224861b05bd0ac606d80c30ac20ce47a6966b0982030c06d894b121e4f3498b8385128a0ac4469451981b6030c2b0890c8987036c0618561121a14b406144c18982030a1e2c0db018615841e283c90c52190c26144f986f62fb2279c575220212ba262c6e71c41130e46d8081275a408c3e3441d928225ac4b283c79f16002431f863906671c5c38685aa850f0c6cad6423581b60f2c1e491e48187036406d80c30ad624b2061c0d907920f2c061895f0ec620243e080db01b20cca061c0d9046a24ec06189430a2a036400f80d9050e23fc11a893b0186250c06d92ed11d90a1e06c841d12a60a1c4ac83c712220dec11a893b01b60f2cb339157098623b220ec0d9046a24ec262841c878f03640618943078e5c8c4a944c581b60f2cb8343c781b20e3c11a893b050e256406d83c711fe599c47695190f821f0c819880f0252440c27c88e2878f03640618943046a24ec28a8852846b03641438959078e254c98b894f2cd624449e6838511ae09241a086df068643ac2ba955711da3e2c061894301b60e3c7b588ff0e2a455411a88e30c9224b43ab82f128190f1e06c828712b2030c4a180db07960f1c43288ed01c6147c05d831109e61efc081447d8ad602041c795748187030c2bf80d90f024fa41a083a3075224444718519098a198c4a7847d1259146606c828712b224b43be80db01b20a1c4ac86291eba235c795894f08fb11b423e44c581b2146449d80db018615fc3c083a312220ea4471910b11fe4fa414389590d7656f447686e123da254c3338317129e08f427d445b8ece1124671834120be155c30e909e8187036439388ff0e26254c391828712b2036c1e283c90a3224ec2b38799107e516406188ed0702551c8f688d70efa0dbc314892d0102116c91188348187036c2b3836b04d21b1417c80c30f56131241fc0d90cc602c23ccc0d90afe43d4488871312a6146449d872711fe036c0b7948501b5148e331853e8a33036414389590afe20fc85880da89e31c9c3cc428781b213c4488838f01b60dcc2b6876107960f2440487f90f82203444f87cf2b36) (ReplayFast.packedGroup 6 0x194c26192dd132220f412a81a52a421f5c01f9143220e26aa469c9d512f61934046935491a354c44c8862f09065764442889f268a0db44cf83cb0d1227aa467c48d1ba92336119819b282d232e139813091930e5407088c7817a45da139c013025e09ca462cc85188e120c64292d315d122e67dd89508fdb1fb44a846bf813a380a139c6bf00262314b568be5073a2f142b48109117211bc405844502564b4451e92c50f9e0e0c12b8653207e231c5f0954110c209ca463d69300c6377a139cb1104e62d9a45cd6ad17ca0e745e2856908ce1234405812b11725bb451e87cf00ea0e0c81f95991b1e18a4b628b10918b2f1446280991b21231655888c188ce12a23b8c4370bde514a35fcbdf178a15a431786bf17c223049a2877110c20cb43608b1102562f446c787cf00ea5392460c483114e222434448bf9ffe33c480046bf978a004c35f8bdf20622f942be931f16ce4d9c883865314ed22e65db8bc517a2149c1eb8fdd07ce00bc6f346bf97be2f14558953117ca1afc5f0931f01e22d9c04c91588d7f08fc2b484830c5e1afc03a88b917a2363c5888861114e1ecc05248b98d821dc49db889e91670e2c54f41ffa9ea07fa424d64f10764b321e5c25507951f96a1294b314b51cc664095ef16891c96a3287308d0f11dc874463584b63cda009c013026d136e17e945a8673157cb3b4287849a49f20cac24728a9056e7678c8a81bf0c6c19c401382664f6c06f801318fe0654058801f16861d9c1bc866b04b252ec90486fd08fe2e5c44e9143034a06ac0ad8a6c832b004c570801322061f4c3d99441187d004e06f93db0266004c14381950c6a136c1e0822d0abe212434387250fc921262af88488d0f08b423b9573014a2e643d791550e2a40cc106930b024d136e2af86870e4a1f942af84da91530944a4a488398861b0c59647e58abe0de49018b991902162418c886b10da40fc3de8861020a56845a280dd016e0c6c8fb82711ea251fc9f146878abe0e841bc8f37078659bc17886870916162c434886b206640fc8838b0106da4d145c2468797320e54070910708ee4c0475b87d30a4a02dc3d98c5f014215dca4146358abe321426dc48b0b160bee43781978f663f620cacc831916122c0ca822d078252548ca87af0f662e74819886f024e5a0c06e8c8722aa1c5410682ea832b122c1bc825105f6321cb4183190bf621bc3f28889032e06543438a7302ca194c7ad42fbacde46545ce42878026037c09982870c6a0bec116855f09b62126245858b2a8a21ba26dc4db15c50bee2af837905f62124392852d2d4221a44359033207e440c4308ae3153e2a3c128831906363dda17dc3a30abe59bc078953d1106122c17d8fa7153d220e5718b9901c2059c11b8ed89093320417d8ae48e4b0384b478b410916480a31acae905f63212143cae71906122c254401382660de406f863527b61c942af8259050e531c00994d11092220c296968f1f2e090c5164883973629c412184772ae52126a68936f0a761514904866b0abe0e8412c83df0e221c2c3a89475252a1a94350819908ce4eac424839501c2441c98087cf0a4a20bc619947714cd21265168b01170a2e4412186c9229d004e9048259298e19ac3b3966f178e22748a181a50356025402380131b6120fe5388b471023090c371c14d1b010a1e3b083a104b20a1c5cf839501c2441c18087d10faa1ef440181050a5a14942958c8918ca30741ef860b16960db4134951d067e0af437e819902ca1d5411186e30da648aa143c55f04b20de4b378c892d4221ac81f8861050e2d2a392c379191611dc3928b9d29a20e547868a728e4b48243358259298e1d9c5e3889d05aa450c5a48f5b035629cc0adc095029a090c001804702b6360231ac0df026618d439283c12ad21c9411684db15d22b9423b9573153e455438a87778d261d72392c55f06f25b7457484771f9253cc43580e1207e2a7cb378bc70c5918d657384db88ee12a61cc823727e5037e09993db01be18d463e84a9206231e2254c01f16860db41bc825b1d9e2b840d283a1187e15a4aec889f0eea218498a87770d7631ec62e86292cde15dc6ce8da703d204641ae92330952136a316c62d15c918d631a95d91f9518d66228521abb221a4b73448795d60ae68838a9e84df3b3c57340df81be31f40588a6d02660de41378259057203c499c82431dc10ae612c801f168629b4b378c7b04860c340a686c30a425712137cecf15c1037e06f826f0abe0ae414295d910d25b9c62042b9a1ce29ba137d031190506d607887251739037e09981b5045a0f041dd825904de037c31a855f090e0dc440882b906022a7a15cc39d0ec62bac0cd92d105724e0c37e852b1fa62dda408c853061a2a3c9be827115b648749844487873a4b449f986fd090e3f4c526463595ce2bac186830120662d245ce886926fa5a64631426f84b20f04ab341b5826609bc0da82f106f252ea0dac3790c6a037e06f839d036a204441f855f06e221243b18ae517362bac0cd82b890230bc41cf881106e2214c57296a1062221a48088a8e90a70e743b18aeb03364b4437e95a690230e741788c8714e62b9c188819b15d6547c5a4463585e259bc1e180f1071218d42af87bf1dc203ec9c1463581e229cc5738b9d0466038404c8e4e8a433e749bd8f1a84df04cc1bc826f0a42)) (q (ReplayFast.packedGroup 6 0xa4e09b81170e162494149857111fe4c7c122890512324c7c4828253124e1b2a48cc253066e0e2c4d58a2d29ae52d40e44293848a2414129829311f6094cb10902113dd22ce4f7891916950a4e98f8253048a22cc4828927052524963858253026e045c1c393230c522494b88892d188e11e498d492d8e16045c09b8387124a5c449918629048a094c9b58928925741e40b9921092530e3c0958b4b10ef40cc1b0830910ed249604c870b04a624920adc38f0afa4c7c493815b06c20a4e1d682931019056e4938a8f02b62c02493c2fd06122c02492c2631cf9248e0b8907883ff320418b8387256a2e640adc38d01c2056c0ff81249243091459689d506ca470405d83090ace0eb4619880f0dbe1f0c983885d022124662b591c083ff1f4c81986fd0fe620340ff87908e1704dc08b8bdf178a1c2c48b8be50afa5c449b3835f070e194c6de89ba922f254432b8a769223078475a470b95622f7c2618bc48a7f19ac29f936f0a764824388870b1222483cafe4915a46e0892489cf7505bd244616f9680921f156c2ae8c32921b0c5cb5c490badce16342968c429213021400e490586ca0d844cf490391fe0ea41c381090eca53fc8a893230da21b74325864924224554892827b2b4a3ad247fcf7526ca4f7432487112d0123ee8128c4691f31c2c32448f78182040a0e4c07f0c660722479c30d020923c6322863d0b5523361268243147906560ca88cc91db420c13d48eb849a09445ef48e984a2090c53748e7aa760b7a471c23704a22b8a46fc2db0d6a573a466ca0d047628f2465c8cb1562094c57148cb847608fc5ef48c5ab0244a222bc3d708ad1c2646286c30e11231659c86c1168d22ce1c688b28e131b24630400180021c22449c55f0b164264433488f93d6549c4f742c582ce07f416286530dfa3f3a0ecc1cd03b20d72441cae514e236546214879988e310c3818b8490bf55f4a59485d90ba01fc03e897a90bb296c03d89d48f5b1eb4881484d8c5e18c452d47ed81760dacb4d426f82b6049437e87d320663fb43f9880d03ff194c0ff415b871e0bf407081250fa61f4481987f310062034426413f88de1fb208bc13f022e2f8c126813f022e2f8c009815b04de5b7c645426f871e3114a7189ed2d5a320c1378a730b5301fca75426f8ece04241c78fc7173a414ca488b4882b72b9c0ad8fc7173a4c7c64381b5862e13ea08bc13f188a004c42e8c8b036a08b4137812f13da01f42b58117048629ca08bc3a11e165484aec816505e21f0408b923b065e2d242d48eb3173906d609f8c4510ba322c009826f074204bc4f6807d10be320c12c8cff1a0238ac0468377034a548478582cd0369217e09f8c4500262174645812f13da01f424187ec90bb04fc00990f90ca604bc4f6885d10be5ab41288c8290bf04fc11b8ae690bb01f442e8ae72d5a320c6de832d29d5217603e95b72aed216e0318d828fcb091c1c794bc8f93094c81c46cd862e0c245a345d78d9a223c2eb47a18ed243522cbc03702c104fe5d6813e8187030c2cb473181861e82384c0c310bd18b606188788baf030c42e4001818600022dacba10e810cfe18b82fd173509ce2468d9e827f09cc09f88ca8573254453a4293a0660ae209fc293002604fc2da833f04b25ab431685d7188518b614994b300fa1f1c3d9846f0141121e12c803f0b7a0ddca9081a521ee3d6c31d85e728d616ac3b482cc867f0cfc56784872c664d22243cc430ada01ec52d825b090e175e6238ca32bde2e147598b2c890f01ec52d825b007e0ddc1d190f9283e531c33391030f9e1f4c3e187f324762cb418d8725170a0664b79433fa96601f43e087cb206622ac33c8b09067e121c1b9856d04b63acc2eb862c8cf30dcc87c86358ca636f22ebc23719b516d6009813f052615b42da96ad07be175c6238b2d24761866aec87c08baf04fc00982930b6a5ab4a5987c10f8e40cc41885d712a251dc53a45d7ad5a03644a885d68b6b15b42da8acf0c32311c4a887cf0f8648eca02904d0fca2cb461980b706ee18d419086e725bd18661d1857d283e46f437e8b85220611fc3e78b2d0f8618d43f245b5a9661f043e390330fd616d424380d9067e23344a88ae881b30ddc06c4487890e175e8838b9e8b6b15f48de82b8867f28345758a748573440c15c413f8526004c398813f067e238cac3839d29be1f9219fd0f90ca605046208c43284657bc52d8b2d06ee548412a907d06361f3c8838b84827f15b439b813f11c615f487c941f237a194c37e814118822e14a11839501c2553452d83cb165905061b98dbc827f030c1b987612b0e0e743f287c10f961f24819902b1156441ca03878b0cf232ec2eb86190b6a1aa4384889310f204fc0a0833e8e630a4c46f873115d654c43e7885b18811cc61498013118a238c3b390f9283e0e8c04c9269199a166c31195d72df21cc48a394d911063ab2471cc8529b2311a462c8c5283e0ad42be91bd0132397c0708b9929b22e12462c8c500fa311a46fcae329b22b3a46dc0bb017a2ce246bc07f11a7066c11981c891a3096ca634293802623444ea88d313de0e74424846f088a202c4c892c512f60e8412c865306ee54840d28f0b21ee0bb4028908d012a56640f380050c820a4c0b048d3a1f25ab43298fb51321234600989e913aa18bc469837711a227bc3b390f9283e) (q (ReplayFast.packedGroup 6 0x1b8e97a935d2121192616681730573490c7bf41958862134a08fc58300da04ca049c5a50b3e1caa036c11f0126045c036815b0af224bc09782b9032a192407a852d1bcd19260ad812f022e15e4036892f012606548a8837b0f7e52ec9bd83a1023e08b49a9863f02121d9475a82a50c920c9c36682b90a5a352c35c95048d9b0b343d0922b04451926152919f23c24d0402386d72456089215cc24314e1047e0368117243617fc049815b29fe59ac2bc9353125e04bc15c8eb522da03d408f42b980da045c90d85ff0126056ca7f966b22a215e4497812f26ee0b7c8cf811f823e06561218a6c823f08b412182b910b1024e08b806d02b615e49a99151125e04bc1bd811f01260964a5d81952da203d423b86e28127045c036815b0af24d4c49781950126331407a8d410c720f046639506832b047c08b815b00da45442bc892f025e3ad49bb8649032a11dc3994649a6ee0f040ca8477168629b461f830d029a01fc70a419588ee007a08fc11702b601b48a8857926a624bc097837b032a04648e295a501de192412c94bb2da203d408f86cd0dc7007c5a186e314d91b369a9837b29765b4412c892f0d9a3acc41f852d1b511b361938865036a36a208fd1510af24d4c1bd94bb2da20964497966b29fe59c43a994570d9a2d0c5369339023d1b36ab6909d1b4a10f46048fa1164119260ad811700da15e449781952b4a4714077811926a6024c07a8d4107821a6cacf4195822e01b40ad857926a618e431f9151125e04bc1bd8eb526ee065412c94bb054a1b34193870b0c921cce5a18a6d0e6630fa324c2590c911cce0a6807f1c251926485864910d25764644470ba4b64822366c11702b601b48a88eb506f60654a5d82a505e209641d08579125e4ddc68480b7025e04243b2966b0a7e59c43a991e1224a0d743668c7f22a62e5a366d56d213a1ae46d2843d2cb2352a324c52d1f2d0b7e007800301ad0a6e16f86671f9d065608b8eb528de056c08b806d22a234242bc93530c7218fc497812f07821a6c663868f032a0a6c32484a915c11926441873f0d5a1cac2f784370d990a6e08b876502b60dec084806d0af24d4c31c892f07760c2c66383c122a218fcb3594ff01ae00140a3835d224a489c3ae419582b63f3c266809926ba3a04734818b1d2901b60ad812f032a045c0ad857926a645442e2812f01620a6c0368eb502120dec3b2870b11d2238c0eb9521074250d41ae91b717ce192443b890b10d209443994877822e056cb38939a8c930e8432482ec8e17056c14d812f092a3e3a307c6fd08fd0a6e08b806d02b604bc11683c101620a6c307848b1902480c337c3191f89183e0588eb500ea4e1c485429b82b604bc08b857926a601b475a81e10c5208b403a966b29fe0654058829b05724e5429287b116721fa40e342b98a4a299a14dd389016101b60ad812f022e15e408c866f0e1602c49a991510b8a01b436588e91f2e38ac901962d00fe192c621860f269901b60ad812f032a1c2c0ad812f016219bc12a88b32c5a045c8a8811905720f041bd83a10af24d4c036829b0dae171432588770c1e1cac71d873f00fe310a459cff910ef056c09784948537056c08b857926a60954940915080db454408487651b1e0a6c0da835d00da3a92399d03312a23212385c2b902b619bc08c812f022e15e408491510d961b449a9837b2cd60e843b285c50c96436c90880ad2c8d1b2e12a81a51d750ae60ad866f023204bc08b82b9022e15e40ad95ff0d960e840ca93530b8a02c468484950c965594a2986cd98323fe215cc5792bfe09540d282b88d9715e4481466f8132056c097819508b3125474e430b802a02b493742b98af23aea149d0e52df507462bc810906f61d949a991510b8a18f40e88821286a0a6c37b41b5a67640b463d419588ee11e463c415b8262045c09b81b525f20a4c0ad8195049a0e3c18582b9025640cc40693f5027e310a19fc1732d650ae615c8a71206620349fa430b988e354453a4195822e04dc0da92f92d5a065404c8387256a056c149932306161b341928e6d0d36368a185c117026e06d4b568099070e4ad42be93230c72454437691ed0a22199c3c885ef0bc6045c09b80f125f25ab40ca830b04ba1a92185c48d0d36393c7378e771ce210348b2415b852604dc0da824d022e091497c815b12520c2c45e8b2d027f01fc09f430b871e0ae443b8a1c8527045c09b81b5070e4be45e28a3d00fe2334237813f27c20e249cc8be484c30c2405d94f883ff01eca75415b870e5c44122815a836b04dc08b870b052606d46208c81088a11bc0ff89e900fa535c2b587c70f861ecc418880f293e1164571862904c23ec464242618ae215f4b889367095e0e041c2866f0cda2d1453791010616500462f83350e6507fe640831703fe3214475968483ff0e1c2be9711119607fc57141b5826209840da9031188d06d613082930e16245c12981b51911098608b83870e16094c14981372e22454495a9323013239f41308eb52d6e0cfc74442938e16045c09b8293048a2d141b0838f025640cc406830911d60eb2149c117026e09143858253124a241414988fb048a241412986cb066e0cd41c889ef1696535c05d83090f8e1f143f587fd039259a453a86bb260d1b2e48282532c4222ca149c117026e1c2c4928253263e0a4c5c2838b1241) (ReplayFast.packedGroup 6 0x2d0a2c3c58710d240cc3ff9613126931fe83d85e922dd2a26434903322062a225d0d45f1741318661d8c6098f314b42928c3898cb398473b81851cc9318e1cf87a098c3253c7524935a206441c54d46bf9d3a1afc73e46e3926a0bba0c5d1ef04b602b42c1809b092a0e8c88586e30452166c8fd84771eca3ff41e0818b1f7d08a604d926904511df60b8877d1e492e461d0825506ee43dc68d905902e22e42113c2551a3605c41134b9782e62e5a62fc52d18ad257e12a81a506ee257a3bec27902e61df24a7c52d129d2b961658ae4987f1d9c6474c198aba156c61c494f8f5a253a604c4a51c492f962de95d097c315fca804bdfad1e2e3a5e8d0ed2472473a5d0cb950f5a2bda5cecfc10b192e5e39482ea80bb12945cd8b9700b91e1682486770f092e6e017802b09a92e5e024804d25c529ce5398eb4972304cc5b3c883023203a49ab4b4b9276135a5a0d1612b022d024afcd9d12be07a25a4cd371e2e3d3c0c28f90924324842834b47abce07b2446c9410ebd1ade1ae86b7111a141a5a0d61f01d92ce67aa8f99030a3c6a4a0c437128210fa2e6c75d0b9a1d7a056c0ad23e92b9e2458c52953b2a7459c8ae70306356425d8d9295cf361425d8d56953b2a746c38db30976357254ecf59153a3ae2571c71720c12aa62a88ae6953b12ec7ab4941805e581a00bc0171282062c0c88f1292c7554c6df40ff81fe36fa4a0cf471e85248692e850292330db44d048eb84aa06941bb92e71b39229691481e68d9736a4b708da08c3b166490344998aa21ada158d2590a11075608590c8832b155c30e8646815b47bc0ca966b22a215e4288932312821b449b2863d015a242c1fb843d11d61422056d1ef032a0ddc056966f22a21b449918f7529fe55e408481d5034a0e845f390412c6d07560318f5f0b061264a898ae325ca365a056c19523de4c8c31e857926ca454436894ff2cd655e43b28109077620840f08eb505be02b447181d512160fdc48c41d5a3de0654a7f966b2646078475a957904aa22944904195a3de075412d80d9153a182c0ca83df056221fc4b192d70eaa142449d86cb07f244a24b1c3a1034a0ddc6ce81e9010a2c64894805312650ac61d081a504b60ddcac490f70006557c1fc843f126641920cad1ef03aa2a7412d80d92d8e0654a3883210562119c61d8aa8832b47bc0ea8a9d0c16096c1bb819507863f4c3af834d25ae46aa0cad1ef03aa026454e860b04b60364b63951312c615dc0bb8195168e2d244998b40969305dc2bb84a507f20fdc21184d309aa4a4c0638072968f182c21f83f716850656252860b239e016c026850925ae1d3c0ca86a692c7182c61d89631686119c554c7ad15512d0e35296d30cf52a760318583092211dc6ef4a898b1a21a4819910715122a74b778aa6968355b46cd8d891afd2ce66c38d988b9b173419948ed87420ddc87b8d1b11da420c8409175224101ce0d4801d088e01ca476c3a1034a562487b800f11d90f2e199875c83ab47bc0ea83cb1621229604b92db01ad075608491ef2d8e0ddc2c18b11034a09541d0966f08ee12540ea8d1502ee0d744528f8f2c460bb474e908320812c66aaf9192962f07b42e481e69623160c23b849501323a72587d1132b692c060b880eb09b9075661d847723de5b1c0ea86530b1621a481987ff2bb2441c55192dd171d07561d08255034a0ddc87b82ed10fe43bc0ea8f0f29451ade2a786b706b901ce00e888300e52ba62af855d15ad2aa62c588692066441c5ca8aa895cf12ac35b8ae5a99616aa571c08525b656ca56dc52328b216ac33393e8953f09a405d96488527030429282930b0d2a3e20c8dc294eb0e3c6594969a52625a2539c2df216529c62529204922b48ac48a49b993725a62537cb6516c60f5c5b04a6b886e00bc21f4a1b8afe4dba48ac257034a0df450d81e929621a84ac081551229299e35286a30bfe490a52dc6e50c0a1d7a51ed161012128b60ab860728c528762f785e3087d2856a2c93e8941b1294281805722d127b62968c5892d31c4c3aa860b12d127ae36093e6937708ec7ca496b8e4e0baa278c57f09e125a6252857f0e2657dc9f490570a05259e93381ea92cb0e1429e84ab0efe21dc84f49638b42166438b86f90ea9257e019912e92b3042ca6949538ece0694b614947871e58224a2c63d24d60b1a037c62100dd24e64a38939128a2db24a7c52515bd252e9348448928f24e44a3494981d603a400e4947862e0c24583494586222bea4a1c943162e2fd43648bd69287453458c86c1161d25062bc871726c923ae47591ce927f09ec2d0817c927b0e0c084835d2996069433d493b8a7a491249cc3052dd524de13882ee926b1ca43908ce89267578c919843c925b093411b8aba92530acc3a782aa807b018c01e49278eaa0a943ae4925a996191a14cc595053124862c184991ebe3a7248ccfb3005610f2485c6030c1216aa484c4ab0a0d2416919924909a5240e8ed855683ab06941c181091e1e41cc0f3812303aa14f4283871b111923ee85c91d72109233646685aa91d70214474c02b1d69238e06b801d01063ad2466c4ab035d232e00a84ad253d22ce00280d71d69220e041890890ef191437b473f8ab61cfa41fc55d0ab620dc61c472d84ee58da2d2c1630b4a167c39647bf834a095c0f3473f8aba30f2399c1670579)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c3d2858322160a0c518cc8b02650a0e2ae84810b1621a4819910719620a0c51947a58afe4dbc2ae84810f4a162a449d6c7026d1e968858a308e975b9c449805f206a28d22fdc86d0f4a21bc44486890bf60c64314874a946b120417d848110de1ecc9fe8a80912715746d7889323ea07e42c1813710d240cc883886f0f66017c12c83792cde1204aec93fd1469224eb738583112604da512c3a52245224e24091f510d240cc883886b105e017c2ae81f9112615e49a98629206a2894a1f8a34944b15e49a986390c7e0de4a5d877f0eca09641d088692066042475986cd06a62ec49c980d5144a0de40b88215220a354a5d8c3a109f235fc3948a2585de0374093489383f209644349033220e21bc3d9886b207e017c2ae903511263acc51293fd150d23668cf88d891272ec44498a349aff219427c8173064d356603f8970995719a46554d5782ea08923a5c74b058d35462bc93230c9628123bec5950ef934de23386a49a2f0c749234ae386ca345c57193bb0f8203eca0c4d17a0360d9457180fd27751bee18686fa944b219c5428861144928c6434886b20661f0c8838a309a2303841ca8ae49a1f57649644d01834a1efc01f8b170b2a1b3267fc63325712ba6070830527411eb65158a5914321a1e2928f40873726747a089a883730e6c3b181b883f347bc0fc86870f5a1564ac78ae92cd65b2456a8f3b15b1322e2bc96c88f5b07e434391ef172a2b64b63910b15aa3cfc54d45218a4253a2343c7ad0abe07e48f78687191633fcb63873f26fe316a67fc68723de07e43d6853508ee0e649c692d51fbe27b2645c5610ab253a4b6489de878f53a41e395288b0f161c2bc8c529427508c4ed47ad88ee1eb2501cc5922162e2a2c3cc532d923152290d66b2a5107e6240805f03f215748f78c8b0b0e5b1c29090a319fd161e7ed91ef03f2017c6458a130afe43d488586531406161c296880b15e9161e2ae8586940715745088f3f1405284e57c880b142533fe57c8867142533a61cf831f2cde0d0c90e491986e6246266dc64128b932ee3178af49967015407646258c4a058a658c62f0c6628ca518c9af275a28c2655c6010d49323e1888f32990b092c319807f1f1907e62408c850aba017c8fa93232cee07e2645c55d0f5907e604c85831d3a125434d868d1cfa3aac0fc8243142507e60fc93ee9417044c5054c8980fa01fc4b646258c4a0d72643c9930cc227e2642d1ef2d9215e48fa4c838a5655fa63fc0f71fe51e1601c878492cb12944b241c9849607224abc38112ad31863b095ca95c7158480c428389160a0a1ddc3bb2a252a7e5718612854f0dac54f4299854e0a6214dc59f05352f961a9947e97a30e7cb7c4b1986c6433a472c39716310b6616c88e49743109c88743db874a48d2179c2f307b52e461c78cb09693369ca264b1981ca59ca588d21b1d2d253e4a791d095cb02ec8bb4a2d9d9e2ab2502c38123da1dfa4b4c55d0ab630da4a7c8c30cc625a2127c24f284116be2d78000912f0d8c44b48e9940a01fc55646e5abbe2aea0a1d48f0dca16aa019c143006e00cc75a4029805223a2034c0d700d23ad23bec1a50ef924469179588877732ac8e182d30a1107461dd932303a22442452c02f07d919261fb86030c911c8639096288c931c5c2fa460da1a646340f440ad91de183202fd1ef00be095401f83770742548445281a5015a160c4a7813315ca0c9c32480ad23de017ca9088a506ee09541d0803f034a253c2c1813315ca0c9c5168f5b0cd248ac9218b171efe44a48a18053009e1422572d521074209540d2837728161ce46d5922b05da1efa516d52121ee19a41d08255034a0ddc4a78b9124860c9c7bf944c929f1e84a328326914b47bc02f82550b06125423b83770742377c44dc1a52abe069458c88a483171d94991857903151bce3318c808453196c64d41e595e6198464d41d798b2327ca5989fc80bf47bc11481d71d66160c099805f015a026423b8a8900c6514458885a703ca10c463085772901079635186bf1f1e3d940f293bc83af2b942c18133045200fc8f7805f015a0ddc04c8b111512075c233843508561a8432095db11360e7c1e186f30a1203ac16991cf220a2d240bb8559129d226e1939451002d075e2d383770d7e1a9435190ed0232181c3008433085a18ec0eb85ab1136318c23b8a2c95cb018c544c0991aa528b661d894f1512162a49ad2431b4d1bce390872915c9170e02590dc845302648f7825b08ee160c22c418ba86a23c202fc099031647bc1bb86f322f6178402f8eb3221619ec0d48b4680bf1bcc2f0917b031602b48f783770452170c63f867b035207a40f680331aa6548c02f85088e73369c1bb8f928b870ddc1d194c70cc658e45f285c30b7e0c9c9618119226108a601f82288de7062c8f783770b0628b4885839f0266026c1e18d53126a1bcc3468da717a2142439482cb12791bce0c58a2d2216026c8f785830266169cb258eb3015a1a9c5a186410bd21bcc23b8738945b062c01f80ad23de08a45168c7f1aa624d45ced5230a111ce65d08ffd20061ce48004a2da3de02b40c5803f04520ddc2c1857f0746531c3c086670cc658e4193871d2486551c0ab86a703d6119c2488075145a30ec4a78b9c84530ddc04d876707460f0c114832703524ee2640c3a32c7124d68ec87ff8bd6) (ReplayFast.packedGroup 6 0xf1c5c7805f188e2f7c299873f09ea59ac62c43c780be149406d8c4705f6146c62d855f17bd0bee02f852501b6071417d8c470a3631541e389df083a53fc3758c590e7e59ec24585fa883b311c1e389df0a36315459b841d0e7e59ac62c848b0bf6163220ecc4701c6146ca39841d10d90f1e2b093f71e9a21ac19687c32ade48ec08a8c3d078e2cda17dc05f0a4a036c6238c5b0abe136a06dc1c501b60bec2928f490ab22f2217dc0db00be056a06dc0db038a148429282fb0a363d2c245938a85f70beca5789692cd63142290cc7f0a4a047c17d85610a4214b206dc525038a017c06d855f18a631142acc0e30cae05ea06dc2fb00be01b4a7481c505f653a4292805f13aa3114620837313720a146198bc501b6310c2ac855b2476413459680b701f203f4262832101e23baa2adc7c10f861f2c815886b11561e2c33f858a8ab30dcc7c387a30cb22134ac38ace838b14942ad91f5038a157c62d873f26fe316402f8c470a3614cc2ac80e309ea243c5c744f5872a1c1427a490fa6fe31641c38c470dd62cdc18890fd179e169c9a98a6527b205341218f2907823c6a2adcb95038a156c299855923ea149402f8b332aae4dfc595890f0a36038c7a5839d09ea40cc383880d170650e44ab9590966747d45ca81c500be1494036851b18322cccaac94af17153066a578c1896671bac0718f4b295e1f4420e8b32972b07142af8c3b0a6647d402f8525188a146c071839d09ea1c043838c57171a4df45ca4c83aa5a07e25cac525166a017c622851b01c63d2c3e8841d8f7a23ca0e2c05f0a4a2e54623947310d240cc0e29601179d071620e91f50af24d4c31f8629070e2e5429285a714ca017c62394730a361d949fc81c515b11076292805f083a2e54623947310d240ccb004c7f80be01b220ec525172a2f3c62d8c7f18b214946418b3723ea017c2928c4728e621ac81f851b17be3d34138831b065a10743ba94991879320e02f8525188e31fc46e8c5898ff47d41bc805f0a4a311c28d8bdf01d20c7ca5d8ad8870353ec1c04c5f8c52234a5d8c07b145500760d5801c960359ac08b452da95e276a06dc39d0a5a4e5c84d93ed29162e1406d8b2c95c70c241b083ac946b02eca5248d186ee2342034d3230c7e148cabc837902120e8c3b384cd0cce49b427c920f18c6051c0028068946709a42ae47778e2a455418f87770901280e96c812291671334333926d17da483c3d08f351166051a4f6d29326312276766889d1e892786072870720b9267e07183011db5255e90d85ff063e1b8638c875c8bef0b9c13b80ee87030e0437093af063a09c42fb4889aa5a22224a6c6c92cb92386314964c91b71f5445b8e788e17148c385863f213d20de02f8116900f19ac8aa94d08ceb50fc52045eda4d219d42f68fd48f5b0c6c90a411f80be047a399c5a702650f261e489528ddb0cb492646eb84e203344ab8d8e8d8b4544375932302120dd48fb8eb30c3e354434784cc8d0b236c4cf80c113c115761c9855c839b073483f4495892a3fe2339c6c52cb916262f48724867706ac512424186c209040a6894d06760a2a2c3c1d501ad157618087328a4b017c8fa806d0aba136e28d94f10b110f6e59e966b16a90ce6aa0870116d90bee1ce8f4c80133e2c004863f0c72489a074c3991e99032638d83a502120dfc18e83db04e2523c68b8b0122ea16ac07492c7224e032400e82ad03560a62149c38f09b5017e2c1805f026d0a161b28561071e2b8c2c4801918fe522a141c5612d1d07e6180810480bf0ce417d96c700be07e4141858318aa2994245828518b659ac342873f187a0a4c59b4339850607e417d903108ee0ce45ca8c532cd625a217dc28303f2017c37691f50a4a11dc17d85872d0621a4819910711c22e3c14286728b0f298462c82851916315a17dc28303f21bb48fa847700be149415b8a0305f65a0a292c10918aa31442c38a5f0ece15fc296855f2d420dc420e968f10d630dc5c4903f094a15dc5f085250aae49c46c746ed873a0a0c0fc9031106e3142339cc8b171914962c3935b16610f1e05b86ed1c4107e623b81f88737274c292839a838b52ec12c803f074221a443590330fd2441c5c78eb30d9a2cdc0cc81c483f307e4339825900be0f7c50d8283078e2cdc4038a64878f160c33981f904b20f1c240805f07be0a0c5ca855f073a3c34531937f0f59201e121880691c3441c51543c78ce607e4141825914360f7c1e388e113be3d9c59b48e18b1621a443590330f8633a4883883f95fe4e8c4d44673a3ea0de402f81f914360964141883f14ca27b462c858d10d221ac819903f220e2e3c7598b3726b6090c0a6867318b520fe0fc91f506f252ec1418b950ab628cc41f88e11832328c5c148e191c20c9a41fd1f505062e5451981f902124c8c31f837929760e8412c87650d9a06ac1a9863922a20a0c41f88690b1a31e464191011afe0fdc3348729044a41b4284483f873a18e40fc9033176220fa519d035146507161b48243029a0712519c58b0b1a157c62f48f78aea4eac1e2488985ee23da404c49b101121be2e385cb2d211e968b0893a8e9712ac9ef41c78486071a342d4ff02650a361b495eb04d2053437e96610519120686c966e8507160c09b855d0902162c43788890e9615fc02f81f90f4a0a0c319824b1c3e1a12141c1f900be)) (q (ReplayFast.packedGroup 6 0x1da4a1a486f90de0f92573cd59135126c602889b0860f0c3c0a6824326590bd61b4814d05e909061838240959f2ae42788b6e85eb0bd4b134a8f873a0e6455d4a35829a2692502c0dd1721160e76683450b0527b62f791ba93b73bdc7fb84e51fc91cb6383872c90a708cc42949d59d6a160c8e291288b0719ac2c1968093731a6c99149b1a13a05f42f3843e91df4274477817c92d3013cad4433b821a0cea4abc17d0449247e950822a8b47168c0d587248c4f4f2434f454d8a9a189a489c07d1761243e8e28eb491ff182c3b748f7a13a54dc477c5f10a11057e81e815e91cb15fc2838503187e03741f7844302412376071806c91672ce44598fa491b718bc76a48b3ad822ce2434d27310d122766f28d7509de373a444d175258d21d68078feb09de3bfa436d3cf1b6121aeaaa948c90d300e4159401d803a5622426cef509de3f8a425c6691aad03de7e280f71d9120fe2ce85990e6920e675982ab0b2a07640af48379dc20f0477548339d9e27e240bc233229508be0cd822f2661205618e961690133b3c5fb47f7a91e1c4c46191d10cc6050c2d587a38c0a1d520c9c07d00f628620c6c18d245a064a3c5c08f251a258a3bbc70716d51cfea8789748e5b1c044d84715988e1c145c7470f8e1e57820fac0e103ea0492388c38f1f5904b61cc812c8e174cdc94686a08dd71f0ca9f428186da1d8414046e9a852039c97d46ab8d5658ea362c34322b51aae3558a8f1bb91aae20a841b1b8d1a1e6ee8ddb0826373233fc5270a3a3172311c03907d117eea3c96068bdb015c07745b7a34a467437c458d8ad23afa0d1c1a319fa31ea2c5c5e90b5503ce07986f4850b537414241b58b1606d2163c6450dd20b1a2c5c51f2955160e06a85f1044915861ce87011a65157e1a195f08ab75614266452d91ca039428a88888a3718e431f920f06661d2a081c35d0a36035a02fd10729265afa011c52300d2008a00cc0bb0206006402f44f391de424a236c4a5187d0ec65788167174d09d625293d2803300643dc4239865e41aa0fec1ad210d068e28e851f184106868ba8d5082d7465c1774033870e15e4993803282d30d2c1a9827517cd0356291920926de14ec06a40a9ac1a0ec2011c52309e6440431f852d241d000611c865b08da111431785690ec20e6496e92a7107220f419881a1034620bc81f87f90fae1fdc76a9303186a04b40fe80230b6e1aac054816902d600022acc5091276407c84f4539875223fc29d93670f0219b44894533894a23da1e2c385078a18f45f6452da4b6484a22bc563088a11a422b45258cd6482438894748573096c01f81a507420ddc6808c63118a0bb4656866905711486ae38aea8a3700140a344f58ec62024a0844db8ade135a24ac8db285111de30286410d4d11d686b8d9e88b3194c96a441d8fae31820e8c1d107f90f263338538878f247cb9242fba1ee0bb417d43b786ee0f221cdc1a50742096c1bb892f0c863cac2a18739235502062b5863301024eb49518ed4852f1edc9af85c506f615c43b283a104aa0694a90803f2c6e50d4097829717ce231417dd2a111d50a1693981ee85070cac512832883a34c740e8424fa1de238a101c1a5074a1cb20e8c5eb217208920e5c36d2db1054e35d971e826b04241c18952823f1c4c7f640e981ba5d0206dd3230c7e55e42bc8523070e04243b383a701b61c2c459405f946a48ea00cc5331095004e00980e90032149402f886523ea53fc63c81348027160c09b80e90b06017c00980190a4a03c4071811f02a60c841808eea82a7038c28d81531e79047e071851b023d054e299855f09ea315a074c05f01d201b428d8019026b01b40788f80823f2e342af81ca81d303a400c805f01e214942c1811f02a6038c09a966b00ca3ac420e839a82a7047c5c289d5165a1a1c142966b1865047e08f851b040607440a989a921362e2a101caff050626720e8c0bb135238dc4ed411f93aa2cb484d8c4281d30064292805f29d203a428d947310d61f0cb47883e81d331145c289d51a222cb206dc523140a01a62cc83c6803347bc00c831b23ea042406d837f23ee01a408f80e90dd61b140e88f72823f0c6c38a966f22aa080c31185ec81d301a4292883729e2146ca39858d0abe2b9a034c019063647d408480db06fe47dc4688be5023e1b1461d84da803347bc06d91f5003201a408f851b08ee160c24a40698af20e1c3858068803347d406d852500be006407482fb049e017c29280db23ea006426d82fb81d231145e28b2d1882157c1c78f1d102a20cc1db40e98b060de408b84db0abe314c290966f22aa11d466184588033036c292805f0a5a0064074824f8abe512487e8b3481d351cc4349033049e1c5490480e8849f0bec12788dd2c022c3200ccc45178a2cb42af8367071e5a94b2f83090032310c619852b0e2a45545fe86630cce27b2296c0db0a4a160c08f877709b61486071855f18ae11dc857448b883a267406089d2883b02ec05e8b2a878f199c2664285850a2f1217dd601179903a6b0080e91559093eb008bca838b0964335889c81b7149402f81c501b6311c62a851b05f62f3c1278b8f05fa401a127c525038a036c02f8c4705f6093c5e7838f21fa0a147a68b3713be1bac39f424f98aa2f3c28d8c5b2d3e21d440b824e85f7017c29280db188e0bec5c780e50a36) (q (ReplayFast.packedGroup 6 0x26b600989ac9607004c5814b8780262e1a5bcc01316f12da60098b689747004c5d14ba580262e925d3c013174d302e0098c0a9727004c5c94bd380262f4a56ec01315b930860098c6a982b004c6364c09802630525eec01317b92ffe0098c7c97d7004c5f54bb980262ee250fc013143d2cbe0098b2e9627004c5894b4d80262d325a7c013169d2d460098b5096a7004c5a94a2f802628ba53dc01314f529760098a5c94d3004c5344a79802629e24bec01312f9272600989c893af004c4eb49f1802627c2568c01315a12b860098ae09567004c5594aed80262bb25f1c01318912f7e0098c8c9757004c6114b6f802632425aac013189d2d160098c96967b004c64a4af180262bc253ec01314f92c8e0098c24962b004c5ff4b0580263082561c0131645293e0098ac29163004c52743db91620e7447289a102561f3c3e18b05017a0f6c5ab94b3166122c61ce88e513421cdc09587cf0f8620bc58280b7017a2cf458a88b100262d349af862919f6302423383d5166215ac9814b158e6e2d1428f8bde960b54bc5984ae786de5a6a567c8e722a601d405b968c91cb004c5678b4d0ae604bc58a857b0b26119c4728b59073a09349f94acf968a004c5a68acf025e2c52567c8e516b22a4e1ce93f1135340cc406942691cb004c5a6812f162a23941c39711256a2a4c582826f85fa03841c7823b04dd23960098b4d025e2c544d48b55263e2c1417e80e116ae0d9c1c788e5168a4dd4a508a9291cb004c4728b3d169a04bc58a89a916aa4c7c58282fd16ae0d9c1c78a751a662a4c37e8cfc91cb004c5a6812f162a26a45aa931f160a0bf45ab836711ca3da45a248e580262d342be85730b26119c0848713094a23924d4c013169a04bc58a8b5706ce0c5ca4d93bb168a20348859033220e2c12458c01316aa2d5c5a680e92ac62cf2074c39d08e222c43e7940702521bf407449899312593c4d44a7799ee34640c28cec948b011ca3649bf88de11cc4e14465834a58d4839445788ca2efc22b8be3179a2474a6044658026115c5f18beb091a2f345f884c31572247423292dc923b5c5441e445780262fac22b8bbf091a2f345f88c6309862fe455c84652216584c48e8b6e88af115c47ac4070925115e00988f517d62f342228a4508ce04ac3e787d3105e1e9c22f83ef14ee2fe442492d115721bf48ef8bd907ae158c22b845500ea01f43149599070626fa53bc01308ce2fac5e6844511ea04ac3e987a708c2194cb56811f01322fd42978ea491eb0e7447a4a4588ce29145e6807f11ce22e45b7910b17f123d61ca8399159e2fe242ac8550fae04b200cc311003111960098beb0ca6195c9b48bf8824f119409346798a522ba2132c5bd23a905e63b4876b0b55000698f86030c1223e40bc860b0002091468887831b4609940ae843501323412000c6790002354430488f90c1623d487c96c70ca6045c53b8ad304a2465253bca77285123d604c860b04c62ab455a8251090639cc21a8d408cf3000498f86030c1223e40bc860b013208dc0b38e6504c6507c3a883011ccd00066a8860911f24c7c305867915ce04bc5b788f500022a5a573c6090c16354433c88f9263e355c54b8aa7131243e41b9865315cd19e698f8b6b175626bc33c8b88800300045b14d5788f212a26a8c24d0c1223e430583ab04c639f430488f90131345e11d8fc691f323e467e4d118ae24d9267ec3a9250923e647c936899d30d0491841bf802632545d382f916a506ee11681bb037a06fc70a4c83888a4a0c96e4a6d802628bc3838a6c98ff091c09f4c7b8a2210f263cc01315de325c9678c4c98cf50b42d547ef80261fba058c0130161318e5e6891717e113a63e787d325a21fe43d384e908bd31162b487cf0fa640fc3d3964d2be6584a3f7cf2701610cf623c807f0c66158c76a9631106a0cf43f781c8803f004c00f4c3f846628e261ac013186930f6318862f147130ee2b1943c986b053451748d786d2235a5f3c66117cd3066116907c8f7f40cc7a5477d95b61df4176817102e600143df8b171e59303e0d283a50f4248ac3bec257034a0e943d08adb02e61df492181e897cf195c55a4be5939a59ac4e742fb834a095417d45018a023ba25efc0e316aa4ecc5e2d5d52b252ec6883943316e12e5603f8f9e91cf3eec883488f980e51dc618472d8e5a223a2e8c0a31ad2049a0d3c66d255e239c3ac4049809203ba044c1e903d617440d3803501112b9e6de8a9a8abb320c2ae491392262b9a56dc2572109230e35185bd0d491c169b9834b0e960d0438991d10ab224ec36e877e8b9b19942e6451b91864dcc1a583410e96146c6338ada8ab70d0cb0e44cd87c2514a19cc33917ee1c145b844af874e148c224855b099a14ec31f84ae96731d84364924a8e5b1cb44fe8705136528d651a8984966b586c5fc48df9cae19b4b1c46e9872a1ba2142d27505090ce626f833883170e0c0c546e5aba61b92280c50111bd19fe24196f4845f0e4c11741b5a67606d2295c52b0cfd07662ca81d8929b15944a644878d16121a46acc0f11a92a3e1c78a8e96670deca5d40698b3e01a2101c10b04051d2e386874a8537166414d4a9180262a42476c25511d911f623e909e92230d4c48846cd874a1b32595cf0f00c9062e084818a93d715944f548df86a6237a465c10b11950c2e085830a95ff) (ReplayFast.packedGroup 6 0x5044406831480bf46c44ec8109186e017c628831701922e242d78c550722419c6298765070e5ae456983a50cbe1fc413890530341197e1c88529062e03041b08f208b5f03248858b888193017c6288c37236227645f18e1d18a60e1c0648c552e2216ba064c05f1946314202fcc3700be314c1b391b113b2197c62a95fb21f6457c064465f97c64c7c9ba8b890b5f09bc569405f97c630dc8d889d907560e1c28882450fb21fc406085af14be18f402f465daa2210f22d7cbe3048a22f43f8405f97c609143f891b113b2454435d805f17121b442bd96bb070e15cc588849312160fdc8d0843d01d64412064c7f115a603245c4426186ca09822d2c12f13b115862be834d034a06a44a592848033147c00c452d894a12b406b44fd874a24aa260c75d0852332a12fccfb0f6e1b5c252857b0ae24d4c3b2855721b61ca48ef83f7092505161cf827106ea1d942b893531d66051488a825e89430d9c5c8449f8dce5a2a210c4fd0b4a155a1f9d4dd12cd0bce122937f01ad01e628a80788473295c7a58a4c834f14a47604159a54a08e444a4077a35e25cc4be81a7130a43e4329807712fe05644bd910b12e20e544bb84c1025505660ac8981235e25cc4be81a7130a507c26f80e30a3e3bf407882d70cdd069e8d7897300ee40c44bf4159a35e25cc03b897f02b240c44c24129873a51ec0944159a35e25cc03b96c702b225ea0afc0e105e501e618480c11e3d01de03b815f00f201de03b83f280f325ec9d980790fa626143d3897712fa593ca60961312da25d432982592d2505664be857d237a25c488387d1212a039c0ac90f907461bf482e847f12f225bc1908f37034e097a03cc97d0afa46f44b8897b220e1f4484a87d30f4e039cb56896d04de25cc03c81591e621bf4a61897482bf04c44bd93b313021f5445b87d30f4e25f403c967d130a15f487c8f310ca61cfa03cc15f00f226020afc97b12f22dbc2b0898480f325e4210897b02be01e44b6415f81c625f40af89850afa056437e885520b9108603b96c712da2614424897682bf2bac3e890950f7a0e7426f80e30a2a34cc4f086fd12e2057c479896e82bf0e7c18f837504e21eac0af925687e725b44be8ecf130a43e432991030fa633544bb407992fa25e4b568077130a25ec4bb856300f215844c0407992fa5ab44c2839d04b20f7c4b780c10a5a25c4b3894a7130501de3cc897d0af65ab44c2839d04b2119c246897512ee04ac22287cf0fa620bc42187a72c26117c32983ef00ee260c3b287b726be15c435d86290c7253dc465897909f24b8c8ef872912d203b203bc97d091a25d423396ad130a25dc222839d02561f4c3d3845f07e60fbcb09865d0cbe22e403c807710561f3c41787d7117615a4630842112f253f48ef44218a4e0f5c24f84a1260616bc210479992fa5ab44c2839d04b225dc67d8979172a260c3cc898107be25bc03286c9018211bc0958ec5188a149c3058974972b344c4be47998e6e25e43b686c10f3225c4759896f00ca194499e4b6f92fa507c37e96ad271e25b246cca79029a2d3a3c5c78b04b202c2444c3a106ea09c444482ac8f17236400f83c116de4434916878a96df2364507801f1522053404c8e6291b3096c058484b825e263a3d4c3370f512046644807b131d1cee6b68d7501fa3552300cf631dba13bc7b84347ab6201ec4ef430b92ee18c44ee430792fe33fc4ec4087807e095412c91ad0416095412c830b0742021c1a38355060e000c94888d923f232a2043c087068e04241aa8ff5060e000c46c8caf19420c04489430790f60c1a043c34702120d54043430b84b209548d6810b02124234950804701a203fa183cca7247e32a2146c3570b2a0aaa081c3790af2427c31c877f0eca04240818eb507725694768835d060e0c7c93d410386f215e484f86390efe1d9408483b906160a3418f966b224a040a146c3790af2427c31c876507720c2c1e08307028e001414680d6860f0f041dc83790af21dfc84f85c502122bfc37b828d86f215e484f863917da02640978033051a42a4507881115210a360978063051a03d4300823718c903d6014801f288a03d475a80d700660de42bc910510f60c1c058909f0efe18e4880884b141e2a445ca8ad0860f15e41bc80b10fde427c3bf90170d3603d488280631d6a01346848436851b00a48e9416781c2441c3e887bd03f231ac88387d110061f3c3fd82f701c20e542bc81672cd602c43f7921b14d217fc146416784d203841ca82f7220e1f4440182bd0f9e1fec3f4847f064e059c75b80b7060e2bb459980b0860f3ad403a81652cb61cec1d8830707422ccc53e825517be596c5aa8b6f0906239a5efcb3d17be3c2ca988aec98d703841ca82f701823ada5acd36d2a392d5e5aa8a7d10162d125a6c84915d92cc62e085c70d4d268601c83ec8fc718743f14919868650520f8c5f303e12396015887a918f18649ff481781c6231a3f8c1a311ca04c21edc39927021fc440b41a3969a23941ed8b590f062d5c48c90f90ca626846de8b308027004c0d143b180260ec2634c01318d1318e00996e298bb004c99c495d80262572456c0131159313e00996549133004c44c4c4d80264bca507c013141d2bbe0098aee9897004c6494c49802631324f9c01313e530960098c4a8a63004c2984c2380263172550c0131541)))) (q (q (ReplayFast.packedGroup 6 0x222e09796ad1346561c5ae4733967e28844c58733152a04bcb5689a316ba1864ab74733a08a08cc5ae94431e011c265ad87f10e66268c1b98b3f2ade1f0481990312766441c5ae870922162c1a399c733025e31a2399c94316b60d9c81d87f08b9730d458142f995422bb417c8a908b0733a4110453f894a1c343698b4a8a5711dc9158a668a3730945a68b3c873701c41ae42c5870e4f3416f890e8373423c1534167816204dc2e58167058a007c0dc839b0e661e1c28d8b2f1116287a28dc51b2cd631ac56e451ba20e1f4440180e114650e6e5c38aa116062bac3e787c30fd25af44d69579264628bc31488d68373059c162801f0736441c3e787c30a362bb46128b4f03725af453c85a713e1146eb2d870307b22a421cdcb8710922a82162c01f0266454459982f127b609641d0839b03e6059c1bd8765058a59ac90d87530a2203d4334851b1d6a56948e280ed24f60d740d58095044a42744778c7b1f3601b45bc968718c5146e099811905be48945398095044a352c84e88ef0a5610f4036895d2d0e2de2162c3271665059e162813301aa2e9c00f816716a5035609993230c7e4544599825907420e6c1bd853f143619ac904858301aa275435691bf0bc6460c15282230d4a1bdc0d58491148a42b2162c2c5112a146c00f88e68a371cdc50983050132007c1938e510266322c07842c5858a038462e8ba70a362e8a162c01f11ce0b14509cb87154227ce23784a8858b0e5400f81250fa61f443f987a7100627cc5488237058927ce1d1951d0dfa3f3c3c086530cce14ecb0993532bfe3094368920e91cf313c5d38b530762049413482f725f522560708c5d14622e9a2e5cba5072a038400f8b5104d20bdc2e58b45220e11fc3e886fd1006482444a45cb974a007c5a882f701c20e54b2d968718962ffc50983a104b22cec75b89f3016e03041bc8c21078615dc25284d50246410c2e580750da61d4c9158d3711cd284e5d280e1072a007c5a8826905ee441c3e88803112b313415e485596a6328c5a7479d8f9e1f4440182bd25521e72343c68710aa22546e749e181c2038c5c249d98b3a44220fec22103fa08924d0c1792421267e2b4886710c229e24c2c30d1309262e1b68371144106ee0dd8e22930b0c645a7416b874a05aa445cb5311162a421a3c1b1068d260e0d888c900f6270a4c0c48d0c1610dc3ae90552c2925fe69080f91a452506305848d0bd617a44a093188cf7186c9e4867a92ef25dcb89497d985e14a4609497b9c4e382407c8e0e92f343fc7654977a58200e4b4549739dc23e5c07c8ebc92e329845098c5692df017c614935914a103de07b8efc92db373c6da80fb1ae121de3bf909f15fe21da4b3d1df12c24b8a4a5c3832c8924ae5618b050d862eaa492c3c11ab900f699b803c919301f403f8076918f46e40f748bd9316130c4db480990122ada45dc0f122ca1cea40bc8170135226e6a68d3f030a34f244ac8550822378242ac6870836103c6e8482b86b2017a40bd19d23f6200600092aa8feb4e9c428430986122f9c5f9441f926e107a3cccee51f5d1cfe93982b30b8e2682394c31306320c045b6466f9f463edc2278e308cbf0c4c1808b628b5f1d64831875e8b4b172cb7445858cae2bda1acc6570cb62b62184cbe70cb62aea12fc1df1249069e1ac858480bf2f8c0d3830918a20914629805f17920c8412f8c4101c6006462a839d025e276440b9177186e02dc37384c509b21d7c07884330e750c2612f8c41003252bc62a425f803231541848b89072e097c6298be3034e017c5e480e11946314409789d9119245dc61b80b7093d0c265f1805f1792097c62981a70032315406f85a484bf2f8c02f8bc9034e006462a85712aae2194628812f186e0e744ec8529017a2ba45c488c714be051614b8144834f2f8c02f8bc9061203740718c4101c22e242d78c53098215c42bd859308ce069c1e0803f0952097c5698297268d069e5f1805f179216bc62987f1061203740718c4101c22e242608c510622069c685825e834f1fc402f8bc917c60c2406e80e3188216bc629812f13b202ec0708b89098231441888c3700ca069a260c57126a615ec18f871b2ce21374b5d84c1234116be5f1830900be2f2406e80e3188215ec0708b890eda16bc628831f0e361d74ba0893b0a0e4e143ac85bf0aa258f22d7c05f17922f8c3f8812f2bde2762184c7f10032315402f8bc917c604bc4ec839d12b602ec1b58ae50f9e1f4462987c30ff61ef42b887b726a655bc08886bb186e01ec153966b0dae297c5c48c5111e20c44b2b87f5180231041fb872923bd080618887f480332f8c02f8bc9025e2764a0f86fd0f06314c10087f12a7e1f04400951d1712442c98f8c4118a2038c00c420180be2f241ba8be3025e27643c18c53074615f487a830915a6080452f884f04aa2e2444d846501c22d044628d3a86132f8c02f8bc9283e0e8c0f9830918a20c84b63931f056a31045c4953d133d0c2611b8be300be2f24a0f86fd0afa43d4329830920962e22184c399221631049f880c981c6147c5e2405f80be31044d4960080bf46c44ec8be300be31540648ad326ea0ea46289721062e314c0d0d44b2e3103265f1805f18aa442c1378b8880bf017c2528be30af646c44ec80c918a251c49bf87f118a60c24a5c97188193017c2528be30af6) (ReplayFast.packedGroup 6 0x1b44229877b24a24d8c3ae88a1025e5b94b658774914309140988033281255b2433c06310c7214cb1586df0da225049074853a64636b23e4c5ff0d16486c6d64775898202340318d208e931a34991876d0e9236b40b347498d1a4c8c34a8725ace204c2260c983278d12ce991969123e204e2229c6dd2e710ed61d28d13026226e499182c524361a340b995cd044900461da8895071e004433e89171862042c073905104790ed6129867d06260e3c1d583b5101a40cc9f8815b026e0f6e2498d12877f062c1c783172d72114c562418b877e0f6c6138c03071e00446168b052e2e039c1c392b5185e54c456383ab03162c64529418b874a0e1c084879b034a0a0c0c5861300c605cc4b143db98062c141ed8c2f0afa5ab41d38ac708921114237845887b72c141ed8c2d25f21f9452943bf960a02a41df8ac71f8e094c1238c2714a65ab497c8c2f2dae30b21dfcd1701510d0e50392f915910a1e55e8365293908f6a708c0482bf0f242be936f263e02a41d585732436367c118815f04de2b22118c71323a21fdc34881fb86461d720afc57d26de01b498f836701520bf41d5918f0e21042e2b984931b3d039e07389cf139207ec4e8857d0f0626d4085823d13964be403b936f04622632085c9c9021627340fd89d1263e02a407389cf0f0626d4122899b02be3dac4c69375138d08f607389cf13921e0c4da810b139a092411e89750a7226320fdd1af136a039c0858be5138a0e740fd80a9050e042c4e686fd0e3634cc4e3428781ce273c4e4935f02162734b388be529ba0c7c1228065138a1d740318cd719962a720fdc9c901ce273c08589cd048a2f94b65899b05ee454a0bdc0dd01c21304054410b8e6e042c4e586132655042e08581311392039c4e792f900ee02344c18063063234a41e08d2a8217039c4e789c904a2272c97c824300ed039e14389b5139212cc4e3810b015255644e8941f0dfa43e42f483a301ce03c423f8ce113360dd472f817b0e4a086404c417b99863cda085c4b3138e1e6c14389b513920e7c3a489cd263e0c7c4e8839d1e961f3c3e987d5207e1fcc45b87890dfa05ecb37810b04e2266c1b687590d761dd42b489c2821708b417382e902ca0154077810b06ba425c0cc81fb131905ee14389b513921d244e6831f0966271c071931f13a20e747a587d5116e1e2437e817b0ca60e7c1a1835f068a0efc1bb82e705d201dc02a885301de263400a93c08e9312cc06489c682b30c1436081590e9112ce25989d10f9240c44e547c9850e26d44e184b313a21f24403c80b00ed1f264e1825b007e1f24424898c8f93096c1bb879b07420694785835d21720b64a7e850889670a1c4da89c921f2194c3e489cb138618bc24185692d8e1db43b0849319f63fe445f8c83096627123e4c9c92d5a26344e189bf06c10a1e14383db13a21f241c5910b01511f263e4898d07b6274414389c909d3442c27447c987b627444e4876d20a25ab43e489ca87b70934b6d42878eda41441ed89d10722576414343db87b6271c4038e491399201e4e496ad131a15b698f84e984de02a21edcea713950ad61c783670cfa41c481c40a981522d845bc82b516fe1e0c5c083db134e0e742748a2906de53845b944e981522d845bc82b516fe0f6c4d392f916f62dcc14b867f15310f6e0548b61025e2de215ac0a916c22de415a812f134d0d8622292d4856b0d8454c82b510be2dca15ac0a916c20d8454c83db16fa2e04031823716f2507cb6382b522ca0e646b59177078202dc45d43db86e602a45b08b73249a1f043e590331156562c5bd910315320e8412c803f20d2219ca668afd145218a40d2873886c302a45b0836117022de487c865307b628a41bb96ad04aa2dec23c907d0f623f621edc56d16f250941ed87cb153222acb56886316f50d862b680a916c20e740958ecf0f9e2a643e19587270228a2054c38f06c22dfc0548b7d0756228481b971881530e3c1b08b7f01520d9ca25901313760ecc5148a9904a6201c5bd436186c228a45bc87e516c21e0c5c089510f9e04bc3e18b73275a269a1b0cb7909d22df497c8f7516e62dec1b088f909862a621b0c4e916fa02a65c08361015113a61d588a116f213a451492f92cca2dea274c2470756228427d436188ce2de41c8876316e6124c22284e916fe04ac1b38569101643ec3e787d325a20d84a70879b0ff228a454c87a70dfa2ddc4d3849b04ae00fc22f857b0ae6155c1f7919889d32de497c8b7318fe28a21b0c46707221d8c5b98569088a13a409540a986262de41c8836115fa09145bf836701510d865bc839106c228147b48f1d1c662ddc40786fd1a2640fcba08b7f262a2dd2473cb6119462ef223dc3e908f60f9a17cc05b00c6013421b41498e6e09f447782f91542239c1d1936108fe052457048ef91ce442c57080c981924eca473caf111ce21842b48ad091cf576444f48d7a5ce33a244ac67d01611eb61ba87ac9117241c262473380a647aa384c70918d2222c39986c9025e27ec1b5956f0f8240cc8818af52d5a254464f4733911631a4399812f13c9222e4a1838f29221c22399cc750e1215b491d87c120661ccc4a88c768e6731a43848c750ada48ec3e090332d5a440c56f47098e122d6c5d689428e131c245ad8c690e6631a45ad8709167e222c54a91030f9e04bc3e194051345)) (q (ReplayFast.packedGroup 6 0x52a1b3c377109e0c6c154921515920334a5980e6861f120c593862f0d1105ee0c581b904c2050414980c90af61294a0887c1061a227ca57856f0962440ca9887cf185225bc0bd856910c21fc41bb80e706360aa40669214861b219409780e70ad648ec50b829725f22a2c33f87f081930504a57811701924be414b8c172a622b02149c293028109860a082610527328c0544261828206e40c58261113e2034149830d2c1628dca988bbb25f259445df430da5a21bf4380815b0af628344868b0b146e04c45b38d8e852705040dc8261101a0a4c18a8aaa852705040dc818b04c220343cd8293062a2c2c51b8ca520a50a4e0dc818b02820984406960b146e06e40a082610f825af407381090f3606941c1830f05065452130c39d206640ac4ad87892cfa037437e974102b506e60c581411162318c0dc8bab0ad2343a0dcc5750fdd06c61bd8c6304fa06c49948243029a0c3c7cf8f15238a464c77d418b92a21f4c3d994128283062c582814b028230bc1ce81b9185a0dcca708c02837309840dc80e684c304bc58241b9828230bc582839d0ae206e4613892f14a6300c1b794e083732c1409780e7037230b4601867f158e0a5c0408a52837305046178b052a622b1c0dc9587029506e65828a532846052a0a0c1b901ce300c0a08b0483732c14097818b83162ef20a0c18b177a43e43c18653028230b20bdcc17181a11c4614412997664fac5db411581ce0914b65806502522ed458f8bfb0f6e1e0c1b5856b0d76304c08a81b9073a1f040549689206659c40bd82550ee904a60738009025209841498bbb17660abe2618aaa852754643e288450f8240cc2b380090f6e1e0c35d81b92cba02a4b38822d02f630ac5659089180d05ee575895b02f62b02130c24500121fc458e867f151504a6122812916160a5c3ba412981ce54643e090330eea0a5c29c89511781044658e951917f504061228111073a04045db8b0b01c60c340948eb70a2a02ec5da937f01cd04060318245001259ac120810100da305c590806504a20c344928d5a82034fc407187d10f7a3adc080830d0a2a2c7a120c12f2d9504461d58a9302b5032652694af14a501e65918c1d01920444073807926fe30c41208b2926fa02a4097839528522f0481982fd101a52a2120cc1d048243f45e0414b825e039a03ccc1d182609045e0814b00f22ca20a5cc1d019204440738c13029630c41208bc106ce1594999849d0a2a0dfc1308271063a58043e78843207e1fe414980b7055e1aec3bc84bf0896301a149c51506263c7a130c14b186202a4124c3670525090608880e7025e2c8a0a5cb23048a2ca403c83b48223032460e8b23029630c4004824518562ca405d836b0222304c28a956f2d621f1c3e286bb0fd61ff43db930723e22f0452b862904810446591824516520dac05d966b261a3e2c5e08a570c52092403d811108b609820a5c0c9183a0dcc27e8bc102962ca41ba832101c6018c29e82710bea304c37385af0ebe036443545f58a2a02f4acb956e8b5f1b9c2d7453d815203c41808d6c829754fc0a587c089fb30741b983131ed1114eb3687b6819330740648c2e87f7052c3dc43b5825e2f021c0cc2b0023004460342bb8a7a5a9a0c6c57b26a100f6464899c803b34d42738d2280131db4004816708a6063427e801d07825a4a00ec76d0cfa00240b38571031a13f43db935f0da2483c1c092f9011a1d3c3a986392dca59ac1bd824508a61d944378063007a0ed42bd88cb077249ec15d83c1003a5a5215dc5f505760fec076401d87761ae40ba801c876b018c07883b5057642747cd42bb80ca190c15d8d631aca10646af42bb811a17f46cc8de51a5e35d415d89128bfb03e46bb8d6f0bfa35ea321c08d00ca5b2c260897f1c1513f60988381831a1db40048167048a04bc191418d8eda00240b392f9048a0e0427e9323243626e434b875d0be2063227ec131070213f43b6800902ce123497c824526be1edc437863f0c721a5c36880630b561d7438b88b51f360ed227ec6df1f161a5c3af43b580ca023407891652d96130470243818eda00240b38d13048a368c07883b513025ccc03184fd025e01941c044fd80121db40b38da31a260ed44c092f9048a04c4019921b0bfe1d742f8885a876b1db400481671a2615c42c980f10a8a0ed41c08d09007247c4ace92992a110ed62198ba100c61d7c36f888c8703567c39d846f13c10b16186830115f5002634c87490c7e18e491386430702114c3b28725021204bc1c3915124361b442ff82c500123ad4ad2875d2252051c3bd83b51dd203bc27e477b8e4a1d241c386990702190c2b882c5220a04bca04825d1b61051e0b9921f059900263a487250c7e18e490d85ff244e1d7434c800907021d2431f86390e4a486c9128643058a45443688387025e042491384530eca02540a38173076a3ba489f84fc828f0e043a486430e4a18e434c921b0bfe0b1400492250ae20e1c8828033025e04243b2814728120974166956c8e4b1d2431f86390e4a489c9e5875c8e4b1d2431c8643198e1c9234cc749026e0c7c31f8639244e59c434c875c8e931d242b895608e934d4c99181308d1f37ec6f984e51bfd114e22995610eda114c0b3868f2ce204da2fdc5fb28a5114e429868f0c7e1f243a485711a264be412288632e6643c443386872c56) (q (ReplayFast.packedGroup 6 0x1e2038c01102de1f143de8141038606c43c1807900e21f0481590331e964c4c60b41c38f9622ac00c906901cd06c600c80e71836147c0718c8e8337441c0544011833605bc03881b1063e1c6c3ae87590b7e0e7c13e8ce70e361d743ac85bf0e42004408ac49319f5004600c8011022a1be20d8c27d0362442c3e081c3003201940b782410282071c3288978838f15ec9af87b70b8a1bdc3579410838705bc13e82410f8a1ef44be96fa83630504252910b02de15ec3e094110032039c1b587cb11561f143fe87c1206605bc83480bb062204ac618833508a501c600c80e70f9622ac0b7819b00e2070c0e3857b094a06c418f871b12421d720e3c0710eda045c0cd816f0f8240cc0e38141263e3d2c03c41c78032039cae18070838709f400c806502de09040cd81c301b21dd20e1c01901ce01c43e588ab036341a40a04071833605bc13e87c50f7a1f048198071048206c460881c31836442c618895b01ba052c0a085292df5052e2bd831f0e36141c9c2893b0aa2052a0e1c01901ce01c43e2819b036230442b388450f8240cc0b7867302824c7c7a58c30836309f400c806502de090497c877480e3066c1cf816f0032039c1b587c50ffa1f04819856f03621d949af87830f6e0dec97c80090c721aec0a0831101760a3c1488267038615ec68984a50d3600fc1ae855700e2058a0e1c14d047106c600c80e706d61f04819816f036230c4b569103159106c600c80e7073a08f20cdcf7b015105ee03e960282df0064099415f9946057a094c4bd1d2500660b7801102f62ecc00c8aab08de11140948bc10afa397422c844882531114008846f1ef22aaa00cc17b02de004400c8bbb2d5a2f043b18bb3021211bc222819b146e4be45df856912a21f3c3e987d10fae40fc3fc87a70f7a126cb09845f0ca60fbc0d881c30af6045c09484eb09c22ed496588f31615070e0b7801900222eec5d992f9177e15a412b8383034a1834b568bc10ec615cc0e18129176a4b2c26a84d31616046435d88e120e5070e12b85030a0a1e7c38d887f12d2255a0d8c011177e2f040a088610f36239c8298b0a833700440bd816f00322eecb568bc1176615cc03f89510f9e20bca3b8bbf00120e1c84f80c90c5230ec5da417b825e05be0088bb902de293c1d0878b06f202c458a810918c6007c0cd8569036222c40d283b70c1a2c8c68781412cde52ec05482f104d24acc6049153093202dc97f817a8363318c00f8011177201fc31b81b12cde02a40e385bb0fcd06c631b807f0ad21db449593252d6a229a0cdc011177205bc3c580b1162a2eac00485790b4e0504458807f036105be0088bb901622c54631816f045a096c458814d00fe0da40cd81c303734edc3f3416f80222ee40588b1502de22c403f9359175600242bc81b1028105be0088bb918c60e641bc85a7175615a40b78141037202a412480e31812442c2908b2284930504ae381248373318c00880e11c6e4ac40928c0916461f442bf8e5d10062d620b7cc63073200445dc966f0152038409287d1100628ca00cc0191129057e11a80a8803300440978bb3055e00440978bb300322f049b4865325ba20f43eb91072766092200cc12f0022245c5d940118316057c008801882bf46bc00c867d021654ca0a9ccfb02b500660af8141075654cc00c80e7062e05bc0c5838f050e054c03c815b1c925804819880d28020d0cb0087d30fe654cc2be838f047609bc53a80a90662546c7f04153871e050418b816f031609841498acb180e08ec0a98c31056a295c1b1807f112e204c3f58c5f2645054e0a095330eda15a40dc81530f690a4e18b816f2a660f1c88584e901522b2407084a0850f057c0b783be84c30e3c0b7818b04c22b2c594823b28962b8a130c16f2a660f1c2748abd1592163454542498152442c0ad401982be050400c94d70f86203c18a4019849202a4087818b2a66301c00c857d074e11241308c0525f2368c260848484c305bc2da8abc84930d941c5815f02820bfc124823b075a203c3e194d702de0a1a124c15f02820bfc1c5816f2ae22af20afd1af049205bc130815f15890986124856d2a65057e0af9532849305bc0c58acb1182062ca9980790af6301c0b78acb0476164c2b980e729ae01f43e387b32aed06e60b7818b159630c4609838d13d505be3f2818b2a6605bc52b96ad14a206e452a971106be40ea0dcc76d04c105bea9982492d5a05bc08580e683430c5c0d0416faa6609241d485192d5a0eac0b7815b03720e3c1b2837d2c021f3c819880d1ede0ecc60c8c2882df4dd40a0830d28960e3c1b2879b076605bc149430daa665ab40dcd44b1ede06e43f8424983160924a4b8b288493062c0d2879b06fa46c40738109144a02a415a824918610ad60c5953325f20e02149c22d21a202a2130ca51056a29520dcd5331eda251c0a0931f0151068ea05948f1229062e4d4895082f72b0c0608c0a82971d64587875c8193052c13081b9031603242bd84a528221f04186414b84c206e40c5814102f621240d180c901d2052a0d1c39d14aa2b241bb812f2976039c17882b929c22544054832f25f905ee0bd82610372062c0d18a5514a253640a541a384c205041878ac5185209542b48d0f007e1e6c149905303450c3e13081b90ade062c0a08293019215ec25294110f8222141b3830f2d7a) (ReplayFast.packedGroup 6 0x8f211cc23904c905268618148869f095c29541a786b6069a1a3c693102d0bfe12b82fe868715ec4b343358ad2236a198d27507e5070e2ba81c284cb1a2c132428d86920a32122c245003d07d61c981f4861f0ea4292430d8696244217fc3a51a01002e0bc800a856b42f4b3f81b08567170431142afa07a1bd2155cb0102b50a4e2b79741094a5a2c2f784d5218a000c97b423182b61e0c08b411f9cea41d4727410b91260abc2b9937306820d2c9ba811f263e15fc1188293279a454499187050216246c3a586dd08fa14448bd84ad0cb908c6449857f055e15cc2c9931f2d8e08c2149c89326ea047c1498713056600440008755055616da159c8930afe0abc2b988f50b250abeb6381308557224c9b9834f26ea047c2bf8713129e15bc8ef84a5233a1fd2151c41500210a4e149801e82bf057c6db4299aaaa521a149c7130526249c000811f0bc21fdc9ba91b285275b1c9ba87f704c64dcc1a0834b26ea4c7c2bf829305660aac3a996d511650a4e9b9834106961fdc08f87130526449c400875c85270a8c3aa80010bc24382148c52700210a3e0ad9353022d0a1e386890884eb3fc47f38ef10a12139c0ad87b7022d09be0d2837707420d72133c63326a90766312855681e702ac076871b227d023e04796cf01e607640eecd0908790766055840500ae1d7418f80ec81e71d7c18f832104cd023e04786090c1633943a68001025e03cc38d82dd244e40f41cf80ab01a20dd475982ad291a0774a9081d901361554a1640f3825e03cc0788a3d0ade33ec2178a70811f023c18f83210ea6099e09780f380ca03cc2b78274811f04bc13382870122023ca90860b074204bc133828700ca09143268f370eb215ec93b80032542458413792c7111240a42a885430aaa21f2143ccfb0852477a137c6030c1205e4b148ff505ce242c032960f06aa3ba4310916684cf40f4133408f8c0652b43ac92772d9e023a133c0ab01e204bc3d580d084c3543c008424990222324504424186fe0a6409141938d96543412080fd032509066b0809d1a4108f61a38a648327552c6ed403d832600f211cc5e1234e0e1447886af0efd08d612395828403093410042298486093451c420184a208dc55a402f805e05620e6c8331325071e2c286590451070e36b943a8373376c6b080f91ae506c635584410021066e28f8c3282df1144a67415f9bb603ec6b94159a09216941f44149a14246ec110414587e200420a0c14915dd045659883ec822732ac852411197460bdc5a741019c6a02747de40e9887e1a1c00840e780ae47aa06fc66f1c5a113471740c988762c9400840bb9f360042054c3d7002101e6294815880e30dfc5014019a15a1f72008c011003204c2008c16f01521e0c03880c92cd6004497c811500f1004600c80e7002205bc054935f0c5202ec06f8071142e5af452440df86de01ec0dc88d2819305bc03880110032039c120952f022102ee0b780a900e202ec12080de817705bc054878300e20064073966b01be02ec59480c91639037e008816f0032039ca978ae7157a0a5c5244079828200640738079073a032458e8bfd01760802054c0110032039c054953f247615ac60240a980e200640738011015102f6071851f1d4a12f477e40a9964e52cc58e407180e200440b7801901ce037c3c180a9182602f4a978c0681530e740b785712aae0504008801901ce03a405e81130cf202a40b7801909824be40a240e982de004400c80e717f64eb452592f9052e3034a988abe81bf01c4008801901ce037ca0294b317f5037e60880110032039c05e80e880e301c44328eb301be301418d83750022006407393ad2a5e01f452a80b7039a1eb4262828d17a2076c0a083191981037e0388eb3063609c4008801901ce413444580b702821eb406f801102de0e7c08090f9236a330c3a341018ade006407380790af60174a128a57197a0762038c01901ce004403880b7209a2194074d52f180901c6054839502de03a40808865022e50a43ea88b700e201e49758140820303a40b7968b0dce15bc25284d52d1615ec0a596050bde0404971414b8ade129426a97410203458423d40e982de15bc2be941f21f201c4074968b094a1c7437794590a16026466693a681d3507c2b791730db61acc26b40718ade1b9c19084c52086018c45d401180e205bc3c180110f8240cc0748951165103a60b780710ae21e0c3e287bd0f8240ac3e1955710ca05040749407046a1c0c05440e9828200640738c1312fa02f4ad0407180e21f0481993b3022d01c603887c12066442c0cd40718362052c0808071028200443e090330f8605bc00c80e71e9603a40af8b208297052c61841b180221f1c41887c120662ca4883888f0152440c52b884f15950406080816f03621f1c3d987c12066440c55f96ad115230320d8c01901ce06c403892bb028106c603881410f8a1ef400c80e7182202f429495a0820301c40a080110f86006407381010296558c0af8b1e829701c40a080110f86057c59341018032039c8958c3080e305bc3e0903300e2137c0d840718f8240cc08b819b063e1c6c3ae87590b7e01c47598fd51ea2179ca5682590c2101c638d96c702de00443e090331652256c06e9741029500463e0903302de00440388101022e06c6a148f4b01524c7c03c410180e200440b787830202))))) (q (q (q (ReplayFast.packedGroup 6 0x464c080919f00b604c486b894b1f9a0c8c0a941a380ce5114114946902b611d40548003008e01340d183230652112c41f875105761dc423bc13125960fb222cc4eb1d250ce64ed884d09ce138c77741a380ce012c0268047288a08a4a34815b08ea02a4116833902a6068c100822523e6112e0718e52867308a40ad84750e520ce21f1d2a1044908a62bd90d70b25019e054822d1aa608a40338329089611a4100857b2bea21fc0d2832306fa0ca42bd818d0ea2164c0d8954f0ae60f8c8978b168897182c467887f19f60634b6981b106660f8c3cb42299aa602a4116815b00ce0ca4225887f08b2027423b8229113a33ac6974229813a007428a822908a511de50e8751237603a222cc22d0152354c03389b1064621fc6cb82a10371112e30596930e6603a2033cd5300ce21fc0af43398e5e0ce474341018e520ca40ad872f067204021d9c8c506bd0ce612683388453119c6a9806704520c8c19483b3019a033c89743b38ade0aec9fd40679aa60ecc033918501fd101e08c80fe876708b4233950d1aa6027405489b1030e349a0d1c60b2d2656743ae84772da610ba0a9c0a9045a50240a18468815308b403180a90346354c0a983b32a1a36dc93a8db3075a0d9c6dd92531b690ece1d983bf080d0ece1d98329064609140a980a9049a2f0c5e689b706e6112a203c0630346377a1d9c24d00c6068c6a983b30646054c1bf9729080e370c43f83bf1ade03845b1440780c6068c6a9815314de0f5c43f80e11ae5054e0a983b38a0208a600f832282a7018c0d18d53015208b40a983292a1a019c8c2832901fd054e03181a31aa602a40a983231b6e36e41d983bf06ca0e2c02f8dbb1b6a17fc871415380c6068c6a980a9045a1b9c0a9950d1b721b3c1d5947102b5054e0d1944f02a6018c20341a380c61404194849103460c8c11484fc880f0eac116950510b2427486f875105f108a6a2786e70ade08b424f84a528e229c44bb82b3053e4a64044846904521a8446484848347018c6f3824d09221404194829108a60eac0ad810b0646116420380a900c608b45ed824314760cc426a837d08ce00fc34b8acf0345140605495148603493c348822481530934128830116d6197c44c872909ee0bc40318a5b0a020f94054830108b102a614880a88a03296c373897709fb056c1d58de689ef0934162414380125ab4b49860b2b3a32ac467866523ba41540a192930d050d7e116848d08d208041268251137a2dac02f8395220e53843e7835f105e41cc314817a89d73a342728e5489d3372c1b58dd889ab37a40088dca815302a46e244c19b8200446e844bf8d8e06942c144a79a96351c1b58d44871b0e342538e9507163a42253c36507263a321c6ce931d1e0e3474f44a19bce37a41c98dd8893308dc1218a0e89132cf45a986c3168911ce35a872a880f0934203414195da05045484469849a09441218a4088b700d40644459849a2d92229c24d04a22f52228c2bb1a39102618b8a5d0722299427d8253046a5ab402f4391872240dc18a434b9dce0d2c7d584ef1f850d2e272879885f30eac44e42a9a0de54e213acb312101096e2048274845f0be40d841ed81e240f489f8f60830727fc3f68a8681a7096c06981ed011a060c2298451055223241178df519924a2c34f42a986960aa4229c25b01a607b4464808d04b2026468f445184b2471a1a5c1ed026508be4648695045d0aa62468062845f11bc6fe418384b2034c0f6825b011a23241e0822f1a5606440c18d311a4e461c68f422f9192471c6fc8191030638042e18df683db034c09789f30f15034e0f6825b025e297411680d303da440c9b88f0109521f4c3e8865308ba1fcc84a822f025e2d545c383a3221645543c9806d184a1bf4071851f09ed07b6069825b045a07b4154807726e23c04a2189de8553034c12c8099055212a41eb91030f9e1f0c03d825b07820d2c80e83191d110d2e0048a632a7e413450c88ff27890aa6adc80d283db42ac4eb40d384b21e2c425825904b628243c5822d00f6034c56c87832ab62b5a069c61904b60964504807b01a64d2456b40d384b2034c9ff93ad15ce2b3443293d681a7096c12c8a092d7a28044328a0a812f1d7c3ae842f0d4900c600f83df01b20c8412d8f37069653241a688d106ee04bc2268063012e0c0c67480310ade1b9c3af87590bfe25dc25382a8812f018c07f80970dce49dc01881e6812f018c07f92970ebe1a5cb548063006207b40f380ff02aa49dc069875f012e1a5cad94031806203fa226d6932b3a233c30d842f1fa5112e14887ba8893016c8e7887b124504a60948ef488831994334922b25261e8a21dd1e30836136a217c6ad0b15106e2f488728813102471490088833017c5798c9b13ea217c64c4417869a57b46744415844a54e43c791f2882716242244411870a23c4a0d440f80fa11bc05087af0f6240cc3e1840d8dda04aa205c56f0fb50a4e2bd829325c5102627284e31e09101e11b8aae87eb0d341a088d687bb101c1ee43f3880e14c21f8c40707e9004620c801087af11cc00843bf88d200421dac52f00210ece2448010875b105c00843ab8a3a00421c9c41300210e3620880108717103c0084381881a00421b5c40b00210d9e204801086cb106c00843638bf200421aac3550a010d6e4a88bb084830424120423dab62) (ReplayFast.packedGroup 6 0x482437e90f2871b2bbc04c82331cf504e61d380690066148c257866b01320fd41c681390c7e483c92d82790f0215142fd81ae82731a9c99180d302710e361fe838c87eb1a2cab040338066442c0b34033803e1db42bf810b18d2194409b83a301a643d49b7910b02821bcc3c086fd07ea026405486071cf63a6c35382330066190423f8a2e87eb026446a8ea2854321a41f641d98542076212fc1ef0b8a097a1d9d22705dd0b1618982c4829b29f40a68b52846b08d461f43b18492244c97a955c873713a46f34399975e2db47538ba886d7370c6e6836b1bb50e4e7f68cfd233905be0b78a3887131c0438a43818f2a0e040dc8dc324ba0dac6e6438187160a8c6e08d5f24ba03e46b7437d8c46133c1afc59906670a7400690c4862312942bd89770b320a7400690c50a0a140c39390b2861b36dc6d983ad1b750b9e20290a105cd0c1e2cc860909990bd61838fd705ea3f42183c30d05ea0c1a186cdd106d63782185c57b213a4afc68e43078982373a17ac39307023712176caa319622e343188a2a85430e6c2ab416f8812298206fc66f02de037a14ec59b02c50a2e18380770c660c2a120c4130f0108a66f38dcb0546377a0b6c71b2391030e18e86e72c8102fe1d5810481730bdc134814d05ea05b414580c3017e02e439840e581ca44cc2ae86530756086e0129466842b215458141f781a602c20e2c311022106263308e79107609820c0c1a5074a414c2c3416984aa0e840d2837721ee0bb404392a120e6079c14e92e482af0ddcb3741558682464206ac45d1d0902a60128490806711bc5974025891a04cc246801f0152034c01f8467006600941db81890ca61a340ab40258152034c012946e806702a4246801f02aa2614069802508ce00cc04c8e6d020612a40a0403388ce123401280a9003e05544c280d302d200cc3b680d51436071408b84bd01c620da06ac76d27e602941ce87b109122d544238a7c8067007c01980d50cd629ec5a8870b1cd500ce1bc94bb03e600fc09f876501ea00cc8a893230d2e17143668d41042a55b209fcc4914f604fc5a2416986f20c9ca63818082ab123400f80a901a600fc012846702aa1204a37816903ed08062dd882c83ef1bfc78d95730b9505a60c4868d02d106060c08a79184a04fc59e418182ce1db45ab8ca3170e202c5174101a486319a012c48d02660604080848d015208b400f81f7004a00cc9918697046e03d44364025845a07dc00f83792cde00945ab81f9803e054c1ce824314f6297409587cd133d00961168379073e531c7e782d50e1612644aa802483ef007c1bc966f08ce06242d38099028207e4a638fcf05aa07da0fcc3990a3631e409587cf207e07e443085350ad23de45aa41f9965e3e245a94187874a0e0c0d2877c8303123400f81670202119c054818703022e1c22282371542062494e8a2e830302a4246801f02ce04040c08b2f220e1f3c4179477143e062411b8a908347038488383950f3906062468167030e0bdc134836d01c2441c1ca87cf0fa21fec401962703020af20c3c0a9091a007c0c3848d020208dc1218aa1031228ba0c3c0a9030e123400f8b2f02ce441c3e7882f28ee287c3e887bd0fa61e9c22285690ec21fe423380e102421db408081a3022e4d2c5a9964f03122a420d1c4e103f1061e054848d02ce1db40808187022e0bdc13492b308fe1ba437e816504863f3c53e8f5b076106261d082fa830f123417b81670d861aec0aa876d030e182c3078754830f1aec246801f0e1203841ca846b016e3ada0aac48d02650406246868d0d2202a4080866b2ac212644688155003e0c9c97a810b013231740788e59031239320aac499045a3acc06c823702810406329848d08ce055411b8ad102022bc20aac0a90d1a194c246846702a905a66ce83791b4e0694042826f03d20584186859d208105560aa81579b3a01d445c80a116aa58643d74155848629740808a7c82a7090c50f4101888a359a054c48d026d01ae1d281a52abd019e2bd967480a3502c607400180a201d400080a900ce04dc246820108d20694233822d00d6040469c80a11a961ebc07c90331a7604941c495ae82034624028406baa7202841d487af20660d6a028c0010152019c09b848d040211a40d2822d00a20c8c27b835f1a860e0cb46953900560fd2028c0a900ce04dc246820108d20694116837d2482079c58b815502d20d7c2b98ebb2d1a363c8a882a1018a114c39f84650c3a191c11280732a6e01546a18d4b01f608a46bc40018152019c09b848d040211a40d2822d02a60c8c1be800103ce0a847e681008003019c0548137045a12342348201034a054c191832924aa458c2c8858f00ea0df401f90ef22520144029800100d62d240f4821f02ae061c0ad8d1d0a121534199418780ce119c7dd93b280d709141be861d198a01ac85d9085288e0d44a6a89290aae1b543739696800306941d488f900022d242e38a4482a704040a980a900ce04dc246820108d20694116934f10f6101c0548067026e12341008469034a08b49a7887b21de568c2b9837d1d76079c6c792730482114c10d81a3030e35e407d8de2830f08a40c38d98845303ec25c8d6e834731c46dc41538152019c09b848d040211a40d2822d254221ec0808383080e4ba2080c06701520ecc09b4067826e11d411480670346)) (q (ReplayFast.packedGroup 6 0x35f207ac0251ba90396058813718ba03c40818025003e034c08895db06ee051c731860b0d4a194c320862900da03d48c981190096391c68d802305e204b462793f10f9e40fc0728b53092a2c0a072c0b1026e059c069836d04fe0a243bc856916aa2b440728b8681eb01b4058813701a631740788103022218a40b38377003e105c1e182f1025a313c9f88eb70fa202dc3de8123020a15dc28a895d01ea5a1c5c94147a23e56fc0f34111804a182c3528d3b0e6610fa081c06d00c60eac6ba40f596a648f460a40eb9e320d5206dc1c502220c1458140bf817e02c204ac0a9016100660849323029604bc0fb83790af21dfc2e287650eda059c1cf83c30162007c08186cd06a618e40048019012a03ac9a086e2812b052c097801f01620de43b68167264607dc1cf83c3020604242bc877f0b8a1d9436681ab03e603d404a8d528033052c097801f01620de43b68167264607dc1cf83c3020604242bc877f0b8a1d9436681ab03e603d431c800901b600640da80951a9500660848379264615e43bf85c50eca1db40b3839f078602c436681ab0c721b5c00c84f92456022c0a383e281b7036c2bc87650212471475a81630b02185416f414b8af204bc3f7412581a604c2083d5ab12a103462568d1c819f0e14982909f11e21ab448440c3838e0792052c4d51bcd025e1c582a31b8100ce65b8cb506ca32e2005c70f063e0e7c1ba86e704e23acc26280c3019e1eac3af82ad0e3254ec679923f0016489ca908555068e50b2018c0d30642296c2264023ada6025a008c0bf004a02a40098467004600c445c80a10f5e40cc88380d1007a0234019837b26be018c34b8d1f1a6234bc950801102b234b201ec2b92a4100ce06980a90026009405f8467006222e405087af2066441c0688eb30f621f0c046848500c61c2c6928a352692060c5af4031804602fc01280a901a6004c2338075006608f446489510fa21ef401880a512260e3c80e83df007a0bdc23f968722a61bf408b80b70296122a052c9510f9e1f0c1ce88c91d6600f478680772a7e298a018c0bf00ea00cc46480250152034c59981f505e20ed41c78105020e244c06e80e3016e3acc42e82930915008e05f80250152026401192f9011a018c6a58d1f076a07d2011c0bf0026119c01188b901421ebc3d890330f8600c49a4910315f100c688189988047034c01181511d66026405f80250026119c018815700c6352c6a083b5014a01f44ca8f8913f9029611b8ad4806308f44648249007a25445f482330f9e01dc3758a62804702fc01280a90026119c1ca80e1024a1f3c3e987d10f861ecc3de80a501420e3c0fa8189047a075c018825913fe26644d287610045096603e8c5b2a7e2cda0fad2f9001240720c4c02501520e5407081250f9e1f0c23387d30f66029405087d10f7a0e3c3eb81f5081e1e9c12c8ad518ae062433083d9280a310c23186fd18720fbc8ef4259881e02fc11b824915ae00c4a9f8a8c83eb02fc0fa8237131d07d605480e1017e009423388c926223e2497c83ef028a265c4ca899118c200c42bd849b130e183c281402386da008a0a8c0bf004a02a4009846701a222e448992f912a21f4c3d3898912a21f4c3d387cf0f86103c54d8b8d0cc20f64a02846304c21bf45c183ef23be2e12068c9b3081e2e3a05fc12f015100ce1bb94bb2b321a340b4402384d20bdc0fa401381a25ab400981670eda0094099813704b20de450d94c718ba045c17883fb017d004e06896ad004a00cc01184f1022e4c843358133026e0de4a5d8fcf05ae018c00980e31ae9034606880a90132009418880250152034409785730afa119c085910b078e0bf41c6910317d21f4c3e8822d04661ecc3de80a100ea0d841c78b6302a2289a1c7c0e1071d0d8608580a901a204bc2be84671796290c0a8c36102a254921c7c3b5209d0e3655b8a97076a3a0a17ec38f28664fcc3e987d1206608ec12387b30f7a20340508075071a0bf407081051d6e0ed405b91e914210e36552973f154d0c46b93806d0756051474740d181a204c20a8c57d06820d346748b170c761a34a2c879081a302a406890f90cc600940a8810b221632041c6806301a643e419388d106210e3601290f90d22199c069806306220cc466d80bb2b024312188c3b10909054605480d3007e034487c8663283e15f43b38311000a001c0b1933f02a10c46054823101c600941d5972701a243e434883e705ea446477e40d1815243e433180d3004a00fc1c6856f283e43e42be8767094a3204465846d0876058c18880050dde03421c6c0a921f2194c0128231123a098214dc499013204dc0fb8e7c8273069447d822080175324005412d81a60094305831f28fa317407880991cbd00ce00f81390eda0e340198c690ca2018c6f14033871a00cc0968137045a12040318c5d01e235d2096c01f2a660e3409c803305364c8404c8e7501a604b214dc38d05362c4c5e98f4116d10a6e1c681390eda00cc08b80d305360ff40a28f84871b00cc14883ab1845078e85080e8825b2f4c5ee8b131566038c2b286c92cba078c0964139827255ac0b39533027230845f580d3178e04cc06c8c690ca204246258529076e0264751413982ce54cc09c800917d6034c24041398152059ca9980330272308408b8a7b17d6312c24e80d3178e144c4568651071a) (q (ReplayFast.packedGroup 6 0x8412b834f004a05241d582f48043006498f80070ae6252c1c1968d074a0084910401d887a02ea003c109034a0e941c187a1016e007400380030196021401b802b007202fc0f381ef0d0603cc097804307a604cc091c7550e32048a099c0190ae604243a885bd05de0d5c09981370b1e065209bc4390fc504ce1e68ffb2721010e1d2871b00861d52097c019207a0b5c164835d0a9e019c3aa81078b7a0f3a079c0390056000c08380f30eb1010e0d28042820f0e940d282eb09ba1c6400181230087099448f401d874a0e0c084801d020e02dc00e8109034a0e941c187a10162031c0208043025a02fc0f78265017208ac0ad887b250e56ec4b68de709ca35f2096c0b12311010e05b801d008202c43af84d1099608bc8c48019021206941d283830f4215cc05f81ef0b1e46e2020d07724ee1d7a010c1a503b605848408222803b00640d28383074a0424096835d059202dc0c0914300861e8415b80b10ae607cc8c482ff004200742a2858f09a61d4c117402199a641dc3aa401d803257d4ba0815b09620e0c2b9810903de46e426587550fc610d4214823912160104440825b0c02185c09985b9027604f43ef889d103a18b400e86a900420f746e4412d8032010c05b83a501620e0c0d285730212153c1ab8595025a134c8c482ff04be0392096c76b06ae478416f913b07660bbc2cc801b0e36048e86384030175010e0588383034a48cc021812d07d9010e05b9233074a02c41c181a500861dac0919227025b171c096412382120e0c3d0876b024634243aa412392160aca021c019099202dc9198d09021206941d283830f420adc058857303e60d748a182c92e82056c091812f2486171c8ea91b90c8e08ac30b88e523760104440825b0b1e04ec2dc833900861802099c5db0bba177c7f74043913a010c2ed85df1ba5010e09e87df0fc218b441386a91af6010c6eb412f834a0e0c91980b1025b46240f741239a120e0c2cc83e9263218748c4941a816f04240d283a507061e8405880b7010a00dc01580bf03de0cac30e91ff1b0504462f4822a820f060489d835705c903960d292e720e5036e30984a0816f02c41958109034a0e941c187a1231202fc05b82e506ae060405c86fb0656590c0ad40d989260c3205fcadb24561904acc40b7874a02dc309879b003244ec05596cf016246240d28109017244fc2f69287001a03a405d822b07a2163c26740b7a27602acb6780b123120e940d280b9250e02dc11540b980320e0c2b981090af614b448288c6816f00641c181a50bda24cc0f7861d23aa02dc1c990ba816f0b7409a8f18816304bc00c40a98752237a04ad20d079501a6001913c803f1bbc2174019826e04cc05f8137016e025400f80b101a6006453c88d90151006600c809500d229f409b801f0162034c0a680a98486201200cc0a9026e025400f80b101a625443e7902f207e194c00c8a1f0d86039488b4019815240bc32989510f9e40fc1ce801f1016006405c8107036e07041408b2e8173025400f8153037a1dca00cc0b7003202540fc801f012a02c409b80d30e163c6a054c0690032025453d8243027d01a609980a9026e02c406c866b1f9e1c7c67180690ece034c1bc94c7228602fc4619294815302e4627812b0f9e20bc0b380b7012a02a453c9477184902a60588167026e02dc05c801f042a313c09587cf207e036c05480d30d8640bc88b865301cb18a435140db8172313c0b3876d0ec202dc04a801f037e2e9c2448a7d16a6441c1b487cf0fa61fec0e587b32c4e06cc0db809e817304cc09b80b101a602dc00f8379064e531a05bc0b7016204dc04a80d3017212041218a2e817302dc0588137012a007c0698481160630d440240b7816e0adc0b3801f072a04ac3e7882f28ee2cbc1ca812b0fa2200c05882b702ce02dc1b887610f9e28fc3fd81370266034c06c83a106f20f0c17880e104d211fc0e582bd033e06742ee80b8816f02c415b81670ec204dc06c83a1012a007c0698a1f072a0db4134812b0f9e1f440e588030332038417b847f03460c3c15e8eb70dfa29f40b280b7018229b41108a69088221fc29f40d9812a0a6a00cc137003204ca04ac095016204dc06980db01b204cc00f93db01ca00640a082371cf903961cf8377030e069411386690f4224d204ac13701b604cc1cf93db06ee007c05880d301324a8404a8187034a23ac33487a110f644a4921922b00a657a40f485cf0191036e0b38137003e039419380db0eda548400f80b1026e034c0a08099046e39b2072c133016204dc06980e50216044431d864125ae048c012860b0eba1a943aa83b9025a16ac80f8b9d283904b62d087690d6224f2091c0e50162044496b8137003e034c0918755016204dc069801f01ca044409180630c82059c3b6812d0d0605dc04a83e9036104b609b80b101a6007c07281110246018c3698331015206c2091c06325ae0ddc2ff8517090e490c09183c3069a04b40f39077032504b608c80991a9634e407e8d42824712ac0318753024606bc1a989190c1a046404c84d90702352a088c0e5026e02c41bb801f01a604b408885ff0c0a1d443a98b4706a606a44664123a4be5794af187a50245044609b80b101a60442096c13706ee007c05880d307860c0c67495e5022302a435340e5826e02c40698c5d01e2039407a810380c6) (ReplayFast.packedGroup 6 0x2162bd8018810715bc00c40738afa006202cc593003101562c880188097163c00c40418ae6006201bc5710031008667d8018802f362c00c4007803215cc08481a5070602c4003804b220a005cb46888300420e943d0817304ee26841ae854f1e2202d41718d0d2bba1bea010c323080d005e0588017065600dc025913f02b61becb214017803215cc1c1804b220a00dc00380b1002e0c8c1c181a502120b340b9918902f216540d2838305fe07bc8b585c70b8a048a00bc019006e012c89f85730706441400380b1034a042402a82c5074a1e840b9801705b6075444180ad0416008402081ee8043006468887570b5601cc06586830eb1005e1ab859502f20ba400d80170706171c01081ee80ab00dc025913f070602c40ad8007034a0424850834b0be205f416d8d031a0e139466f404b810602c40038171058a0c8c0ba804b00aa0164007803702b60e0c08480bb00420d2c056873525121da484b4083800e012c0588171064603fa01bc019000e02c41c18573006e5a344a591d3010605c41918020810700644418b67095a0c2a01bc019000e00dc001805900aa14b468e40378032020c00380b1070606942b98109220a220c0568257041202ac01b80d705e602e201bc01902120e0c0588007010615cc8828883015a08242bd808501560694065803703de02dc84b96370a9e1da418585070a061a0c16981070eb502de0d281ef010a095c1ab893f04f20b64166817323421044341875b199610a4021815e81570cac05582d900c102b61c181a501ca032c59540ab865606941ae86fb1a190216171917f00c1020e003800f288a12b4055808302fa021416a8060810b00642bd8506810700642bd85f10be61432010d18901fd005e850801c800f001c0588017064a24e40108dbe802f008405680ff0032001c0429161227602dc2bd80ad0042005c0588383034a15cc2c99189010602e2042c0ad004201866f380611b7d020e00c8257091a02fc43f92a101fe021404140bf8032123412b81a50d8e08940f493c30b9902de00380f1016202b401088dd016d02ee00c8cfd2512254a05bc2c51ad902b600380b10645029e6f395511af902565229128810b00642c79189097e074443f972b0a5a141a029c0e31dbd008600c800701620e0c2b995230042441402382c50646056c0718e50805301348f540218032001ca9185730af60084015852d0a0a19542c94021800e548c0588323058a3b0c77580f91f89005e00380170042014c00c80292a46016c02689651a39014e00c802901620c9449c83832e22016c026806a8043006401080070162005c192893907065c44029806a810700642bd80d101fe4b8c06b406b82b603c4397834a80a7006497c857b00a6550c4b2850280a700642bd87650ae6042400e851123be5aac210800d208d008600c80070162005c19292f9004210949198d828043001c0588017064a00842cc85e501fe165c6c140218032008400380b1002e0c943b2857300a615ec1fc806b128a232c07680ce80d700642bd87650ae6042416384a503864e7c2ab85ab088e42b2029c01925f2429407f800305be0b1c0e1816123121042010c019000e02c400b832512724be40108053015a0362029c01900420c9449c92f90bca0362010c019070614440bb8158802f001c00b80191a2217bc2f280b103f5005e00c8d110b3e4dfc288857327ba4be400380b1002e00742f1890b00420f6c07840218a120be40ad4017803234442cf932326fe4be400380b10706069400b832300c6478430180952d1a1d740f08414802f00a49bf8047049d001e00c81a5074a001c00b937f1a2214440108029254208ac2f085eb0039008600c8017000e34449bf85112646080c1d28383034a0bcc471968d03c2088c861806b0bc2007200bc019000e080c1d28109034a58dc0588383002e0084b468883009e0ebc0f087d8804300641d28109034a001cb1b801705ba080c97c83830ae6008428784f30bca08ac94391df10ed008600b80070162080c08481a5074a0e0c3d0802102ee0b1c0b080192d9e4be48c484110032014c249930503ba0fdc2f64053803206c40748159283a17b2010c019070615cc0848876802f006400383a5070606942b98109002e252c0658876802f006400392f901620cac17586fb07061d9408481a5074a1e8400b8181058e058401084110bd22e5c115815b10f6125a010c12d002f006400380b106560bac0d283a5070615cc00b887b26c608aa00bc0190706101cb4640078032001c05880170df60cac1c1968d010615cc4a581090042014c4a4896a80a700641c180072d1a042405885731296020c00b832b0df600844a9815b2c86006416e9402804306941d287a10042014c8e78dbe80a70e9417580ff0e5621ec08840219d86252477580f901ed005e00c800707065a34041857312960e940d2931f002e15ec5b389490e36142450683f9009a04e4029828504ae08ac24992ad0361005e00c931f0706001cb468075034a0e940588017004257a411682570086029c3d787b10f6640fc40994272bb22fcc58d8b35179d00868a482650445005e00c80b102b60e0c2b980072d1a252c0d28021239e016c035804d03b6042400b8a77228621d444081850c01010e237847900bd0086010923324410086058815b070604240d283a50f42)))) (q (q (ReplayFast.packedGroup 6 0x58c16882cb244e02d408d9594801300940a4813100460084155870f060e182c080922b00120e0c0bb822f1a1202fc092841b2da608b403a8901013d049609883830c1600941178d09017e152c2a480230eba04940e782cf014e02640e841258c16026401281d501d2473c22540098012097433d80f4820300940a4813126fa151c3878021060e182c004821b0d3e02d4092800703ae067c08094791a12082c25e91370d8a02fa092c25d02ee06a411741018c16002401283a5000e075ca3c92950892078c11540b5804a182c34f821b0e32489ca3c81010c3e05fc12e83a50456474c0f1403b9c963a1407e8ea0806300c4011860b0012009401d8599016a567498c82f1063a1c6c16882cb022e04c486b945300b22cc42e38549045a1a7c49e8a230e2102d601d85990c16009486b81af0bf500ee011860b0012009486b80590076168438c93190eba0c7437c403b810a5222018c009004a04c402081af022e009402081af0046182c00480b5006200ea05acbd9179a2fe44a8849d0ec650aa01dc0b5179e2f0c01d8b0c816b15a405a8bdb1636127428a844501822ce205ac569016a254427687cf155e20bc0039477147502d624e841d12a100ee4a687bf108100c618e81c4804700ec05a8023014e00940d78041004201940188130804702d401281af008204940c7803b004a02d40be842700460214143834f035e0104046814b0dfa137c305873701ea086c0a1865324561d3c2d685c903be38e470c8e3d1c82009c25c81c787e6215c1ee418f8076009405a8023010a0a1c1a781af008202342a185410042049407a821b028648ac2e4818f1e363ce404e8df5038e086410f81da831f0094011803b016a06bc020814b010a0a1c1a781250436194c37e818f03bf08f4489839710521e320c7c02502fa0214143834f035e010404683f9233e063c4bd41dd804a01a20edd18b00c9071e7038e1701f238320bfc9ed10f603a208fd5b3023e109c347809d08b1047ead98427023d02d63058025004605fc3b8883f02ae071c01880b5195651e423b40b5838e182c012802302fe1dc441f81570012095c0eb91dd22ba05e439a947927aa02d41f6869f00b2135c10882070a96462a0ebc6690c4d071e3058025004605fc3b8883f0012075c12b81c72b3a4774451862683af182c012800901ea086c01f96d31956193c9158179000e1ad4137813082ff182c01293190eba067c0bf94792c0e482c94981c72da50746213844a838f034c191417f8c16002401285a10cd205fa0cfc60b001200940d8843728a600a42d0817f8d3e0d3c9e4403b81e2182c012803b080a29ac8e780e880770094305803b2a4606c201dc025263200848b09606804702643058025038e067c0e880e903aa05fc011803b1135075630580250ffe086a011c1c72632067c01180d324160c8a0e8c02502ae00242138017022e03c404c844a833f008c3058025036210dc02681d10bd6067c8c9919f0646044409841d18c16009421b81b1009a2d0c85280d300d1071e3058025038e06bc38b8b430397034c86b41c7a2e20094305819f0ee220fc011874f02ae435c09881c7143a51e41f693b109ad071e0ab832325962292011c60b004a56743ae81c7035e20fc8b887710046067c098825d03531a7c0cf81a903be342405f41c78c161d740128083111a01042f7812516850716ace875d0e3217ea0e1c72f0bd21cac35a82e4838302b409841bf8eee2fca0dec0e301c22e620dbcef9075a3bfa0dac5e122f106ce32b865b1331030e0618eaa835f021402c41a9a3fa098a0d1c06d13dd067e06986a482df01cc120416b81363c640b540df81be05ba0ccc351222206620a6c3ff010a067c0a98005000643148ed859907ca131c0a6414f829e17bc45a819f218a000c0a9419f86fa22420cec0e1135506661958937065102be25280ae832b00cc89e80e88327379c6ec838b1bbd063681e80a682e31e5425041598c5e2f3a0a2cab1155a11141df814508bd00be1eb802f0326056c034c08521ae0162019c03300d2432a019c15907fe1e6c2528085010600cc2ab835f07d2188c001817082b31e541f291a307ce166467780e8805f064c017815903190176042805c82b302140ac80e923460176041805c82b300843ca402f822e00dc1bd818d02b21e14017903d0371064e1d581451fc50636031809786d6025c1b58dc506ce373a0c4c613153e006c15841879d8603e47754171810605c40198005120505ee0bd882d106a40cc3e5840c81a312940b3401b8b7e006c3ac401981a20062005c00b003100c6018801883070c2c00c4181ad5600620bec451003105d6226801882e7347400c4171881600620b3d1e30031019e03380188287050c00c408f811e00620b2c293003100be017801882b3056400c416389b600620b0d3050031057e118801882af0aec00c415388f600620a8c343003105364bb80188297063400c4149abea00620a3c56100310506b908018827f0f2400c413d8a32006209cc297003104de139801882675c4400c412f88e20062096cd9f0031048eba0801882233f3400c4107ad5a0062079d31f00310396a0f801881b3477c00c40d7a5820062067d68b0031032e3db8018817f5a3400c40bba806006205cd35f003102de97c8018816b44d400c40ad8f060062055d0f90031) (q (ReplayFast.packedGroup 6 0x44a000c0090082042405a81dd0002003c035801500420cac1bf9105000a44a401a805b00a100161bf800d195601040388d8f000a0cec029802302f100d6004802106560dfc00a80b503ba00040358041001e4414006912900b6022c01a809680b700346558107273a0cec0bc82750047181c0644021816a003400a8cab001207740358001001e00840678023000e027c2ad84bd00b603ba04fc0b5000201ac0678023000e056c02080f7015d008e084837f24ae44fc0f6828d24f1008605a800d002a32ac00481dd00d6041c4ec91a908e605e4010837f21a25232010c009016a041c0ee800d002a32ac8d4915108e61cac4ec806b0002003c0ad8109000e1bec0ae80230d4600848a0821d042e1e8408e811f013d016e00694452b4a56ca010c041016a12f4077913f05c6055460f4015801207740358001001e02d4083800d014a005419586fb0042083406781c3207a016c6a140cf8bee107a00ac0b504ae01ac0008041020e00341bf9105002a033c07bc0ef01ab44fc60f40cf84e20dfc08480b5001a107c10680d5212d00561bf810913b2005496c80cf24fe022c791845a802b001400a85a2814b00240ee806b0002003c08480b5020e00348378205041612f4894841f014a276407b832b052a462c14f8d8f054a0a840cc80c881ef002405a8107001a450450e84728003042405a800d06820d341a883a505061ca4000820f04220082007c00f03ba0126057815a801f07740078049097a354a029c00d022900060ad83290e5203c4000805280d702d4083806a81ab1af468a40cf808201c205ac0fb01ee033c00480d5016a04dc2378a2d01fb093427d40fb81ee033c00480d5016a24b409b846f09f62f3a07bc099001a3a72067c099019d035605a90d7001a04b2067c00d00c60f5c6a440b58162003406980991aa654d435f40b381e202be0718026814b02fc088832b0abd02760708b70805b0274249806300590276031800d005901761da836300ba184c6f0404781e2568c05980168043011c7d480211f71011e06a8e7e8073009c07b80fb030d00ce0678ba9062e2daa015c063005600b60c98033045100ae01580a5001a1e6c05386770072379c1d58291076a032c6f484a1197a37b404290d3029e33742d88d8d1bde1d5428391691bd612cc09d85d30d5231bc63a852d0c5609f42eb402b801a00ac1f7839b014e018433b803907d6060406583ab028640343a88612805737640158003219900ae0068027227a0e6c2f28613016a0214053806124be1d443a9850722d25b34057852d02c202c408c831d0a2e506c07082ed1bd5009e0238ef9028a3bfc0818efd1afa10c42158eed1de616cc0168ed7004e00ac78387430972071c0c8818509c63bac76e91cd1e1100ae0238ef9020635f42188eed005a3b5c01381451dfe10ac77985b31dfa00ac75884bb01fa3bac04e81c7030a137c2718edd237e3c2204ecd7d028a3bfc77e80471df2040c2188eed01fa3bac40c881b104610ac77985d50a3e1cf41f88f09008a473476e402b805a3b5c6be81451dfe00ac8e981851db900b66be802d013905160238ef9001a35f421a8492812b01cc7f04047808e3bb404a84331af902562338103012a03a4535809d90f6397a04ac103008e3bb42138d7c808f010c6be80950206397c023846702ae10b40b98efd07aa00248cf91931d62059c70884bb089e066c61c40959cbe3bfc6be8095028a3b840f88edd009a48a40c28ed6812b35f4779809508ba38447818e5f013a3b8410991c6812b119c0db83d5012a397a0a2cefd054635f4233809d1c220f54b8d8436828713bc2718efc827f2a041238bf28197056c065811680d71ca4194806a826f0c4c18c880881d70bac8a0855f01d504962568182820b0ed40824101a76643cc3e98537261d025e21c809681eb0dd4190839f04e21c6c40a816d0532339a067c305091d031e8188bf6804b0e2401240b78846005a050c1b3190d00965c5870718b1004600888c900f62772008c8c914c50036008800c8027231487b808c801b003407a8013004a0284052802521721a7418040a1804a0e6a006c00d00720282006c025001a0ffc07a913d0941028600680f503190036012800d02a600d4012800d02a604c408480f5017e044475a8349029a05c425280cf02ca03648b08067228900360258131008204240128013023619dc448862319b21294063800d0aae00943cd400d8b32154c14e8333233200340d592e302a20b841ae401388ce00440098a8f016e028437293f28143004c0088a8f08ce4fcc0808013016e0044547809908ce04ac3e987b30f4e028403a812507de117c2228ad904762f3a05bc1010132119c0098011151e4fcc12680b6824b08b40128383017e4a6c03184a6816f004c0088a8f02561f4c3d3802508ce22e403a93f3045a1f5c0208125016e0e0c05f804b026e3e242228ab9028a117c63083ef093614140d391cb0c1a129a09bc011145904964748f8904690406008813081eb009403140df836200cc07440b5acfe0e6a04fc1eb0376037a018c06501fd008e9e493d50e55008622e8e8080130094305800900e6042c09f8137029200840e580f4804351e43cb94528013008c00480d3063e03d4ace85c502e90026011802502ae00c40108149060e1c3c2a385490a9604c4004959d2632) (ReplayFast.packedGroup 6 0x40fc3fc8bd708aa12d4a854047806202c406340038006473c0278d52808703840134031826200140188043206227f40258139008d012e00080050132026c0614047800a327ca6c8c58808700c4002903113fa2a140408c588063000400280ad00624074046864d1c8a25c4133828b29b22a0a01dc37701ca0e8c3b383c122861ce413d4031801e00040a3837721ea03941d180ad0ece00c412a9521007e119401cd1432b025632018c00f0002010c07290f50bd202b4002809922fa3aa42548030805f0424017403580022fbc10083348017002c000942f1d4e29fa018ccbb15a900be8298006805b003c1c284a5006e0f1429985a108fa570200ed5110039002618280088057000488c80da8037006c2ac40258082207a011c08308d9006e01b9362803301b44f440158106134a009c00111d900361ca86788017202c521400980f20cb495240058016001418f80f1001202bc15540098162001418f8321005a002c03280f1004e00240de8251078225ca005c01301620014190800b00ca0c7c00681251966029a006c00f000a0ef41e08013001a0e84005810b005a0024190831f0032598c00d8509002e011c8b094c50aa208948ba90811216005200dc0050782004c00683a101620c840058065021600b4004831f03fa21fc0534019800a0ef41e08013001a0e84058832100160194085802d00120c7c1fc83f7014e21fc85a8225276a45d43384013801a0e840858005005a002418f83c12a4641bc15488f7035a07f41128cf50a11003604c8005005a0024085809b01620c7c00695231682353c050882b00fa347a006c005005a0024085809b01620c84005806500360284415807d002654d4017800f000a00b4058832100160194004810b0136006c050882b00fa004c04683bb0c920c7c00685090a0a00643a787510a9e15441e083bd07721adc90f8aa903a6022200dce5b1d4203e472540139be637fc07c8df0801b001401680b10642002c032842b014d002e0078005005a0524005916903021d3c21180d68017003c252814901060014190802d0162023c9e980d10e9e02da002c00f000a0524006800b002603c4249808f01a210c407f401587da0072002c00500160054a9180fe802b00e4002c015011e02c400240158162005499a800b216600aa00ac00b005622bc07f400b80161c6c3ae801b0162000400a80f500c618442f280d900610056005871b0eba0054047802302ae019c20080fe8047002c38d875d002a023c21a80fe802b0004284814b08520622005c00b002700e4058806100265522005d0b701fe40f405882af00160242009c00f0292018ca2284350ede539a007c085004601cc29d805700d20a3c0368001001e005400982ab063e1a14032804b004a01ac85d81b50dc100960428069000214ec147862900da27a40bd805e8027004c0258025001e0004042853b00d20a3c065802300e6420c161920119f203a485b906f05d60f040b5401380960054011800f073e0004042806900da010c01a82fb0026217471d40358002021403480730132026c88e8052804b01cc0428069019646a42f780150a760a3c2e286ad0dee13fc79180011e32008c007839f0a8a012c0748b9b004a25540bf911d0086014a012c05b010a01a406580150a760a3c2e286ad0dee01cc791804b235217bc07480250a8a2e6c27f80011e32008c007839f00da0f0483782e5006a21c488e803a804b0054011800f073e00040428069022e0dec29d828f0196152c2a4896105ae20840284015801e021403480cb022e008c0398245009a1b6402591a91e4613fc2f78e1b004a03a2007c015001d01ae23c86571d8d003e042806900da045c00782450556019434280f1000206744f4847900963aba00ac069010a045c00782450a760a3c31480cb0d76015c1ce812b02f61f3c3fd8b2d054e2e12007c0850a7601a4147862900da01cc00a872d02f6003a034c0010096010c04280e3004e12f474e405b810a01cc0494057810a01cc29d8057051e01a40d14057810a012c02b800101c6010c09440578002008c02b851f016214540398c9b18e627e49d9966b0f9e32743e194b300bd015e23c805b00ae0214039853b051e01a6314817b188d016e23c808500e6068c02bd3b3032e1f4a029c04b1d3101461e18022809b008c1cf80850a963d443d5827106ea0c6c81e8838807b092c0ff4035810a01cc075402f808606e2011c023010a12f485b8d52805300040214025810a42da011c08500910086000805e802b005405980e125a22e7a00ac0f1004d003e01288788003003c05a8001074202c4069808d2b020694a90803d02d255ec8948220801f0004069800d2c4a0004069800d20de1afa002d54900c10006098800100c601040028003001a065404b81af056900160008063001a037c865802e800300140078000800b002400a8329065609c41bf80b5000a095c000804103ba4294853833f01aa17b200ac0010012003400a8069016a0e948508021097a039c77482e68043428405a83a5020e107c8a085ef08e50056000909d00121ca400680210046005487795a300d2125c0ad4023808202d4006906f009a44141a2822b035e00a2010c0050002010405a8341041e00540269104802b00243948d42800b0004002800f80ae0fe40244005800202d4020800d035e))) (q (ReplayFast.packedGroup 6 0x3e00180012ac6508c00680e5000e11e474e8ccd00aa3a9428f81170e4e003c5158a59220e04bc3e7400f803a000c072871d015617a41d187670002043c1bb808300720d74032808500c61884039802300761bc43a2400d800240c4003810f001a508c532801301322b6400b93e4801b40c40038c5a801711e400093e129b60cb4a774009800e000405680b914ca18a401e4007800201f40bd80070d02536ca7587b1065a50c2003c0011b7a584c19688fc800b24c4000c001000e0024002804b22061f4c81987a7101a070401080472c261d0432980ab0099001600180090132001c00280010382002c07280ab199a3a9439180650a52018c3108ea90046279c31789d2801702440048001117900260038009001602ac32980ad000200e403b808d00b6221c13389dc8017000409840098006001c1d48001001201343f29433062e01dc819813d101a5c640234009800600740038005000202b488580e5015602a402380590dfa19b4070800908fe009c029805122c2101401583e1003e035a003c001000e00340268029001500360018001000e0e44018400b8006000400380890062328c02c83a5205e194c1ce8f0d00ee213c17d4007800240c404889c113be130c01f899913fe004c4034005800a057c0d190310031001605e8002800300040028029006d001600280b300d9001600e8003000202c408484df000a001c2588023088600a4010800d006601641ca910701c21f4c3e890330fae04843d387bd100620341f78461020a03642ec86fd08fe0b0415f8051008a0cbc136826b10ca0fc4a7688250016128c630400d8e4e2f8409180d90ca603741f78126800f001c002801d0006119c00080b1004200dc222803300b2019c1ca910701c21bf43e88027100621fc15f8ea5065e14a45c88056800b00740018001016211e40028091000e00dc0078457001a0054034801b0a522d945e18305072a441c070844509861f440338aaf10061bf4a5f81348037000c752900b10fe1b0401380e116c9005600180150a524014752862f10fe010c5b1401596ca2f0c070862f004e21fc754400d8006016c0068c3d2685003e23c8037012202c43c3838722a205040999323005a44b400d85c5230203849f288e928121742006cbd91476202c5e14007808206ba002c001000e0074001805d07c2010400280a908622a22003c01d00021294084847901621d9c020801501a2046c0668037224a5adc49c800f225a3a22000c029000600048188951194640cc02c880d062a02c40039031073a3c340274007a05e062c040802f19a24a8443d8cbe8003000c000831701f900060588061000e291c0008bcf227201fc3d894eb0fd23212003c0b100be000c03083870eca0104991915100ea18f40178007179e012401a8b7106b62194222802700e21f3c0128bdb2b463a2c2b1800d199e12da02fc0b100d63f6402f40758132005c9f28aba80bf000c02f81a100c101ae3d787b1206640fca19812b00c22fe41969345179d00fe23c84c3133204e403b95b104964f840518337065a1ec43f481c8806f000c88580bb012a01b437e86530a3e0402016cb7116c604cc2618a9680370e1c3b28037221600b428893230c7a1914038806b142a01d48bd801a80030004129824b148d004e12a803f034a0e841bb952102d2022c39c8f7f12be32b40094079a216045c071802701760b741d380830ece0ddc047835c8073020c05580e507461d9c1bb952104aa01e401f8038803b1cdc001401b803a006a01ec24b06de01ec01e87a929b50246129831309f5023e086906d19990006000813e80bb000402e4033800200ca045c0012c7d003e00781d8811300040e6408580024672041c001028d0206000830880f30004232407580024692039c00f12b101c600788ca80d700044284069800233c2033c00f23cd0196000926880c700048be406180022fca02fc0011939016e000864c80b300044d7405780022f52029c00113c50066000801880a300043f8404f80022902026c0011379012e0008992808f00044fb4031800227e200bc0010135002e0008bf0800b003c02c4003800626a4a1940038002003c0018017000a002c4fa805f02f618a405c8c9900620dcc31a90f4806300040018017000a326c02f800b13ea326420c8b092b0e29fa00bc13100170004001805f08de003c000800300be02c45f7804717e60e740058bf1048a4dfc8a893230fe22f5435d86290182158c9bc815b1f12111455a84f5000e20b433a400b8002017c058804717e60e743b181090ad23e24222812b10164b4455a87cf0fa6290437e80070ff21e9c932849b08be06fc1f7801702b5000e00080310162002c0019031008e2aec04c809b27c9000e018800b000602c4818804b179e011e07980468097012c0238b71148e0e5412585a88097003c0008109008203cc523880b17f21d94122937f22a22c6c9918bdb0da20da432590db0aae126c19e4003816204240039265048a000c023903102b22fe2001c007021249940588003008e012c0248026809743b479781e11bd5000e003810924ca0e0c05f80c50162011c0248027000603b2024d0310139011e085803581e20122005c001006202c402387671796120c2618445156e0ea40a08bf50ec2002c2b4862f000e00bc1cc8035220e01d43e78d8f105e) (q (ReplayFast.packedGroup 2 0xe0028003015a40c40038009027202641ac80171d55000e000810f0262000c007800d0156194c07286fd000e0004087800b00f200e45c68ad7047e412a005c0070002043c53180110496002a007c003003a003405583a3000e000408794232ac657bc0078099010e08640378039143229641ba802302dd) (ReplayFast.packedGroup 0 0xc000840f0041)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35451 : (runProg 6 (evenMask 217) (s35451,get4 s35451 0) p35451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h20 h39 h64 h72 h76 h79 h80 h84 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u20 (R u12 (R u8 Z158 8) 12) 20)
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35451 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R Z7816 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z1173 u7 7),Z5418,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z1814 u103 103),(R Z5757 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2660,(R Z6895 u7 7),Z2660,Z2660⟩⟩,⟨⟨Z267,Z3794,Z267,Z267⟩,⟨Z1316,Z5505,Z1316,Z1316⟩,⟨(R u8 Z2045 8),Z5857,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2844,(R Z7120 u7 7),Z2844,Z2844⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),Z4496,(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5592,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2235,(R (R Z6492 u64 64) u128 128),Z2235,Z2235⟩,⟨Z3005,(R (R Z7391 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u20 Z990 20),Z5099,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1533 93),Z5671,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6794 u4 4),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R Z3207 u128 128),Z7647,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1195,Z5440,Z1195,Z1195⟩,⟨(R Z1844 u4 4),Z5780,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2719 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 (R (R Z375 u4 4) u7 7) 8) u16 16),Z3874,(R (R u8 (R (R Z375 u4 4) u7 7) 8) u16 16),(R (R u8 (R (R Z375 u4 4) u7 7) 8) u16 16)⟩,⟨Z1347,Z5527,Z1347,Z1347⟩,⟨(R u45 Z2090 45),(R Z5954 u4 4),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2888 u128 128),(R (R Z7154 u7 7) u108 108),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z714,Z4571,Z714,Z714⟩,⟨Z1452,Z5611,Z1452,Z1452⟩,⟨Z2253,(R Z6714 u4 4),Z2253,Z2253⟩,⟨Z3041,(R Z7515 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u29 Z1056 29),Z5123,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u93 Z1581 93),Z5698,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z6818 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z7690 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1212 20),Z5460,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1870 u108 108),(R Z5803 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2773,Z7024,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z475 12),Z4151,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1384,Z5545,Z1384,Z1384⟩,⟨Z2158,Z6058,Z2158,Z2158⟩,⟨Z2958,(R Z7241 u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4671,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1484 93),Z5636,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R (R Z6736 u4 4) u7 7),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3062,(R (R (R Z7551 u64 64) u108 108) u128 128),Z3062,Z3062⟩⟩,⟨⟨Z1114,Z5147,Z1114,Z1114⟩,⟨(R u80 Z1649 80),Z5716,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2551 113),(R Z6839 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3451,(R Z7715 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3738,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1251 u72 72),(R Z5478 u102 102),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z5840,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨(R u39 Z2807 39),(R Z7083 u7 7),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4399,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1405,Z5572,Z1405,Z1405⟩,⟨Z2191,(R (R Z6290 u64 64) u128 128),Z2191,Z2191⟩,⟨Z2985,(R (R Z7342 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R Z933 u84 84),Z4708,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1501 29),Z5653,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),(R Z6756 u4 4),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7602,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1137,Z5172,Z1137,Z1137⟩,⟨Z1752,Z5740,Z1752,Z1752⟩,⟨(R u113 Z2602 113),(R (R Z6863 u4 4) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,(R (R Z7762 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7830 u108 108),(R u65 Z22 65)⟩,⟨Z1179,(R Z5422 u102 102),Z1179,Z1179⟩,⟨Z1819,Z5768,Z1819,Z1819⟩,⟨Z2668,Z6905,Z2668,Z2668⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3829,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1327,Z5509,Z1327,Z1327⟩,⟨(R u8 Z2049 8),Z5861,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2866 u64 64),(R (R (R Z7127 u7 7) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4515,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1425 12),Z5596,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2239 u108 108),Z6510,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3023,(R (R Z7397 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u20 Z996 20),Z5103,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1553,(R Z5676 u102 102),Z1553,Z1553⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6800 u4 4),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7657,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1199,Z5444,Z1199,Z1199⟩,⟨Z1850,Z5784,Z1850,Z1850⟩,⟨Z2734,Z6979,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z421 1),Z3878,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1353,Z5531,Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R Z5978 u4 4),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),(R (R (R Z7166 u7 7) u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4595 u102 102),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5616,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u12 Z2258 12),(R Z6719 u4 4),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3045,(R (R Z7521 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5129 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u93 Z1594 93),Z5702,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),(R (R Z6822 u4 4) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,Z7697,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1216,(R Z5464 u102 102),Z1216,Z1216⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5807 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2782,(R Z7045 u7 7),Z2782,Z2782⟩⟩,⟨⟨Z502,Z4171,Z502,Z502⟩,⟨Z1389,Z5549,Z1389,Z1389⟩,⟨Z2171,(R Z6122 u7 7),Z2171,Z2171⟩,⟨Z2965,(R (R (R Z7277 u64 64) u108 108) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4687,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1488 93),Z5641,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R (R Z6740 u4 4) u7 7),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3075 u64 64),(R (R Z7565 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1119,Z5152,Z1119,Z1119⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5721 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6846 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3456,Z7724,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z5489,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2031 39),Z5844,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2820,(R Z7099 u7 7),Z2820,Z2820⟩⟩,⟨⟨Z554,(R Z4435 u102 102),Z554,Z554⟩,⟨Z1409,Z5576,Z1409,Z1409⟩,⟨Z2203,(R Z6374 u108 108),Z2203,Z2203⟩,⟨Z2989,Z7351,Z2989,Z2989⟩⟩,⟨⟨(R u20 Z942 20),Z4727,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u29 Z1505 29),Z5658,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),(R Z6766 u4 4),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7617 u64 64) u108 108) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1143,Z5179,Z1143,Z1143⟩,⟨(R Z1761 u102 102),Z5744,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2612 113),(R (R (R Z6873 u4 4) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3528,(R (R (R Z7781 u64 64) u108 108) u128 128),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R (R Z7847 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1183,Z5428,Z1183,Z1183⟩,⟨Z1824,Z5772,Z1824,Z1824⟩,⟨(R Z2677 u84 84),(R (R Z6931 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3848,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1333,Z5516,Z1333,Z1333⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5865,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2872,(R Z7139 u7 7),Z2872,Z2872⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4535,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u12 Z1429 12),Z5602,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2244,(R (R Z6567 u64 64) u128 128),Z2244,Z2244⟩,⟨Z3030,Z7495,Z3030,Z3030⟩⟩,⟨⟨(R u20 Z1004 20),Z5109,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u29 Z1557 29),Z5687,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2476 80),(R Z6807 u4 4),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3258 u128 128),(R Z7667 u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,Z5450,Z1203,Z1203⟩,⟨Z1857,Z5788,Z1857,Z1857⟩,⟨Z2749,Z6987,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,Z5536,Z1357,Z1357⟩,⟨Z2136,(R Z5990 u4 4),Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4607 u102 102),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1470 29),(R Z5621 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2263,(R Z6725 u4 4),Z2263,Z2263⟩,⟨Z3049,(R Z7532 u108 108),Z3049,Z3049⟩⟩,⟨⟨Z1095,Z5135,Z1095,Z1095⟩,⟨(R (R Z1629 u16 16) u64 64),Z5707,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R (R Z6828 u4 4) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R (R Z7704 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5469,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z1940,(R Z5811 u102 102),Z1940,Z1940⟩,⟨(R Z2786 u102 102),(R Z7057 u7 7),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z506 u76 76),Z4187,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1393,(R Z5554 u102 102),Z1393,Z1393⟩,⟨Z2182,(R (R (R Z6168 u7 7) u64 64) u128 128),Z2182,Z2182⟩,⟨Z2973,Z7311,Z2973,Z2973⟩⟩,⟨⟨(R u20 Z897 20),Z4696,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1492 93),Z5645,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R (R Z6745 u4 4) u7 7),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3087,Z7572,Z3087,Z3087⟩⟩,⟨⟨Z1125,Z5156,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5732,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,(R Z6850 u4 4),Z2574,Z2574⟩,⟨Z3463,(R Z7734 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3762,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),Z5496,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2036 39),Z5848,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2834 u103 103),(R Z7109 u7 7),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4463,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1413,Z5580,Z1413,Z1413⟩,⟨(R Z2210 u47 47),Z6406,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2993,Z7367,Z2993,Z2993⟩⟩,⟨⟨Z979,Z5090,Z979,Z979⟩,⟨(R u29 Z1509 29),Z5662,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),(R Z6770 u4 4),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1147,Z5184,Z1147,Z1147⟩,⟨(R u39 Z1770 39),Z5748,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2616 113),(R Z6884 u7 7),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3536,Z7794,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,(R Z5434 u102 102),Z1190,Z1190⟩,⟨Z1832,Z5776,Z1832,Z1832⟩,⟨(R u49 Z2682 49),Z6953,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3861,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1341,Z5522,Z1341,Z1341⟩,⟨(R (R Z2082 u72 72) u102 102),Z5869,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2879,(R Z7148 u7 7),Z2879,Z2879⟩⟩,⟨⟨(R u80 Z708 80),Z4551,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5606,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨Z2248,(R (R Z6672 u64 64) u128 128),Z2248,Z2248⟩,⟨Z3034,Z7506,Z3034,Z3034⟩⟩,⟨⟨Z1042,Z5114,Z1042,Z1042⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5694,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2506 113),(R (R Z6811 u4 4) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,(R (R Z7677 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1208 20),(R Z5455 u102 102),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1866 u108 108),(R Z5799 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2762,Z6995,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z462 12),Z3886,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1362,Z5540,Z1362,Z1362⟩,⟨Z2150,(R Z6006 u4 4),Z2150,Z2150⟩,⟨Z2942,Z7216,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4651,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1476 29),Z5632,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6731 u4 4) u7 7),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3054,(R (R Z7545 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z1105,Z5141,Z1105,Z1105⟩,⟨(R u80 Z1638 80),Z5712,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),(R (R Z6832 u4 4) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3432,Z7708,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1236,(R Z5474 u102 102),Z1236,Z1236⟩,⟨Z1948,(R Z5815 u102 102),Z1948,Z1948⟩,⟨Z2796,(R Z7062 u7 7),Z2796,Z2796⟩⟩,⟨⟨Z510,Z4352,Z510,Z510⟩,⟨Z1400,(R Z5558 u102 102),Z1400,Z1400⟩,⟨(R Z2186 u108 108),Z6242,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2979,Z7320,Z2979,Z2979⟩⟩,⟨⟨Z929,Z4703,Z929,Z929⟩,⟨(R u93 Z1496 93),Z5649,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R Z6751 u4 4),Z2329,Z2329⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7581 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z1132,(R Z5161 u102 102),Z1132,Z1132⟩,⟨Z1733,Z5736,Z1733,Z1733⟩,⟨(R u49 Z2587 49),(R (R (R Z6855 u4 4) u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,(R Z7749 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z260 8),Z3767,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1293 93),Z5500,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z5853,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R Z2838 u103 103),(R Z7114 u7 7),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4479 u102 102),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1417,Z5586,Z1417,Z1417⟩,⟨(R Z2215 u47 47),Z6450,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2997,(R (R Z7376 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z984 u84 84),Z5095,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1529 93),Z5667,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),(R Z6776 u4 4),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3183,Z7637,Z3183,Z3183⟩⟩,⟨⟨Z1157,Z5189,Z1157,Z1157⟩,⟨Z1800,Z5752,Z1800,Z1800⟩,⟨Z2645,(R Z6890 u7 7),Z2645,Z2645⟩,⟨Z3559,(R (R (R Z7802 u64 64) u108 108) u128 128),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7817 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1175,Z5419,Z1175,Z1175⟩,⟨Z1815,(R Z5758 u102 102),Z1815,Z1815⟩,⟨Z2662,(R (R (R Z6900 u7 7) u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1317,Z5506,Z1317,Z1317⟩,⟨(R u8 Z2046 8),Z5858,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2863,(R Z7123 u7 7),Z2863,Z2863⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4503,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u20 Z1422 20),Z5593,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R Z2236 u108 108),Z6500,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3006,(R (R Z7394 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u20 Z991 20),Z5100,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1534 93),(R Z5673 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R Z6795 u4 4),Z2435,Z2435⟩,⟨(R Z3208 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1196,Z5441,Z1196,Z1196⟩,⟨Z1845,Z5781,Z1845,Z1845⟩,⟨(R u113 Z2720 113),Z6971,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z3875,(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1348,Z5528,Z1348,Z1348⟩,⟨Z2107,(R (R Z5958 u4 4) u7 7),Z2107,Z2107⟩,⟨(R Z2890 u128 128),(R (R Z7155 u7 7) u108 108),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z722,Z4579,Z722,Z722⟩,⟨(R (R Z1460 u76 76) u84 84),Z5612,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2254,(R Z6715 u4 4),Z2254,Z2254⟩,⟨Z3042,Z7516,Z3042,Z3042⟩⟩,⟨⟨(R u29 Z1057 29),Z5124,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u93 Z1583 93),Z5699,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),(R Z6819 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3331,Z7692,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5461,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z1871,(R Z5804 u102 102),Z1871,Z1871⟩,⟨Z2775,(R (R Z7026 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z478,(R Z4155 u102 102),Z478,Z478⟩,⟨Z1385,Z5546,Z1385,Z1385⟩,⟨Z2159,(R Z6102 u7 7),Z2159,Z2159⟩,⟨Z2959,(R (R Z7247 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4675,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),Z5638,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R (R Z6737 u4 4) u7 7),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3066,(R (R Z7556 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z1116,(R Z5148 u102 102),Z1116,Z1116⟩,⟨(R Z1654 u128 128),(R Z5718 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2552 113),(R Z6840 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,(R Z7716 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3739,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5479 u102 102),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),Z5841,(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨Z2815,(R (R (R Z7094 u7 7) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4403,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1406,Z5573,Z1406,Z1406⟩,⟨Z2197,Z6350,Z2197,Z2197⟩,⟨Z2986,Z7343,Z2986,Z2986⟩⟩,⟨⟨Z934,Z4715,Z934,Z934⟩,⟨(R u29 Z1502 29),(R Z5654 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),(R (R Z6757 u4 4) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7604 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1139,Z5174,Z1139,Z1139⟩,⟨Z1754,Z5741,Z1754,Z1754⟩,⟨(R u113 Z2603 113),(R (R Z6866 u4 4) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R Z7769 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R (R (R Z7831 u64 64) u108 108) u128 128),(R u65 Z23 65)⟩,⟨Z1180,Z5424,Z1180,Z1180⟩,⟨Z1820,Z5769,Z1820,Z1820⟩,⟨Z2671,(R Z6910 u108 108),Z2671,Z2671⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3830,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1328,Z5511,Z1328,Z1328⟩,⟨(R u8 Z2050 8),Z5862,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2867,(R (R (R Z7136 u7 7) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4519 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1426,Z5598,Z1426,Z1426⟩,⟨(R Z2240 u108 108),(R (R Z6530 u64 64) u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3026,Z7489,Z3026,Z3026⟩⟩,⟨⟨(R u20 Z998 20),Z5104,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u29 Z1554 29),(R Z5677 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6803 u4 4),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7662,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,(R Z5445 u102 102),Z1200,Z1200⟩,⟨Z1851,Z5785,Z1851,Z1851⟩,⟨Z2736,(R (R Z6981 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z5532,Z1354,Z1354⟩,⟨(R u109 Z2121 109),(R Z5982 u4 4),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),(R (R (R Z7169 u7 7) u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R Z4599 u102 102),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5618 u102 102),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u12 Z2260 12),(R Z6720 u4 4),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3046,(R Z7524 u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u93 Z1082 93),Z5132,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1606,Z5703,Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R Z6823 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,(R Z7698 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1217 8),Z5466,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1930,(R Z5808 u102 102),Z1930,Z1930⟩,⟨(R Z2783 u102 102),(R Z7049 u7 7),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z503,Z4175,Z503,Z503⟩,⟨Z1390,Z5550,Z1390,Z1390⟩,⟨Z2172,(R (R Z6142 u7 7) u108 108),Z2172,Z2172⟩,⟨Z2969,(R (R Z7291 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨Z883,Z4691,Z883,Z883⟩,⟨(R u93 Z1489 93),Z5642,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z6741 u4 4) u7 7) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3078 u64 64),Z7567,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1121,Z5153,Z1121,Z1121⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5722 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R (R Z6847 u4 4) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3458,(R (R Z7726 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1266 29),Z5490,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2032 39),Z5845,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2822,(R (R (R Z7106 u7 7) u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z558,Z4447,Z558,Z558⟩,⟨Z1410,Z5577,Z1410,Z1410⟩,⟨Z2204,Z6378,Z2204,Z2204⟩,⟨Z2990,(R (R Z7352 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u20 Z943 20),Z4731,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u29 Z1506 29),Z5659,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),(R Z6767 u4 4),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7622 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1144,Z5180,Z1144,Z1144⟩,⟨Z1762,Z5745,Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R (R (R Z6877 u4 4) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3531,(R (R Z7786 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R (R Z7850 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1184,Z5430,Z1184,Z1184⟩,⟨Z1826,Z5773,Z1826,Z1826⟩,⟨(R Z2679 u84 84),Z6947,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3852,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1335,Z5517,Z1335,Z1335⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z5866,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z2873,(R (R Z7145 u7 7) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4539,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5603,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2245,(R (R Z6600 u64 64) u128 128),Z2245,Z2245⟩,⟨Z3031,(R (R Z7500 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u20 Z1007 20),Z5111,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u29 Z1564 29),Z5688,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6808 u4 4),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3259 u128 128),(R Z7668 u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1204 8),Z5452,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1860,(R Z5796 u102 102),Z1860,Z1860⟩,⟨Z2750,Z6989,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,Z5537,Z1358,Z1358⟩,⟨Z2139,(R Z5994 u4 4),Z2139,Z2139⟩,⟨(R u113 Z2933 113),Z7204,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4611 u102 102),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1472 29),(R Z5622 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),(R Z6726 u4 4),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3050,Z7536,Z3050,Z3050⟩⟩,⟨⟨Z1096,Z5137,Z1096,Z1096⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5708 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6829 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3395,(R Z7705 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),Z5470,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1943,(R Z5812 u102 102),Z1943,Z1943⟩,⟨Z2787,(R Z7059 u7 7),Z2787,Z2787⟩⟩,⟨⟨(R Z507 u76 76),Z4347,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1394,(R Z5555 u102 102),Z1394,Z1394⟩,⟨(R Z2183 u108 108),Z6182,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2975,(R Z7313 u108 108),Z2975,Z2975⟩⟩,⟨⟨Z908,Z4699,Z908,Z908⟩,⟨(R u93 Z1493 93),Z5646,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R (R (R (R Z6747 u4 4) u7 7) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,Z7573,Z3093,Z3093⟩⟩,⟨⟨Z1127,(R Z5158 u102 102),Z1127,Z1127⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5733,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6852 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3464,Z7743,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z244,Z3763,Z244,Z244⟩,⟨(R u93 Z1286 93),Z5497,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5849,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2835,(R Z7110 u7 7),Z2835,Z2835⟩⟩,⟨⟨(R Z562 u76 76),Z4467,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1414,Z5581,Z1414,Z1414⟩,⟨(R Z2211 u47 47),(R Z6422 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2994,(R (R Z7369 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z980,Z5091,Z980,Z980⟩,⟨(R u29 Z1510 29),(R Z5663 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),(R Z6771 u4 4),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3180 u64 64),Z7633,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1148,Z5185,Z1148,Z1148⟩,⟨(R u39 Z1772 39),Z5749,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2617 113),(R Z6885 u7 7),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3540,(R (R Z7795 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1191,Z5436,Z1191,Z1191⟩,⟨Z1835,Z5777,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6954,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3866,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1343,(R Z5523 u102 102),Z1343,Z1343⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨Z2882,(R Z7149 u7 7),Z2882,Z2882⟩⟩,⟨⟨(R u80 Z709 80),(R Z4555 u102 102),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1440,Z5607,Z1440,Z1440⟩,⟨(R u12 Z2249 12),(R (R Z6686 u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3035,(R (R Z7511 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u29 Z1044 29),Z5117,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u29 Z1568 29),Z5695,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R Z6812 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R (R Z7681 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1209 8),Z5457,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1867,(R Z5800 u102 102),Z1867,Z1867⟩,⟨Z2764,(R (R Z7015 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z471 12),Z4129,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1380,Z5541,Z1380,Z1380⟩,⟨Z2151,(R Z6022 u4 4),Z2151,Z2151⟩,⟨Z2946,Z7227,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4655,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1477 29),Z5633,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R (R Z6732 u4 4) u7 7),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3055,(R Z7546 u108 108),Z3055,Z3055⟩⟩,⟨⟨Z1107,Z5142,Z1107,Z1107⟩,⟨(R u80 Z1640 80),Z5713,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2532 49),(R Z6833 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3433,Z7709,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3733,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1242,(R Z5475 u102 102),Z1242,Z1242⟩,⟨Z1949,(R Z5816 u102 102),Z1949,Z1949⟩,⟨(R u39 Z2797 39),(R Z7064 u7 7),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z511 u76 76),Z4367,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1401,Z5566,Z1401,Z1401⟩,⟨Z2187,Z6246,Z2187,Z2187⟩,⟨Z2982,Z7321,Z2982,Z2982⟩⟩,⟨⟨(R Z930 u84 84),Z4704,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1497 93),Z5650,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),(R Z6752 u4 4),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3102 u108 108),Z7582,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z1133,(R Z5162 u102 102),Z1133,Z1133⟩,⟨Z1735,Z5737,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R (R Z6856 u4 4) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3493,(R Z7751 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3771,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1304,Z5501,Z1304,Z1304⟩,⟨Z2042,Z5854,Z2042,Z2042⟩,⟨(R Z2839 u103 103),(R Z7115 u7 7),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z575 12),Z4487,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u20 Z1418 20),Z5587,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2229,(R Z6466 u108 108),Z2229,Z2229⟩,⟨Z2998,(R Z7380 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z985 u84 84),Z5096,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1530 93),Z5668,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R Z6777 u4 4),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3202,Z7638,Z3202,Z3202⟩⟩,⟨⟨(R Z1169 u7 7),Z5190,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1811,(R Z5754 u102 102),Z1811,Z1811⟩,⟨(R u20 Z2646 20),(R Z6892 u7 7),(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3564,Z7806,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R (R Z7826 u64 64) u108 108) u128 128),(R u65 Z20 65)⟩,⟨Z1177,Z5420,Z1177,Z1177⟩,⟨(R Z1817 u103 103),(R Z5759 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,Z6901,Z2665,Z2665⟩⟩,⟨⟨Z290,Z3826,Z290,Z290⟩,⟨Z1322,Z5507,Z1322,Z1322⟩,⟨Z2047,Z5859,Z2047,Z2047⟩,⟨(R Z2864 u64 64),(R Z7124 u7 7),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z4507,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u12 Z1423 12),Z5594,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2237 u108 108),(R Z6506 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3009,Z7395,Z3009,Z3009⟩⟩,⟨⟨(R u20 Z993 20),Z5101,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1535 93),(R Z5674 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2446,(R Z6796 u4 4),Z2446,Z2446⟩,⟨Z3209,(R Z7653 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,Z5442,Z1197,Z1197⟩,⟨Z1847,Z5782,Z1847,Z1847⟩,⟨(R u113 Z2726 113),Z6972,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u8 (R (R Z378 u4 4) u7 7) 8) u16 16),Z3876,(R (R u8 (R (R Z378 u4 4) u7 7) 8) u16 16),(R (R u8 (R (R Z378 u4 4) u7 7) 8) u16 16)⟩,⟨Z1349,Z5529,Z1349,Z1349⟩,⟨(R u109 Z2110 109),(R Z5966 u4 4),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2891 u128 128),(R (R (R (R Z7157 u7 7) u64 64) u108 108) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4583,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R Z1462 u76 76),Z5613,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u12 Z2255 12),(R Z6717 u4 4),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3043,Z7517,Z3043,Z3043⟩⟩,⟨⟨(R u93 Z1070 93),Z5126,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u93 Z1590 93),Z5700,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z6820 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,Z7694,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1214 20),Z5462,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5805 u102 102),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2778,(R (R Z7030 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z491,Z4163,Z491,Z491⟩,⟨Z1386,Z5547,Z1386,Z1386⟩,⟨Z2161,(R Z6106 u7 7),Z2161,Z2161⟩,⟨Z2962,(R Z7265 u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4679,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),Z5639,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R (R Z6738 u4 4) u7 7),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3068,(R (R Z7560 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨Z1117,Z5150,Z1117,Z1117⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5719 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6841 u4 4) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3454,(R (R (R Z7717 u64 64) u108 108) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3741,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5480 u102 102),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),Z5842,(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,⟨Z2817,(R Z7095 u7 7),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z522 12),Z4404,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1407,Z5574,Z1407,Z1407⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,⟨Z2987,Z7344,Z2987,Z2987⟩⟩,⟨⟨Z936,Z4719,Z936,Z936⟩,⟨(R u29 Z1503 29),Z5656,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),(R Z6758 u4 4),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7611 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1140,Z5175,Z1140,Z1140⟩,⟨(R Z1759 u102 102),Z5742,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z6867 u4 4) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,Z7774,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R (R (R Z7832 u64 64) u108 108) u128 128),(R u65 Z24 65)⟩,⟨Z1181,Z5425,Z1181,Z1181⟩,⟨Z1821,Z5770,Z1821,Z1821⟩,⟨Z2675,Z6918,Z2675,Z2675⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3832,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1329,(R Z5512 u102 102),Z1329,Z1329⟩,⟨Z2073,Z5863,Z2073,Z2073⟩,⟨Z2869,(R Z7137 u7 7),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5599 u102 102),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2241,(R (R Z6532 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3028,Z7490,Z3028,Z3028⟩⟩,⟨⟨(R u20 Z1000 20),Z5105,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u29 Z1555 29),(R Z5678 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z6805 u4 4) u64 64) u128 128),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),Z7664,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,Z5448,Z1201,Z1201⟩,⟨Z1854,Z5786,Z1854,Z1854⟩,⟨Z2743,Z6982,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z5533 u102 102),Z1355,Z1355⟩,⟨(R u109 Z2122 109),(R Z5984 u4 4),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R (R (R Z7171 u7 7) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R Z4603 u102 102),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u29 Z1468 29),(R Z5619 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2261 12),(R Z6721 u4 4),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3047,Z7526,Z3047,Z3047⟩⟩,⟨⟨(R u93 Z1083 93),Z5133,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1627 u16 16),Z5704,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2522,(R Z6824 u4 4),Z2522,Z2522⟩,⟨Z3341,Z7702,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5467,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z1936,(R Z5809 u102 102),Z1936,Z1936⟩,⟨(R Z2784 u102 102),(R Z7055 u7 7),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z504,Z4179,Z504,Z504⟩,⟨Z1391,(R Z5552 u102 102),Z1391,Z1391⟩,⟨Z2179,(R (R (R Z6166 u7 7) u64 64) u128 128),Z2179,Z2179⟩,⟨Z2970,Z7308,Z2970,Z2970⟩⟩,⟨⟨(R u20 Z894 20),Z4694,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1490 93),Z5643,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R (R Z6742 u4 4) u7 7),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,Z7568,Z3080,Z3080⟩⟩,⟨⟨Z1122,Z5154,Z1122,Z1122⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5723 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6848 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,(R (R Z7729 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),Z5494,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2033 39),Z5846,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2828,(R Z7107 u7 7),Z2828,Z2828⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4451,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1411,Z5578,Z1411,Z1411⟩,⟨Z2205,(R (R Z6400 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2991,(R (R Z7361 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u20 Z944 20),Z5088,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u29 Z1507 29),Z5660,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),(R Z6768 u4 4),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,(R (R Z7626 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1145,Z5181,Z1145,Z1145⟩,⟨(R Z1763 u102 102),Z5746,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2614 113),(R (R (R Z6882 u4 4) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3533,(R (R Z7790 u64 64) u128 128),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,Z5432,Z1186,Z1186⟩,⟨Z1829,Z5774,Z1829,Z1829⟩,⟨(R Z2680 u84 84),Z6948,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3858,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1336,Z5518,Z1336,Z1336⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5867,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z2876,(R Z7146 u7 7),Z2876,Z2876⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4543,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u20 Z1431 20),Z5604,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u12 Z2246 12),(R (R Z6628 u64 64) u128 128),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3032,Z7501,Z3032,Z3032⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z5112,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5689,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2492 49),(R Z6809 u4 4),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3260 u128 128),(R Z7670 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1205,Z5453,Z1205,Z1205⟩,⟨Z1863,(R Z5797 u102 102),Z1863,Z1863⟩,⟨Z2752,Z6990,Z2752,Z2752⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1359,Z5538,Z1359,Z1359⟩,⟨Z2144,(R Z5998 u4 4),Z2144,Z2144⟩,⟨(R u113 Z2934 113),Z7210,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4615 u102 102),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1473 29),(R Z5623 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R Z6729 u4 4),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3051,Z7537,Z3051,Z3051⟩⟩,⟨⟨Z1099,Z5138,Z1099,Z1099⟩,⟨(R (R Z1631 u16 16) u64 64),Z5710,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6830 u4 4),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3397,Z7706,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1229,Z5471,Z1229,Z1229⟩,⟨Z1945,(R Z5813 u102 102),Z1945,Z1945⟩,⟨Z2792,(R Z7060 u7 7),Z2792,Z2792⟩⟩,⟨⟨(R Z508 u76 76),Z4350,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1395,(R Z5556 u102 102),Z1395,Z1395⟩,⟨(R Z2184 u108 108),Z6190,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2976,Z7318,Z2976,Z2976⟩⟩,⟨⟨Z926,Z4700,Z926,Z926⟩,⟨(R u93 Z1494 93),Z5647,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R Z6748 u4 4),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7577 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z1128,(R Z5159 u102 102),Z1128,Z1128⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z6853 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3465,(R (R Z7747 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5498,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2038 39),Z5850,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R Z2836 u103 103),(R (R Z7111 u7 7) u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4469,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u20 Z1415 20),Z5584,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2212 u47 47),Z6426,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2995,(R Z7370 u108 108),Z2995,Z2995⟩⟩,⟨⟨Z981,Z5092,Z981,Z981⟩,⟨(R u93 Z1527 93),Z5665,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),(R (R Z6772 u4 4) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3181 u64 64),Z7635,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1149,Z5187,Z1149,Z1149⟩,⟨Z1789,Z5750,Z1789,Z1789⟩,⟨Z2626,(R Z6887 u7 7),Z2626,Z2626⟩,⟨Z3542,(R Z7797 u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z5437,Z1193,Z1193⟩,⟨Z1839,Z5778,Z1839,Z1839⟩,⟨(R u113 Z2713 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3868,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1344,Z5525,Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z5871,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2885,(R (R (R Z7151 u7 7) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z711 80),Z4563,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1443,(R Z5608 u102 102),Z1443,Z1443⟩,⟨(R u12 Z2251 12),(R (R Z6700 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3037,Z7512,Z3037,Z3037⟩⟩,⟨⟨(R u29 Z1050 29),(R Z5118 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5696,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2508 113),(R Z6815 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,(R (R Z7686 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3688,Z87,Z87⟩,⟨Z1210,Z5458,Z1210,Z1210⟩,⟨(R Z1868 u108 108),(R Z5801 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,(R Z7016 u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z472 12),Z4143,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1381,(R Z5542 u102 102),Z1381,Z1381⟩,⟨Z2156,(R (R (R Z6026 u4 4) u64 64) u128 128),Z2156,Z2156⟩,⟨Z2952,(R (R Z7237 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4663,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1481 29),Z5634,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2314 109),(R (R Z6734 u4 4) u7 7),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3060,(R Z7547 u108 108),Z3060,Z3060⟩⟩,⟨⟨Z1108,Z5144,Z1108,Z1108⟩,⟨(R u80 Z1644 80),Z5714,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2549 113),(R Z6836 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,Z7710,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3735,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5476 u102 102),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z1983 39),Z5838,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2801 39),(R Z7066 u7 7),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z512,Z4379,Z512,Z512⟩,⟨Z1402,Z5567,Z1402,Z1402⟩,⟨(R Z2188 u108 108),Z6250,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2983,(R (R Z7331 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z931 u84 84),Z4706,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1499 93),Z5651,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R Z6753 u4 4),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z1134,(R Z5163 u102 102),Z1134,Z1134⟩,⟨Z1736,Z5738,Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R Z6857 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,(R (R (R Z7753 u64 64) u108 108) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3773,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1307,Z5502,Z1307,Z1307⟩,⟨(R u8 Z2043 8),Z5855,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2840,(R (R (R Z7117 u7 7) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z581 12),Z4491,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u12 Z1419 12),Z5588,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2231,Z6470,Z2231,Z2231⟩,⟨Z2999,(R (R (R Z7382 u64 64) u108 108) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z986 u84 84),Z5097,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1531 93),Z5669,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z6778 u4 4) u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3205 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z1171 u7 7),Z5191,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R Z1812 u103 103),(R Z5755 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2649,(R Z6893 u7 7),Z2649,Z2649⟩,⟨Z3566,(R (R Z7807 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R (R Z7829 u64 64) u108 108) u128 128),(R u65 Z21 65)⟩,⟨Z1178,Z5421,Z1178,Z1178⟩,⟨Z1818,(R Z5760 u102 102),Z1818,Z1818⟩,⟨Z2666,Z6903,Z2666,Z2666⟩⟩,⟨⟨(R Z294 u72 72),Z3827,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1323,Z5508,Z1323,Z1323⟩,⟨(R u8 Z2048 8),Z5860,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2865 u64 64),(R Z7126 u7 7),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),Z4513,(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u20 Z1424 20),Z5595,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2238 u108 108),(R Z6508 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,(R (R Z7396 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u20 Z994 20),Z5102,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1536 93),(R Z5675 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6799 u4 4) u108 108),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3211,Z7655,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,Z5443,Z1198,Z1198⟩,⟨Z1848,Z5783,Z1848,Z1848⟩,⟨Z2731,(R Z6975 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z3877,(R (R u8 (R Z379 u4 4) 8) u16 16),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨Z1350,Z5530,Z1350,Z1350⟩,⟨(R u109 Z2115 109),(R Z5974 u4 4),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2892 u128 128),(R (R (R Z7162 u7 7) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4587,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5615,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u12 Z2257 12),(R Z6718 u4 4),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3044,Z7519,Z3044,Z3044⟩⟩,⟨⟨(R u93 Z1076 93),Z5128,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u93 Z1592 93),Z5701,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R Z6821 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,(R (R Z7696 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1215 8),Z5463,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z1917 109),(R Z5806 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2781 u102 102),(R Z7037 u7 7),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z492,Z4167,Z492,Z492⟩,⟨Z1388,Z5548,Z1388,Z1388⟩,⟨Z2170,(R Z6118 u7 7),Z2170,Z2170⟩,⟨Z2964,Z7268,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4683,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1487 93),Z5640,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R (R Z6739 u4 4) u7 7),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3072,(R (R Z7563 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z1118,Z5151,Z1118,Z1118⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6842 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3455,(R (R Z7722 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5488,Z1254,Z1254⟩,⟨Z2030,Z5843,Z2030,Z2030⟩,⟨Z2818,(R Z7096 u7 7),Z2818,Z2818⟩⟩,⟨⟨(R u15 Z531 15),Z4415,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,Z5575,Z1408,Z1408⟩,⟨Z2199,Z6358,Z2199,Z2199⟩,⟨Z2988,(R Z7346 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u20 Z941 20),Z4723,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1504 29),Z5657,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z6763 u4 4) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7612 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1142,Z5176,Z1142,Z1142⟩,⟨(R Z1760 u102 102),Z5743,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2605 113),(R (R (R (R Z6868 u4 4) u64 64) u108 108) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3527,(R Z7779 u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R (R Z7842 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1182,Z5426,Z1182,Z1182⟩,⟨Z1823,Z5771,Z1823,Z1823⟩,⟨(R Z2676 u84 84),Z6920,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z298 u102 102),Z3847,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1330,Z5515,Z1330,Z1330⟩,⟨(R (R Z2077 u102 102) u103 103),Z5864,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2870,(R (R Z7138 u7 7) u108 108),Z2870,Z2870⟩⟩,⟨⟨Z671,Z4531,Z671,Z671⟩,⟨(R u20 Z1428 20),Z5601,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2243,Z6535,Z2243,Z2243⟩,⟨Z3029,(R Z7494 u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u20 Z1002 20),(R Z5106 u102 102),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5679 u102 102),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u80 Z2470 80),(R Z6806 u4 4),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3255,(R (R Z7666 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1202 20),Z5449,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1856,Z5787,Z1856,Z1856⟩,⟨Z2748,Z6984,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z5535,Z1356,Z1356⟩,⟨Z2133,(R Z5986 u4 4),Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z7180,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4604 u102 102),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1469 29),(R Z5620 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2262 12),(R (R Z6724 u4 4) u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3048,(R (R Z7530 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z1091,Z5134,Z1091,Z1091⟩,⟨(R Z1628 u64 64),Z5705,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2523 49),(R Z6826 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3392,Z7703,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1219 20),Z5468,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1937,(R Z5810 u102 102),Z1937,Z1937⟩,⟨(R Z2785 u102 102),(R Z7056 u7 7),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z505,Z4183,Z505,Z505⟩,⟨Z1392,(R Z5553 u102 102),Z1392,Z1392⟩,⟨Z2180,(R (R (R Z6167 u7 7) u64 64) u128 128),Z2180,Z2180⟩,⟨Z2972,Z7309,Z2972,Z2972⟩⟩,⟨⟨(R u20 Z895 20),Z4695,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1491 93),Z5644,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R (R Z6744 u4 4) u7 7),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,(R Z7571 u108 108),Z3082,Z3082⟩⟩,⟨⟨Z1124,Z5155,Z1124,Z1124⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5724 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6849 u4 4) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3462,(R (R Z7731 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1278,Z5495,Z1278,Z1278⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5847,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2831,(R Z7108 u7 7),Z2831,Z2831⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4459,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1412,Z5579,Z1412,Z1412⟩,⟨Z2209,Z6402,Z2209,Z2209⟩,⟨Z2992,Z7362,Z2992,Z2992⟩⟩,⟨⟨Z962,Z5089,Z962,Z962⟩,⟨(R u29 Z1508 29),Z5661,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),(R Z6769 u4 4),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3175,(R (R Z7631 u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨Z1146,Z5182,Z1146,Z1146⟩,⟨Z1765,Z5747,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R (R Z6883 u4 4) u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3534,Z7792,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1187,Z5433,Z1187,Z1187⟩,⟨Z1830,Z5775,Z1830,Z1830⟩,⟨Z2681,(R Z6952 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3860,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1337,Z5521,Z1337,Z1337⟩,⟨(R (R Z2081 u72 72) u103 103),Z5868,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2878,(R Z7147 u7 7),Z2878,Z2878⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4547,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u12 Z1432 12),Z5605,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2247,(R (R (R Z6651 u64 64) u108 108) u128 128),Z2247,Z2247⟩,⟨Z3033,(R Z7505 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),Z5113,(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨(R u29 Z1566 29),Z5693,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R Z6810 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z7672 u64 64) u108 108) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z5454,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R Z1865 u108 108),(R Z5798 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2754,(R (R Z6991 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1360,Z5539,Z1360,Z1360⟩,⟨Z2145,(R (R Z6002 u4 4) u108 108),Z2145,Z2145⟩,⟨(R u113 Z2939 113),Z7215,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4619 u102 102),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1474 29),(R Z5624 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z6730 u4 4) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3052,(R (R Z7538 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z1101,(R Z5139 u102 102),Z1101,Z1101⟩,⟨(R (R Z1632 u16 16) u64 64),Z5711,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6831 u4 4),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3399,Z7707,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1231,Z5472,Z1231,Z1231⟩,⟨Z1946,(R Z5814 u102 102),Z1946,Z1946⟩,⟨(R u39 Z2795 39),(R (R Z7061 u7 7) u108 108),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z509 u76 76),Z4351,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1396,(R Z5557 u102 102),Z1396,Z1396⟩,⟨(R Z2185 u108 108),Z6238,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2978,(R (R Z7319 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z927,Z4702,Z927,Z927⟩,⟨(R u93 Z1495 93),Z5648,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R Z6750 u4 4),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u128 128),Z7578,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1131,(R Z5160 u102 102),Z1131,Z1131⟩,⟨Z1723,Z5735,Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R Z6854 u4 4),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3467,(R Z7748 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u8 Z251 8),Z3765,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u93 Z1292 93),Z5499,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5851,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R Z2837 u103 103),(R Z7112 u7 7),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z568 12),Z4471,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1416 12),Z5585,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2214 u47 47),(R (R Z6448 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2996,Z7375,Z2996,Z2996⟩⟩,⟨⟨(R Z983 u84 84),(R Z5093 u102 102),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1528 93),Z5666,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),(R Z6773 u4 4),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3182 u64 64),(R Z7636 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1155,Z5188,Z1155,Z1155⟩,⟨Z1799,Z5751,Z1799,Z1799⟩,⟨Z2628,(R Z6888 u7 7),Z2628,Z2628⟩,⟨Z3543,(R Z7801 u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z1194,Z5438,Z1194,Z1194⟩,⟨(R Z1840 u4 4),Z5779,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2714 113),Z6966,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 (R (R Z374 u4 4) u7 7) 8) u16 16),Z3873,(R (R u8 (R (R Z374 u4 4) u7 7) 8) u16 16),(R (R u8 (R (R Z374 u4 4) u7 7) 8) u16 16)⟩,⟨Z1345,Z5526,Z1345,Z1345⟩,⟨(R u45 Z2089 45),Z5872,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2887 u128 128),(R (R Z7152 u7 7) u108 108),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z712 80),Z4567,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1446,Z5610,Z1446,Z1446⟩,⟨(R u12 Z2252 12),(R (R Z6713 u4 4) u7 7),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3038,Z7513,Z3038,Z3038⟩⟩,⟨⟨(R u29 Z1051 29),Z5121,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u93 Z1580 93),Z5697,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6817 u4 4) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,Z7689,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3699,Z88,Z88⟩,⟨(R u8 Z1211 8),Z5459,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1869 u108 108),(R Z5802 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2771,Z7022,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z473 12),Z4147,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1383,Z5544,Z1383,Z1383⟩,⟨Z2157,(R (R (R Z6028 u4 4) u64 64) u128 128),Z2157,Z2157⟩,⟨Z2953,Z7239,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4667,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5635,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2315 109),(R (R Z6735 u4 4) u7 7),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3061,(R Z7550 u108 108),Z3061,Z3061⟩⟩,⟨⟨Z1111,Z5146,Z1111,Z1111⟩,⟨(R u80 Z1646 80),Z5715,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2550 113),(R (R (R Z6838 u4 4) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3439,(R (R Z7711 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3737,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5477 u102 102),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),Z5839,(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨(R u39 Z2804 39),(R (R (R Z7067 u7 7) u64 64) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4397,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1404,Z5569,Z1404,Z1404⟩,⟨Z2189,Z6252,Z2189,Z2189⟩,⟨Z2984,Z7332,Z2984,Z2984⟩⟩,⟨⟨(R Z932 u84 84),Z4707,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1500,Z5652,Z1500,Z1500⟩,⟨(R u45 Z2332 45),(R Z6754 u4 4),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z1136,(R Z5164 u102 102),Z1136,Z1136⟩,⟨Z1737,Z5739,Z1737,Z1737⟩,⟨(R u49 Z2591 49),(R (R (R Z6862 u4 4) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3500,Z7754,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3774,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1315,Z5503,Z1315,Z1315⟩,⟨Z2044,Z5856,Z2044,Z2044⟩,⟨Z2843,(R Z7119 u7 7),Z2843,Z2843⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4495,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨Z1420,(R Z5589 u102 102),Z1420,Z1420⟩,⟨Z2232,(R (R Z6490 u64 64) u128 128),Z2232,Z2232⟩,⟨Z3000,(R (R Z7387 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z988,Z5098,Z988,Z988⟩,⟨(R u93 Z1532 93),Z5670,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),(R Z6793 u4 4),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3206 u128 128),Z7644,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z1172 u7 7),Z5192,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R Z1813 u103 103),(R Z5756 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2659,(R (R Z6894 u7 7) u108 108),Z2659,Z2659⟩,⟨Z3570,(R (R Z7811 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35451 ok35451)
