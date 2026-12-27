import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s38143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878294296514854936) (lf 1107976775717486630) (lf 57349)) (node (lf 11068532865973856059428) (lf 7084360455804573614104) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51132727140421) (lf 1080959575597350958) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488242360368) (lf 738668409583337486) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9961593105863866925062) (lf 963862690173468712) (lf 140753461166128) (lf 9961593105863866925062)) (node (lf 16443154611) (lf 6641611579735509680158) (lf 16443154611) (lf 16443154611)) (node (lf 8191327264458147414166) (lf 1008906378532208694) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014103650366) (lf 9076545764274534137878) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10330428900450345598984) (lf 864791188510081078) (lf 1108004268877463622) (lf 10330428900450345598984)) (node (lf 106115288604825) (lf 7379481348182792060968) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925349) (lf 118756382826504) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 1107976775717404704) (lf 3457327) (lf 3457327))) (node (node (lf 100616656707719) (lf 117660831105102) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 100060658843692) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 891787497708060680) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490133) (lf 8560036937906308562980) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1006706695) (lf 963853888912908312) (lf 1062940778772955174) (lf 1006706695)) (node (lf 131403384971407) (lf 864774696439644184) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644899552838074382) (lf 7896026217641687826484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662547) (lf 972878684111699982) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 109955995164716) (lf 1071957873766563896) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 7896017198347805163550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761939) (lf 963875879145537600) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 882787995705966614) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 1080963973643788342) (lf 1099005860212703312) (lf 1302559)) (node (lf 1564851) (lf 7896026211044618059816) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 1107993268392067099) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 118759604289568) (lf 3408183) (lf 3408183))) (node (node (lf 31339370061863) (lf 1080981565829988419) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217821735768226848834) (lf 1008916274136809516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 972885280778911752) (lf 15906726091) (lf 15906726091)) (node (lf 3473761) (lf 828752496758816804) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 878301993499017246) (lf 1062950674377408560) (lf 13355835527)) (node (lf 62126769446959) (lf 1080947480969445400) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 98961281613876) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 1071975468100337678) (lf 974951) (lf 974951))) (node (node (lf 84023517546408279848181778) (lf 819750800632234030) (lf 972886384317087812) (lf 84023517546408279848181778)) (node (lf 9076653868811560468630) (lf 8265006123018195828766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 1008916274136842312) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 140747555340310) (lf 3277079) (lf 3277079))) (node (node (lf 1297071879269629976) (lf 963877535526600768) (lf 140753998905462) (lf 1297071879269629976)) (node (lf 516143) (lf 92364211847208) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 738665108095631368) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 118760543928352) (lf 3522881) (lf 3522881))) (node (node (lf 89464347826477860678582308) (lf 756688303235072024) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 40136939708425) (lf 7084360467899201519662) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 1071931485487497224) (lf 7584211023) (lf 7584211023)) (node (lf 3244399) (lf 8560181053094384680996) (lf 3244399) (lf 3244399)))) (node (node (node (lf 92919001325703) (lf 1008895937332641822) (lf 127550328799280) (lf 92919001325703)) (node (lf 12148170899) (lf 756691604051656734) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 7896071254737473241142) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913337) (lf 1107967979624333334) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615985488007) (lf 1080959579020197934) (lf 1108004268743245892) (lf 100615985488007)) (node (lf 3825639465) (lf 1080950779504345118) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457348688) (lf 117653516222540) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227941) (lf 882795691481792544) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 1008916280780783688) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568160) (lf 900815587817930796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 7305649318299359805448) (lf 15638257831) (lf 15638257831)) (node (lf 3440973) (lf 17181638688) (lf 3440973) (lf 3440973))) (node (node (lf 1044936279962452104) (lf 83568118562840) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502109321) (lf 7379562416274619760686) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957436235950) (lf 738668406630514702) (lf 131957436235950) (lf 131957436235950)) (node (lf 3187075) (lf 1098997067341004836) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 878300893584719896) (lf 8781478932684030279718) (lf 286731)) (node (lf 34637904994343) (lf 7896017195049270280216) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531386436) (lf 1080959575597367342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419363561) (lf 8781388847497343172622) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222791) (lf 1008913530189774888) (lf 972885284000137272) (lf 11745222791)) (node (lf 1098979476296319140) (lf 783713201681711134) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 1080963973643927606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 82468741185558) (lf 17248821441) (lf 17248821441))) (node (node (lf 14563877015) (lf 107214598160438) (lf 9076861042636729712710) (lf 14563877015)) (node (lf 833265998702641304) (lf 6715425583125804515368) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1925351) (lf 108856349032475) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 108856349163552) (lf 3211569) (lf 3211569))) (node (node (lf 127005875364007) (lf 131948912164899) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734143692805) (lf 1008906378532012076) (lf 46734143692805) (lf 46734143692805)) (node (lf 1080992019110461640) (lf 1071931485487235080) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424599) (lf 882795691481890852) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1543626759) (lf 1008913529116033048) (lf 1098997067475222566) (lf 1543626759)) (node (lf 131404458745999) (lf 8265006119719660945432) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412361) (lf 864790089602433076) (lf 53331750412361) (lf 53331750412361)) (node (lf 1108019665060905138) (lf 8781532962685419290638) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 12080840850) (lf 13086867500) (lf 1071975470918910008) (lf 12080840850)) (node (lf 101717107957927) (lf 7379517371482252951582) (lf 101717107957927) (lf 101717107957927)) (node (lf 778315) (lf 963875879145553984) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 891795194960723990) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550798350) (lf 105564055633984) (lf 1099008059235991632) (lf 86441664369572614550798350)) (node (lf 4362575925) (lf 864783492532666408) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 1108015258624950299) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1098979471933243424) (lf 3359035) (lf 3359035))) (node (node (lf 57728185999399) (lf 711652306961285144) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821735768159698950) (lf 117653516156972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 9076680864566774104072) (lf 1941613) (lf 1941613)) (node (lf 3162467) (lf 9002839860469435924516) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 891820483057057840) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 1008889885857841176) (lf 62126769446953) (lf 62126769446953)) (node (lf 102158438002440724053245970) (lf 1080962874132234292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 9076861011850404134926) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301523) (lf 900815593925050414) (lf 9076689904751377694788) (lf 87421443301523)) (node (lf 31339772813337) (lf 900806792530427934) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376054863) (lf 1008916274136858696) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 140751985098774) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 1080969474624847936) (lf 1153052362060709992) (lf 303139)) (node (lf 12953575583) (lf 92364614516776) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 882780298318970888) (lf 7986815079) (lf 7986815079)) (node (lf 3293509) (lf 1107994367903711264) (lf 3293509) (lf 3293509))) (node (node (lf 101716168335497) (lf 7379454317788934766616) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 810743596075876398) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960495) (lf 1071975467697684488) (lf 7449960495) (lf 7449960495)) (node (lf 3408241) (lf 9076689887159191650340) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13490135177) (lf 1080950779504255006) (lf 127557845188656) (lf 13490135177)) (node (lf 8929043885775664726162) (lf 8855193846986918133790) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12617996332616565440534) (lf 900819986267308086) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716105818168) (lf 6789140491931134230550) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 6715326495144419672198) (lf 878307492533633076) (lf 9076861041537218084932) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 8265105202209998159902) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401323032608) (lf 1080987063388209228) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260711) (lf 1044925280483049504) (lf 3260711) (lf 3260711))) (node (node (lf 98967322140834) (lf 5637767235) (lf 98967322140834) (lf 98967322140834)) (node (lf 141300197744825) (lf 963865983540641836) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781959) (lf 9076536749378697986056) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 140753058463776) (lf 3408207) (lf 3408207))) (node (node (lf 3154468875) (lf 1080947480969183256) (lf 3154468875) (lf 3154468875)) (node (lf 972888033719779464) (lf 7896071250339426730030) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856946257) (lf 891790796242812942) (lf 62129856946257) (lf 62129856946257)) (node (lf 3383707) (lf 8781695104366632828964) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 878307490654584856) (lf 882796791798988838) (lf 1597575)) (node (lf 25841409253391) (lf 7379517368183718068248) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 8265105211006091182126) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 8781397854696597929998) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171593) (lf 95668450738220) (lf 972886383511781432) (lf 1171593)) (node (lf 31339772698647) (lf 8264925058224903012382) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622395033) (lf 900825483691229248) (lf 123709622395033) (lf 123709622395033)) (node (lf 3187075) (lf 7305739397988488773654) (lf 3187075) (lf 3187075))) (node (node (lf 12416393353) (lf 963870381587324982) (lf 127557845188688) (lf 12416393353)) (node (lf 499763) (lf 810740297138339880) (lf 499763) (lf 499763)) (node (lf 1990891) (lf 135247849324571) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 129749620228128) (lf 3326259) (lf 3326259))) (node (node (lf 8486285992611741450374) (lf 123151745450051) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 105558351282220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110232232) (lf 7305739390291907379208) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440987) (lf 1044925280483147812) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764917767) (lf 756694358199435294) (lf 9076861025044543668262) (lf 4764917767)) (node (lf 1071961176664260750) (lf 900803493995544600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418185) (lf 8265006135112823734324) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852564533) (lf 8781541969884674048014) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044108140551) (lf 123156241842220) (lf 8781695115361749106744) (lf 17044108140551)) (node (lf 135802102669479) (lf 7896026205547059920926) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955020955674) (lf 1008911876090396736) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3522827) (lf 8781541974282720559126) (lf 3522827) (lf 3522827))) (node (node (lf 122056462221454) (lf 105564055650368) (lf 140753998102608) (lf 122056462221454)) (node (lf 4362592311) (lf 8265006128515753967656) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 675614714117668872) (lf 15906709733) (lf 15906709733)) (node (lf 3506491) (lf 107757508788256) (lf 3506491) (lf 3506491))) (node (node (lf 57727649128485) (lf 7084261376612771282968) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575462789314) (lf 117653516173356) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 59930162339885) (lf 8560181037701221892104) (lf 59930162339885) (lf 59930162339885)) (node (lf 3178857) (lf 882795692287361060) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740205143286557491204) (lf 86866519416862) (lf 1062957271447273520) (lf 9740205143286557491204)) (node (lf 11216124835161333661736) (lf 8855446045267516456984) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 64327135158341) (lf 1080962874132299828) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805189939383) (lf 82466593570838) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985504407) (lf 95662746656814) (lf 1062957271447371844) (lf 100615985504407)) (node (lf 4362543159) (lf 86866653708318) (lf 4362543159) (lf 4362543159)) (node (lf 6375989279) (lf 1080973869248577608) (lf 6375989279) (lf 6375989279)) (node (lf 3473695) (lf 1153051257046138902) (lf 3473695) (lf 3473695))) (node (node (lf 1351843) (lf 109964249628744) (lf 1153052362329145452) (lf 1351843)) (node (lf 864796144030826654) (lf 963862685006069800) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927751) (lf 1044909887320227848) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 129749620490272) (lf 3227975) (lf 3227975))) (node (node (lf 128105521160357) (lf 8264898033328603856920) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101532530700077023300) (lf 7084369475098456277038) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449731119) (lf 1153049057083326472) (lf 7449731119) (lf 7449731119)) (node (lf 3506545) (lf 1062939679261327396) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9814001136677396004875) (lf 819747502097350696) (lf 1062977062656868400) (lf 9814001136677396004875)) (node (lf 11363464596172608782372) (lf 864777994169057310) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 119311441748167) (lf 8855337975369133785142) (lf 119311441748167) (lf 119311441748167)) (node (lf 17181868268) (lf 8560027923010472411158) (lf 17181868268) (lf 17181868268))) (node (node (lf 7896026205551489900678) (lf 98961684193332) (lf 1044943972181082182) (lf 7896026205551489900678)) (node (lf 101717107974313) (lf 819747494782402600) (lf 101717107974313) (lf 101717107974313)) (node (lf 17181712606) (lf 1008923970718318670) (lf 17181712606) (lf 17181712606)) (node (lf 3457321) (lf 91262686642208) (lf 3457321) (lf 3457321))) (node (node (lf 1368103) (lf 123156241842252) (lf 1368103) (lf 1368103)) (node (lf 17181450430) (lf 98961147199532) (lf 17181450430) (lf 17181450430)) (node (lf 7584161895) (lf 7231871349203642138632) (lf 7584161895) (lf 7584161895)) (node (lf 3211601) (lf 140753461166112) (lf 3211601) (lf 3211601))) (node (node (lf 59926672416811) (lf 7379481339386699038744) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874296242312) (lf 900815588220796974) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129856716849) (lf 1071934784021987342) (lf 62129856716849) (lf 62129856716849)) (node (lf 3506559) (lf 9076861023945032040484) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 2483101701) (lf 83568118751256) (lf 9076689888258703278118) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 7896026202248525037592) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197556295) (lf 7379517383576880857140) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 1107963581577953294) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237139) (lf 100066497314860) (lf 1153030368606601272) (lf 1237139)) (node (lf 65424633258023) (lf 7379508364282998194206) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311374549144) (lf 8265042170506912530496) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326211) (lf 8781478923887937257494) (lf 3326211) (lf 3326211))) (node (node (lf 972878684850667656) (lf 1008906378532118582) (lf 135254426697808) (lf 972878684850667656)) (node (lf 516139) (lf 7084369471799921393704) (lf 516139) (lf 516139)) (node (lf 1990819) (lf 135247849455643) (lf 1990819) (lf 1990819)) (node (lf 3473717) (lf 17180262432) (lf 3473717) (lf 3473717))) (node (node (lf 26940786663461) (lf 131954482479188) (lf 26940786663461) (lf 26940786663461)) (node (lf 125357748953282) (lf 109956263641132) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315742795) (lf 8707691939896383438856) (lf 7315742795) (lf 7315742795)) (node (lf 3318163) (lf 1107975676205858852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 878297595452440606) (lf 891813885987192880) (lf 11208302727)) (node (lf 35737416622125) (lf 83568118824984) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 900818887158333492) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16443547829) (lf 1062927584633421838) (lf 16443547829) (lf 16443547829))) (node (node (lf 47832447000599) (lf 131948912074796) (lf 9076861034940148318264) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 864777994974527518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 8855446067257749012544) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 1044917583902015510) (lf 3260687) (lf 3260687))) (node (node (lf 35736342749209) (lf 105558753960000) (lf 1108016364713328750) (lf 35736342749209)) (node (lf 4228309039) (lf 900812290088566824) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 675614716265152520) (lf 16443613413) (lf 16443613413)) (node (lf 3408193) (lf 1071964470836232224) (lf 3408193) (lf 3408193))) (node (node (lf 31339370061833) (lf 711652309645639704) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575395639430) (lf 1008923970718318636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957302051044) (lf 1153030365385375752) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342697) (lf 9002893903664964468772) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9740205152083657170948) (lf 86867056287774) (lf 1044943972181000240) (lf 9740205152083657170948)) (node (lf 7717953587) (lf 6715371534432717832222) (lf 7717953587) (lf 7717953587)) (node (lf 1531287650685304900) (lf 7379562420672666271798) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1112522164304265398) (lf 118757322391574) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782161559) (lf 1008901980485435427) (lf 140750642348100) (lf 118209782161559)) (node (lf 35737953542185) (lf 1080950779504328734) (lf 35737953542185) (lf 35737953542185)) (node (lf 14967038111) (lf 5637783628) (lf 14967038111) (lf 14967038111)) (node (lf 3244321) (lf 1153056754604359702) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 963880282359513160) (lf 1153056760912593012) (lf 1351717)) (node (lf 35738221944865) (lf 8855401018067335692328) (lf 35738221944865) (lf 35738221944865)) (node (lf 6912794663) (lf 140746615422984) (lf 6912794663) (lf 6912794663)) (node (lf 3375433) (lf 127557845188640) (lf 3375433) (lf 3375433))) (node (node (lf 1044936279962468516) (lf 819738698689380376) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906183) (lf 819750795330633774) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957436268774) (lf 6051207674188580175886) (lf 131957436268774) (lf 131957436268774)) (node (lf 3408249) (lf 140748494864420) (lf 3408249) (lf 3408249)))) (node (node (node (lf 25840603750407) (lf 107213658619944) (lf 1071986461069115440) (lf 25840603750407)) (node (lf 11363716799950966136868) (lf 86867056099358) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415303) (lf 1008906378532192310) (lf 135804250415303) (lf 135804250415303)) (node (lf 1999084) (lf 747680004737122326) (lf 1999084) (lf 1999084))) (node (node (lf 31337759301641) (lf 1008905279020490804) (lf 140750776565830) (lf 31337759301641)) (node (lf 101717107875993) (lf 963862685005742120) (lf 101717107875993) (lf 101717107875993)) (node (lf 942181) (lf 1080987063388209236) (lf 942181) (lf 942181)) (node (lf 3457325) (lf 118758396182560) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120682653817520134) (lf 131954482479180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 1008905279020367916) (lf 614467) (lf 614467)) (node (lf 7584161833) (lf 8560036922513145774088) (lf 7584161833) (lf 7584161833)) (node (lf 3375445) (lf 6789149506826970382372) (lf 3375445) (lf 3375445))) (node (node (lf 11068316686594672508964) (lf 7895990173451506008088) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5167996939) (lf 95662746730542) (lf 5167996939) (lf 5167996939)) (node (lf 62129454063665) (lf 738668407435853838) (lf 62129454063665) (lf 62129454063665)) (node (lf 734173610880778264) (lf 891803990382477350) (lf 734173610880778264) (lf 734173610880778264)))))) (node (node (node (node (node (lf 90119) (lf 89620398571544) (lf 140748628820006) (lf 90119)) (node (lf 11068532865974057410596) (lf 7379508360984463310872) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59928820162629) (lf 95663149400110) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312604388730732592) (lf 972867688995258382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961593105864873598986) (lf 1008898681950502947) (lf 140753998102576) (lf 9961593105864873598986)) (node (lf 12416622757) (lf 6715398556030482104350) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061571222) (lf 1080963973643878454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720439936224313406) (lf 1153012774138593302) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1261038684137005064) (lf 900827140072210486) (lf 140751985492038) (lf 1261038684137005064)) (node (lf 7084382990303170461848) (lf 783718699374067752) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1990885) (lf 1107960283042897928) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 140748628738080) (lf 3506479) (lf 3506479))) (node (node (lf 127005875314855) (lf 123151745400867) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 100060793061420) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 74772159791112) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539285) (lf 9076545771971115532324) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1543577607) (lf 963877532842246168) (lf 140748629082150) (lf 1543577607)) (node (lf 105015105872015) (lf 864774696573861912) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523156041) (lf 8264961099116549947444) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 8781478919489890746382) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253523) (lf 109964249595948) (lf 1107986671322398776) (lf 1253523)) (node (lf 93696104730989123407855638) (lf 8264952079822667284510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 1008911876090331200) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 8560172038198548529174) (lf 3211529) (lf 3211529))) (node (node (lf 18144022421519) (lf 900825489529700416) (lf 1108013059601662032) (lf 18144022421519)) (node (lf 1564843) (lf 8264961092519480180776) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 140750642249755) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 1044936275599491104) (lf 3424567) (lf 3424567))) (node (node (lf 26940786663433) (lf 1080987063388209219) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 1080973869248479276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 8560172030501967134728) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 972878685588095012) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 864777994168983582) (lf 1071957873766367280) (lf 11208417415)) (node (lf 35737416605737) (lf 963853888912998424) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 98961684267060) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 1098997065864609806) (lf 974935) (lf 974935))) (node (node (lf 84023517546404981246148614) (lf 864786790262095907) (lf 8560181070686570725444) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 8855301933377975222302) (lf 1515577) (lf 1515577)) (node (lf 6510338127) (lf 1080973869248512072) (lf 6510338127) (lf 6510338127)) (node (lf 3375385) (lf 1044953870872936470) (lf 3375385) (lf 3375385))) (node (node (lf 1297089471455674392) (lf 1008911880586788928) (lf 8781713156148537688168) (lf 1297089471455674392)) (node (lf 516127) (lf 92364614500392) (lf 516127) (lf 516127)) (node (lf 15369543845) (lf 747672307484590088) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 1044943972181000224) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 6641584554839210524696) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 7379508373079091216430) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584210991) (lf 1107960283043332104) (lf 7584210991) (lf 7584210991)) (node (lf 3285391) (lf 8707755005684329529380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370119) (lf 1008893184392585246) (lf 129749620490288) (lf 110511187370119)) (node (lf 16308936883) (lf 756691604454309918) (lf 16308936883) (lf 16308936883)) (node (lf 52232641372183) (lf 8265006136212335362102) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986815033) (lf 140747554947094) (lf 7986815033) (lf 7986815033))) (node (node (lf 118208171532423) (lf 1080959575597277230) (lf 140751985475652) (lf 118208171532423)) (node (lf 3825639449) (lf 963857187447930910) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457348640) (lf 131948912214092) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162407) (lf 891802890870751264) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414894044227608610) (lf 1080973874818842696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806208975238779502624) (lf 95662612267052) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16577847527) (lf 738665111048454152) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 1062977062656868384) (lf 3457357) (lf 3457357))) (node (node (lf 1400875) (lf 83568521216024) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 864786791067549742) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877742) (lf 747675606019473422) (lf 131407344877742) (lf 131407344877742)) (node (lf 3219847) (lf 1108004266595762212) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752580083736) (lf 9076626837863919976486) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 8264952076524132401176) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285802504266) (lf 963865983540953134) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 141303419347177) (lf 9002749776382260445198) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745353871) (lf 1080956280485314600) (lf 8560172056890246201400) (lf 11745353871)) (node (lf 1499191) (lf 783713201815928862) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 8265105215404137693238) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303419248833) (lf 1071939182068629526) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 101715094462601) (lf 100061195821110) (lf 9076870049835984470086) (lf 101715094462601)) (node (lf 864792845495894168) (lf 7084360464600666636328) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990887) (lf 5368971291) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 5369102368) (lf 3244337) (lf 3244337))) (node (node (lf 127005338427527) (lf 131954482479182) (lf 127005338427527) (lf 127005338427527)) (node (lf 55531042086981) (lf 1080963973643681836) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080992019110461608) (lf 1107960283043069960) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490135) (lf 891802890870849572) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617368583) (lf 1080947480969109528) (lf 1108004266729979942) (lf 2617368583)) (node (lf 855780147877691534) (lf 8855301930079440338968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434569) (lf 864790089736650804) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 1153029266276384782) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 5637693484) (lf 1098997068683182136) (lf 1237015)) (node (lf 105015777091751) (lf 819741998700740638) (lf 105015777091751) (lf 105015777091751)) (node (lf 778267) (lf 1008911876090347584) (lf 778267) (lf 778267)) (node (lf 3391755) (lf 972886381230080022) (lf 3391755) (lf 3391755))) (node (node (lf 86441664369572064459407374) (lf 105558217089088) (lf 1108015258624950352) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 864783492666884136) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 1108016358136594459) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 1107986671322202144) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241161) (lf 6420178589958019465240) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 123151745384492) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722712109) (lf 1153029265873731592) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195235) (lf 9076626836764408348708) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 900809546275553310) (lf 107757508788272) (lf 1122313)) (node (lf 11215908654132681343016) (lf 1080947480969510936) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16309215443) (lf 963869282075787316) (lf 16309215443) (lf 16309215443)) (node (lf 65428660084791) (lf 9076870019049658892302) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100615582834835) (lf 900827139535339566) (lf 1153030369411907652) (lf 100615582834835)) (node (lf 3825655861) (lf 7896107270340352737310) (lf 3825655861) (lf 3825655861)) (node (lf 778327) (lf 1080973869248528456) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 9076843001849941131286) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 1080969471201927232) (lf 1153056760107286632) (lf 319523)) (node (lf 12819292335) (lf 963862685006020648) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 891787497707929608) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 140750776483872) (lf 3342661) (lf 3342661))) (node (node (lf 128105521160359) (lf 756688305382555672) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 7896017207143898185774) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076637231) (lf 140751984984072) (lf 61030076637231) (lf 61030076637231)) (node (lf 3441009) (lf 1153030367264423972) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13490266249) (lf 92369915838504) (lf 130856380121136) (lf 13490266249)) (node (lf 1482805) (lf 783713199668428830) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 900819986669961270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105719864) (lf 7305649325995941199894) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 7895918115861830975622) (lf 900818892459933748) (lf 9076870048736472842308) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 8855401012569777553438) (lf 3825541145) (lf 3825541145)) (node (lf 141302345490649) (lf 117653516222542) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 1098968476816801824) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682362613922) (lf 13086916684) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12953567416) (lf 1008901980485435436) (lf 12953567416) (lf 12953567416)) (node (lf 16577781927) (lf 1153011673687425032) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 1071986461069115424) (lf 3457359) (lf 3457359))) (node (node (lf 15772016811) (lf 6641611576436974796824) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 8265006131814288850990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856946225) (lf 78070694543374) (lf 62129856946225) (lf 62129856946225)) (node (lf 3408255) (lf 9003056033251550101540) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335443) (lf 900827138058944536) (lf 972885282792177702) (lf 1335443)) (node (lf 61026049810471) (lf 819738700165857304) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806791) (lf 8855401021365870575662) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753663541480) (lf 1153012773601722382) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1163400) (lf 98966985670700) (lf 8560181064089500958776) (lf 1163400)) (node (lf 65424767508519) (lf 8855220868584682405918) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687688) (lf 900825483825446976) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195139) (lf 828744800177422358) (lf 3195139) (lf 3195139))) (node (node (lf 14563877001) (lf 963877534855512118) (lf 129756868477008) (lf 14563877001)) (node (lf 499755) (lf 810740297540993064) (lf 499755) (lf 499755)) (node (lf 1925315) (lf 17180131355) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 130849266073632) (lf 3375413) (lf 3375413))) (node (node (lf 8486322021408760414342) (lf 123158389325908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125357748953282) (lf 105558753935404) (lf 125357748953282) (lf 125357748953282)) (node (lf 1080992018976014504) (lf 828737103596027912) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473755) (lf 1062939679261065252) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4765048839) (lf 89620801224734) (lf 9076870032243798425638) (lf 4765048839)) (node (lf 1071961176664227982) (lf 7896107267041817853976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 8855301945472603127860) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852433461) (lf 1153030365788028942) (lf 7852433461) (lf 7852433461))) (node (node (lf 30238650343447) (lf 123151745310764) (lf 9076843020541638803512) (lf 30238650343447)) (node (lf 135802102669463) (lf 8264961087021922041886) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 1080969471202066496) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 9076689879462610255894) (lf 3162383) (lf 3162383))) (node (node (lf 122058542669974) (lf 105558351306816) (lf 1062977069904658536) (lf 122058542669974)) (node (lf 4362592303) (lf 8855301938875533361192) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 6789077433839769534472) (lf 16443580645) (lf 16443580645)) (node (lf 3522875) (lf 118760409694240) (lf 3522875) (lf 3522875))) (node (node (lf 31338833158153) (lf 7379409281792660979736) (lf 31338833158153) (lf 31338833158153)) (node (lf 963880284776317062) (lf 123151745400876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13429734148749317144652) (lf 8707754990291166740488) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211625) (lf 972885282657959972) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740205152082650513412) (lf 107212987531294) (lf 1071964470836232240) (lf 9740205152082650513412)) (node (lf 1466419) (lf 756691601769955358) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 8265105214304626065460) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805928259798) (lf 882787994900365334) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171548823) (lf 107214061289518) (lf 1071964470836330564) (lf 118208171548823)) (node (lf 31339772715033) (lf 86867056361502) (lf 31339772715033) (lf 31339772715033)) (node (lf 778271) (lf 8265105225299742343240) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 9076870023447705403414) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 109964249645128) (lf 9076897092324469669996) (lf 1368227)) (node (lf 1581121) (lf 1008898681950863400) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1062924286098145288) (lf 7449927719) (lf 7449927719)) (node (lf 3260743) (lf 130849266335776) (lf 3260743) (lf 3260743))) (node (node (lf 128104447385737) (lf 8855193843688383250456) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 7379517380278345973806) (lf 119310502125765) (lf 119310502125765)) (node (lf 110620845065368920025317422) (lf 9076861008551869251592) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3277173) (lf 1071946878650286116) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1171471) (lf 864783498371137576) (lf 1071984262045827120) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 900806791724892190) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 100060793241654) (lf 122610110881991) (lf 122610110881991)) (node (lf 17181868268) (lf 8781388851895389683734) (lf 17181868268) (lf 17181868268))) (node (node (lf 1253401) (lf 107214463991860) (lf 1062958370958999622) (lf 1253401)) (node (lf 101717107974297) (lf 864783491727196200) (lf 101717107974297) (lf 101717107974297)) (node (lf 17181712600) (lf 1080981565829988430) (lf 17181712600) (lf 17181712600)) (node (lf 3375405) (lf 828753594659684384) (lf 3375405) (lf 3375405))) (node (node (lf 30239724216359) (lf 123151745384515) (lf 30239724216359) (lf 30239724216359)) (node (lf 17181450424) (lf 98961281417260) (lf 17181450424) (lf 17181450424)) (node (lf 7584161893) (lf 7305658325498614562824) (lf 7584161893) (lf 7584161893)) (node (lf 3244369) (lf 1108019656671526944) (lf 3244369) (lf 3244369))) (node (node (lf 59926403964965) (lf 783709903146827800) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 900815588623450158) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 1107963581577822222) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539327) (lf 9076870031144286797860) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 4630585349) (lf 107212584894488) (lf 1153030367398641702) (lf 4630585349)) (node (lf 91277957943849737030778894) (lf 8264961083723387158552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197523471) (lf 819754093328646196) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986896979) (lf 140747018207246) (lf 7986896979) (lf 7986896979))) (node (node (lf 1466515) (lf 105564055535660) (lf 118759604486200) (lf 1466515)) (node (lf 34638307581975) (lf 810734799445983262) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 8855337980866691924032) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 9076626829067826954262) (lf 3449251) (lf 3449251))) (node (node (lf 253979) (lf 1008913531129298998) (lf 17181638736) (lf 253979)) (node (lf 516123) (lf 7379517376979811090472) (lf 516123) (lf 516123)) (node (lf 8929278100447367282850) (lf 891820483057057819) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506485) (lf 882806686598234144) (lf 3506485) (lf 3506485))) (node (node (lf 31338833174565) (lf 1008923970718318659) (lf 31338833174565) (lf 31338833174565)) (node (lf 15302435010) (lf 109956397858860) (lf 15302435010) (lf 15302435010)) (node (lf 7315742763) (lf 8781478916191355863048) (lf 7315742763) (lf 7315742763)) (node (lf 3375457) (lf 140748494602276) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355786375) (lf 878300893987373086) (lf 101160438923312) (lf 13355786375)) (node (lf 62125695688749) (lf 83568521478168) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226540220488) (lf 7896107282434980642868) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 134706416615604) (lf 1071934784022380558) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 30238650327059) (lf 131954482479148) (lf 9076870042139403075640) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 864777995108745246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 109956397891656) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 1062931982679932950) (lf 3326223) (lf 3326223))) (node (node (lf 53328528793625) (lf 107215269298240) (lf 140753462034542) (lf 53328528793625)) (node (lf 4228309023) (lf 7896107275837910876200) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 8559964864919107715080) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 1107993268392067104) (lf 3440961) (lf 3440961))) (node (node (lf 57728186064937) (lf 7895918115857467949080) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 1080981565829988396) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 118756383260680) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 9076680879959936892964) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10268778631) (lf 107212987596830) (lf 1062958370958917680) (lf 10268778631)) (node (lf 7717969971) (lf 7084306415907579953182) (lf 7717969971) (lf 7717969971)) (node (lf 1531287651155091524) (lf 864791189114060854) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 135805122822326) (lf 1044917583901622294) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615985488019) (lf 1008901984982138926) (lf 1044953873959944260) (lf 100615985488019)) (node (lf 35737953542169) (lf 86867056377886) (lf 35737953542169) (lf 35737953542169)) (node (lf 123160269340830) (lf 117653516173388) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277089) (lf 747687700647411744) (lf 3277089) (lf 3277089))) (node (node (lf 29140078370853) (lf 963880277192015939) (lf 29140078370853) (lf 29140078370853)) (node (lf 35737953509409) (lf 8855446054063609479208) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463)) (node (lf 3490121) (lf 129756868476960) (lf 3490121) (lf 3490121))) (node (node (lf 1044928033423917192) (lf 864774695634173976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125705) (lf 7896026214343152943150) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080995317913796782) (lf 8781325797102559870990) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3424633) (lf 1044953871812460580) (lf 3424633) (lf 3424633)))) (node (node (node (lf 43432789794823) (lf 92369916117032) (lf 1108015258624950320) (lf 43432789794823)) (node (lf 101716973740197) (lf 963857187447603230) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1080963973643862070) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652382) (lf 7305658333195195957270) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31338296188937) (lf 1008913530995081268) (lf 1044953874094161990) (lf 31338296188937)) (node (lf 106115288703145) (lf 1008898681950535720) (lf 106115288703145) (lf 106115288703145)) (node (lf 827427) (lf 8855446079352376918102) (lf 827427) (lf 827427)) (node (lf 3506477) (lf 1044926379994693664) (lf 3506477) (lf 3506477))) (node (node (lf 88859811120685952352403462) (lf 5637783619) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 1080962874132037676) (lf 680003) (lf 680003)) (node (lf 7047028777) (lf 1153012773199069192) (lf 7047028777) (lf 7047028777)) (node (lf 3391829) (lf 7305658340891777351716) (lf 3391829) (lf 3391829))) (node (node (lf 90673421238059478307651620) (lf 8264925054926368129048) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214667) (lf 95663149383726) (lf 5302214667) (lf 5302214667)) (node (lf 13577312605488510992464) (lf 6789140487533087719438) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 711652308504789016) (lf 91264834207782) (lf 711652308504789016) (lf 711652308504789016)))))) (node (node (node (node (node (lf 155655) (lf 783709901133471768) (lf 972878685722312742) (lf 155655)) (node (lf 1433647) (lf 810731500911099928) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 963865983540903982) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192107241) (lf 8560027918612425900046) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593105864873598982) (lf 1008898686447255592) (lf 7305793459875714990136) (lf 9961593105864873598982)) (node (lf 16443187381) (lf 7084333437505344225310) (lf 16443187381) (lf 16443187381)) (node (lf 9076770979996205891734) (lf 963870381587464246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248952545) (lf 828744798566744086) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893321) (lf 100060658950198) (lf 8707908146763358076998) (lf 10268893321)) (node (lf 864792845495992488) (lf 8264925063722461151272) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1876163) (lf 3221487643) (lf 1876163) (lf 1876163)) (node (lf 3522863) (lf 101158828245024) (lf 3522863) (lf 3522863))) (node (node (lf 127004935774343) (lf 123151745400899) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 100061195714604) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 118756382998536) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359063) (lf 1153012775078117412) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 1008895936929988632) (lf 1044953871946678310) (lf 2617319431)) (node (lf 131404458746023) (lf 864774696976515096) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412365) (lf 8855256909476329340980) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880275) (lf 1153022669206519822) (lf 16577880275) (lf 16577880275))) (node (node (lf 1482899) (lf 10939383852) (lf 140749837041720) (lf 1482899)) (node (lf 93696104703966975552176150) (lf 8855247890182446678046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761883) (lf 1080969471202000960) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 8707745990788493377558) (lf 3227913) (lf 3227913))) (node (node (lf 86441664234464075638292494) (lf 900825483422752832) (lf 140753058463824) (lf 86441664234464075638292494)) (node (lf 1466539) (lf 8855256902879259574312) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 118760543928347) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 1062950674377408544) (lf 3506487) (lf 3506487))) (node (node (lf 57727649128487) (lf 1080987068958376032) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217785703672605851654) (lf 5235114028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 8707745983091911983112) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 8560118002699601379364) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 864780749256523806) (lf 1107986671322202160) (lf 13355901063)) (node (lf 62125695672361) (lf 1008889885857792024) (lf 62125695672361) (lf 62125695672361)) (node (lf 7718215763) (lf 963869282075770932) (lf 7718215763) (lf 7718215763)) (node (lf 974903) (lf 1108004265119367182) (lf 974903) (lf 974903))) (node (node (lf 84023517546408279848181766) (lf 864786796906020910) (lf 8707755023276515573828) (lf 84023517546408279848181766)) (node (lf 35737953558581) (lf 900806791993557022) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 109956800561224) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 1071975468637208598) (lf 3408153) (lf 3408153))) (node (node (lf 10625756967207516225560) (lf 1008911876090257472) (lf 9076861061328427384936) (lf 10625756967207516225560)) (node (lf 12953575607) (lf 1008898681950797864) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 74770012176392) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 1062958370958917664) (lf 3195205) (lf 3195205))) (node (node (lf 92919941079177) (lf 6715371531134182948888) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 810743595539005486) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856700463) (lf 140746615816200) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342703) (lf 8781541981979301953572) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110512261111943) (lf 1008913529518686238) (lf 130849266335792) (lf 110512261111943)) (node (lf 12282388627) (lf 7895963155152276619294) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 8855301946572114755638) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 6125057705276382412822) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782210711) (lf 878301994975412276) (lf 8707908145663846449220) (lf 118209782210711)) (node (lf 35737953443865) (lf 1008893184392724510) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600452128) (lf 1008923970718318668) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211559) (lf 90165322481696) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 5235114051) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238511067168) (lf 95662746484780) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040911047) (lf 972867688592605192) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 1071984262045827104) (lf 3490125) (lf 3490125))) (node (node (lf 3154485291) (lf 963853888912719896) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 864786791201767470) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974385) (lf 78068547059726) (lf 1974385) (lf 1974385)) (node (lf 3416479) (lf 140751985213476) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 864780748853870616) (lf 1153022670817132582) (lf 1204359)) (node (lf 61026184060967) (lf 8855247886883911794712) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153092) (lf 1008901980485746734) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1153054011731837160) (lf 9076536752677232869390) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96217938911367) (lf 1080971124227833896) (lf 1153029269094957112) (lf 96217938911367)) (node (lf 31339772796967) (lf 783713202218582046) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 8855401025763917086774) (lf 123709622509721) (lf 123709622509721)) (node (lf 141303352131776) (lf 1107967979624464406) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 119307280507017) (lf 963870381587218467) (lf 1153052359779008582) (lf 119307280507017)) (node (lf 864792845361676440) (lf 7379508369780556333096) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1892547) (lf 14495776795) (lf 1892547) (lf 1892547)) (node (lf 3309873) (lf 14495907872) (lf 3309873) (lf 3309873))) (node (node (lf 6715398561535624495238) (lf 117653516222531) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412128261) (lf 900825483422728236) (lf 46734412128261) (lf 46734412128261)) (node (lf 8855486620552901755048) (lf 140746615554056) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359067) (lf 90165322580004) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764852231) (lf 1080947480969371672) (lf 140751985229862) (lf 4764852231)) (node (lf 1071961176664260774) (lf 900803493458673688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192783) (lf 864790090139303988) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679253) (lf 972886380693209102) (lf 7852679253) (lf 7852679253))) (node (node (lf 17044108140563) (lf 117658683621420) (lf 1108004267937939512) (lf 17044108140563)) (node (lf 135802505339063) (lf 819741998834958366) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 1080969471202017344) (lf 680011) (lf 680011)) (node (lf 3457291) (lf 8560181045397803286550) (lf 3457291) (lf 3457291))) (node (node (lf 105014031999119) (lf 107215269232704) (lf 140753326932048) (lf 105014031999119)) (node (lf 4094074925) (lf 864783493069537320) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 675614713043927048) (lf 7852564517) (lf 7852564517)) (node (lf 3440955) (lf 140749836845088) (lf 3440955) (lf 3440955))) (node (node (lf 31339370061861) (lf 6641539518842936737816) (lf 31339370061861) (lf 31339370061861)) (node (lf 118210990497927) (lf 131948912148524) (lf 118210990497927) (lf 118210990497927)) (node (lf 59930564993069) (lf 891787498379329544) (lf 59930564993069) (lf 59930564993069)) (node (lf 3309923) (lf 1153022670682914852) (lf 3309923) (lf 3309923)))) (node (node (node (lf 22541666164743) (lf 900806791725080606) (lf 118760409694256) (lf 22541666164743)) (node (lf 11216124826914795126824) (lf 8265105198911463276568) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134419) (lf 1008905279020580916) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1153052356020912142) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879251) (lf 95668450983982) (lf 118760409792580) (lf 118207768879251)) (node (lf 35737953558569) (lf 8265042151815214858270) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054815) (lf 963880277192114248) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 1153049058022850582) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 1080971125838446656) (lf 9003083094431732973676) (lf 352291)) (node (lf 12819292319) (lf 1008898681950814248) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 74772159660040) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 14496170016) (lf 3162439) (lf 3162439))) (node (node (lf 128104447402121) (lf 756688305516773400) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 8264952088618760306734) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927759) (lf 8707908112678497615880) (lf 7449927759) (lf 7449927759)) (node (lf 3457393) (lf 118758262308900) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900812294652502150) (lf 783718705078321192) (lf 135254426697776) (lf 900812294652502150)) (node (lf 31339638579237) (lf 810734797835304990) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248573974) (lf 7896107283534492270646) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206715971502136) (lf 738672807629848598) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 7896026205551489900690) (lf 900827139937992756) (lf 1153052359644790852) (lf 7896026205551489900690)) (node (lf 94298575369917379513745432) (lf 8855446048566051340318) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101313240) (lf 123151745450062) (lf 15101313240) (lf 15101313240)) (node (lf 3326247) (lf 1107975676205760544) (lf 3326247) (lf 3326247))) (node (node (lf 125355601207458) (lf 117653516156995) (lf 125355601207458) (lf 125355601207458)) (node (lf 140750441922744) (lf 864790088797028396) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 747672308155727880) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 1108015258624950304) (lf 3539279) (lf 3539279))) (node (node (lf 128654538793122) (lf 6715398552731947221016) (lf 128654538793122) (lf 128654538793122)) (node (lf 8560262138234951729288) (lf 8855301942174068244526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856913489) (lf 118756785520654) (lf 62129856913489) (lf 62129856913489)) (node (lf 3441023) (lf 9076843009546522525732) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597587) (lf 83567984533528) (lf 891803991053746214) (lf 1597587)) (node (lf 61026049777679) (lf 819738700300075032) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 8855446057362144362542) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753663525096) (lf 78070694674446) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1204243) (lf 107214463729708) (lf 8781541992974418231352) (lf 1204243)) (node (lf 65424767508503) (lf 6715425577628246376478) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008925627905540248) (lf 900825484228100160) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3219847) (lf 972878684648570902) (lf 3219847) (lf 3219847))) (node (node (lf 14564139161) (lf 1008906378532012067) (lf 130856380121168) (lf 14564139161)) (node (lf 499739) (lf 7896017203845363302440) (lf 499739) (lf 499739)) (node (lf 1925283) (lf 90165322481691) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 134148203610144) (lf 3391797) (lf 3391797))) (node (node (lf 8486322024707295297670) (lf 131948912214051) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13423386818) (lf 963875879145439276) (lf 13423386818) (lf 13423386818)) (node (lf 1925227) (lf 972878683709046792) (lf 1925227) (lf 1925227)) (node (lf 3490139) (lf 1071946878650023972) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 86865915248670) (lf 1153052357631524902) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 8265042148516679974936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 900818886621462580) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724904574675183108148) (lf 118756785913870) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836387863) (lf 123158389325868) (lf 1153049060304551992) (lf 47830836387863)) (node (lf 135801968320663) (lf 8855256897381701435422) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 8265105220901695832128) (lf 1728715) (lf 1728715)) (node (lf 3211535) (lf 1153030366324899862) (lf 3211535) (lf 3211535))) (node (node (lf 122058542669966) (lf 107215269249088) (lf 1071984269159415912) (lf 122058542669966)) (node (lf 4362592287) (lf 900812289551695912) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 7231799291609604079624) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 1044942872669356064) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999397) (lf 711652309108768792) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035937878814244998) (lf 123151745450028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177963) (lf 8781541966586139164680) (lf 16175177963) (lf 16175177963)) (node (lf 3228009) (lf 8560172045895129923620) (lf 3228009) (lf 3228009)))) (node (node (node (lf 79791760605869319544422404) (lf 86866653634590) (lf 108857020432432) (lf 79791760605869319544422404)) (node (lf 3691421747) (lf 6420223629252828135454) (lf 3691421747) (lf 3691421747)) (node (lf 1531274456545771588) (lf 8855401024664405458996) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 135805928259766) (lf 891795194289324054) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100615582834823) (lf 963865983540813870) (lf 1098986069003206724) (lf 100615582834823)) (node (lf 3825655849) (lf 963857187447865374) (lf 3825655849) (lf 3825655849)) (node (lf 15101321431) (lf 8855401035659521736776) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 1153052356557783062) (lf 3522847) (lf 3522847))) (node (node (lf 1400995) (lf 109956800512067) (lf 1153056760375722092) (lf 1400995)) (node (lf 35738356228145) (lf 1080956277062533160) (lf 35738356228145) (lf 35738356228145)) (node (lf 7986798663) (lf 1071931485487104008) (lf 7986798663) (lf 7986798663)) (node (lf 3293511) (lf 135247849717792) (lf 3293511) (lf 3293511))) (node (node (lf 128105521160329) (lf 783709901133545496) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 819750794793762862) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192090799) (lf 9076870015751124008968) (lf 132507192090799) (lf 132507192090799)) (node (lf 3252619) (lf 1098968476817162276) (lf 3252619) (lf 3252619)))) (node (node (node (lf 25840603750411) (lf 878307491728326696) (lf 1108013059601662000) (lf 25840603750411)) (node (lf 11363716799950966136882) (lf 86866519228446) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804653084887) (lf 100061195894838) (lf 135804653084887) (lf 135804653084887)) (node (lf 2097396) (lf 9076536757075279380502) (lf 2097396) (lf 2097396))) (node (node (lf 18143619768329) (lf 963869282075697204) (lf 1071965570347958342) (lf 18143619768329)) (node (lf 106115288719529) (lf 900812289283031080) (lf 106115288719529) (lf 106115288719529)) (node (lf 843877) (lf 1080987063388209230) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 882796790993436704) (lf 3391789) (lf 3391789))) (node (node (lf 88858040197222780681601030) (lf 123158389325900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 98961684070444) (lf 565315) (lf 565315)) (node (lf 7047258153) (lf 747672310303211528) (lf 7047258153) (lf 7047258153)) (node (lf 3195219) (lf 140753998102560) (lf 3195219) (lf 3195219))) (node (node (lf 33538393350181) (lf 783709903281045528) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 8265042160611307880494) (lf 5302231115) (lf 5302231115)) (node (lf 62129722695729) (lf 140747018076174) (lf 62129722695729) (lf 62129722695729)) (node (lf 13086916643) (lf 1153052357497307172) (lf 13086916643) (lf 13086916643))))) (node (node (node (node (lf 4630814725) (lf 83568521404440) (lf 118758396526630) (lf 4630814725)) (node (lf 96218744414351) (lf 8855256894083166552088) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 819754093462863924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896947) (lf 7305739393590442262542) (lf 7986896947) (lf 7986896947))) (node (node (lf 1728659) (lf 107215269134380) (lf 1044936275599687736) (lf 1728659)) (node (lf 65424633159703) (lf 810734799580200990) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866572952) (lf 105558351380544) (lf 123159866572952) (lf 123159866572952)) (node (lf 3482023) (lf 1153022669743390742) (lf 3482023) (lf 3482023))) (node (node (lf 221203) (lf 1080963973643681827) (lf 1062977062656868432) (lf 221203)) (node (lf 417835) (lf 819747496258879528) (lf 417835) (lf 417835)) (node (lf 1876069) (lf 107757508788251) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 891813885987192864) (lf 3522869) (lf 3522869))) (node (node (lf 22542605918217) (lf 1008923977362178134) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 109956800512044) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535279146) (lf 7305793433487435923464) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408225) (lf 7231952429390097743908) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134610055) (lf 819744752982736926) (lf 118759604289584) (lf 10134610055)) (node (lf 35737416622121) (lf 963853888912982040) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716473473078771784) (lf 8265042163909842763828) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2023543) (lf 140747018469390) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 810743601377476654) (lf 1153056756886061112) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 864777995511398430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 109956800544840) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 1071939182068891670) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293663) (lf 963875884313002048) (lf 1108019663248212084) (lf 53330676293663)) (node (lf 516151) (lf 8265042157312772997160) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 8781325793804024987656) (lf 15906676901) (lf 15906676901)) (node (lf 3473729) (lf 140750642249760) (lf 3473729) (lf 3473729))) (node (node (lf 57727649128457) (lf 8264852997332330070040) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 1080987063388209196) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211051) (lf 1044909887320621064) (lf 7584211051) (lf 7584211051)) (node (lf 3195245) (lf 891802891542118436) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11342520455) (lf 963857187447791646) (lf 140750776483888) (lf 11342520455)) (node (lf 92487031301390908245950482) (lf 7379454321087469649950) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 864791189248278582) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 1062931982679539734) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532435) (lf 1008901980485607470) (lf 1062968272469459012) (lf 118208171532435)) (node (lf 4362543157) (lf 963857187447881758) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 123151745400908) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 90163174998048) (lf 3178789) (lf 3178789))) (node (node (lf 55528357437477) (lf 963880284506996808) (lf 55528357437477) (lf 55528357437477)) (node (lf 96716463925156082222497824) (lf 810743593928343596) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577798375) (lf 738665108900970504) (lf 16577798375) (lf 16577798375)) (node (lf 3375437) (lf 130856380121120) (lf 3375437) (lf 3375437))) (node (node (lf 8560118005452542083208) (lf 900803493190008856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 8264961095818015064110) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080995317913796782) (lf 9076473702282449567758) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3449251) (lf 1062968270321975332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 43433863667727) (lf 107213658636328) (lf 140753326932016) (lf 43433863667727)) (node (lf 12416622771) (lf 1008893184392396830) (lf 12416622771) (lf 12416622771)) (node (lf 135804250415255) (lf 100061195911222) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652350) (lf 747680006884605974) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1261038684137005078) (lf 1080962874132037667) (lf 1062968272603676742) (lf 1261038684137005078)) (node (lf 106115288703129) (lf 6641611585233067819048) (lf 106115288703129) (lf 106115288703129)) (node (lf 106994141370981130044981282) (lf 882780298318929928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 1062940778772611104) (lf 3359023) (lf 3359023))) (node (node (lf 100617059377319) (lf 13086916686) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 864791188308672556) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 828737101985349640) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424597) (lf 747687703466000420) (lf 3424597) (lf 3424597))) (node (node (lf 11068532859376786292772) (lf 8855220865286147522584) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15705137346) (lf 963865983540887598) (lf 15705137346) (lf 15705137346)) (node (lf 13577312605488510992432) (lf 7231862345302922264590) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 878288798956634136) (lf 118758396264486) (lf 878288798956634136) (lf 878288798956634136)))))) (node (node (node (node (node (lf 155659) (lf 783715955561054232) (lf 8560118003799113007142) (lf 155659)) (node (lf 26941189349415) (lf 810731501045317656) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052440094493458500) (lf 1008901980485697582) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 141303419363565) (lf 8707601871202370748430) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671480967) (lf 1008898681950724136) (lf 882806687403638840) (lf 10671480967)) (node (lf 16443154597) (lf 7379481342685233922078) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061472918) (lf 1008906378532257846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952513) (lf 891795194289455126) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416393367) (lf 100060793167926) (lf 1153049061244076102) (lf 12416393367)) (node (lf 864792845495992472) (lf 8855220874082240544808) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1876131) (lf 107756703186971) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 107756703318048) (lf 3178801) (lf 3178801))) (node (node (lf 100617059360903) (lf 123158389325902) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 963870381587218476) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789159081) (lf 1044909887320358920) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408215) (lf 828752495148138532) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764803079) (lf 1008889885857701912) (lf 1071975469710950438) (lf 4764803079)) (node (lf 131403384938639) (lf 7896071238244798824472) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 7379562419573154644020) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880243) (lf 972885281181564942) (lf 16577880243) (lf 16577880243))) (node (node (lf 1482905) (lf 5235040300) (lf 1044953873154637880) (lf 1482905)) (node (lf 93696104730989123407757334) (lf 7084369466302363254814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778323) (lf 105558754050112) (lf 778323) (lf 778323)) (node (lf 3293449) (lf 1153029266813255702) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550798358) (lf 900827140743299136) (lf 1071986461069115472) (lf 86441664369572614550798358)) (node (lf 12752142506) (lf 7379562412976084877352) (lf 12752142506) (lf 12752142506)) (node (lf 7315693637) (lf 130849266335771) (lf 7315693637) (lf 7315693637)) (node (lf 3309881) (lf 1071957873766367264) (lf 3309881) (lf 3309881))) (node (node (lf 31338833174537) (lf 6198817661073102192664) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 5637767212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 8781532959386884407304) (lf 16040943787) (lf 16040943787)) (node (lf 3539297) (lf 8707691955289546227748) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 864777994370547742) (lf 140749836845104) (lf 13356032135)) (node (lf 62126769446957) (lf 1080947480969461784) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933395) (lf 1008905279020564532) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 1153049057485979662) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 864786790463569966) (lf 8781541999571487998020) (lf 84023517546408279781031942)) (node (lf 31339772813353) (lf 900806792127774750) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338079) (lf 963880277192065096) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 1108004265656238102) (lf 3424537) (lf 3424537))) (node (node (lf 1297089473536073752) (lf 1008913531800387648) (lf 1153051262549065832) (lf 1297089473536073752)) (node (lf 12953575599) (lf 1080956277062467624) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 828737101985218568) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 1071965570347876384) (lf 3227973) (lf 3227973))) (node (node (lf 128104447402149) (lf 7084306412609045069848) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 810743595673223214) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960527) (lf 1044953869933412360) (lf 7449960527) (lf 7449960527)) (node (lf 3375473) (lf 9002902910864219226148) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11342651529) (lf 1080953531370700830) (lf 17180524592) (lf 11342651529)) (node (lf 16308953267) (lf 8264898036627138740254) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672326) (lf 900819986133090358) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1693418338862825528) (lf 738672805482364950) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118209782145159) (lf 864790095440904244) (lf 9076843027138708570180) (lf 118209782145159)) (node (lf 4362543145) (lf 1080950779504394270) (lf 4362543145) (lf 4362543145)) (node (lf 1585320401457250336) (lf 1080981565829988428) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 118758261948448) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414891845003001860) (lf 13086867532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208974138999439392) (lf 95663149137964) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16040911015) (lf 8560027915313891016712) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 1108013059601661984) (lf 3359055) (lf 3359055))) (node (node (lf 3020251147) (lf 1008889885857513496) (lf 3020251147) (lf 3020251147)) (node (lf 1044953874296258756) (lf 864786791604420654) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856946281) (lf 882783596853854222) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359103) (lf 8707908128071660404772) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 864774695835664408) (lf 7305793449980110340134) (lf 1335431)) (node (lf 61026184060943) (lf 7084369463003828371480) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285802504260) (lf 1080959575597416494) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507124990184) (lf 972868788506902542) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 95668115988614) (lf 95660598984739) (lf 891813886658396216) (lf 95668115988614)) (node (lf 31339772796951) (lf 7895990176750040891422) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441666201) (lf 8855446061760190873654) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162371) (lf 140747555078166) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007063) (lf 963870386754863158) (lf 1153056757825585222) (lf 119309428007063)) (node (lf 516157) (lf 810740297004122152) (lf 516157) (lf 516157)) (node (lf 1892515) (lf 130849265942555) (lf 1892515) (lf 1892515)) (node (lf 3195187) (lf 127550328537120) (lf 3195187) (lf 3195187))) (node (node (lf 8486322024707362447522) (lf 117660831105108) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 105558217064492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 7231952413996934955016) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391835) (lf 118758262046756) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617434119) (lf 1080971123154092056) (lf 1153049059096592422) (lf 2617434119)) (node (lf 1071952929991475342) (lf 900803493592891416) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 7896071253637961613364) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679221) (lf 8707754993589701623822) (lf 7852679221) (lf 7852679221))) (node (node (lf 47830433718291) (lf 117653516083244) (lf 140751985377336) (lf 47830433718291)) (node (lf 101717107859607) (lf 819741999237611550) (lf 101717107859607) (lf 101717107859607)) (node (lf 679963) (lf 963875879145603136) (lf 679963) (lf 679963)) (node (lf 3490059) (lf 8707754997987748134934) (lf 3490059) (lf 3490059))) (node (node (lf 104464276177038) (lf 105558351282211) (lf 1108016358136594512) (lf 104464276177038)) (node (lf 1564735) (lf 7896071247040891846696) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 6124994647185017716744) (lf 6778560549) (lf 6778560549)) (node (lf 3473723) (lf 891820483057057824) (lf 3473723) (lf 3473723))) (node (node (lf 26940786647049) (lf 6715326495137909162008) (lf 26940786647049) (lf 26940786647049)) (node (lf 127007083520135) (lf 5637783596) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722466349) (lf 972886380290555912) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342691) (lf 7305793448880598712356) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740061028098481635332) (lf 900827138461597726) (lf 1044942872669356080) (lf 9740061028098481635332)) (node (lf 11216124835161333678120) (lf 8855401009271242670104) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1089988771729391762) (lf 1080962874132250676) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805995245751) (lf 1153056754067488782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87421443301511) (lf 95668451000366) (lf 1044942872669454404) (lf 87421443301511)) (node (lf 35737953558553) (lf 8855337962174994251806) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 1008916274136907848) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 9076861016248450646038) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 109956263641155) (lf 9076870070726705397868) (lf 417827)) (node (lf 12819226783) (lf 1080956277062484008) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 118756382867464) (lf 7986864231) (lf 7986864231)) (node (lf 3211591) (lf 127550328799264) (lf 3211591) (lf 3211591))) (node (node (lf 101716168319113) (lf 7895963151853741735960) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 8855247898978539700270) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927727) (lf 9076842994153359736840) (lf 7449927727) (lf 7449927727)) (node (lf 3482023) (lf 1044925280483409956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2885804043) (lf 878300894658461736) (lf 17181638704) (lf 2885804043)) (node (lf 64325255864357) (lf 819741997224263710) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 8265042165009354391606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248985325) (lf 972867689532129302) (lf 17248985325) (lf 17248985325))) (node (node (lf 7896026202252887867526) (lf 107214463942708) (lf 118760544010310) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 783718697226567720) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589668568) (lf 131948912214094) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375401) (lf 140748494503968) (lf 3375401) (lf 3375401))) (node (node (lf 125356406513826) (lf 117660831105100) (lf 125356406513826) (lf 125356406513826)) (node (lf 140750441922744) (lf 900818886352863276) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 1108016358136594464) (lf 3178833) (lf 3178833))) (node (node (lf 26941055131685) (lf 7084333434206809341976) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296258696) (lf 900815588086579246) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129856913457) (lf 1062927584633028622) (lf 62129856913457) (lf 62129856913457)) (node (lf 3473791) (lf 1153049058962374692) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 106663500726406) (lf 107212584878104) (lf 972886382303821862) (lf 106663500726406)) (node (lf 91277957943850287122169894) (lf 819738700702728216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806735) (lf 7084369478396991160372) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 118756785651726) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 100059182366755) (lf 9076689898154307928120) (lf 3422740499)) (node (lf 30239992635415) (lf 7084360459103108497438) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687640) (lf 7896107289032050409536) (lf 123159866687640) (lf 123159866687640)) (node (lf 3293443) (lf 8707691947592964833302) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007049) (lf 1008906383028650038) (lf 134154915053648) (lf 119309428007049)) (node (lf 516147) (lf 8264952085320225423400) (lf 516147) (lf 516147)) (node (lf 1990851) (lf 1107975676205760539) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 135247849455648) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 131948912214083) (lf 1384489) (lf 1384489)) (node (lf 125357748953282) (lf 1008911876090232876) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449976939) (lf 8560117987306438590472) (lf 7449976939) (lf 7449976939)) (node (lf 3539291) (lf 1098968476816900132) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134560903) (lf 783715955963707422) (lf 882806686598234160) (lf 10134560903)) (node (lf 26941189365801) (lf 8855337958876459368472) (lf 26941189365801) (lf 26941189365801)) (node (lf 101553901350691461298487368) (lf 900818886755680308) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16443662517) (lf 1044913185855504398) (lf 16443662517) (lf 16443662517))) (node (node (lf 47830433718279) (lf 131952334995500) (lf 8781713129760258621496) (lf 47830433718279)) (node (lf 7010591510958326464662) (lf 7379562407478526738462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14899888330) (lf 8855401031261475225664) (lf 14899888330) (lf 14899888330)) (node (lf 3244303) (lf 118757322784790) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552427150) (lf 105564055699520) (lf 1108015265201700972) (lf 999903581552427150)) (node (lf 532543) (lf 900812289685913640) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 7305586267904576503816) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 1062957271447273504) (lf 3375425) (lf 3375425))) (node (node (lf 57727112224777) (lf 711652309242986520) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 131948912214060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 9076689871766028861448) (lf 16175177957) (lf 16175177957)) (node (lf 3309929) (lf 8781532974780047196196) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205152083657170950) (lf 107212987547678) (lf 118760543928368) (lf 9740205152083657170950)) (node (lf 3557187603) (lf 6641584558137745408030) (lf 3557187603) (lf 3557187603)) (node (lf 1531287651155091538) (lf 8855446060660679245876) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 135805928128694) (lf 82468741054486) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118207768879239) (lf 963877534318641198) (lf 1107993268392165444) (lf 118207768879239)) (node (lf 3825655833) (lf 1008893184392658974) (lf 3825655833) (lf 3825655833)) (node (lf 15101321375) (lf 8855446071655795523656) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 1153055655092715542) (lf 3178785) (lf 3178785))) (node (node (lf 1466531) (lf 109964249694280) (lf 1153056760509939822) (lf 1466531)) (node (lf 35738356162593) (lf 8265105207707556298792) (lf 35738356162593) (lf 35738356162593)) (node (lf 7986798631) (lf 1107960283042938888) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 17180524576) (lf 3342663) (lf 3342663))) (node (node (lf 828755251310133384) (lf 810731499300421656) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 819750794927980590) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058031) (lf 1153052355618258952) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375481) (lf 1107975676206120996) (lf 3375481) (lf 3375481)))) (node (node (node (lf 43432789794827) (lf 92369916100648) (lf 140753058463792) (lf 43432789794827)) (node (lf 11363716799950764785700) (lf 86866653446174) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 122610110881943) (lf 963870381587398710) (lf 122610110881943) (lf 122610110881943)) (node (lf 2097388) (lf 1153011674626949142) (lf 2097388) (lf 2097388))) (node (node (lf 31338296188951) (lf 963877534721294388) (lf 1107994367903793222) (lf 31338296188951)) (node (lf 106115288719513) (lf 92364614238248) (lf 106115288719513) (lf 106115288719513)) (node (lf 876645) (lf 1080981565829988436) (lf 876645) (lf 876645)) (node (lf 3440941) (lf 91264834125856) (lf 3440941) (lf 3440941))) (node (node (lf 88859811084653856798556166) (lf 131948912148547) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 963869282075574316) (lf 581699) (lf 581699)) (node (lf 7584161865) (lf 972868788104249352) (lf 7584161865) (lf 7584161865)) (node (lf 3293523) (lf 747687701318516772) (lf 3293523) (lf 3293523))) (node (node (lf 59926672416805) (lf 783709903683698712) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 8855337970971087274030) (lf 7181279307) (lf 7181279307)) (node (lf 62129722499121) (lf 6125057700878335901710) (lf 62129722499121) (lf 62129722499121)) (node (lf 711652306357305368) (lf 828753594659766310) (lf 711652306357305368) (lf 711652306357305368))))) (node (node (node (node (lf 1105927) (lf 107212584943640) (lf 1044926379995037734) (lf 1105927)) (node (lf 131403384971431) (lf 7379562404179991855128) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 819754093865517108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 828740402130911246) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 109962102112300) (lf 1062950674377605176) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 810734799982854174) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778333) (lf 105558754033728) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 221195) (lf 1080963977066709046) (lf 1071984262045827152) (lf 221195)) (node (lf 11584834534455200006170) (lf 819747496393097256) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7315726437) (lf 118760409694235) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 101160438923296) (lf 3359031) (lf 3359031))) (node (node (lf 57727112241189) (lf 1080981565829988387) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834058006599) (lf 963880277192015916) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 882780299124572168) (lf 16040960235) (lf 16040960235)) (node (lf 3440993) (lf 7305739405685070168100) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 819741998096760862) (lf 1044936275599491120) (lf 11208351879)) (node (lf 62125695688745) (lf 1008889885857775640) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716473473078755400) (lf 8855337974269622157364) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 974963) (lf 1044953870336065550) (lf 974963) (lf 974963))) (node (node (lf 47832447049751) (lf 878300895061114926) (lf 891820483728162884) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7896071241543333707806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 963880277192048712) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 1107967979624726550) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293657) (lf 963875879145463872) (lf 140753864687732) (lf 53330676293657)) (node (lf 4228243487) (lf 8855337967672552390696) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 1153003977105915912) (lf 16443547845) (lf 16443547845)) (node (lf 3506497) (lf 108857020432416) (lf 3506497) (lf 3506497))) (node (node (lf 57728185999369) (lf 8855148807692109463576) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 6715425586424339398702) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211047) (lf 1062924286098538504) (lf 7584211047) (lf 7584211047)) (node (lf 3244397) (lf 972886382169604132) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13490004103) (lf 963877533244899358) (lf 14496170032) (lf 13490004103)) (node (lf 12282405043) (lf 756691603917439006) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003847) (lf 864791189650931766) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913385) (lf 1071939182068498454) (lf 7986913385) (lf 7986913385))) (node (node (lf 118209782145171) (lf 1008913530592428078) (lf 1071975471724216388) (lf 118209782145171)) (node (lf 31339638497305) (lf 1008893184392675358) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555735073) (lf 131948912164940) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195173) (lf 828752495148040224) (lf 3195173) (lf 3195173))) (node (node (lf 29140078338053) (lf 1008916278633300040) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806208975238779568176) (lf 819750793317302316) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257863) (lf 6789140484234552836104) (lf 15638257863) (lf 15638257863)) (node (lf 3391821) (lf 135254426697760) (lf 3391821) (lf 3391821))) (node (node (lf 1044936279962468488) (lf 83567984345112) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906181) (lf 8855256906177794457646) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957436268718) (lf 1153003977508569102) (lf 131957436268718) (lf 131957436268718)) (node (lf 3539321) (lf 1071975469576732708) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9961448981879698046982) (lf 92364614426664) (lf 1108016358136594480) (lf 9961448981879698046982)) (node (lf 134702591025331) (lf 1080950779504066590) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 963870381587415094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640521278) (lf 8781397859094644441110) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1261038683667218440) (lf 864791194952532022) (lf 1071975471858434118) (lf 1261038683667218440)) (node (lf 101716973658265) (lf 7084333443002902364200) (lf 101716973658265) (lf 101716973658265)) (node (lf 1892581) (lf 891787497707888648) (lf 1892581) (lf 1892581)) (node (lf 3408175) (lf 1071947978161569824) (lf 3408175) (lf 3408175))) (node (node (lf 96218610196615) (lf 117653516173379) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630403) (lf 900819985864507436) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 882780298319101960) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473749) (lf 972868789983297572) (lf 3473749) (lf 3473749))) (node (node (lf 11068532865974057410602) (lf 6715425574329711493144) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 44535388921925) (lf 1008901980485681198) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577312605488510795824) (lf 7305649321597894688782) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 756694357796782104) (lf 1044926379994775590) (lf 756694357796782104) (lf 756694357796782104)))))))
set_option maxRecDepth 524288 in
private def p38143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc970d2e1074d4bf615a92fb88fa195a325cfd70ab2052c1bb86a30d521a9c3f187350f321eac3ab86eb074e05e40bb864b040a13f42ca85971fa6156c2f152f980a64bde00d92f59f624bce1be92f18a6a4bbe1ef8398a4b3052c07c829124b2015a976c0fb1dc94bae7e986091fb14ba61058176a5cf0ddc32c91bb08ba3f4c2a883a6a5cb0ddc0a5855902f20e9c145845d0cb14aee2ac814b06ee46ec32b851108ba176c1d382050eaa4b6c0bb52a186ee052c73686e30e9a4a8495d83a705164b8e7eb92e188ba195a8c7c011231d4b7e00692dd850a02a296dc7990dd54b6608b8fcca5af052c0bc92bb02ee0a2c7eb820525ab158c8dd85110bb54b4e2b1865d25a314442f152cfa4661ec2966c20d02ed4b2e3378fd8a5930f7c7e6448786fe0f5c1cc4485890a12cc24352c7808e476a962c61f0a7e146a95cc37500620efc23292b72572030a961c0f71dc94b0629f923ea57f0df48c752bd81ea3b9295dc29d25594ae694f8752a56f155423283a6a56b1e6435352b3821a4ac601b806c857f15a401d83b6857b0af419082bea55f14cc2c752ad82964a82955c14b041605dc03f92a98dce4a9e3ea86b6a54b11ec1db52a38296069c0bb925700a94a862a6802f02f10ec61bf83b0a53f1f0c360529d80820ed294dc4d509d9474602391d081e311e41d840ed81e20034076529985b24a4a0dfd299037e3ba40d98f22837f06dc0df8edea53335446a381b51a8105a60a88168a52f0cd4263921ca52b0b7c16382d9141d4a4e17582e714014a4634284f08df31f3c37c528f8a8605ba946c59f0bb54a2e26b8134a5130d341a78194a50f0d2c15b5285813203aa93dc7350f711bd693d86f4a507152c2a69014a5030264054527f9c2a38e42fa8e368cb729142e889fa8caf195c285865aa4fb418c83285e720c149ee3f287eaa4f3054c93bc56b032949d63f98733863e1d0c3995273854649c63f687238fba1c8a937c37d0a060e6a936c37d0a7e0e6a935c37d0a860e6a934c4d709d9482e9059068a48f009c9235267852605e2932c34706d5498e2ac83a586ee0e9289ed13d0cca42b20b2c01902c949861bb8033074d1f4e3e187d2a4bf097c193525d82a6159c28d525b829603d414e804f24b305e492bd18b0d4149560e48567007206420b2c149078a0674012816524a7014c36fc6df24a31f8c351470b8faa1c2a927c57d02ee49368c587b0a4971f843835241a47649040295249a4661dba923c377074a491602992438e9a49063f086a08fcf1f9c3f487788efb1f743be523f86fa0f841cc523d9e2e197c78a523b86ee052c371874d02f219241d3523987be162291bc55b0b151f6e199835e8d371a6c3ed523586ea0e3a1d0c377074148ce3f0874ca46348c49198efb03323ba2919c1b1034a3b6a918cedd1e1e067c778522f99362b3c09c8a36a45b05240b2522b8ab61622914c3750a460f241c7522787ea12ec2035193869a464a90ed21d09c5489608d833b0166049a911c11b067e01f409452218c8619ea90fc4e5243b0d8c207c7a30f4a1cfa204c4090946103a90dc4b909c148662359217a39a1b3a90ac6750cee187c29c851a8d2b002c34a8692a42716941fe521189ca483e340920da2d61e6a363c7dd0d8d482e81e866320d90e4e29a8392a413054c15781cb0325481e2928164a40b11e41db52038a66162a900c25f057147fe04c80eea3fb0df40a88016a3f70f548f851f98a860e5a3a4c7990e9147de3f186dea3eb187c32c51f3858a270a8f8c55f23cd47be04d8326a3db0a1c05451eb8a8e152483f51e986fe0eca8f3c37f0769478e2b2856d0459476e1bf91e28d97476c36551818b7608c2368c69d0da11dae8c0876aa3cb167c2ec51e38ada0ed28f0c56b0325477e0a98194813f027c07451dd813203a28edc7e90f3547662b491d786fe0ee28eac37f0ada0ee23dfc1530ada06523b3c7e90ecd1c763ea87be8d3f1a7c38e51d38fc61d128e8c56d03251e163f487848d3b1a743b551cf8fca1bd23c5c7a50f15473634d8788a39715e40ad8f90a39346e42ff51c78c4212da8e2c7e70fd21c4a2c9c55d0b1116462c884ff0b25470e0ad8edea383142c28885d8a37f13fc28085d8a37b133c8bb51bb8ac619528dcc7e70fd21f1a3e6c69d0f9946de26785c10cf546d6180836aa3670bf41b551b185820c9411a51af82aa055c19351ad85ba133c19b85c123570d848d4d1630d01459e2e09166a34f1ce438ac7e50e2946961c08383096d468e16591a184aa09d28cfc44308ad4676221846aa33701141da51999366029c54c519784aa0a8a8cac2f90231464e0688132a32314cc2c4518f8a7e0e628c6c6dd23171f8437151898cfe17868b183648bbf177c28485e0a30f1fcc8c2c35f0e831a7c3a047058d3e1c128c1c5c30c8a19f23d4c5c1099e191433d46918d221ea427e51818f9e1fba8bfc68122fb08643f787018f9e1c028bdc5c322f3134c34051778b821a0237ec7e90df945d604c8016a2e71cdc8b8c7e90d9545be268811b0b820d0c340812922db1fc4369c7a50da545ae3f487e6a2d30bec1b55167866e133c340916586c6458e3f387e90e6d458621684c309c9457e28885010cf20d9e053863a86cb0d9c1878364a2bb046c2638335024d13a612085c50c01139e274849f09cd456e167833106c9) (ReplayFast.packedGroup 6 0x4c9c7eb8fd305620c24185818f068e087c95d5307822a3f32978c34f025d4b0e7eb92a38562195a031d2a31f9a018c01c8035006e39b47d083e525863df47d08e6d052238045088f8d04164bc44f84063807200dc03180611efa3e847368291260d4a8e7de8d631f9a3e8400f9321008600f47be8e0125ee4bb42ac92a2a6434bdc7d0801f1cda4c849958f7ca64303e4990532b9f4239b407c92f7003e00fc7008ee50246014435287d50db205041ad8f8ca65314c42cf86050b714c9e2a8841b07494a8e951820b1f194c961a4812ea6470d6c0a05321834e015492b931ca63f069c2ac9258a63b0a442cc46938c3e19520cac1951ac63f3c349931b86fe157c1ee83b4a633054c8e852ef820a01b2973c1231c011a4e7e781951ac61a4c97792e6a62f14cc3049236a62b13641a48134a627195c7eb52e783aa4b6403646939f7a4b9c34992ef01e601b2349c1cd1efa4bbc0cb8fa1006603cc9618e6d1f9a026498985991a2a0a2c3498fd6a6271564019931186ee1bb439a8757074e117424c530fa50a03bc986c34d25154c2e9538750a61315742c553079dca3df47d08f8d03420d6c58d92fd164d4bc6943834b064a08aa973cfa11f7a4b9c9788f7d03423e32978cfbd25ce4bbc2b0819702a606440c9834b1f4201b42c780910a663e347728e011faa0d6c9788e6d056a4c0e3308fd6a5e302ac091812f156e46cc1708a98a5cf4b9c97893031cd94c160bb824f2497492c3715303a5de4c0c0868fcca6073e847c68ee506b63df450f80911c02082c93289f0a5e33df42ac80331f420ddc90282911fae16642ae86ed0dc61cd43f087570dae0e9c22e8fcd07ca4bc497fc58f0a06194a978cee507ca3e847c6835b25e14bf61a2836aa5e3019c048849b1c0213740918144a5cf07349738e6d25de4acc7e652e78ac207340a9819303220d2c97392ef87ca3f32973cee501560244700812f0246297296dc561039a48261f1920889f713ec27a92cb852205e21cbc37d072d4b26142830ca57709f419352a58ed234560a58d14a51b157c1bf83d9254948161bb829d256e16643b4d2db0ea91a4e23e80ee871f0dfc2ae83d9240906567e78195071e4aec1c781970a3a15842c5858f25923ec429387691fa1172e9218056871f1a4c27a8fbd004e172c1c75241a3ca3f4a1c7c38f1f9948e6302928c871f0e3c28e92cb1faa14ac7d887692471172e2b0855d1efa3f5c7e692f724810e3e7e885271f6214742e58fcc832b3f3c1c78194a5c31f8c3d584fca477054c0c9438f871e3f32904c5350b1d0e3e1c78fbd032e48ec7d0920925773df4933c1a31f194946142863aa413009c1bb81530ac248240c98e6d05623f5c95b874d0fc21a847e6802725ee4af4028523b83723e320cacfcf0d26065268ac55724cd01662cf85b880af015c00080588e4f0ac40c946ab86ea006c1c84617820e47fa125c6050ab617720cacfcf032a092a2e5c37d25dd06567de81951f421aac7be87270ab2052c0138d1502ee08141bb8053248e1a8c35486a10fc61cd43f087ab0eae48ec7eb855d25ca144430b84fd0b963f4c30285dc9a2b009c3a2c6e30fc21a840298727a5ee3f32355c5310ac2072c3b4858a832b009c1bb8fcd25ee014c35186a90d4e1a843f187350f321f843d587570dd606547be814b0ab2498c2cc817724760a2c7eb855d25ca185c27e85cb1fa6181495d4195804e3f3497b80530d4e1e6438687270d521cd43ab86a30fc61d141bb853102a61584355828b05a206541028f8d049e17942dc85110b3e3f4c2a883a70c924b9c7eb46ab8d563f5c33092cb1fa91aae2b087691f1a4bdc1bb8d150d5603cc07c8e6d08fa47fa355c3770a6248e47d886ab0721345697b85310ac248e47d883911f1a0ad473680f90d573f643378fd50c661aaa3b4c60b1fb1092e7e7824b0d270e3c7e6464b83d60c9a317d2510e8916ae0a58557053a05e21c7c55f06fe0f641da42ed82463b92125cfd11f9e3ef41bb80271f9a4bdc02986a90d4e1cd43cc87570dd60e3c14585991efa092c7d082b1055e3f5c95b8e6c84973f3c01392f700a61a9c3cc86eb071e0a2c2cc8f7d0ac2092c2a88fd31fb218242ef817d237e162a125c0271f9e4bdc02986a90e6a1d5c1bb86931cda4adc07c86a70f321bac1c7828b0b323df438687270d461f8c3a287ab074e11747eb8fcf0ac2054c14583770c9606441028f8d0fea3f5498082ed049e092c2d5862e8c973f5c7e7856105160ddc0be8f8d1fb2192c3b48fd50feb187c32947698c5e1aae98082ec8c5f18cc317839109fa3ec43fa92f08d27009c97b80530d4e1e64375838f051616647be86a90e6a1d5c1bb92fd1fae155432183a68c9716542cb8fd30c1217722ccc14b0ab205e21c7c02725ee014c35487350eae0ddc1c78e6d256e3f5c97f8f7d0ab24b821c7c6a70f321c3435187e30e8a1a843f0838f1f42043c2cc864b1efa166e2b092088b331a9c3cc86eb0d521cd43ab86a30fc61a4c3d583771a2a157497e847d1efa1964077814b0ab2498c30b809509fa0e9c0bb8f8d0016165c2cc859b0992082c20f87690fca1aac038438f86ee4bec7eb8555247619847be8fd50a663e34980856102a63e340ca8205049e092c2f285af0b124b241c78fb0a6030d6c77252ff8ac23f6497392ff0aa23f4c30491c0a5ff)) (q (ReplayFast.packedGroup 6 0xddc951845d074e4bb42e546a79ac6009c02483c70a960ddc0de80f30b960e9c22e92eb0d521a9c35087350f321f843dc86eb23ea3df42cc828b1a2a3e8408792a09a2b345498951f58092152c1bb83a708ba4bdc7d0810f1cda11947eb856b056249048fa857d0a423f5297bc0490a960ddc1d3845d25454bd63318fd6a5d703cc02483c7037a015a920c0490bca17d42f792411fa14a8e02486650cc63f547eb83b98c3e15ac32940f1809215bc0ed80f11cda010c951837f0ada11ec1dc52a3809215bc0f080f11cda076c02181531ac63ef495183eb06fa45d2972c2af021e010c8ff52a3804e01241e3854b06ee0abc02181bd254611741d3874d0fc21a84029801b25c73ec41cac37d07294a8e08791fe81e3358c95e80f0a51b006c02481bd0f6e3f3e3cc86a700a503c66b18023009215bc0ed81bd01e20eec7e7837f008e15b41e98fb10036015435487350f7249ec7eb8479077149ee02483d31f62148c1dd85490afa197c2fa92679fb23f543378fd09f9f03c41dd8d63004601242b781e103b63ef41bb854b0b964adc1d38fd708ba4a8a1dac6a924f615f2078cd63009215bc0f081db01e20a2c7e783b4a33749ec3544fcf804601241bb854b078e172c95b92e3074d1f0608a84988b9701241e381bd0b951eae2fa857c81e3045407883b5a58e3ef20caca370d0a1272078c023009206f41bb83c714220ac47eb85cb256d01267e781950abe0dfc02483bb01e20ed46b1438f822201b2078c7c124ce3f3c0ca855f06fe01241dd87ab071e1f0414e80f11fad1f161dd91e6871f06547e78fcd071e39b430cc04525190e3e7e78f8d0c3214d47d8801b0f8200940a58195071e0104700820b02ea1b8c3f086a1257a013a1c7cfcf1f9a1f04012814b032a0e3c7eb855725d605e230cc6191f991eae8cd8e6c8c331f040a5802501e23f5c2ab81790dc61f8435086e50fc61eac02483bb1f9e06542af85890f8a4bdc97a804f01e64b7c9798fd51f621864295837525c94bd63e0814b004a03c47eb855702f23f3c0ca928d1cda4bae95e8fcf25ee1b8c3f086a10f82009402747c19f9e06542af837f00920eec3e08f7ca557157c1bf83b48f8b06547e7855f00920eec1bf87c5076b00ec1da47c58f8a3df47d08d63034e00940ca8fcf2556011473692eb0a6a3ec400d80f11fae155c92d8ee481e301247e78fcd032a157c1bf83bb01e14bae0ca87c51f9e157c02483bb03ae163a955c19500920eec8f88fce8f8b3f3c0ca855f06fe01241dd87c1808e0ed20cac195003e3ef41bb8fcf25ea358c01b8039006a39b47be8e01029615643e0855b0aba3f4c7eb82150836119414e92aa8f833e3497a8d6326023f3c0248fbd03aa0eec2c785311fa216440ca80351c0200e47be80371cda007c97586bb841615640a5837708364be43e087c50faa1cd43a886e70d760ea40bd80bf01094c067de819525ea358c01c8f7d0ab200d470080371cda007c1bb8fcf1f423e340d0931d0dda1cd43ab93010ab615747e98fd7083611941d45301832a007c7de92f51ac600dc73680391efa3e847c681a1263a1bb439a87c5006a3804105855900ba01241dd8fcf0b22163c2988fd125d64be620d85970bd6174a972c4fd1fb2182430592e4a5eb06540248fbd07823ec47e783bb0a6a4bc600883988f7b1f8c3de52ab82f61da41d441959f7a06549558fcc8d671f8435952e98faa1f02955c04907763f3c95581d50e514aae0248fcf1ac60f0497a4195832a3f32383c14b260906560ca8fbc8d6f174c37687350f8906567e786b70a663f54955819525e2358c7d0804907764c0498146b7832a4bc46b192ab021a3df47d08f8d03421564019814b06ee01241dd8fcf25f2380410581770dda1b8c37387350fc21f543ab87070d6e4ba42c4855b1fa6106c1d4808508ba04849425301821a11f424c52ab832a4bc46b18f7d1f423e340d08559006601247368291263a1b9c37487d50f861adc36080911c02082c17692ab010a001c1cf80c6a5d3179497452f9832a4bc40488d62a5e33df47d08f8d034200cc02483bb1f9e012c1e081d71f62164429a85e50b1e156c2ae8fd31fae083468a86e30fc21c1c974d301049d06567e68fcf00920eec0ca8d6325b30734394c11300d906567e78049077606521c9c7e90e520c7a0cac3c11f62018e1be839280933f3c0ca80490082380401d8d63008e3df400f80111f9a3e341ec855f03464be435387990dd617742ab80f11fad01260ca8fcf1f7a018c02480391efa00d401b801f1f9a3e347008e6d0416156496c814b03aa0f94988817b05160a747eb855d0b1e140c32a52bb93664bc44f84745a47e3ec2024cfcf032a358c95d8f7d1f7a15640248f8d007a380400f81a30e8a1772972cfd30b2e3f422eec14b03464ba2024cd631cda4af47e685dd1ac64bdc95d80491cda4c1c7de8f7d0ab20ddc00f80510d521a9c39a87990eae1bac1d3926725c917766b192f7003e065c02a86a90d4e1cd43cc87570dd61772972c01f0b3202fc04389a68bbb007c7368fbd06ee4adc7eb855d25763df42ac83a700924c1c0a581970b3205dc9728f8d017e0814288820d1fa617742c3808713654c1e9838062a577358c03193071f9a010c73692bd00c64bdc01f8e01008639b40e585611f7a007c007837700a21aa439a8757256e) (q (ReplayFast.packedGroup 6 0x9fc7d082af031a022c111821d013e0c9a13fc04907663ef40bc803304fe3df23a9c3b31f7a05e40198f7d01e201240e487529ac7089c2ef47b982fa03b23d5c3b31f7a05e40198f7d009203c4085875384fe3e82064c0c9002d0ece0788049006e0dfc7e683db08f60eca360c1210109172e0e485ca80931d4c0788fcd009200e473680310d823ef23a9c0f11f9a012401c81790d8315b41ed91e6809339b47be80490ea50bb601d91d6818f12c418f918f0f2901267e680f100920244700404981e20124017817903263f5c14e8f8d034a4ab43d5865f1faa1ba43e186c1022e4b7404a82ed018d1eae07883db00760dfc22e83b28ea73f347368f7d1f420124017817901e2064c97a4745834a493a386c3db0ddb00ec23ec56523cd0afe01d91da83270f6c1bf8479057d05e607880491f7a064c0bc83bf1f9a3ec49608fd50cca197c9518fa082f33f340c9817908fa3e820bcc1931f7a3f3413f81791ef909fe024870d1f99064e7c68fbd00921ee473681931efa09fc3a28fcc84ff3ef402481a5240a3f5c13f854b06ee493c7e9856324821cd4376859901720e9c3aa87990f6e358a0c9c0f11cda09fc0798fbd00921eac7d081c90dc6064c7eb87531dca197c23287c31faa1b0496e8285012a0c2414580c701224b9a3d5c0491f7a152c7e692b9259e1d1402486650f56499a95ccfbd25ee064c7d052a58a760e5a8c7c7a50e613f660e4803902a649542b3821f044a4bea7e8c26b0151064e07886e31fae072401c815304fe03cc0248fbd0a960ddc1d392b708ba39b41578193031a159c9668fd284ff3f347de804904fe1ee61dd83bf25c51b8e01c81c90e4d09fe3a28fbd04fe3df40bc8fa108fa39b43dc8fd70dc61f843d88f8d1ac701242a581a5249e15f47e985e50ac64b5c920874d8e6a1bb2371c04902f23e8423e8e6d0f723f5c2a583770dc61d341d3845d1f1a01240d28d628f730124972920488fb03c40898049006e026496e8fd50cbe3f5c159847d0c2d05e63a280490a960ddc332866303523f547eb8fd90c3e19bc7e881791cda463c37687350eae1ee41d3857d08ba179c9758fd282f31d1407881130092152c01b809908fa05e497587e11fa61ec4952427f81e2044c7de8049007209fc73693011f42072439387291fae0f8432f8fb11faa0a1418480a90516025495c53018e8a01247de854b0cca3f547ec92f70eaa1e643db866f1fa23e343d5c1bb0f5509fe024827f1f421c363318fd70ad611f4386417982960ddc371874d02f20e9c145845d01dd4bee0c992f985520c9a3a2c0f1009214742918744a5db158c96891baa5d7158c32952418092152c3dc9240a49f052c92752e5834a3e32951d2a31fad493e10685ef249d09fe02480f1039200e43938fd70cbe3f5408b81531f7a0abc0c6819306120c2c2b3827f068e3f4c193821d1c02106c3228a14a59b0814076812101163804993841b24231d449538084a3c31314908478989621e2423542b582a60ad48f052cb82a64a2409752c3a59e15f2920d2410af91c9e0a98726a57b1e743bdc7e50ef54a962f3857ca54301148ea528d808e475293bc14b042a05da1c8c375072147460a58178a31f052c2a692ca9ac73454956470d856a1c323e0c04302a60ad493b40f181e23e32386c0490cca196430f8fd48b97054c8e8439982964b32078c5cb1f9a358c02480f107760f347d8870d08f23f5c1bf8049073214fc961470d8e1a03c41dd87c11f991c3602485cb1f9a3e843868d63009203c41e68fb10776172c7d0837f0092463c1db856925e9463e024918f0cca3f5293dc4b10f131e243ee879081e3172c7e680f11ac64a947d0927b08f639b495e847b1cda008c02484791fae152408a81bd1392197c1e98fd51fb23ec4291928d0afa19bc2fa8fd0a4f73f349528fa1022a172c6b18049037a4a8495e8e6d008a0264077828b055e0acc7be8fd70296153401281790dda1cd43dc927b09314b0e32f8fd4a4f701240de927aa5433f349528fa1022a172c0788d63009206f43ff92a1004a008c7be8e6d23a30abc8e852a19ac6172c7e692a51f42045402481bd01e227241e98fb1251a49ec95052a58b963f34024870d0b96012433192a19fae15a435480928e1b11e497a46a98082475a353c5230a8e17bc2be45cb9f9a358c7de802700920f1c2a5837701e206f435386a91efa1c347d092a108ba0e9c3aa85cb0f321bac2cc828b06124af4736847d1fae197c1428fd4a5434a84736870d1f423ef43538049013202a41428fd52546197c7eb52a385664bea950c6a91efa3ef43538d6301e24af402481bd078e009c9028fd7092e3f6434289d30bde49042b18fd2a3eb187c29f92509a2b0a2c32b470d8d523df46b18fbd004e01241e3854b06ee06f43868e6d1a2a11f422e8fd7254a0e9a68acd631f7a1a9c0788049037a4bb402486651faa3f6433784971fa21a142fa89d28e1b009c02483c7263d1aa67de86a71ac6009c02483c70a960ddc07881bd02a61aa47d08d1508ba0e9c3aa87990e1a47d47368043055e064c185818d0ace0d4c1028fd30bde093a8fac0491f7a152c1bb8d63078e009c68a845d074e4af42e547278ad61c9a68ac6a91f4234549728e6c9a2b358c95e86a91f423ef46b1802700920f1c1bb85cb256e4b0a354cfbd1ac6009c02483c70a96) (ReplayFast.packedGroup 6 0x4bc1a6834f03194826701920925ae4b7c3f0921125c601247df84151cde3b9c0918ac6a4231f8496f92d700923efc20a802d1cde3b9c7bf8f8f02463ec41059210a5eb00b47348e651cce068492c52099c064bd496b92df0fc2012403392090dc63efc20a8cc71cde11947f1520980923efc20a9209166d4c060dd8edca5eb380c96b92df0092019c97a9300a6074c0c7325305a5523f0a981c02b1cd639c473381a524b14c067e18415166d4bee1a6812ea5ef0a4494b52f59fb63dfc0d28f8ea5bf012496f81130f754b9e3048588a5cb15743fa52df80924b5c08992dea5c700e42b092caa5bf018c8c741a983523e947bc81a51f0d4b763b987468f773f4c01d87bb1f660f247ed5167848e459a904d2091f454b6e26b81309f8b105c20a8fc4a5af00ec8f452cf80761eea8d8c34b23614b3619282c0a58b39c40918ee8a57339a40918ede89eb48d427a83a4a56f2cf459a8433167d4aa67e08f7b034a3e2a8fcd24d25311f8601b804923f247a43f092a9032e07340ea8f871ef237ec7cf802b082a49641de80631f391f8601b91f90fc24aa603692b302163e8a3f0c037009247e48f492a900ce1f8495b81c91bf610547cf52b7832e47a40248fc3082a4ab624c8e02a4c7474c1c84fc39f8237fc7bd8f8b0fc6153494e918b0f6215f494c851f1f5e4a947e147e1806e47a403381970fc207246fd8fa51f3e3e1c01685f90a960e9491987b10afa4a6428e83971f391f860cb91e924b64ab493187e50fd21f82956cfc11bfe3dec7c587e30a9a00ac10587e1240a04f438352a9806e47a4024918f021a01248f48499231d1f863f08e051bfe37dc2fc92670f7d1f863f0843d0ede462c91992a91f821efc7c052a9a53a3dec07892a38a960e9294ec02b041615340bb47e18fc617e47c08559240a1f8494b52998a4615f2944c54b0bf20e94933d24908794816015820b02ee4aa40424fe98bf217c47f451f9806e01248fc91e9240a499c94492b2a52f1efc947c7690b314a260248de11dc6105492783bd25e63b82933d1f91dcd493e0cb81cd24b5481601b91e9240a3b9c0868de11dc610549275205806e47a4902526381e2380c7c792591efd496e6f08ee31db63b7401692598ab2082c8aed15d0f7d493e6f08ee91dc63b740168fcd8a9617e47e652138bf217dc7f3520786960ae2902cee907863b8a8fcc037009247a48fc92b3240e484c8f49205249d49563048590a49f0b0c59b8f8f06b606846498f7f0ac249940c852138092481459b92099fb606ec7c752078092463c7e992a525b63f5e7e9918f240e03c47c78e031efe3f5c7ee52079f163dec6ff8fc306b60684105802b0bee1c1c2a29208a3f300dc024921302a6493c033920723d23efc8fc895322e9493e90981cd009200dc8f4918f021a481a920cfb10ab2082c8ae522b945e324c09f8cc8a44f46fc91547d58faa3efa911d1c125d5484e024803700ce484c90387d4a4431a2c1b947d585861f52909d1e91f7e481e24d8099261d1f567c78e0306b610543ea52059f7e47e620a8e02a3b710542098e08a31f3efc1e18fdaa2bb1d5c3a68176835306a47c881a11f013f5e0d0855906b6082c2fb8706835306a40dd8f769fab159c0c84fd39f7e0ef47d94fcd874a1d443b98fbd887a1fa626e849a8fcb12647c747e39f1617e47e047e182421f7614580ec8fab3e3c0cb81d91efe1eec105802b1f7e156438381770bee1bac7ee8755074a0ef49528fb28f9f165c35b47c38ada0eda3ddc55f076d1ebe011925a8d7700ac35d47ad834e49623d2c13d252d1d162a687448bbb00942ee44fb805e13ea3d1c37d25891e6601992048f2f0ddc95b479580664c723c9c35325311e460a492068f1f132c9104743884a489a094c11b0251058e0a4816282cf05240b3412b823604aa093c11b024d049608d812482f7052c0bd4175829605d21d3c377074d05de0a5817687470ddc1d143a986ee0ea2038c74300e11b563a186d48e5f1e9439746ad8f4a1ab23c0c7a50f451d963d287808eb71e943b247358f4a1d6a364c7a50d911abe39a86ae8d331cd434c472b8f321caa34bc7990d2d1d563cc87548d1f1f3c34747638f9e1d8a378c7cf0de11c5e3ee87168b3b1f942ce472d8fca1cb2358c7e50d611d7e3f2875e8e631fa4398471f8fd21c7a36dc7c30db51dce3ea87728db31f5436c44498fc6112212ec7e304b9002e3f0800a8b3b1eec2ce44fd8f5e13f23c6c7ad09f912c63cb84b08eef1e4425847758f2612c2398c78d09611cbe3ca84b08e5b1e3c25844498eea1122395c77708910c7e398831e8e231cb418f470f8e5e0c7a358c72b063d0976387825c8d5f1c4412e40718d6201c2356c6af00e11a3e356807080171a3c00546978d2e002a34cc69900153ec62ac8033082a0e927d0c02d264d3e3608a92de8b3300cc2cc4f7d86fe4a72772c153251139b60a8928e9c03054c92a47bf8066498a3d5c38124251d4e268922283db05540f6419182a606420c7c153031d0ff61c083fc8b3704f48ae416f82a205ba0b5c15102d505b60a8816c831b054c0c6439b86fa0e6a1dbc37f076d09a60ab8268889f0e0c22742b580860ad21d9c0430b3509fe02387be82f30df48fc40f1805a00cc6fb409f864a0c8c15c40498f560ecc7de817900663df40a9802d1c0203c402480370ea6)))) (q (q (ReplayFast.packedGroup 6 0x1aec27b83b90b2b0f9477343b99dbe3ba433186651dda0ee477544f78b9603c401c86bb0ba613dc1f28561032248ec1a58595056a4844024841506d63e8c7c78e6f06b6048c55d45958d7603c42e585d309ee0f9401c8561247606441a58049082a0dac7d18fe31f1e0d6c3218ca889ef174c02485cb005a105407880390d76165427b8fa51f220d6c3d18fed0ad60ad40c88e71258a081407b80850d721b6c0a047a38d760f847da80490b9600b420a83bb0aaa19841d28feb1fde1d443b9866f24263f9c201843a89ef1aec07880390b96174c2ca83e1009200b420a83bb0a960e943a887731a2a1e8c27b85f9037610ec7d58f9d1f5a100c32f8fa70cde3ea268ac415005a152c1d28751254e15ac15a8191040a02143f492b91cce06ec27b47a39f0e198c7cc45d380d61aea27bc02d082a152c2fc83a50ea248cc97487b1253215f47ce84f70a42198c2e98fb91f7639947db4595805a012420a839d02a60eec1f38fa31fb63e3c33186650a9617e47f18fe1074a15ac3d18e650ea216547ef92e90ba51f960168f991cce1fa498587968ba7083c2e947578db61ae22e5c0f100721aec3ab8d150fca172c7718df703921b8c7e48dfd24760abc73592cb1fb2048c0248fc50c862b726fec7570d7634543f285cb01e237dc3718fc90cbe3f1c28584ff24a137de7cf86630cca3f241dc8fc68b4f169c0f645cb809217e407880390d760eec1ed856d1f9a3b9c6fb8fa30b9607243718e6f03223f8c102865f0fd23f847f286b30ede10ec201866f1fb937de33186651fc61fd47f047e9805248a23f2c7e51f820f947df47e587b60f747ed475781e200e43ab47d581e200e48ea4757a3aa3e2a0bdc1a10f2903c60bd8df700921aec7058dff01e2380c7058dff077637e41f28e050bf20f846fe8559034a4a643d89233231605dc10291d105160e9c29187451c1219249698e0c8e9b0d241b8417b8faa012491586bb02f63ddc3a692491f011d3601684150776152c2fc83a50ea21dcc21e84dd092e3dfa0bdc0490faa00b420a922b0d760eec2ac8fb10ea21d5c953874d0fca0f947c7820b010a05ec77381231cdd1f9635d83bb0faa01247d887570e9a1d449538559005a105491587e504163ef4042817b034a4b123f2c6bb07761f540248fb10ea21dcc20a839d24563e447c787e9260600dc3f247e99f1e0eec3f485791ef51f967d887510ee610543f28f7ba41210f23f2c579252e0a2c8ff417b82f602123eac6bb1ef61aec3ea83e507ba3efa3f1d1bf246d1f5635d83bb009234541c287e51f824aa47c587e30faa4a64926929c8fcb0eec1ed8f8f1fb606943f2417b82421f740bd524987ca3dfa920c55b0a6218142c5522b80d21aea914c12301091f0e33186650f863832904c4dd092d47e620192289f674b7421d4f7b9ef60f6c7bf4d159f660f6c68a4fb39f7e0f5c7d944398f7e492421c518f8a62162a7e6c41723ae15947ef4fcb868e0dba7e1c56523ad189631292ea9f7b00ac9204e0b87b6380a68ac3e11f5d1fa61dd8f8b082a1e6494b8d1500563f249208f988fcb15347c78fb30fc34a742fc91f88f87399470546bb80921f8490486bb0fca00e43e18dd900da07340e48e051bf217e43f44e078afa4a642908dfd1c164b0470147e99bf237ec6f080f706b628dc50f92210936380a3e1c7e5007248248c787e50072482403680490fc2482435d87e50fd200e43e181c924b23e2c7038f9e9ccb187c9754e079dc6048c07b835b13664c9450f47e99ce200e43e18e6b0a9600b420a83a50ea21dcc7378e670bf23ef23f2c6bb24121f8402487e5259e39946ff8fc323b63f2c6fb85591bb200bc0248fcd074e1d44701877325e61fa46fe85910bca181421f84031c0d3f362ad846525fe38327e5c1d51bee37646fd82911bf2378407b835b14224bf450f4fc39cca1f949678dff1bee1f846ec86bb24121efc3a887731f8601249158e029f87065c0ea92f71bf5399635d92090fc201247e584151f9a3f0c7324fcd9f96012490487e10d761f947e6924f24b3012420a8fc39f8628ba927cfb10ea21dcc20a8e6f2457164424d85e524553f2e90480490fc21aec3f28fcd259e3f2c3f292cf1ef61f8490480490d763f347358b371dc6048c7e192de9f9b4b3c0cb81d51f9a105497a925903aa3de492780f7145d4966016925925ee3e1a7e6c1d5259e3dec7c58f9f041639ac771812301ee4aea7e1ccc7017202d463492fb158d1f963f2920925591f9602487e10d764b5c981802924123f0c92d93052462105409187e51f023ddc7e68f7e8fcb10540148fb10ea24a9c042820b0fc94b7e4d992bb025e05cc1a68a10a4b74b7c97d92e2a457137421e4fc3a5ae1aec90487e100923f0c20a93049f8701249818029032e496c0918fc3145e4c1c09792db069248aa983c1d9032e2b2c05c929715523e047bb82f50a9617e455b83a5027e499a981ce6b082a4c0a971c9c9167602d452e52df93922cec05c8b1aa4ab082c0bb518f839a01b27e5cfc524aa3f2a7ebc0f713991aee90484990d751f562a685591f811aee90480490faa1aec70147d580721f0c03681cd231d1eee2ae858e8d771f5402487e125ae463c0ea87bb0a6a39bc7c792a51f7e3dfc7ee86bb1fbe156c2c747d580921eec96b8fa31dce4a947eb805d0fa948260899208a423) (q (ReplayFast.packedGroup 6 0x88c7e0406f80820dfc8d780170136028c0528327043a0b041834003a0f6453c0ca8dd31c92083c00190b909f2462c359806f20620ecc7678fd71f4d13e600190b909f206546e980210fc21a84029804f1ce244240ca8dd3226e186477144f9832a374c00c8ff106ab074429b87e4800706546e9800304df006c136d0e925e644da001c1951ba6453c01087e11faa1a84919826d00064422136ce711f4101be2a985dc800f09bc7e44003a0f6453c69487e1041e06546e980211faa1a8c35086a50e163f84359800301020024003806f04da3edc8c585bf24aa3dec818426da3ee0934127832b06b60d54269867f0fd61fc48e786b10da60804136812702ce0a3c27c825c9fc3453c7ebc41722553f560ca8dd300a6013c07c91371d9e18649799109078243a27e8c04523e13f3629792349f9314b40b34fc784be0aea7e2c55f1ef93f06818855302ed3eee07d8f6c9f733e8c7674fb787b244da7d1c619226d3dee02391f09dc71fa476747e1832a374c3f08ff1035e41ea738c1951ba639be1e2912a8fd303d47b647e1a0f6065c0ca8dd3037a1f823f2c28302d51c369218050832b41ec89b819521721c343f283e5228a06948188fd9226e1f941ed91090776065485c811720f60f948a280911c9200b42a5912b082a0e943a892a71c023db42fc914f0c1e083c523813b00051f963868197226e065485c811720f601b401c9031033206947f887e19bc24512386d1370e1a442401d83db012244ac72487e5226e1c34884803b032a42e408b83db00da07548a2907b039240c40488e49253a1b9c953820b1eda1fa47bd470da26e065485c81170e1a152c2ac914520620f940ea803900d91c3689b81952172045c83d870d228a0f940ea809100da4acc8958e491eda00e4767841502464814818470da0f63b8c3f08039006a40c4724929d23161ec438647e1a26e065485c811720f61f8403681c9012240c48958e4907863ef23f0d13707c244ac73890e88e1b44ac1d4c5f9078615f20cac3a91f6e44dc0ca83e5058641ec386859101224acc72492db1eda4884767835b0246296a386c195039a40c47378fb7225644dc0ca83e50e1a41ec3f0802b041648147b6835b02461c1c7678fa30c3214d488490e9077a3ef21d4cfb7225644dc0ca83e50e1a41ec0488e490fc23ee40e680672062126c0159255240a11743758755075244247b6861902463b3a7dccf6d032a44ac89b83e5012239243f08fb725663b3c0898fd69f6f065483d81ad1c123fc27dad2c3074906568a2912b226e19948a992c121d241ec0dd870d032a0f6c8848e71879241ec2fc92990f6248cc73883a5005a39ba0cac66522a606547f885411f6a40c40e2816c9f6b41ec0dd91370cca454c96090e907921dc473741958e1a41ec0dd91370cca454c96090e9079217e494c87b323ee4554771801d02ce0b8c08981948e1b44dc7da91450a8e152c8a7870d22113ed689b83e51f6a40c42ac855322121bb48a74fb5a26e3ec61f2803925b13e9e3f48f6c9f4744dc1f2907b0be2453c7cfcdfd22a93e761f281d325653e06017829123a13dee7678eeb88f64b5a771d1370a46148487492c122a539c620a8e6f812239223bbc77d0eed39ae2a0816a9ccb097c1a582ba9c1700dc085806c9c13074c6f04e07868e45a2702d1f70f6615f23f0c4150fc11f9620b87e49c03105494444b3896613b26ffc02b041615343834dfd8ab64b9a6fbc5f92255378629b816c9bb349d433e4d158a8605b23f2c47d229d1f8695591088fab00ec98d47c38cca454a3e0c5f920f51ed600e8fd102cd1dc62a687e08db715340d581768d831ac439082a28d771564019820d082645721dcc2270ace477a1d0c2271fa903c61dc8e0300921aec07883b90faa37fc91586c10db6376401c83bb07ca38142a587711bf61b8c70684651bc248447ec91db0742290c09d8adc8ee30ee435d83e51c0a012407887d51bfe48ac36086db1bb2378407b877123b627340dd8df88ee30f943e18e048db7376401883bb032e07340e48e051bf637e42a585f91c0e1ec491983a50f86476a360c3b90d7603c43608e0307ca381415a8e0d0072198c6fd82af0c2d0e8670491db0bda499c1d046c1877237843ea8dff01e21aec1dd8049032e07340e48e051bf637e42a585f906b6381c3da870b049e08143e086631c19191e17b836a8ba70c9c2e5c5a303d90db61a2836c89eb138c396879c887710ec3b8876f23a648cc27a45958bf217b47ca4085a3a648d2041c1eb0a35000e042800301050ee635d80490b960ee42e98595082a00b41dd8ee91dce045c68a8edc8ba703c41dc86e30b9600b402484150d760eec36083e50ba61d441d283a30c8e3f8a2e9c039039215840c88205254e174a360c04901e20ee437181c90b9600b420a80390d760eec36d81170d82159c700923b040a0abc3f28df7074a0e8c2a586471fd937de01684150ea24a9c3f48e711a2b482494446c1809200b420a8d151f323fcc7d0820f0ea24a9c36087e91ce9345601684150aaa0e943a892a70d82484427b8e671ce6083c0428e71251204ec3d1c64314851b06157818d01da081436046db80920ee42e5802d082a03c435d83bb1fb63e3c2a583a50ea24a9c2e98205041e38047ef45d38fd20214737812102160abc07644f78246119456e43b981e2) (ReplayFast.packedGroup 6 0x3e8c8844071800606546e98071003e008c01280271d9e40c488485671f7101c60b28ff122ba01c48848041000615948eb9145038642e4332913722a611cc2a082870c763b9428883fc838705947f880712212000c2b2915d00821f140ca8dd30506070c3db92b51dc6006c10441c3a28a02140b28ff1038640c42a6907b00e244246fb9145000615948ae80410f8a1f0c3f092990d6643a2104ce6d21d107a604d826880e306546e98071003643a40b2926b1fe101c60ca8dd3228a0f1c0b28ff1010a3b8c350918b00e21b6c81881c3217219948a9814b8a820a1c0b74145807e0ee2038c20502ca3fc40ca8dd3228a0f1c77186a12466152c8c583a704121a9436c808522ba3db40389031007e070c83d90b906b60504090808e80e345142a581951ba60f1c77186a124660e9c1ea8461231608241d284c90d4a1b641bb87e122ba01cc00185bb1a52052c2cc8339052e02fc05e800b03d241ec1fd80710d5a1db4258831f083e137c1ac814487ab45140ca8dd3078e3b8c3508ecf07aa40c420081951ba6462c767854b078e48cc1d3845d0fc21664145915d007a185c85c4411807a023a200c195010a0b0c0ef43d5a2ba00f40ca8dd3228a0f1c77186a12316152c91983a70412000c1dc822707aa036c04743d582ca3fc40ca8dd3228a0f1c8ae803d073a054404791fd002e03441f58812841311740b28ff1010a06546e9820907aa3b3c20081c31f7510060ca80850fc240c40ef85990516185a1eac0850fc206546e980f9017242e42cc81c3206108263f0915d007e00f48188ecf017216620b2c1951ba605948848027228a1f8483d8df71f4d05960ac808522ba000c0ca85650082475c0f081db0772089c0b282ab011e136409941658772089c072808e810b41ec3f481951ba6000c8ae83a1206200943f085211fe2006402992b50f6e1a8c8fb91d3010a1f0c8958165228a0f54874852f0722059c7e08fe282cb153429285f90af9021689b910902ca0214001915d074240c42ac87e9032a374c2908ff1003200943f080730b7634a492380530d461a848e991f7231648cc91681670b3205dc1d3832d04aa0ce40f284c9063e1ac437f821904763e9c8a283df225643a4208923507221004221872e82cb14847f88525228a000c28e91da810b14847f880030f8245142ad80850a5a4abc8a9408580061f048a2808520f645741d090310ab206546e980250fc21fa42908ff1003244ac02986a1231605dc103820924660e9c2cc86a323ee491c208860906ee052c0398d2902ca059c0fa823904aa1c4418f8b270e461ab41b9800b058602f415140858f82451489580030ab645741d090310ab21fa40ca8dd30a423fc400c80250fc2163459f851d0a6a43a49238053084e021435147c1a25645742908ff100060e8481881951ba600943f087c10bca3e9a3e0c7e90fc21f0459f47e9a2ba000c1dd87c31ce244223e1c04108f9148600181951ba61fa429083bb08fa39bc8844521800614848a2853723b514860ca8dd3000645741d09031004a1f848fd87c31fc20a0c8a9816b0a42150c874801b00aa1a8c8e991370722045431989c28f8742e47f087c2a3f706546e991fb1f773eec85c51fb850605a23f4c1951ba6457401e8ecf0fd2457401e8041221206546e991fb228a0f1c8ff8283032a374c8ae8041221247ec8a283c700060e8481880250fc205ac28e85430a8243a41f5915300362c3402a86a30c66498a8ffc00322ba0e8481885591d9e06546e980250f5a42e28fdc5370006476e7e09236874300fc1d051d587261c4c13a515d832a024a8aad1af002d453e288863a9fe71bac7e7c3bb1f9d1ed629787b49fd7136409a4fe787be44da311c62304d13f8e0018633246e14cc8a94fe18a820a1c0b54fd7948e10945284fd58f0e119a7e4c3d3072d3f0630491549f73475c23d91369f6b1ce41b04fa78a960f1c00c852507693e860f683269ef7006c02a4ee5896e09b48e3809d089d392628885010c751dd601080528bbb1fa402a43b5876a014a136c47308e212da001c003228a06546e9826d079e44aa136c003228a39247f88525229e151c3f0826d0eea4ad43db85dc84db09b488481951ba6008c0128ecf206244dc23d92a08eeb1dd4771c7e1032a014c6e94e4982a21dd4136910906fe453c00191450a8e1f840ca8dd31dca3924020801701323b3c0118053256a1edc89585ed1dc53b963ba907b032a374c010914f000645142a387e10bde014c95a87b71dc74a642be90e90a4239b414391528eeb06546e980191fe2006c874826d221205e4359c3d3226d09b68a78003228a151c3f081951ba609b4923801900363fc493590e88bbb15f42f7907a89f3151c2f684131f69000e00191091ce2453c001910920f61f8427c90310d7644aa27cd14f000644242a881951ba61f841cc8ff10032491c136c413225501be20587630ee9000e0ca8dd30006008c7dc4003800644ac02081951ba609b4037801b23f643a2136c1951ba60f2c136406fa0f6453c001804106fe1f840ca8dd300a61a84352918b0e16093c818815300de005c04c8ece8733071c6f0406f8156453c3f0907b049e40c40a980030082157c1bf806f23be064400b826503960aec772808e849f154c1cc406fa0f6453c001912b0be21f84102824f06a63db41ad90b900de))) (q (ReplayFast.packedGroup 6 0x4b4a990c6451db11b069908cd7146a2e841a1811b0d0e19d43b6837306e22fd41618285068a079461e8c6f065a191405982550d814c8608d813b13ba28dc1a186870cea1db41b9837113e20a141a281e51406284419686b304aa49d28c0c07323014c7e3818218a63b16a433b5313865a0954163815b04e24c3c10151998e461c42381c6d30e053b0e20584a909c12a1e122815b03f60c741394a5d82fa08b2425c84b156e29cc761832d153246640538a5d05f64c445678a8707aa0dcc5548689093a0b5c81e53118d0e0dca52eca731d860cb454c884b156e2974567930b8d0e4bee33a9289850a0dca52eca5d14e63b0c1968a9910962adc05385e5048a4a2424e859126154a263448675050a3f2c9444a8784760dac1a38a86a5132b3c54392fb14ba16442bc85df22913b0e4258ac525121fac7618acd156e1a2428e8aa9067a19141b88347150e19f497dc5d1158d3b0e944879d0fd6212c55b84bb098a13842198acf0d0e1db41b88ec3068a1acc55444af84ea1c4c38d83930eca12bc22b46b3898a1aca944ca7310962adc3af92890d121a1c5668acf097616bc21992faa61715e4834530583ca08ec0ff52898cea18ac38a884b156e0dcc1618285153209d412a9288a5d345ac8de52978c6626ce19592e8909729cc195884f109626cc0799297159a2b248cc82dd0c66028c562801700b64c1498592e9a5d21ce41af8319062e07fc13a930f8e2e1bda974d1cf0e2a4ba2985c4b906560cdc262835f0e721cfc3bd93078f02116c20184e0a60b08e454393038112024a97fc31d03de09ca97dc40b07ea2b1a96fc3f508154a5e94b89b314e62b1c96f8685159d4b7e19b832b048e46f43f9874106be03cc16e9198a52f19d43158ac5159212f427884bf09aa2b2c19b9242936726cc09f8acd25be26cc1748a7306564b4c3429297159d4bde24c92f589aa13c2974c1ff063a09d202cc53900b14b9e19b85c125c7133c77252df86a626cc09f8acd14e6091c91792d98d0a4b4e27884f3259f135424c52cb86be1cdc8b591368fbf1a7c3ef5297866e0d7c39b916b252d4b160c39286a5871a5c3c652bb899644da956c64325530cdc33f5297a37a2b1a323c3450c8d4a2628e8aa8a4e31484235526385ea0daa92dc5790c0549663cd9255a2d6493e26286daa4931914334521388ae484c3bc52438886190c22b87e70cfd48ae266916b24530d0c89b52138e620fd46495211a2d645de268834322ed48262e18680a40b18f405582bca3ff134c36d51fd854649c433f51fb8af219aa8edd1b90bf5472626680bf22eb19248ce515d82e20a828a9c33b099a02fc324812b05461c8c36746678c8a19fc3f4866689d3109c274514f833a3ffa8a2c68509e544de321867ea257249c09e8960a213134403e812aa1d314f40b550b98602018408c507b80ce077a818c7ed0d3619aa7f8c6330cd13f9e0b982a09fc70954322817305421c8c3f686da9f83190c3228c6c9f770fd420f4fb9807e005a7dbc5c31dc93e8e2e185c117e13e7e2e08a2e9edb1e0427041cf839e01b2664c07d19913b968e486809dc71b4420f4ecf89ae464a3dac64d04aa1ed2761c34106862a1a356c34f0d5939c61a1867f1cdf45b4094476b8ed61072736c4cf07ea358a6fbc5d10d0134be697841c9ba72d3c2e88b069ac71a043b5841e9a5f1dac3414d298cd21fa634d87ec8fc31d6c3f8472f8e5e1fc23e2c6890f8319d433b8539229e16e23dad2750d051db61a383708e1f133c1cf864d0886119a382c64d0cfd1b6e19e86b38c8a19fa356c08b25151a3e18083728bbb15840c7458d8e0a1db2290c78b0fe114761a2837089bf38fc7ac81231d850fee1fe84b687ab0d14177836a877302ac31e82ba853705f4115429785ea1642137c53702d508d603e8b0683eb01148f44195868a0bdc1b7416586964be411a40c7817a031c01980311a5d031e05e8d73005e34da05ec023004a009c73d4085820a4a12038c099021202a2001c00322ba021403880c70f86442405e85592062072c1ea40bd8a3a1fa426f826f0006457406387c32212059403880850fc201cc0ca8dd31a520ee4767907b07aa072c81885dd02920ddc35186a123ee462c919922d0b320e941d381f503de0a6c14b80bd0e1e1a541fd868e87ab45740ca84df02b201c4042800303ae3f046b143b98006457406387c322120f54350918b07721a8c8fb8099007a137c0ac8071010a1f840ca808f00c643a43da810701a205140eb43d58fd209bc1ea451d8a42031c00180710ab614742c4452180e23f0400144df9fe2000c06380710a6e3e7a137c071032a09bc6e94401807a45d2063c0711fce031a1dcc1650fc245740018205044e40c4104c55902ed070e92f863a818f41ec87481c3221206546e9801b00e202142c383bb02ca1f848ae80031a5208247f8852f07723b3c20086a30d42474c8fb918b246648d41c8922d02ce12f419681ef22560ffc6b190310ab216643df83a7053609542648443018d10061dd83d582ca3b8a1dcc2091fe243a489b8099032a374c00d87e10776059402986a323ee04243da4209a1d2070c88481951ba6006c0388085077605943f0915d038e0744771903121721a84352855923161b647c081771d9e081420881211eda03ec99141c39f6e01c20b2c071032a374c01180271d9e) (q (ReplayFast.packedGroup 6 0x4c1a13bc2550d66471413b45418a8205ba0f9c05b02b207cc0ad89f1164e060462c525b865a029c6135229993212ec649842507ea102c3af879d2661060617c818103ad484e25683ff08a908ce2128c92845f08cc191822ea38f08dc666c1e503fd3066122925a973f133491442bf84e6212c15f80a7184e046c64a8c910e22325c2668443097a18cc9094b9d82fa0af259dd1c7089d2cde16e82d11831256631589b291d7027c11642bf9096134c19a8b37023623ac5ce82bf0c861fa215fc9591096046c59b833509a60afc33f87f316761c445cf4b3b91d60ca416e874106be091c3888b3a857f2564425811b166e0cd426988eb06520b7431e8645057e1c446638ccd06be091c59d51378a6e05ba666c73722d646f459dd14519a90afe5bf8b9f01b2121408c82bf057925665ce884b02362cdc19a84d311d612343f4863d0c8619146368b9f1096123416e80a7166e25644ae80a302120af400b803f030205a459d815b257237ea3f4c67f0fd23fc25cec84b02362cdc19a84d311d60ca416e9341091a2e7489b8ccd0fda1fcc321869b0e8219a41af862b048e33449a1c6850ce94d068a28cd1197a2e74662933f848e4cf62d792e7884e4b9a475c0a71872029c99e88eb0e2230ea475c8ed11d6110c321867f0fda473423580ab0232028c02d8016a67b029c2468c3b0886190c33f87eb186a12f439683f5186d3fc616e8ff0a66f190c8ce4b37814e2cda965c7ed0cfd2cde161827310964cdc19a8711267a2cdc08a84ed097e4b2c5cf8cd50b5e32fa59bc711266e4cf408a84ed097e0cd416192cb18762e7c66a8cc7197e091c2138b36a5974d049658b6f17324cfc5ce5341987e330c668933f8c6612f492152cb8656091c965533d8d0a4cf28bcc64308860fd425e872f0cfd2cde19483350586134c1af87370e721cf48b591cf0f9a1a0433f8645166e31c45d182f922f22cfa59bc5c10c0631a42bc82f9166d4cde61382c3022a3254319871109e6325c3428c930c86326c6949176a63b102c908875ca26f44dc666471189aa123427642978ba245f4341427390960a5c1399337263a029c99d82c305ee1c44345933d822a13ca388c11b17462cfc6688c3f18e20d0c269832d0c662ce432282550e261c5c388916b0e3e078c0f2868305422fdc2dd8171068e08b299dc68906e54ce62b5818ea66f191c99b931d2672335c59f8c7106760b5432286b30fda334434d80a70cd218cc61f53398d0e0dcc17e876d0c8e19d433b81150b6e18ec30f933917a62c6c11b906ea67319148a05337a63a2e8c57a8ba10c8e2dfc1a182d50d6619143f6869b0cd218ac3438674a63b0c0498e931117454c76180931d2622029c61f531da63a1a24347531d86864c748a484c7065a046c9938bf703ca191c4f88c70a64f0c04988531d82360d0c269832d2292191c5fa8c6f03ca27c295bc633167145e60ad8202a2930d1c8da507b8d1206527d1c68906e133060ad82709603134c1a1864d264d09ce14b884b04e62c042f286890eda1a3c2ef859115ea3e8c6644bc3807e0632580ccc1032a1db43478bc316020cec19f8bd297871c043f78bc2999315e48a44b018eda3e8c3b685e50bbe17942c891490af22c0459b823b03ca01f410c4cc18d1209ca5e1cfa3166b0d0c8bc427384e62e845ce8b99097a4adc3cd879f22d61a6c59a926516c20cfc32386b316fd2cd616182fd06022dbc57a8a878c6627262bc866c84e727242d7827324ca2a1c5fa833f0476079426985c30d021fbc3808cc904312a1e93289c90b5e16a408d84c717de0cfc0f2915f03da029c2e18c350d020cb44f887eb0d62319c1298345064d27264e48a871982131c9328bef067e08ec0f285c30d021fbc38087cd042e17f40b8856f0af241ec59a4a87939209ce17b830105fa0b0c65e8c35166a319c319832d0af2056c12a82730fbe19b24e4ca87014e30e461e84bd256e1e6c8b589c906861acc5e18c1905ee499295bc4c708661382543c32d150e4c7498286f322d645ee19f917a96730cb40ad82e104f12a1e13585e524ca191c16183010b2205a45018b3d167212ec31992b7150e1e7295bcb3d256e4cc626384e0950f0cb48e7871504ea2a1c12a8b1aa63b2fd45f984c7086612ec31984e10f3a1d7c3bd9275881612b422b51cb88663b928a8c53d02d9272619f8c3d186a131c2198fb68b1b01f410c858d083d1b061a391b2852f212c36089c902760a5c8e59150a3fb1a2433b51cb8d124c728a8c84b0d82272409d82970d1217943b68fa30bbe454433a85391f3f16e42888a11a4a20dca14bcba1198216bc5d084d306860a5c7cf8a11063a0c441ea8c6f0c8a19fc3f591cf260a07fc5fa8245068e45a459e4f9f85ae3e7a508ca111f3f0f546374a1189a60d0c32280b323f90a5e2698343187a0b8c14b8c6f0c8a02cc12a91fc852f0d1461e8ba10bca0dac17a8297167a05a4501c245239527c6322825524ea19fa4e4d331146a28b421989dd0b5e131c4ee811b06863edc4f8834706d60b0c7cf824513920bd417d8a1114061acc19682550fd61fcc3998715266b07bc1384f9f9f3e3b92999c2af008647727dbc23b1f6d4cc64ee83430d121db45178fa313e246f40f2823b00fa45f2997c64308d54cb6321932b8cd21fa433f5327817e4c8e341916d02551b0642586c10d12) (ReplayFast.packedGroup 6 0x400c0ce8f9aa7f735740cf8d6ca7f3143428985d8a7ef0b541758a1aa78318f405593c09bb315746ec86548203040436753938686134c9c98b349917190c64552e9867a4ba29fac3bf1b590ade12f82b6a7e74d8463141018d8e04029f8c1991a814fbe7788de5042a3c4a146c03701d108461468210a7db17447b753eb892e45029f4c4cd06861c1405f93929db74fa40d981a71db54fa66a1819b1a814f9e1a092ba9bb3140c2c5421186720a4c1088dd8a7cb00dc07753e385ae28a29f0c72305491b163bd86c4a7bf00e491d527983c2076401c9278a7bb0ba478253db899648229ecc0b305454f5e2699224a7ab4ce413f818d008612129e9c0b927a3193415253cf895619fa9e6c1731fee191499c9044a797177c789467d8b86177c7b8431d863a19f29e4c4cf0cfd4f1e2d481fe83f74d8c66641598b5219bc0fd815905114f162bc8f0e9bef133c6fb46038aee180a36ac6d50fe54f0e06b83ad09094f069cb9393a2da049a1dcd3970772049a8c0cb3523024daa9c5d38b042d033e9c986d48193033c064431d863a084c15053bf891e04629dec0a5002d4eee17482d114354ee619a82e926ca4e229dbd17302514ed617382e913a14ece071813283bb0c94041406582fe01940ee53b1949a02fc4de46299436322c05a8ab284c7098c31453af82da0a229d6c8b1116a146a364c6c90e7d09861308016a63f1d4c19f931e811b05fc046822e810746bc0418326a7570cd41988ab28e4f00fc39353a984c60c9a32cc50309fe1962176c3f105da0f9a9d3c03903194e9618e821684f709ec19353a385d23cb236ac74106c112c636a84b0a7430ba41b0539f8e824e329cec2e506c9484e2ea85d70a353ede1a08fb68ccf0cf433344a38946484a9cdc4b908ad4bfe19692fe89f30f0c27c4dff834a37fa1d4c54b07511dc61e487708f5b00943d65209868248220c0c4c123390186030818097eb02245fa531d884a4c72092c4cd024939c62698e709f4f06dc7d3472b86f61caa224c37b08911abe0a786ae84bb053c12e539789a64e5a382c33d0e093f3600e8fcc841300cc1045333820e4cca042c03701094a760d2929ca27b0d2494550aba27a197c33190aa8c4714f40b742818502188a241c34322e245ac2414dbd869236f2241c4d3272e049c31e80ab09054e6625d843309c94e5e1a1867ea72b05f4943470589961c129c9c4d322e245ac09382950cfd4e4626284e2a71f1e6c271538d85d20d9290cd219024d4e2e8b586810cfa12ac14c8392a713133405a8126a70f09043ed53858d0e0dc29c1c4d70d1613c29c0c4e326ff483433f429b86960a6a258c3f5097a12c29bec4a1093e0cdc32192710cfd3ee61168fb904614dee01f9278854f117c39642a5854e0c5c15246238136188a955c3e325554de600e852f07214dde01b8099020a03ba9bac01d0a5e48b29b9c1c722a14dc60258092a6ab104c9aa5239840a48e29acc53126b11ebe09d8139128d155e2ab87aea4a714bc00e925324594dbe0ce8052a6db124424683b0a6d7134c0945369a5ba48d29b3c03f011d4d968b98360a6c71be439e4e01878638029b0c4d323fe45b4912535f8e1209329aec5ef12c5234e20d88d2a6b701a42c753598c16162a125c59f04954d5e1f2858ea48f068c2ac9246a42315842c55161a2c248443cd53558aa2491a8c6d18d049d013e351804e9f4f009c7d3535380661d129a8c6070ac647929a7c027074d1e5e1be837f07d91c363868796a69b48d49a5c62f00a51c268fb8708a693131c4af53478ac20642925c20d0aa60094126924b02ed4d1603583eaa68301ac2c383eaa6630cd41b04e0580d6076a3c8c1b11c0a1e42092c0b50249038e06e80e3002d4c7625d92dea60f16dc2da851aa5a718dc31c851aa5731314927920d09c54a5e1a684d901ca04ca92dc50b09fe18ea917c39b24da16dc33c522987e20fa42af91d6a38b0d34068812ea257136406981309b7b1364069813294670d042e8917e94630d34070812e92bf04a4101c6cb09c507f6101831303f9212e8678dbd078243c215fc13d0ff909ce1de83cb1b2107ce0f9884b12be04e45168a3104e6212c4af813903e628cc517427782fa08ba139c1f31096257c09c89dd04e60afc13b85af225528ce425827303e60afc13b895f02722774519912b8d0a48ba519c24725cd28c6425895f027207cc13982bf04ee28b451892f5146528c6425895f027207cc51783f509a228c408d8443097a1cc43bc8457199f18ac33a4c3d82fa0c325fac05d01252e862fc866c92bf09cc42581f3057e09dc6488c93192a12f45c692d307ea212c13981f3057e09dc342922f084e16bc98e42bf827604f450f4277993204e451a41f384e6212c15f912b03e604f413b8ba1066a029c61e82dd0c560cac4af85410146005c5fa8b3d04862ce438a873906bd2fd602d811b066a0b74195818118de095413a87190e2a1be439c8bf506be07c426989f097eb33349818bf484ef07cc89582768d670b7494b4277827a2e8413b86b2999b0cac11c8ccc8d67257c0538679014630f42d4801700b60b7404989b3011208e45fa4277827a029c61e8633199d07ce6488b8d24b6326426389232256046c91485a9014e19e40518c270c56325400b805b068607cc2a0827718b21acc38d8b3903022c9a359c4bb0eca))))) (q (q (q (ReplayFast.packedGroup 6 0x515e1949456aa1300fc9a3412b868604aa236c64308d9541e1a08d84aa0b1d041b24e01805a38023b8c1a50ee153e609c94f8a94b0ceca524cf1898a33c26fbc3411bed540e00c80489f7350c47dc52438996490a3dac33d0f6927c619e89f088770ef421d47e9866e1fa2a80c33d17a153fe0d88199203d35966b28d76a41f131490784e2a9fb04ec42454b59b420f246e34e0fa04e383c720820d1c2d409e81394b51ff91fe609f87f8a96704f4a594d67837606e40d68d66a9f7360c0ce8ffaa9f30cd49c454f780864a12365c6cb09c953761438678856b0ad423f54dba9b63684a6e8dc6a9eb13fc1db54b7a96e1fc29bfd37f09c953ce26292a8a9e31314a77c337243d53b627394eb881e0d92a74c199035e35d2a73d26b07d5539619b91e0a9c7351478781ab1de153861e690cca9a70834a6954df8706145c28686550911536ea6d90db078243eaa6ec3bf1b5d536e1e383cd2181536625d84b9193d535e25d84b917f5535629985370511534e2a98706a9a31924763445388a61cfe3b2873ea99f12ec25c896aa7034b4c33c4d85898a4e026bbcf8f1ffa06746c24d65a99e35dc0cc8d64a99f06bc0d18f7e91934fbc78588cd085e2322a66c33f0405531e0a894c6a9973c347a68ef91eb237b43b88f32a99301ac04954c782a6075aa62d0ef22220f1c6dd54b18a760e6aa54d4a929611b2e36581268407131c1018126a987130427154c1938a0b444e354bf8c160faaa5ec0d3091e1202130d1af04c20c9aa5dc03b012552e6107820b1dfd52de3c084e4a04f083c1059026a96b085483545838b060e6aa59c13b101952c652d8a85046e29c2a57c4c7066a52b627286cb02514ea628881ed275152ae19f9348a00b40f4802820d21513f9e19c8fe6a95352a452a823914a552a611e824314d5257e263833512bd529e2608466a94b133405f812a8c0710c430154a3866e461c95d54a18a2e141431d46f5a60a1bd4904549f80ce024aa1bc139286d527676f826f1e45526e11b949aa85b50b43f740598cea016433b549b83ca085aa4cc23f048a2daaa4bcb0516461bfe2e184d30236095419e823b291607943f586cd0dfe1a0c093829d042d50d612a948aa763119473342a981aa061c15e4125864e0aa41154101824a02d408046298c5250d49d854838be6419aa35d46b290630c2a4ad1cf03f14e960b982d5274a3f9aa49d1870e0951560f294549fc702fca2942c7858e0d047f153b389b24eca062c33d018952461a5944c9cd72d6c0ad8bbc8ce739ac8748672a91f056c76e548d842a400aa41c35329051b6e1948274863b45ac9e7831c818345ac06084ab0db551ee27f947aa9134f5c36787232911522e0f2832d0d61522632293d8a90f4d8461153d984aa0b249ec52d18a164b42a42c32d22b950561a19415257551a60399468a7830d2c0be834309a64e549e082b8a90751ac1748a0aa90315bc02581daa8ff133c56f547386c247fe8b191fea8c751cca318c30a8e70b741658c62a86f0d0ca1b51ab866e46aa939c33d018a193405c9272a30345c48b5918099e3132c2678cf0a8530ca4a385263868a498a062c4cb2851030612a9472800b031400280c0a8fb05440a981d8a8f714042f154798b82301aa3bc349236951d605c94528577099415d54738c8a0c72a28d4510e6d51c619b9456a8df1cdca36d16b25754576322915ca8d70b741718a28a8d302ac31e85bb2361457619e82cb04aa046c26993971ce227c43f6807303c61c8c8ae822aa8cf18cc13a546588861152a31c2d11845518603980e5869a039230fc61f24b61952a2fc349270951760be91b091d70d2c0be82f528ba1b4c3f89397166a18f42dd88eaa8bb0bd41a184d326d6049c03980ab28b3516414d545b845a0be4a2cc3252729515e16e8360a8ab0ce42e184cb0f69514e19e864d24e61c12a28d17126d5513e0db903ea89b45c48b583b9064a4602a25c33106c146061a19180a89345ac31e92a886df50941b74c8b8c8a322aa09d4130e6d511e1a39384a88b0cdc8de54438b0e0782a20c6451a5150fe19581fea3130cc432284cf231150f629e8678863f0c7c9eb543b89a60d0c093536b86864daaa1cc9a50b82261a9f1d3e328713f361dd8fcca7c74eec9f15439a776318aa1bc36122e64f5a1d5c3ab07dd50d605c80b315d150ce2dd8073045d50c60aa8153045950be0c392c5007a08baa16c7cd0bf939be59a834309a639baa15d361171150a63268682a84f087494340e181c2036c00b5425850a19d20fdc1fb283d508e2908466a843113425b541f86560d8a4bac6cf0d8e03f24b8c97112ea005aa0ec4cb28371934a0cc705088602e493843b989a60d0c8b8916b0771502e0f2940a863f1b4c18f453d851214f49d74297899e0a5aa0bc7f10d0550563f886d32711504e8b59396a7170d0437e938aa81b0d04a06431d867245ac38f831d0725504634185d1176511ae256846aa81f170c1a0917d241108662018fcc826f0d042e1821881cb13640728136a81b37dc5d9540b8b8a4c7a7ffc1b51ffd50261748828a80f129c3bd8456a433110c2669218a80b1a3433b53fb850a19e28a7d3fb1f22453c6c353fba7f606ac0db8f76a80715fc3074d63899e358aa00c0d525894ed69da8b3105d628a29ffcf1725aa3c4a9fed16b23070ce48c14d8d9b1a) (ReplayFast.packedGroup 6 0x9ac08a8993294218cc7d448df8c66467a13bc2771e52005405443b982b6090c7c3427784ee19d41dc9289128d0ee67949409077222d4195956e87733ca4a048015002225c413b8993097a20a433a862b06fe0df439c873b0ef61b1c34d845b02060e1c025896107d615bc3364277a34a12fca1c837f0d0e251c19b827711be1cdc8b8916b07721a0495492bb0c8a267448d84d905e2261c43288890252106c20b88b50486415246fd4390d0e251c19b8f292812144c28685050a2e4eb41b043b9866e12fc8b592a9257619144ce891b09b2097c4c38865077255f41a588de84ef50e43438947066e12fc794882911f60ca4a379471133a261c39b84d92afa45c48b5886511be1a040938129016616ec039891b04ee0d2c186944c9e5350e4ace80a711f604544c994a10c6619d4794868705ba251aad5c49d1f7d4c7e0f2807d263d56a626d91a4a873269400a801127f250e4ad389711ed616bc45a53ad86564eb2ad3c5130a0a16e296fc42725bd569600a801105160b3c32680b901de3a6a258c4d10236110c25894f8ab470bec1b955a18b7219daa37c33728dd0db6177836ca8df0ca4a379470ab3f191416a8173201556767df957912c152f626c94bcaa4f0d049074edb9db6549aacdc79d09c1566690684e0ab2b109449a557986fe0df4abc55918c8640c495d5575a28a55d4286850506fe0df4ac88588ab270e041c19598ab2355b41f4558f8c862602ac4c4d508fd56068b59444aaeb45141bf837d07ce3efc4b189530b82144c28685d924d207ccaba955f1ea5550634484f29fc709547f1448189aa1202a44c33b291154ae1ad90489fa714a4aa04fbfab120dfc1be9593032e3efcac881cd2b2a3f4c80995812a56179486695910c12182cac790dd0826165c35b55819f7e0df4ac095909fa70df47df95910776143428285891f7e0ef47e9911306fa56441bf860b2a553f4e7df95892b260df4ac883bd03aa566c0e98fd32b2a065c1dd81f726ea1b843858f4d06b655fc2f28250ab3742241de909aa6eb07dc9ba559989ae12da35bc5510d6d565e4968387127548b620d898a9047208c4a0813910bd3efeac9958906fe0df48608fbf202e0734acb4fbf86fe0df486095932b123efc84881d52b2d3efeacd837f2b32564c82b82c306fe3efc0b8819703b20dfc1be90c10a5e007488185e50c12182c87f90fd041a07dc9af922cab370dfc1be90c10776143428290ef0792162487d559986fe0df486095932b12074cacbd59721f5564e1dd850d0a0a0dfcac995990b1e43eaaccc37f2b260df48609597879243baacad05f077a4132ac9c3bb0a1a14142c795929fa70dfc1be8fd30091564e1be9591ab2243341df9110ab230f0c1de90daab1f44541de90deab1b029c47452bda57a1152ac5c0b30172217aac4c37f06fa56246d08daf077a36eaac4c37f06fa56241e283cb218156261bf837d219a0f048775587898e0cec3655585869e04d2ac1c5f11e1155d64b185130a1a0dfc2ec89530b823d1aaafc953109e10542098e6ea31b560caba83810706463427584b6a31b0dfcac2918d2abd560eac1957b1ec155d61be8f3d2ae23ccaab9c4752ae546361bf8f3f1eae55d41e083bb0a1a14142c785891bfa065c3058f531a9a3c2c7a881d503a607342938f1f00923bdc00e8033231a48b2ac2c3bd1e811ade019820d0d6e093aac1c37f06fa3cf41de8f4aab030eecabfc50d0a0a16229fac3cd27e9053e0a6814f0d6155f68b58df6aaf755c47ab557980d20fa2abbc37f06fa4d02abac37d1e6155ce28685170ca555c627591a4aadf0cdc1b0556d80d6162aab5c4c309822602ab4c817084a206a97cd2f912ce10cc4c552f9884a10b44bc42ab85564be2118c59f0b4608c2ab3c4ff0a1216e2ab2c021079e014aab1c023003203e40d980548e1b008c38655619dce3c340d78d4eaabf3d647a683c31e815576219842d197555660d89558aab714a49164f239e463c3c0da8f049e4706c40d68f22aab3555c0da903aaaaf42740d6906099af15641e287ac967b335c5ad85771679335e2bc857b19ad555600e8390a45b07dc0d6922ca33706ac2a685f923354a8e016841525452d2e3218b4aaaa7110c3bb919e8f131064398411d87ea12f43c4400b823a047c00555518ba2170c66547bd8f7a16caaa7c4bd0886115c1fa84c90eed54a629183cd0d55466e2be919b2a512cde59b8c590596309a481c6451205553614986432a974a3c93055498b822fda7bdc3cd1ef5551e3218bdaaa8b190c48947d38fa61ba20fac47b03e93bae1ed8eeaaa8713fc32953698806149c9b4843eaa8307dc916553f8e120942a9ec55b0ace076aa9dc3bd0806149c1d28001246954e62af858ea82f134c1a087530ba21b4ca0b553789724e42a9ac5c323c154ce19a84c7243d502e03e940aaa630b44a25552f89ae0d24099552d8036149c1c852ef806e4bbaa95d10321c60ef488d536f80324dbaa94c0250346014a930c55924c1549e76f8ef3033a351aa5bd4b7255139ae7358c56aa4b131c272920d272d548e0ad82df1f0d4dfe262937eaa4300e40c853b386924ecaa8fc0b30676080aa8ec6890ce9546e12a9474a8a351441b25519848e507aa8bc24706bd54561b0840f09cd544e26e868caa23157c1d8550f89ce103ca38550da41a139aa85c2dd2945)) (q (ReplayFast.packedGroup 6 0x36fc10683c124ca232a24dc5130a0a126c2dc46118a2614143088f790b71184630685e704420dfc1be90f3224e434488e83bf1ef24d74831460d8c221d342d482210c1a17d493e460d911a065c30885e7044216a430688bb134a1d3440f827706a60dfc1be897929f2385402481c5250626641c390d3217e4044019820d0e0d223630885e7044216a430688bb134a3efc3a68505002205b4024806d022e3854444927d11191836343860c8c2316a411089630d0e18424b1c5e72afd1d362f38f790442447c1be90cf0e9a418245dc8a312a216bc4b1474d8bd625e44b183871331179e282837f06fa3ea43a683eb0bce0124035816c8bcf1d3424d8fa904423fac2f3911f22ae22ec2e088a8a2af07dc83045e79fd6126c7d482210bce419470ac1f70bea22ea2f3cfeb06fe0df43a683eb09363ea42f388bb03ee4154048922d1c293fae1be85130a0a126c2dc8fa921a214bc3a6911d0442449c1bf90f307d60f9c1dd8feb225246948ab909f0cc655cc00151578a0a145c9284feb8cca197c84f80030dc6418c9a990208e9b126c3a6837d06fe0fa4282850d2ad91d361f285130a0a126c2dc881f0022145c04991a50cf21d3492884d924ca023a7d4c81f04ee126c97c4f7984421a1c3094e9b87860f3c6ce498784420dfc89891570826443a489c22106fe3cfc6f484171e8d21962138fb6903f126c28985050b7247f23fec04929d253ea110c5130a1a4fe411082770ffa1a2ca1c47fd9ef21ff240bc34d02651ff6432822104ee55d49fc85130a1a14141bf80150022145c1be9593234a1a1433b84d50cea18142f180eb0ca6052c315925109325284abb83eb1cca024407887fd1022250443a864312260bac74d47fd8a1a004491d850d0a2e194c1bf87fd1e963cb47918f752a9a3c0a3fec50d0a2e194c41187fd066a04e440b8987103d1ff63fe95a510813de6432822104ee55d41dd8d79a59e4692432c0a72942219433a489d8c86132c3f44865844209dc429d5712ae90a9e0d78199036235e213dd27b233909a67bc8f870346357a114cff7033e40fa112d0a506b6419a072c08b01c9088611093f9234a126c11482251fd613142dd84e10f360a9c8b584d9057e3ea2114cfeb0b76131419b86810fe21e04114881709761382114c13f09cd089624d886484433fac9fc85e50b76144c28685e3040a0894039808b044e0884114885304f6029c134957700ce53f40f942698a0a05ac024889d04d20c9a13dc50506fe3cfc7858ef700661564383819703320684024827b1e3d214e26283370d021fc4369937d29ca4dac25d8852a6fb0cdc1a98d9f027a39b442b42258a1a144c2f18feb0b76024ca4f806926fa55f41978347044a14141be816d299e0124ac2955710ea412c0cc9010ab0b1314a728681027a1fc442d8781243555f628685130bc6024ca4f937d00d23fac2dd8505002205b402480a7299e55f444e94e503e61ca47df489d91d221d40ad889caafb04441b55557ab2e249a9bec34f238a44ac9bb812e9fd7144c28695570bc6556404588b526fa55a409f87af27f2143428995570bc6022c1a795591fd613741bf837d2af94df6aab85bb0a1a144c9fc85e3069e022caac8feb09ba0dfc1be812f01564df43d7957d86e2182424b83e6a6fb0cdc90784bb26fa25baaabd55727f255f424d82beaafb555cabe842f03e64fe41bf837d00d20fac30486050ced55f6aab93f90936367aaacd55912ce10bc4a95559884a10a44a855578b7655141a194cf241d551642b842510a553f69fc837f06fa269430490d921f20f046e254f986fe0df4217906120960efc82a42a78b761e6c3ce916b0ece1a0433d831b066e24b44a0893507ea0a9c20e54df9f363fbe7f781a51f0951c619e91e0a8731db42f14e6f80e639baa04c08b2b0946ce19a951884d3005428b8647236609a213dc27b02d54eb63229544a5130d0c9074fa9a41e2cd47d4474d8a2614142dc86790e9a125a7d4c33710913ca6a7c917326610afe79482bf10213ca609f94fc9227562c48980b51081367e496813d10a526961bf837d134a212c1df8a11878e367a4d2c37f06fa42fc9fa90f0933b1d8c3d04993930202d440d4971892e3d824acc3bb2b55251e121941e9237103c1b048fb884a139245ac06901252226aac955690cb12ec49648298f36139a3d7d59512591d3605394a089371a1c33a85050a2e284213bc277128e126c05394a10cea19e434395a68937126c13b89470d0e269400a80112b4e25c445a86790b5e052c3a68277128e0d144d2850d0a0a0f5447d836b05ea22242c58a028e9b143428b891b0caa1914001449b905209dc4a3850d002a004428b874d06e221941a28655123603a432280b31db109de4ac88fb06a609dc3d78015002225c419b849b234a13644c9899d130f12f4921449b92b223ec053849a92c30dfc26c80d3252e537a24dc9610c56144c282837f06fa469433a84d90cf216e4305849707ce126a4b0c95911f60d4c13b87af90ca029c3d7882892b30b742898505002a004445a897112c226942dc82470b5e256433c496184d614140b791a5130e55dc4b08fbf0936044c08a94a103c219d43058678893725847df82771052126c09c84d910c9261e135850502de22d416e83531112090c0ad89872b3a3ca24c3c26b130e3ca61868f86930f) (q (ReplayFast.packedGroup 6 0x138c7ae8d0d09ea1e6c20c916b0e0a4aa4484846501a239621bed5930022258424980110226029cac9837f06fa528433a8679297e3de2244c4892b26122428685172aea004424686530bce0dfc0f98611131e190c4b5897d08460e7c87b46118912179c0f98011014e5284aba848d06fa184447b863312de2604211838721a9184630884d307060cd424485e703e6004405384430c864aec3f487ed239a119c1cf88ee8c231224aba8011014e12341c1885b10be227441d449b8c861fa2244c27709120e0c09e861110be126c6cf885b10ae5514465879d0ebe1c1c0f983870e851c1e008848f2af1184613b848908ba56a2244c01112c21314a678383091226044b7842509c21e6c8b592a91bee235c04591c52759122624484c5255a0e0a244c011098a533c1c1837f06fa1fb43f8869b0f02122403484e125f20facabb856f0e0e1094308887c8e0f0e0c43c86118c860b9c3354489898a533caac84e08707126c1bf83830022122430894bd128224d42f382771276190c3d785048c23126c4248489002218443cd916b272e55e424786431281184624d884909a6122430885e78bce0042308c277093624ec3d7921a8913122430882768913126c4938fbf0022123424446118936004449d892d097a555c49384c5085e486c3ce877b2b1a18cc22d460d8efa1d822f3c4912ae9144e32185058996110c25c84e10f3645ac3c2867f0cf6119c18d87888913126c4a080110a1a145c053865311d2528449d86430c6655c48ac447784421d3221dcf530e0e3cfa1c0c32905b60d8215fc5d1241d0a1e3a0834b26620b0ca26422592be1e94107920e82db10d4acc9208802b1364a044011802a09dcaba80111af1005626e8959093600540088927102604fc17485130a0a145c45d85b91e4a03be9288678802b004424d801504ee03bc4938813027e0ba419b895109764e443d3874106c20cac45140ef92b20056342957525ee004600895752ae2089400895750916214c6eb8fa90c1a4692008c49b01de1a3400880ef002a09dc03582210a0a0dfc1c0837d070612dc25f809102da0a1c1f3860b057e3d4c79f8deb0bce106c45442bf86fa18444b38f3308063d6a143c50502da126c1f282870c221ebc43e896711520cdc25d832b04864872143c22106fe3d4c79f8f4f1bd63c2c02481b11119005624d8277002201ac28683810a2e0e0c15f84b7002a13640488653092e126c110837f222a43bc71a905f2232106c4548b4b048624d2077c277002203bc1128015050e0f9488d42878442184a112c49b002201ac110837f1ee23d2c7ab8413126a206c4c993a281df09dc008806b04421434282837f0b1603bc7b88f4b1ed208944c58f56844b17bc78c40ef8a1a14142c5849b0442089409f894d01de332443a4225844220bc40d88010b823322077c49b129a170449a4015893655a409f87ae8023089424d827700220afc1bf838106fa0e0c25b84d9092e0fa2008c0110a1a0dfc1c0851706fa0e0c32983e908ea12da008c797044a005414380ef06fe00441c0837d07060fa40498497252e023c7328477096d0a1e24d822106fe0df478d8f1d1a8e3cb4793801b004e1a342f283eb1e3e182c2098f25080610ea077c0ef09360ba417188e881df126c40882dd1011005624d8225002a3dd434683bb0a1a0044abb923b103d005600a801107020e0c14380e901de136425b4287844a1e5c1dd828706fe0df479f8f311a9a395c78f801b01f21c32143c37f04ee126c1c18093275a01cc24494cf0f5e13644af9544844b55d4ab8850d0a2e55d42458653002a0044ac980eb06fe08843cb83bb0a26141433b8675015216e414395770126023c73293ad2476207c7d482251046425c8858db71d6640642a987ac844b126c11287fd10e9208e20990bb2066375466b8ed2903f08841bf8f491ede3d54209881e8c1b126c286851709ae194c30689870c86208a3cbc49b06fe0df43cb830d1c720fac7e3860b27f53ea624d8fa912693f1e24d879713275094186460d802a00440758f571cc618344c988569f53206c09c88569c731e5c286850506fe0df42c583ea9317104c4c54dd789ae13c23cbd5770a261414ad087971bae55c413b4dd7aaee126ca894797aaee065c1dd879703960744aba827704420dfc1be8f791c723ea409f882f1036170481a8dd71fea443487690810066091c9294fa9893608844a689350b8244ea7bcc49b0d1938e624d95750d1a3d82489c073122508a61a282289c2b0bbc90049a5898a48224ccc3412a6925e670d948d2101258e70c9001042a41fa489d4b927dd240eacc924e84530bbc7e341a9835208a40d681b10332401a114c22903363ffa469d20d2435232e42d84c52435223620d887c903f0dfc1be8d571e923c5c79d8f010036491a3a6c61112263d4c383c41b1bd518461108913082610546f8460d84420dfc7a584131ee1179e7ab80491e16182c0fb8f508937207c13b85e72ab2179c28685050c22163c1be860d093643441bf90f30c22179c28685170e0e075417a8dbf0caa0f0448180028e0f0df4306849b21a20dfc87986110bce1c1c0e68dbf07823d441b5834903e51c1e306849b0442449c1bf90f320421c1c831820d012238e411788d28e0f075c110860d0936449c1bf90f306fa434430885e703a2071c70490632042) (ReplayFast.packedGroup 6 0x141c2c5496f9ad6068c7c2496b811608aa4b3c15302a2537a4b0c26912bb35f40ce8ff692b303ec07a8e9492af08e46fb91630fb5254e055945292a3054c0ab9206929b019ca6348a9899a02d44544941841a1a0a49dc4271f7524d62af86a8925b05f4900492789ba249c7eb8a40924f10b42198a3892430d247d1491d817e0b2c324833b232d24269b281269197097c96248bf880e12b422a418b831608ba220c0b5040500462208c8f18f6320c21288cb156a00446328441191e22fc09f8a1d123e032446b8bdf18f612ec2208c8f098a320c47bd5991bed235e1a7808b025d22fe2208c8f0022319464184c3117e2e2c1958c7b09761094a7748bf91962ad445f8bdf19060d3c2208c8f0022319448f808b171631ec09782430976109459294e50b76023404c8016917f004463288bf04722e2a45fc441191e31ec25d801118ca0ccc5c5832b098a22fc90f48cb98f600446328b8b0882323c09e833511961e743d3875f0e82507c64188d7084a4c7433c81f702960122465c441191e12ec263801118ca04f446548f3870e12f422d48efa2e61d4a472c3292a15225611c87da888331ec0088c65066e22544778a1d17160cac17484410b5219e43158c89097a490c646848b18e20e1c22d87830e820d841af813911e5110663d801118ca0cdc44a8c83088219e4315926d191212f49218c8d0916239463844b1897a0e1c206444191de28740088c6518f612c4174889509d62e2c195891f099e0fd442784b7088202746448017097a242455a86ad010e2f7c47b823929463232484c337023604e43968fb4896323bc50e801118ca13c464184d709aa322455a84b1191922560088c6511de28745c588952536323247bc0e325b52256174832b112a528c479cab504721ab45ef48ef991223bc3888c8c91df31ec25e801118ca0cdc0538c2511db18cc921488d89ae03240438130802323b40088689191d00460088ab5068623bc6448c7b097a223448f80a7014630945c580170c66490c64680d7117e486c3ce87150ef62ce422d8b25070e42e42478c7091df28740088ab511de323c09d8c7b097623cc5ef833f269201f464148f3a4ca0b0c25d813b098e248448e84e30f361e743cf917122d61d7c36380fd020602c4056936b272e2cd431f8641190601dc3a1931d0b8e006c29392c291df1a24476c011156a23b44778a1d0276323c3b684f117be177c26a8c83191a03b42e880b51da923be1b988ef022204546e548ef86e6322417e8c250c660c045928115227e19dc92d85390fca162c7f281b7035e41da476c011156a1db464185e717bd2396211838721a1004648f88e5191e31ec6418425191200442898c8c91d3130442f44578c66115a472d52f080244f246bc5a9191e12ec64184c3084a13943ce875f2639232e27288bf884a320a45dd4490e6d1b2608186c906c122a609c8335114725d40934895816a0484079845d01da117432b86431d8d22362688c8290fb0cdc6c24879816a486243ac2af274d0a5614a829120010a4e74682931cf121be0d1824e8f5f006c1e580252699159626b928b080204ca2b1c5630cee167c409451b8a5e1ebc3179554851f01048f4425d8b3e159428d4097812e0a3c12e86bd0185217e25c84e2870704e41c1485b8886130423446cb898e1b2a42bd4b110a70e6c29f8678909f16841fe401180224eca424c011270109860088260908300449de40e180220382064c0110191020e008808283bb00440ee483b80223ee241cc0112425038e00880e2905f0044983482380224b4a40fc01122a9100600884009037004492e48138022485228dc0110a3520461e582189013479c28483fc90030f0c93392a28ffb1ff4720841521fd1ff620984171c591ebe00c802300a91eb609c93e88f2f0b3ca1b4791804a4dba3c4c831106e08dc419477d8bf23e9a3b0c7c301251d3611380928e1b17d4293801d03ee1e42308c0390125122624485d10b82304a244cc050b8633ca23bd5512a922fc21c1c2db1e510dfe0ad81fc802f004400b437d86fa271c16e89c286fb0b8c1748b0a85e710bc212955d199509de33091288443538c0688d5103463bea068c1bd034a350a008c0110442029c068422187060cdc1be827709120dfc6c240d18c7a034432282f311c903460688489044211dc2f382f311dd179e6fb916d0ea511de17988be8443034423b8383066e0df413b84890442255c4a988ed09720ca4907895f082e543a110c5e7002203640688383066e0df413b848904420bcc47788f3085212e4a9b94af0f4e01cc3a0945d112a251c43742f388ee0df413b838309120ca4aac950e81a3179c23b8383066e0df413b80d109120044427885b097254dc6c2879b0c7a18448b580d910ae10a46fb883905e620ec383c3292a1d0bce1798e648bcf0df406895a888ef0e0c19b837d04ee122438394cf1b0a179c4af807308ee563a308c0d10c8a21022f3c0d10c86217a28bc4651e8114360a4852f003a4b0a1bfc37d299e09da1bec50d0a2e55d4008848d0ca6179c068848904420dfc8c6957b109e25743218e7112a6557c20b910a81a30df4244837f1e820044ac9827712c20df405380d111ee26041c18329091208847ae84132a1d0346008959304ee0df4053848907060344a3788f281a300444b0956b09120e0c11084b90886)))) (q (q (ReplayFast.packedGroup 6 0x1ed248dc13d295d233609e895e917b0b448c4429786820a5a45bc33b27b122c61a29384915b524439b4899a4561e6a449c91b09c520ce5a58e4d041640d2103c2931136081c435823d11220a4c44d886b11820d6439983371066054c1738837027a22c40538711112622b495d87ed0e46247444c88a5869646ba41bcb8b26611cce05388b6852b054c0aa829486b30a4c44d883302a605544018139123e0d2c14ac22d045616ec73742078526226c41b88bd052a081c4018139027e20cc487835789ae4a42103c293113620dc1ab8359117a22444a682f905fe224c0a9889904aa14542878519114a19542f186451bee174469590330fe6081c39948bd906e22f4149889b119a22644608833027a04e44588803014e224c12a949f0e2201cc8a988ac919b23344608832919b0a4c44d813910060be44a64837917a141c0a98155119a3cb4a3e8ef3129a20dc1dd8dfd1e4e083444888c1045a0d2c48f48cd917a0a4c44d8155119a226417888b712620a6c46080731066229419a933109a24eda498c8cd11320bc44498293113622dc45e889106660d8439b917122d651bc4569297106623869b5820f16692336466829305160c1c47088910516145428781530a3219543228f01041a178c7b748e185160554007891f069e0982466c29311360be417f8899116e224c149889b2a621cdc8b5917104aa0cc445e88cd1122233e322831c919b054c4608fb4917b0b0c45e894d100522f617482931135222e7a98f3908063daa43bc49124d1176e3af92de81df0a4c4be80ef119a21ca077c97d0a2a141c0778fb90b72222a077c0ef12fa176c46085150a0e16e433c88771117219c4a04877906204e41b387fe90cf19e428388bc8bb7145428785db12fa219c28388cd1116170c43585b910ee16bc83c48cd9282145428385b90cf2141c28a85b9117b14647bc48678a2a141c470886d128222442dc88cd058619e49fd85af0c5626cc45e40ef92fa219c1a685150a1e23042ed829301de39044a440ef9f76230414985150a0e146414a85b901de3c12433c97d0a2a143c283815312621764467822f00e63a5478988670b723c2c2f48f109d2b0a4c4be8931119e0d2c28a85071f7225042dc8e950cf13eee7dd8e74919f145428785d902a6003c04788cf1bc7244c6f148cf8a2a143c2ec8293119e252614a8f1292630a4c42289311f8e252428a850f02a617641a8822f00e645ba7e3c34b0bce23127dfc52f0f5d219e433888b28a23eee16189409f73222c123886a9f6b25ac41948cf91c21704467496782a6259c7d49003033e41da7d4c199036240ba4bec5150a0e14644be85b901dd3de69fd863a9e53054c0a88d6f84d206640d78d6e9283143c283947d1282531a759c5150a0e56822f0c2410bc245ea74ad3fb06ce0c1a36dc2c504aa1b6a6f1cde31be208346f24e79850a0c1a1b3c5070a320d9a73ac2d110e139961a582c09c8325242e188c492c719144b14e3b80fa17142138e3a9c7317042138ee49b3f15e42fe4d79a85a2cd2664d2550e6d200620a8800925b0bc44964c8989ae04ca632c13927712e2e39b917122d625aa592c2432945261e24584f293030d8439d869b02a6054436494810cd90d7611c835c92d74daca198b34923f200c44c93611065243e458823911b523060a98155069e25aa45bc3290656224a44fc4c50d0120f60f285c3271520dea63806b113d1e26174903c852b0a5444888c5048e238214ac2951136090445b4295847208ec4a442938a3246bc1a2850f0caa20f4592834706920cbc0a9800f00260a4c17d82fd01d20a543c484d3106e21b43ff864501663a04105820d264520de0a981510c8a20dc40380b31cea0664740483782a608dc0b9880301663a0214ac2950c8a054c8008e8d02e620dc0598806852b20c43ff864501663a32149c519235e0d142878655107a0d240a988c1121e247ca638981130e0a541498e84852b0a7414a8ff6930f411414a8e8c9303003c009810501d1247e287850702a61914822829505ae3a343ff810924160dcc343858a921f191416a9044918346bc28c83450a1e195441e834702a6230448f890f2b3e21aa48fc15302a221b432282d5201606647d5490f847608dc988888a91832c944c3815702a20a249888980907b2c948d78347068a2264460883d10e20bec4c3890f04764c4448f490fa98e4c4446085150a1e141c2ed891f0b12170c1f2906a907b0d141a388c1046e065c1a4883d0a1e054c007851902ae054432a8c8918ca0a241b482fd1b1a420c78c838f0c862e2c837848b121d322628781970a0e054c0a88f771f360da40d48f870b1e069c6ae83e51f1d31961a285190a1e19541a388c1046e065c1a48153001e004c0a88c65033a067c0cd8c891b1a411c841907705fa190c95780e9121e0f741f284849913065c1a283471182143c283815302a20da40d48d7d262e163c1f2900498cb143c0cb850702a60544801836903523fdc2c781b31ada0f947fe494180d61622255d16b0e3e0e4c15084ab12812c062e8807d16012c9628385190c762c9433c4b8b922e04ec4054b4b8b7625e4107820d1c252c9628a85070cea1a1c2dc4993865a27c24c7c13b26c1262e196811b09a607944f8498785f651f24c0c50f0a0e162c8c882fb00d6531a4bec15102a606a40cb89758a1e) (q (ReplayFast.packedGroup 6 0x54c28c813f066e1ffc4608733238a44ac435886d10e2197444082390c9a1c1470c8d1920021fcc10891848d57536c0f946a79bee17448be452b8a56218427d94b302722092332d22522e6456a30cc139244916ce0f281368a8f21cc418813d110914aea5987f889f72114a59894288a30b34172880a84d345ac8b884d304d2049a15ac645000d09ee321800684d348149cb424f82a605441348f2912b9074e98c82b48377184c2cf8614834f0cdc8de8249230d0476245929a808f40a4337902c800f001c7b386bb1e76011c1e48f54808f3c5c1278f01034e06ec6ab86bb1e76006c02387b7256a1dd46f9803f023a001c1f583f10ada09ea023c0071ece074c1278f01034e001c7b386bb1e761a9c7b781bb0a4615f42a58f490126011c2b38227028a475c94b808e84f7014c01191d708f63982127c1bb1aae1aec79d801b000e3d9c2918fb4837704740038f670376152c12741c5838a45420ddcf17000e3d9c0dd81d38bf23d520ddc1a7023a1aec79d80071ece148c2be87b124663d547af83db1e9225243a341a7800e3d9c0e981a70006065c8a841a7800e3d9c78b81bd034a06ec6ab8f011e5604747ec8f6f034e093e7a483db1ebd069e7aa80071ece1aec2d98f3a823b3dd408e8d570d763cec0038f670036093c8e98f5523f2000c13d8451034e3d24a94852309f63dbc2a3857d0f6e4ad4ab28df3008214ac77681511082188a295d1f70d763cec0038f670a46059c319866f1ee509ee0038f67032e09ea27dc11d034e1d847a44451800e3d9c7aa85f91e2d069e78b80071ece1aec79d811d1aae148c0de8f5f034e152c01387b10f6e48cc95a934f1ef61174079849884f706dc8a88eec849f3c5c3d986a30d763cec08e8d570036001c7b38523037a1a9c3ba8f6f1be61f0c7a481a787523d5208ecf5f023a3c0401c8729023a3c040d38f491e2e001c7b3854b0d763cec0e28eed0e1a000c0e48f2b0cca3ec20e9ceed03623c5a0d3c71d023b001c7b3811d034a3c5a08ecf17023a3d247aa80071ece1aec79d852307521ef43d8411d9e2e069c08e8df2834f1aec79d80071ece1dc47aa411d9e2e001c7b386bb1e76148c3e18f6f0e8a00bc74a40558a2216e2003c0071e02093c02a8d571ebe3e7473083e5034e074c0038f0106aa3cac15e8291023a2c6a0d3c1a703a701546ab800703a63c020d3c3bb0efa3bb429b81a72a723d220d3c6bb0f2104760d08f1680ab001c780824f00aa0d547954055800e3c0401286bb1e76006c68881a70efa3bb427d811d0dca1bac8e992b50eaa01547af80f301f2398404c861923da3d247b992610f7e14ac26492350d560fd425e845104f513ee35d874f1e7504760038f01034e009435d8f3b00364d2c08e8f4909f6398430c8f5e89f7001c78081a7004a1aec79d801b05223e0427d81750aa648d41028f6f0496000c2018f54823b001c78081a7004a1aec79d801b248a001c78081a7041208143ca92610f7e0474001824b27d9047626486bb1e76006c68885272a5a48d4221811c8efb3bcc003c6bb1e761df40e68d570e9e1aec79d877d039a355c00d81cb1e563c5c0e38eed032e204435191f72ab6001c0018fb19f723dca408c6bb1e761df40e68d570036072c79581c71dda065c0a987752ac637cc2008e608efb3ec47aa86bb1e76006c1e58fb31cc2008c3be8eed06aa3f847958f7301f214ac02886a323a648d4201937300051df63be8f551f66398401186bb1e760f2c00d856100a61a8c8e9881100064d647ba4fb382a610047dd8df29f633ec46ab4219880608642f48fb29f7701cc9b84fb98cde3dd27d8cfb11ebd074e0e9824e8d770e5435d8d5707c23d7a35dc6bb1ece4bcc7af4f798a6a0e6a3bec1af1e2d1aee7aa86bb24d63bb235dc6bb1e921df478b424f849e3bb235dc6bb07293bce1278f008fcb150c3f2471da58e3c02373cfd303ee4d7a35dc3d31ebd093e78b824f1aae1d1c1278d570d763d2438e8f3b25563d9c7aa85f907ae0664105929d0dce1c2c952824d1dd707dc001471d8e3a37cc12780911aad3a567308eeb1ebd1c761278d570d763d2401d8f550ee24c6c7b3424f849e3cec3a78e951ece093c79d852f03323d5438e87af1ede100c99480029d2b093c79d852f00320f347da424f8032009435d8f4903323bcc7b385251d2a093c94e8f6f1be61f0c1dd8fb49d2b0064372918b23ee3a547e983bb254a000a779cf5f0d763d2429a8fc88e9f0f2c7aa46bb8d761d3c3c8cf3b077a3d523a7c6bb0776018c77946bb8d761d3c6ab46bb9eaa006477985590066066435d8f6f0f22156c35186a123ee462c7e981772472000a779cf670a4a3bcc7bc8d5700323ed68cd8f549ef33bcc3a7c74f1ea93bce7b383c31ea93a5600c86a100a51ef68c58091253a37ca3a7c1991f7a1d1e0488df28e3b1e4492b886e8b67100c2cb85ed0a8e148c20985b32a761ef43a745b38b2e1d1c38e85b29cdf0724036488991120122720c2dd112511b6265846c83f708e40fd438386520e0a70ac4c525592e2e21a955c96970f249fa497d8476502a4afc2c92a3521be012886e8acb46bc2b2494d868a38524a4c3c3254504ae269812a83bb0c8c0ee48c982a623224a0c2cb1a51084610a8210824b0d2c092493186724e9218ec3390639247e196945483f70ccc0fd47b58996) (ReplayFast.packedGroup 6 0x1fe6269811b12fe2e7c3f586490f7f12f44bd47b389a60ddc1bc87b28f7b1daca2247b3884e45dc3b5c5c10ed51e563b084f28f271fac95d47918fe22e7a3bec11b099a0dec1bb837908b71cb422d4761891612443b088210eeb13341bd83770c861df4233476189161d843bd8775099a16ac3bed1cd0fda2e7a3bac98d0eea1d1a3b0c48b0f0e1d8424f85ab131a1dd625e896c8ec3122c3b084d1099a25fa3b0c78702360dec1bc85ab131a1d3e3bb874786ea0dec22a45ab86f60ddc05a846888b71e1c2d5445988b2128422d47458c5619b2399c24906c91c761a5817d045a20dc19282c327811c363c9837c8dd745c48b588e08c930de41bd872c8c03128424f85ab8c86119a2b1c60123722cd2295c2d105ae0b2c50045198146005a287c4d70a0f038409944fb8656545a242c09d096d11462e891e088030caca784367834606bc7c14359a05a0a747644299aace19da149c08b045d0a2621394450b82476a0bac20b005605d2134c1b102cd003e007888c84bb003c12e4261801e158a127c00f10910866007884081c3003c07040c9801e0322103c00f1071038e00780e282af003c4174155801e208a0a9c00f080105460078812802f003c00b40ef8276547a009c02f0b55003e0a982990026055c0cb82070c92143c9ac815105260c34077800f0a0e163c1dd89750c123b742958f0b1e223c4c1f183dd1e0e0864784415382a603be14c868501dd054e0ab819702a2054c324801305260c34918800f849e0a4c3248155001e09a41a68260840f004c149864908a2081a127c013052619240ab81970615004e28c815302ae05440d4856f0c920a640cb850f0a0e003c009858b0b1e1bac304895128620cbc1a3834f06ce03a41ac824f09f6090c1ee83e5090a0a2228cc15302ae05440d48299032e143c28385190b161824375943106961952375c1570c921bac27d82e705d60a4c40646eb8526081a27dc157032e093c0a981510352143c283858f07ba0f8c1dd82990b1618243058f87208240ec821903709f6086620982188c93055c37582e702a6055c0a886490352065c287850726b6093a375c293014e239c0a9815702a219240d481970a1e141c2c7806905c2093a103c6eb040e2312324c0a70c911aee1958836840f055c11b82068c93055c14986490dd6081c11b88c5032e22941824649822a044435d452b82ae054c0a88edd1de206746a2429985323aca28ac5d1263d0a661498299113619240ab81970a1e141c4b3858f00d220341758515046e14ac22888c48a2b145483742998dd60a6228ac29302ae1924386819702a605440d481170616055418686130a2a143c00782610696178a386c157032e143c28393568dd7055c12182068d77055c0a981511aed19260ab815302a236340ab81530c920664353c1af1af519260ab815302a225ba31dc1a31ad514ae0ab815302a23eb40cc900c834306840d68d5a88a3055c0cb8155001e0c2c186834b04c10d9e0ab845106ce23fa27dc15702a605447c58ff9033640e21b3c2d310190a660ab815302a236344b381970a1e141c2c783e520dd0a561a0917e8513564449e42118b0e38120abc15704220a4c0a98151235e03bc197834d069e0d9c144867710ce19e434281d903ae18ac2c38609093a024414a852b0c910a5614984fb040e18ec14c8239052918ee28785190caa203447f864505ae42b227dc8c9052a054c3534289842203bc1b38157235e0d3c1a6829302a605441ab828928fa076c73c806b012219d4303849d09f618ec32482950d4f409c70b46498a1e146432a815311b6258c48b463b893a3c3227dc21101de05440a98157235e0d341a7835705260a240ed806b06ce51f424e8e790cea181c28383970122143c28c86550a5613eca65452b921e250a27dc153052a409c7218e3f0cbe391214ac8c5027e201a144c0ef06ce46bc197829302a6054430586050b0e19d424e862b1cf2075c048906f1066231440388db027e0a620abc21101de055c1448367052609a4287800f09e213548eb84f30a0e0e6c9a08498851308440ab80ef06ce0a4c34282698a5613ea0abc15701df03bc8d7415784220d9c0a9801302a202a40ab81d703b64fec305942482af004c1b380a9235e0a4c0a9815702a218ec0ec82890b0e18ac95f809104d219dc302822f052a4e8c324429582a624dc4948923118a0e1c4898de684d3054c0a881d9052a1a14304822f06a20a6442289371286134c134879b10bd0a66324829911220cac17489808533054c14c93ee8c93054c403880304724fba31dd1af0526054c9fd942505e2181c1a88547812208ba1b3c50702a614640a880a70c7619e433a860b00ce076a1b1c649000d0a6611c8206852b0cdc1a18341108a2304462421184220a4c14a85471a0a21cc1b388c110da0ccc43581e5283e1cdc1c981531de2143c28c91af069a21c414c8655000d0a5614a829310e50a56418821102a60d9c1b18207047221b441b8295069639d21b1c83106ce0cd4108815306c61cdc8b8916b12d621b42f3887a86cf0cac435421184220a4c43986a7106204e43ff91af01de0d9c9a146a78422135c94880ef0ac9151e435887304722304436421184220a4c2a34211842201cc1498873118221b4435887b0cbb08e40f283330d4d08461088873069246ba108c8850a1e))) (q (ReplayFast.packedGroup 6 0x4c541a481530265183625d837506f2101c1ba837b0c191dd63af959a88d31cc43ae840c88b7116c3ba80a308b21e54234837506f60ddc22a87790efe1e143b194a70f7a21443a188548f7b028c1ba874f0c9a24143a189068f2b028c1e8837506f60ddc4c8886308aa1d3c3bc89190f0a132c326846688b30f443c38459132111a642c874f121619342344787897212ec4b4477d810e005a3a7c5ab002d19261ba837b06f212e43a7445b88b60f44413877d097620522d5c0871461121e1bd8379023604f427a446989820dec1bb94a70c92473418d92ca862b0dec1bc84e30b561e6c18a873088b711a422d84868b570dec1bc8893063613d224ac49509c1121e2438968892b2674203448789761df2237c62b0c862032234c45b07a2264222dc85707a2116c22e846908de1164243446f87a20dd41bb8d1f1a3633f41ed849488d30f4422d845909961174243846f06ea0dec1bb80f50f2a11a2243c37506f61e1c403445b88ba0f441ba837708b6121c68f8d1b092a0f6c3de8cfc890f116c22e83d106ee16ac24a8d25090e34043dec7bd08dd16ae22d84b909960ddc2d587bd09c60dd41bd92bc8f7b12e41ba837b06ee03d43ca885a8b5716ac69283e119fd16ae1e983d71a01116e25c845a890f00eca7a848688df0f441ba83771a1a342468383d30929116625e897288a7126427943d18f7a0f44229846f06ea547495f90d887a3114ca8e862b0b56204425e83d106ea0ddc22c87790f0a18044b645ab8b561ef634484528efb116c18d87f88b570f4423785ab12b613c426b877d109916ae27884d7097e13cc1e8846f0b561264229881106ea0dec1bb819508aa1de43c2878708ce046c326883e8b570f444bf842312d9114e1e8845306f60ddc49f85ab101e132c40588471d9e240419e864d0ffd1e1e1bd837909961cc22d5c81108a60dd41bd85ab0f0e1dec22a84bd125516ae1e88453127e132c1bd83770b5611a442380ab0172135c3de464986f60ddc324481187a22634408877510b12046490845312712036171866890170f442298775127d1efe3f693968f7b205c480445b86f60ddc1bc84cb08b51d6634484f08e6b101c306c60d08a90f461e8868925e90f4626a84f107a2114c23789250d0a252c215893287a3114c499845307a2211c94b8901099e114c2b2837706f20cbc1a788c70c8a174469743d188a611bc49284d507a24a444a543d189a20ddc1bc83d10eb21d9c2e0841c89df2cd420b936a88e31a24277445388a611c439a87bc8e7f1cfc22c47478c661162238c45308de0dd41bb8977066e1fe4342867712da213c95284d5096e432c23887468f7b11bc229894e87a30dd41bb857708560f4239ac9650856133c1bb83790f79114e39a845324d11cd639a87bf132e21a42698375097a0dec1bc811b0e9d201e3bc84548f7f114c8a247478d0a13ba324c6491fa9114e39a84530e8e12343df8997103a04e41ab88588f7f1cd425e833706ea0dec3fd882d117204e4174832b10d21ab422a88e30f7e1e0a3fdc4d525211efe11c91848e8f1cd440389a10d0a11bc24c8375014e48bc47a811505ba423229fc84f0909114e3a3853f08a50d8e14583628a7f123440684d72326195c00388070c8a2442229c747066e1cd41ba837b0a7e21a43fd88590d0a0ba425e8835065619d41b0862b08a514fe23784990e6a0dd41bb92970a7e3cf4797868508f20ad4008453f8e6a11bc1cb92a50a0613fc29f86550ce2001c34287778c8a00423a7c77708a91d1e269811b0e6a0dd41bd83790e8e1d3c398877908aa204440e474789a6046c19b873506ea0dec1bc87470e9e1cc439b877907021154478474f88de0dd425e89970d0a19dc9528f3c8e8f11bc269811b0e6a0dd41bd83790e8e1cdc39d91710e621a6c9eb84bd1216265c4aa82e90d0a19dc33a92a50c56423433682f10af621fa3a3c3370e8e12f43a7474789a60cdc3a3874f85d20d8419588aa8e8f0de41bd811b0e9d1cd639a83350e8e1efc4054811891a201c4c6480b86ea0de41bd873509a6046c398875d080e1cd4269811b06f20dec3988737066a0484237843103e65464450476b8b5218ac33c47358e6a15941a7834d065e1d863a388d1120e229c12081e50b8616bc195930527161bca3a3c37706f2109c267876b23791cd642a846f109a10c41ba83770aee51141e887350fe111be4058761023a11bc26b9409102223544c685c3048225b425e85650e8e22bc1a68779065607949c589109023201c3b0480d900e2172405c80b08df1d8419b846f023a1fe442e480b89ae502408e835711c626841a087f8900f0cdc3fc43638cae0d8a3fcc37b06ee1fe2401c6430fff508c95d47f98c864aec26594228f271cb43c947b3884e358a3b0c7b312421a24237885506ea0dec1bb89870cea217431588590992190c3b084588f6711bc423811d127e1ab446383750aca0d5c1a6894b10ae190c32b85c30bbe43aa3cac7870ef611523b0c4670f0a1de2237c46f0ec22592237c76109a60ddc1bc87950b8245dc3f687ef239a1a7421087b3024604744b6837b06ee190c23747b3823a1e542e0917706f20ddc26987ef0d3a10840398761116a1fc436983430f651e563ca86850ec225da3d9c815271225b23b0c76109e61a14269811b023a1fe43d989a1173e1fac32484bd132d) (q (ReplayFast.packedGroup 6 0x408c105906692f312ec25c8a3a92ef08e44f44975865625ce174951492db0ccc4b6496f86560cdc9d0496d8472507a4b4c999148d259e25d878692b70caca9845ff8b8a17fa395c72b0f1917fe2d785fe88a3288c4f78a21053e12ec1a0845091ef0b449279163112b0cac44a429f853e04f409f8963135626dc26189b50eea26e2463c9f50f0222321bac4d9014a0dd214fc8c7252e0a7c09d8abb150a2ae426184bb11ed0a7e51089ef144620444d8421384260a7a2ffc23b0bfd231e4ad813b118e258c55c48c7898a12ecacc88c1898a231c460496589b219dc427848506ed258e26c8377014a12144aec3fb109e23524adca21141e12ec42449558c8a283a4a8d24f13b1253e2e18cac9297067c02449078976241a4a4c5c32a4d251644391de928710142c4493f8bea44b2419c83312f124f67818e630f323d2a0cfd4ff033d24ee9278a14833f3fec0cf9060927317044fa4937a5aa001a499cd4d1e16068c77b493186120daa495c5ef1ea524a695c8bd6924b17ac88a49239eb23be40d28f0c9233400c83b819f1f35245e93e8913223a17bc89349138bd617d488f41bb8c2606ec2f1491194aa2664534490f8d3e1e9a485c07d11b9241e2198998920b317c62d838718b1240ea9b8cd8920312747a648ff866e224a3b0c4c50ec123e626294b691eb0c1c2958f2c91e30fbc7bc83e891cf4b1c80e48e3866a515a470c2151df1237626394ac91ab392433c452b91ba14ac46a48dd8a56236a06fc0e701be005a46dc2e905ba27fa46aca0f05c6305a469c2d71631033e19b879b019e1e9a468c49d1ec1232612f82c087030cdc1c048c18d0223042e8924f17a1212e4258b4b142242fa463c3412a01231640484b687f711341fd48c1a49e317245cc0d7019922ce25c84bb15a522be24793c29157191449848a785aa3f9a452d2d520852286217921a819b033400b43ad875a0fa2409c813249d204619f807d1021226e26286a69123191c555488d8986109490d4775884a234c6fb46a7934a10ccacc42818eea4c720f4c6a71f09015614081e90cf2140c02a4887801a02a2442d24f1431220604d8fa08a831504311867890ff50a4550487b83123992439c6330cd921c62dd863d10db061c8d8486b82fa0b02434c2db0e7d103e207939090cf12e425d8ce090c7057c0b0869690c316bc205485d8c664e6a42dc49720dd21663228c6090ab0d2c52e48518c8a3232426c645164121262628902908f4f843f64845870e101a34bc6970f1921063228b86907f1914aa348398c8a31da18ac75d15f1002e18a800a8a1b0c542864699862a1a623c6c3150f1920d618a92e089fb0c5427e4691862a1a4234bc3150d2d1a5618a86949063191463f482f80e602ac96d482d96d237dc5d848278aee19aa412cbe90ea632a22aac5cd0cf6155420e48238b7651c2410c3d5257231da40ec4971e1920664fc85e71485205e3228ab0831b2f0c0c680432649205611494f71299143e1a6850e902719144a048118ba21094736480f9bee203621295988da313442e2807d0ea61b4449d480b898a10941fa875300fa17447714807866e09048b292088fff0ba4a7647f985d2224a3dec337065637dc11c91648f0f10942e894e48eff10b42e094e48ec313943d3874128511d7612f82f1278119260ad81c10cbe2ce2306c15b092b05a476e44878d161db2234c1e502b652543f541358efa04d222dc44b04c5116609c942888ab1574206c58b080b14cc298867886f3079414a437789b20dd63be80e302610c5622d83770ec210341bb83150f2a0dd41bc8859098a1ffa1bdd50d22ed0de63ca845906eb13141ba837b06f2115408d813b102a12ec20287310d0e1d744168433080d1156262837506f2214425d84050d0e21a42198494880b0dd41bd83790cea19dc93685a91a4611a218ac40d06ee1154262837506f60de418a8487097613843cd879d0e621d7c20285a90cf249b468e4315898a0c54243c815027e1ffc4b443158976109440c84c5027e0ba418a445586ee24ac22a860d127111562128932881b0ddc22d837506f6121c206898d097211543bf876312fe1d0c4b6440d881a13141ba837b06f2046c324878712d21cc43ae874312f5121e1bb84c50ffe116c1bb8487098a201c49c87bd0f2a21623dec37708b311643de448786ee131422d87f9100e131405387ff11e21164243831510b20b1494b890a8fff0dd41bd87fe900f0dd41bd898d0fff12e495e885e8ff30ddc22d813d081a1d864b6898d0c1a10944bf440d898a0dd41e8885910ae21443248d1f0c1a10bc24781f287a344ac051877c86ef116c1e8899b06ee1d8441387f9128a0f441ba837b06f2029c28c88f9132222cc4b9845908aa1dfc3c187630d3e10342d486790c56150436d8b391232018444347f987a2116c4cd837707a21d844138dbd0ff11d861e883750ffe251419b813910c61364a04929701c604c44b988b311ba1d844c2877d0472268c2e88485245e1eac82947ff87a21e543fc47bf916e1c8c3df437787a2266c1e883770ff3218c4c8837506f61fe422c84548ff3134c08d837b06f21de422c873086ef0f4494b891906ea0ddc3fc8f411e660f4494b89190c8a001c2b4926f0ca91fe642b837506ee3cbc23c82b48e7f0ca4319873f06c11ef61bd83790236131c27a479589b2) (ReplayFast.packedGroup 6 0x49c15f87630b8a1a9c21984c5097604ec53585af05022a2a353c9fd02761e5454945c5824e1e54353458d8476079419f83f50b8a1632353c6a70976226a353c6a70ec626fc4088a468d4f049c3ca86a68e5712ec3c0875b1d851a9e26284bb0d4e0afc09d876309761cac2128ae090670d1452e91ef01511cae26284e10f3645ac3954763857e049c41986870cee19d42d4862b132e27541b88373068a0b0ca1289ed13d60cb412a82750e321d8c4c849978d0e19d431586770b521e5409d8a6b06e20dcc1a282c3284a2a0c540832d04aa09d438c8763263a2a2a4c8d31d13e920ce093945f10652516a20924e9067049c343938506e60d1433b8675284a16d492d8945110e178c0478832931312ec53b8a6f12671094424492980d607ca480c425136d1d2e25d84c3101d19ee26295990cf51a6634c874a871f221c1c7478d868250d23a4c7490f190bce56c842d15a10afe48082f3057e2fe4600842d09ce1e6c8b59177249e2a2494b8bd4857f0afc25c8cd91bee1fc43c084e7085a114215fc341057e0d0466f85c3241d24061798127120227cca2f8a890d0e4d8428e8bd492030bcc093945f06821a1c48085e71335240651c8ad126c2147463948fb94722b4466c8c73097203ba470c84914dd23465c180ef13c11cae6fb8ae08d97212455646318c621b2a21dcded11c23d72179c2f3024e1a1c21d84dd11a11b2e273879b0ece45ac262855502360d0c59a93970d9613d42e3861b015a1caa179c43b05e6137448045678afe184a21dc127087624a447d868706e219d40a58373068a5094184806b0b0e076c0dd85670c25098e0aa826291f710cc21284bb024e249c604898915c24d8426283412692080c03c80751906541c271920f015602b431e86410c7e1e742e482290ef623ec62749298866109425d945f252e4ae4641443b88763d5a47dc99119dd1d4e26188fa8877049c3438b1b09ce1e6c8b885df12523d4c21d8073132e4bf417a8933169e29a43a98b0692672f7c9b3893297bf017c0474997897626649b5896888773d3434385df1ea637ac4cb8f0b0126083c1ed843b1811265e7a686870bbe3d4c78580930bde0f947a749698b822a2a494c4bb09ce1e6c4b4916b0bbe265c7a989991251265e4cb8df717bd24a62e0892897bf2a4c0778bde92d345ac67e8df712d133f64d589f522c227f258dc795024d17fe21385fe8ccb04e4332419d833a3efa47dc4bb11f5244e2fb89128b6708ec2d947ff827e1ffa134c52504d11c361a9870c94bb0d1492f4a318656459a399c2e70e650d8e22e8362870304fc1c04875839221d2496c34b125912ae1a084aa9423248ca6548cf8672233a484c335121104160829280934704f4a994441827611024d0c3cf233524be1e29354920701cc14a4805916613143fc832b14e9049e4978963024e201409f813d136920160938963100a2b444978bf914720ba4481879b0f4e1baca82499b951222cc15f4805824e24bc402899b1342179ca6b49a1866a130c2f3899d16c5266e09385e713e520160938963125e2a243de8a74824f049c4978963084a201409f813d136d265e57080ef1905201625d8127084a258c4978337132e266c54584c7100a1fe24cdc997125e049c2128963066e12ec4d0832b133629da4d0c4c509761fe24cec32b0ff1266e174920f26924e4410794ea932f24bc093842512c60cdc25d89f5136e2784195822488530b3c63d4233846632742148c90846710bc1194213867e046c9eb80b304aa0b2436686cf27261ac43918212925f049c4b1892f1187230c09d8ab9084a2aea497c963125e327455c85e717c524be0938425085e258c26288c315762f946498343125e12ec90793490406138c6c285c90b9e01cc03c8075015a1e7431f877b132e086402f8092931b055433a49758b0e4d1a48dc91b194a1094656491b885a10cc64e48c39442223e2128a2288a312ec25c8ce2888f1b44511429f84924e72093c45129ae111c461898d066a114414f812712ea2d8a093c29f08a2230c4c68447024e0cd44b9880586562d92093c8f9098e13943ce811b07ea1cb430d83350f3645c409380ad123600a43af94e50a9e25cc1958b67111e20a2223c8c3131a0cd4263811b08a20a7c4f988050976139448d94e511f21e6c3ce854f0c7e45c43af89f7024e00a44fa83f51052111c396498d918611444b1829f13560cdc4b9832b14d526061c387469187114414f896317c62a141a184bb26fe18fc4f784c509ca1e743af879b22e2049c05680b123c2153c46e88c317ce2f94414c0770b8e1a5c3a1445188a2258c14f8981131a22cc3ff86eb1051263614f898108a2131427287a70e8225b43cd94e50ba226344b18a76931b1bac9c6498192c60a7c4c084bb1572179c64e4981853e260419f8451098a13943cd91710ea6237403c937f23c2173c2e48127015a01d431f898c932f30ac65389918d2e1d1a4c6cc9d125e215c6538f310d2f0e341c58696930f181c33c4549865a0b8c31987470cd219b413c8103167200741c583870a920ed24c0c29f12c61314272879b22d637dc55d4787815603f2228c45112c60a7c3c38981097626162f38a3893030a7c22889630f0e131c27287a70e8225b448d807d13c11e1e4da84bb0f0e26da4bfcc7b19c602cc25c958692170cfc485497b9c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230ca23813d09760e2c4248a0e8717511c2638a23144a486c3cd879d22d61c543af8b35272e4c742dd863d0b520e2c12f93fb285e08621c5ca250696280405492810c66026c59c886b138d05560ad8048812f27a44ad801080130ae404b81550f3645ac9cb87a70e820024093899512a2255419591b3019e0042004c2b9012e00220f8d4210151002649381550f36049c3cf869b0f3a1d7c8b59397097607c4004893b22c21dda004d16b272e2cd42a7917126d650ec014896b098e046c25d820508ba0a2c0c38017012a030c35e86bf254e002404091610e8620ac525838d0d29002600483f90e62101c205861b08920e2c2d6883483e30d1c1b582c322d64e5c31e9171287602ac4f4895111d608a44e089d7150e278a0aac4c70976249c2724097824e264426382b90976025c212938f22d6265449d409782aa0d0c263811b09761174272937f11ba1e6c3ce87a722e245ac3af8741287600a44ca895508020cac99880cf11b609ac31f8097072624ec0f8931c82ab12ec0aa842513c105564ed8343098e13949bf87610f3619144eb815513b1027e0be829b045e07ac4cd809e8a930d2c92f445b8bae159a225c4250d4d0ae622582b90a9204fc25d845b084a4ae4556445b898a0cdc25d813f133a2382225c6310a920ae42259259154d0ae62cd813f0572116a2cdc2b90c62112e25d84c509c6230c27042b98572112c2198549121e04fc25d877f14ed155618b827088970ae409f87a70e821e7c3638549024e25bc09f8a7f04c60e0453642b98f3a1524318844b05721524318812711862aec1fa84c50f3645ac3b385550f3a1d7c1a58a71263a166c54b899704310ae609386310a920ae43ce844b8ebe29c444d8aba85732b0c3cf86c704c62a5c3ff8aba84c70d2c12f8a590c960ae412781570896193c13142b984be0d2c32888c905721e1e16187868fff0fd426284250f3645ac3b385550f3a29c43af859b26391a4604480168b370b8c3ce88430f3e1a6c3bd87150b5216c42d686790c5619a4336863f0d221ec455e89810e8e2ce494c45498976131c09d84e30a92166c09d84c70f3645c4912801108661e9c3a0879f0d361e743af84bb162246cc17487ff16364c744684b1b8b5217d43a2c7450cf12c462cd86310276131c3cd9171244a152400884bb22c231724e4c17d259a0a6a2cdc6310276131c2cd86fa912f097c414c64b0d1a180e33b95671319166e093813b1621152631881270a9204ec26384bb1392138c3cd879d22e2166c05680b10276131c19a8129244a1d7c8b584bb166a4e5c2a7863f0ff20cac44b8b851052180a588c9950f3529660c38218939304ec26384bb132a4e3a2a4c6310a9126568b5917112d62626a48818702fa184610c830c8a93049c2f2813b098e12ec1a180ef09c64d24101920f1b0a1e6c3ce879f00e602ac05885bb0c7a1c543bd86c70d3608bc4c48b7d18be152460b861104312626a48945d02aa0c32487c2470ffd116e26286fa82ab45ac8b8834b23024e5c4b581eb0c7a06240aa845b02ae093a430c30d1e5a1b2e1be82df252518c6093834706d626443188861121e4fec2d486ca91fb23849278c1914b11b2e25d88fd08661b2c2618280921f18c4093899110c20d1c054809b0c9612ec1fd84bf11fa10cc270879d0ebe1b2c98e85af131123f625d801112662b82430c127068e0dac161926307aa20cc05481eb09760fec25f8861086613843ce879f0e2a1d7c34d88fd263a16a42d7867914a618ac4e448fd953a2b6c53092b714ed226e2d7931c90c32a945708a7f14d22b9c196842502b6486c319890f04f118c60938991068e0dac318886105f64fec2d4813b098e12ec07784e300221e743d084330ebe1f3498e889b18322c7a430c13b098e12ec07784e300221e74219875f0ef6226c2d7931d0816307463e84ad10b91d6e3e68c188c632644093834706d60b0c93183d5106602a404a92810276131c25d812709c61e743d0879f0ebe1f3436380fd016218c43ad8861086616bc98e8c191621218625d84c709c61e743af879b22d645c447e8c51189e2cd49cb936b0c8218fc4144631827612ec26384e30f3e1b1c07e80b10d361e743bd875f0e2a117458d863110ba1524256843310c118c625d813b098e138c3d087cd0f3a1d7c31884330b5e4c7460c8b488c6312ec09d84c709c61e7438a8b55132a33bc59c83f5084a18c258dc13b0976131c271879f0d8e040c025869b064a2c6c31986690c7a0b0410e809296372edc8b08bae960f10cc545c5af1831266e32885d8932f12ec0c380e7011208ac11783250b760b04049863d00be07cc217867a9323511c093489ba2c22e0a3adcb7b22c22dca37dc4bb09c51a9e2198ae08c07234453b43398b5e0ce22e2c60303e50ce6219872b0df64c1215fc3390eb5049e15f81270b8a1a9c4f9813b0f2a2a22353cb1b0d4d1d6e0b9949a8d4f049c35385c5136a046c1a084c513be07943ad8a410b8608ec3b1c29500fa28e23adc9df0d0e4e141b98675068a0b0ca12862b1426281412a832d23a91a9e2e282bf02761a9c56c82f3134a1fc43c084c524362b4a353c5c5057e04ec0938687270a19d41b98a75068a18ac161942515562a6c12a832d04ea233c38945c5824e1e5409382bf0ec61714353875b135627542d789f50fc345dc3f0931c8eb7) (ReplayFast.packedGroup 6 0x1e6c3ce879f22e21d7c363827b086612ec4cc84c5000a187493282c302061afe4248ab0820710cc25d8999098a4584912936b287624345c38029015a16bc205840907f2040c040801b0d2a1ad230ecbdb244a2a3a077c4bb00220cf4077820f8c9a3612077c4bb01de2baa093c4c5000a049c21993990f361e743d0879f22e245ac8e787cd0d36498c107926507aa0b0c18b861d0d7b1af42d782291832295a35eca530c8647ea30eca7b1516299218bd2650eda498c26e936b166a25ac0398189055e207424b85eb0bde3d6c9ac84de841f498c26293990f421f3421984bb1332083c2008a6b15162442114c32d0c864aec3c782e30cd60c642f781fe841f10cc25d8999151e4584602412789ba131425d8005024e499493183d5058605a4271879b0f3a1e7c8b587150d8e040c025820f080229fc5348aa502b60cb413883172575083e9318b59092e5582093c4bb000a083c20081271525083e2628aeb133e2eec609811b06860794a8394cd2956138c907863d015602b405880750f3a17242e7820f0452473c62a832d291607e430e886288bf0fd42e091b7237a107422f831b0e591a9e5c387a917610a1e14387a9180916b62d6826381c2235a057c005015e098c09d86a70d7a131431685ad097623043f687f1239a1e04270842518ba190c05c919d194d1af600280af0276098c353813b0c862aec461850515791a9e55f84bb0d4e235c65480e1084a212463046a7898a2fa4324cca90c6312ec4074263815e0014a2382628c5b022c46b80e107034ddc049426382760e04a2f82628c371094326850484c722c4076813b0976137413187eb0ef61a1c33a862b092e467c76480b9155d098e38282628703517c1c045b1884a13821fbd24f050d0e06547874b15b902be0028381288e02bc46b83f701c209ea1fbc4bb2572038463042f581b6005a057c0050702511c26280af0b6102de325822f0bae0bd2057c4bb09c61e6c8b584010c864aec3c7831b108612ec00284e30f3a1dec3cd878509ba125c42b8abd1e66110c8ce919f0c5a13d423380b7015e0fdc1fc85510d2d16c625d84c509c61e6c8b59171157e4ae44b5898918c1110604588d70132005c01b80928703001422084bb070216b61a685ab002e086444085b511a9110625d800508821314271879b22d616b455f8be9101632a22d6c40127ce2a12220c00528be11021c0c6570701110622088b104f5110626286fb0f361a1c9c28f19068a195c003883f0dd6205a13dc65704f510061a184408703131495c84e30f3645ac13d828797b637dc63f4263a7ce2a0a093c6432a0d00161c0800506f6098c51089df065610040028263024e00544da838106f628841439537147510062728a12870300141bd82631442049c09e801513690bce195832916e1098e093801504c6001420082f3027e0e0453a8aab06561396664953087031314002840105d204fc9b08b81065646acab789730e6e45c49b5841718e50bce19883351555098e26e812706f6098c200813f000a0cdc34686750cee14e42dc81eb0a920e0419582e912e655bc22882f2870304fc5d68ba516e210b43834263824e100409f837b000a0cdc131832b05d255bc39b89951009098e0938401027e0dec0028a75132a1b0c39b826307022dc2228c9950e6d10061bd8005024e100409d801515711006093801506f6001455c837b000a10049b08c5a8803049c263837b000a26543cd885f193d0a1e3cd82870f4d0dee093899106f6001400a89b5098e10043f887811476249c90d4401824e2644002837b002a26d4520917714710dee1bd813b024e0054002899114ea2b6422882f3080111461bd813b024e00544594401898a1384200879d0f42498c1ea87150f9a297c54d8b390ed630621bdc37b000a28ec25c812713220dec0028015136a29048b08a3886f7049c00a8991000a0dec179936108a200442168c7288a3498c1ea81690b5a10b422884e48b5b337c5d28b410b3631021bdc4c5024e26441a3800506d60b0c1bd8ad915a229d427385c10f361e748b587150f521a04555830f062e498c1ea8a5f19822a6a1bdc991024e00142d6897f06f623ea2d6c34706d60b0c93183d509ce1e6c3ce87a122e245ac38a86f112d64e5c0b885ad22ee31245a38bad256e338a2d6ccdf174a31045a082450c91166e122948e89cb0d0c90784172691112695c8aaa88032124555438d865600221c5c2d7065a0954a3342f5931a0ae6303824e800b001426c9409024d002626283370ff1001600482b9024e0bd44d8838b1352240419b84c50fee12ec22e84e110921e6c3ce89af22d61d7c1a594f30d0226dc320863f263a171c2d485b10cf220d44cb814b0d7a08640248005250207dc744438b920213144d884bb11f2139431e879b0f4e45ac3a08337249e50a44d789ad125a26a44a389a685eb264400482b9135226fc09392650b5e10cc25d88490e5626bc3e882f51832269a140c433098a12ec14040098716002409e82b9071a28ac4ed85af0fc2288a1c6c1270eda0e2c15c84bb124e100422485af0fc20e344248a14871b0f549318541140e27341c68a030acf559c9ac4449924e12ec2248849143911261ea92630a8228340aa89d28803131c25d89e913c256648bb438d948e2734503824502b63e4a1c5c009027a0ae4093944713b6)) (q (ReplayFast.packedGroup 6 0xe9a200c9df146228e218cc01508021c1418c8a1a8803293435689f886331ab44f6430f848a183209fc009015e0014262830f0632100409f846f1941100605780050802106463d8c5b089212e463a4449815e10643bf8c728833131419e864d020612846c2440199ce32845d48a3119b50c660578009061e131418c813f0276329455c834d12362e3ca6c80e109c204bc46b879b00e62f8c37e85b286374a0446b4319800a0c3c004831789ba1a344b8430f801202bc002830f062e0c6426280af000a106418d87ed239a100425084b9265e02e463a4401815e0c6c3f88781098a001426e84010432125c42b8087264a00dc02284e107d22e2a18dc64306351006262864306361fc43c084e1085a31cc4af8c4086371c148db8c728633339c66d842d18ee219c4244317824e0c3e0578005061e0c5c26280af063204ec18d4319898a1554250941502062aaa18bcad5131e31da187c009062e02bc27a84010276498c53a864314be091417585792b2219ac18c830f0fb2473c0fc83d502b62a6a200c0af09ea112420094c3015e1e6c8b58643236e2b4227acad90276505218bc009015e001456a8ce710ce04ec00284c5015e138c944879b0b8645c48b5831717f911be62d8705017219343f691cd233a327a20ccce718f61c1405c864d0fda47348ce8ce286372aac38280b90c9a1fb48e6919d15a5002600480af08de04fc09d831b0832517ca6c446f800a02bc004846f10ce12e426e945f10ae125ca6c82e91c2a0cdc3f687f12b2247343c0856f0c02139c1ce83c307ce32f2237c009000a219c224d4151165084e2b7860b0e89040e38280b9020500260578005098a002409f813b04260c6c20c945f193e16b4321941918b510669858ab886370014057813f0276084c18d945f185216b44af8c5a863704ec09f80af15722a6c4af9385068a2aaa109c46f15a9002610982f5042602bc002800906562ea2109c4c5015e0014109864929861e6c8b587850892517c32192bb0f1e327c18d844309ea529c20c8c9c8893530c3cd916b08022ae4224868705de4f9c7e58a88842702bc002821308de530c3cd916b0e0a1874a2f8c5a8c3b02bca2f861c88df517c650421384261004a618ab915361e7c343869b08de19d2109cca1188a2b54343944706e22ea45fe8345065a084c63b46a78fda47348ce461d84c61872324c821194118765f18df719391556200844886bb0cac199835c8a2702e48ba446b94fe090c534445f85e20ada225ca93048e29aa207c4dd12e10e360d78fe486ff109448542bb8b560862057c0af027e12ec17a80af000a0aec09f84bb081e04fc25d896f027e210443e42bb857602bc002813f0976103c1bf8337027e12ec43e920f0c7a16ec1c68a5906960fde117815311910e3609f838d16d10dfe09f896712da2ec215dc0af027e12ec00282f5057612ec09f800906562dda17ac64310f90aee09f84bb06520022143d281057602a2092c345024a0daa107d56723c9040e326927081df1d6c3d040af815e12ec00284c501de040c1078433050e13843cd879d22d61d9c22f870518b90a1e6308ca90f521fac5ca875f1135083e0088cb70e0a193405c87ed239a4674659410381de131405784bb000a040c2d5891b050e0bd4270879b0f3a45ac3b389a508be083c5f242f5898a19241318be8850f16ac2628cad0c622fb4107c2f511ad040e26284bb020610cc107840109c21e6c3ce916b0ece117c55d4229848a0dfa107c433098a12ec55f813b068654949cc899911ba478431e879b0f422fa403985bb22e21f34a1d8b95015616bca2e8c19165d040e5618401196d03be26280af09760014077813b0206083c1148433050e13843cd879d22d61d9c3c2875f134a117c3828bd71706235c2d780ab0816190c2354287800a040c05780ef0276083c143808b0702235a143c2290866131425d959907ed08a626284bb00221874382864d01721fb43f891cd0f020604270842519dd083e26284bb000a083c219828709c21e6c3ce87a10f3e45ac8e787cd0d3626943828a83068e29bc2d788fd045245a454a4287800a12ec10784330d7d083e0088aeb0e0a193405c87ed239a0604573410381de04ec26280af09760014931820f04c6040c219828709c21e6c3ce87a122d61d9c3e689a508be2d945458b02850f0014057926301de04ec1078263020610cc26284bb09c21e6c8b589a5105a30142d782808207040c1438c09181e10942894287898a18c45a78cef0886190c9f382eb0fd61fb43bd869b10ba19a4627862b05de097ca1e420fa4c6131425d820f08660a1c270879b0f3a1e843cf916b239e1f3434d89a5089649941ea82c30d79112e21984bb09c21e843e68a6b15162952143c43324c629ec53283d5154205a40aa420fa4c6131425d8aeb14fe29a4107926507aa0b0c552832d02b6190c143844b09c10a1e3cd879d22d61c542aa867e841f1314549863115c103be26280af097600140778127041e10cc9cc89990f361e743cf916b0ece1b1c143845f0e0a2f5c46b878724c90a1e26293990f3a1d7c3cd916b086612ec4cc828711ae499435385af0c2e010c98e8293104631fa107c1270976004419e820f024e187600884bb126633ca093c5ab04c620cc0f685cb04322352081c4c519e618c460940ef898a001409380ef2732) (q (ReplayFast.packedGroup 6 0x15bc2bb857913ae07cc4e0821927f60192144c9e1066e109c2e083f51ac601cc35e8289049215dc04989291381171636686f1048e16bc97385c50c020b745fa8219140d171612385af25ce0cac19b94a306be171452146fd85861504386852b02fa024c0ec822f00d61bee2028dfc8de316bc123860c8b8b171439e46cd8dd61b3452089df136a07942e184d30ec51b3637586c30d9a1bae375897714551bae120823b13b51b361a086cd0dd627a44f083af8b860fd421383ae8dd7134c0f285af0dd51b3626986bd03ca1b34375ca470dab174403e82948d9b134c8bd8fb70fd6109c8e78ccd14451b0e4df89b113524cf44db46bd93d2276c97389e08cb74d8c44a45c58f9a04742e244018802196ca2f80808cb7279c4de84010102134c9c2834514361a1c1b982c3065e511c4fd811b0c8a196c11b89d12b46282c3c682550fd61c84341820d0541196e2008081270a0d1450d864513ce26f4269832f0d0e0dcca2389fb0d7a282c17d89d10cb61afe0a386828cb7100404094470cb51af62008081270a0d1450d8645288e27ec4de84d3065e046c3c687eb0d0617445224401880228a44f3832b066e291426786bd14364eec32292a90fda1fcc8e6874106be090c4e88bf50d7e235c00a80ab149a467452446bf94520cac19b864525521fcc3a0835f0fd61c544de82190236282c4f8825526691af62008a45099e28fc1fa8263069628a419b89e7065626f408d8a49097a053452686b90fda1fcc34d87410d7a0d7c12189d102fa1afc10c80e708bd1afe5248a0b0b1a18cc31e86688d7b0d2c51482c305ba4ed4505817d0432039c15b46b9966a4e5c2dd863d0b1a29642dfc219011208ba2c6c34b01524a04143809b187a0b0220cc5a9287d100604089e713f62914514823903ca0cac2678df70ba21fcc14a874100fa1f6c4de85ad27c50ebe03e8d62828f1fbc38087ed0e4622aa040ca3f14a2291421383f501020d4c03881470dae48cc8c583af068e0dac161820513ce16bc22085c1099e26f41a191771ac63b943f687ef00f60914391869d0f9a274420e85fb24c6082420c845d08010ebe4f389fb14a228fc2d78081075e26f43ca8a4519e221921d7ca51147e134c52284270b1907f621384d10b1902065148a51147e279c2d7824725ce2912038c07103fa020424383af244216fc184868b28491ad632189f88b7f488417d868b09e613c426a85bd8cea126492d85158b0e06ea1d7c68b0a390b361d782cd23e50ebe4e282d913fd01c60fe8081075e14544ef80711441145628a86850cee4a448a285b509aa1264513845b0c860544003451580e21ab44d484d30943046c34286752522278c31589e109aa12f41fa955313c9114633a86770c7218dc10381570c261584117444797ea08620a6c4430f2501c634286770b6a4a4426a914509320eec22d898d02a201c444391d71e32090c003888711ea24f41a5817d02990ebe0fe808106ae07f404086850cee111c94884f310ae16d44c684d5014a126400b857f00be0ebc1f544478d0a19dc33a929109e6496c2da84d5110e178c2508499011e06ec4ba8de28803286c526862927a107f604081fd288e10044de81fd28be0202200c9e713f607f404086870802282c1b68a1b0c8a505c522440193f60cfc08d88b114360b2c12a864509a61e343f586cd0e421a0c9b5821505410d8e11c8515148907f60fe8080863347fca1441fd9452279c19581fd040a0d8c2d68a1b2a621cdc8b5831886c728a44f3832b137a0cd41b18a1b27c651ca1b2c6d525510d8e4de81fd1452279c195836314161d7452c93b5106d0d8e5148451285107f64f389fb145208e40fe85ad143622f452241fd93f626f42f38a44810307f404083650f2a049c526836314350d9604089bd147e29444f385af148a45dc3f5875f25be12f452441fd8102294451481fd13ce091c78c41fd8d1a0206040815daa3a47f429c86891f3d025e344876c810302044f4809713fa28ac3de8a46812f020451586ad137e025c8b8916b28764dac59a9397015601cc2dd863d0c8a28741a5945d2362061c0a6c219061a0a1a04bc33713d21cdca0f80972852090c506875d13a50206040814d13b627bc2e1823b02ba26c4287895527fd05762238a20829b02040a689f313be091c195833312da1cdc37e916b03ca170c9c592bb22f616cc5098a3d28c226d20a6c081029a05720fdcf130c8a24da0aec9d50b8609049e5414d8102091c2d781fb0c19020604089db0d5a26c451085af0686134c0a68245138e288c1fa8427237a17043f587ef0ebe1a743e68409083a17ec1c2839d0ade15dc9a28a1e829b1ab44d884d3068628842d78e391445020620086ad0102091c12489a91382053439b942913ae08643ae808902fe27641178645238246ec003414da2d651144f04081810226a451889b681030cdc040951928520d9439989d705a227043ae89d881030cdc10287370e7245c48b591cf28764daca2292bb166a4e5c01485bd0b7e18fc32289e10b5e50fc0fe814d03c6079c04086b50d7220d494f815d02c2030c04a801717ea27142a489c28c9317c47b2461da3ce3df4a5d460d93de4b9c4fa4601a5ce0b9c4e6455587e2157c1f4437d86fa0b8494944f5942a0b4451144a193de27aca3789f888df170c49c444987ea1eca20cc5710aee) (ReplayFast.packedGroup 6 0x15e4533483580ee01d4603482d960a25f45a6481f861a3b7a403c27504e2056c3e0c63316a5180e0948603175508a617488a8838708a40ad81c28c07091c195860302520cdc3e08ad7100e31e4167874509f6339439b8015107a2ffa403c34d252e16ac070812f19ba33c440f88d700e617048f78bff03c60a523e0c1290656180c09c916719b91d0e5ee897d1901087e193821f05811cf65e6897d1899180e1a986f083871dac13c412986a61bc4079812903864f8c3018c8f0e7a2bb2301c3530de203cc0e193e30252180c5c48a7d0e7b1a34322867512ca195c73c90bc8c070d4c34682470b5e1bc40e181290cea0d4c07993e30e7a259424b8e79215d16f6183854103c1070e09483530d1a16f40e1853915d916f61a9868d025229f429cc5ab04321f020e1c5af06a61a3409486f105d2091c33b86750c5614e42dc809f136614442d181c30a932a442a48aa283870d340e1409f8656027a094c3530de204e409485bd26c2323a2dec3530de204e4094942b066a546439b84d322e218645188c80825320b41a986f102721a340948bbd19ea315c3de825f182a0d2c3014129905a0d4c37881390b7a04a45d98b79288a1d743f98743273d04a61a986f10b7a134c34683350272546439b9171025201cc1a586770cea14e411885b88b7b0cd409c85bd0656546417488070e6e560460346038c96180a417c5af045120b61a9826b0e1920ae1a589c8900f134c090880b100e33d2411c5e7189920868e492172949207603493be901723bc25048058fb61cdc8b58df715bd06460c882c08fff0cac5338b2515d11f46a3f92a88d9b1b3405386fd15451b363e880a706620cac32287f928261b323fccbf50a3108f620087e104791fde45683608fc3146402d9302847b100411e87e10fcf2f743228337014e30345e684bd0c661b6c9218713182245ac1e8939715211f8620087b3014e2f323d9c33704d62dac1958c0d0a8214643198061160a116c8d38b38847b100411e87b30f0f1e1c3e880a728c608e4195864529462254629873707a245ac9cb8aa28fa3029c61147b3847a1ecc32dcb89058a095419488cf0e26196a3d9c23d0f470ca416e88950e6e45ac6fb80c119011dde38a87768f27179c5d947778e72225211ec401047a1e4c3bb80a70efe2a8a3c9ca7d0eff028c3a7477783ca08e4194826b0666028c2a085190e9e0184533815b0eee07e211ec401047a1dfc3c3c0a716f11dfe20082d9814e0b623bbd1cf0e72116a16cc5ff189908f613583290eee150428c806115f608f416c87db0e6e45aca06477784d6150428c806105ba079411c8329112a1ce48e781f902b617fc5a64767a326471425f89028ec7056c7ca476188861cbc062475b8b861d2e0a391828e8b0cdca49453d8cde14f23a1c249048e2bea39ed2e715bd1cce03984f48e1b1a343e046f18de2100237ec0c911ad1bc6346860c8dd72fac0fe8caa8dab016c00b46cd88b62c5a361cb79179a07f462646bd8e820b7427d46b3848e1aca027c695009d196e5da8b890c661b6a306c0a70f8116f65d986d116d51286998836106662a42200c0650802128434592f500ca12842008fa3068a511c345837309e650942de8308894301940ae840082a307f4521406582a201942008a2106ae1a149488675136213545128a230c56046caa78a2682a30194200815106ae12844da460183ca08e451944a189a60cd451c84a10ff628f2250ca3b13be0cac32192bb08861fb43f991cd0e82119c22d839d073e272c42b934114590546032840106ae054222dc24305ce0d7a0a8c4a1066e1a1433b85b5228a4a4426a8499097e19d4300845b131a054444392810b1a475c73c852b1d3a426485e84650c8a2862300c9ab13ea27dc4fc811b22f117fe0f2823909a61b52250c685252219dc25f84d50b5217143f591cf199a12844d445c59bee1e8c95443118cae41fa09bc2d123061fcc3a087ef0e021fb43918645270e0c4c1888137105e0a8a27ac3f50b821eca274d2bb0fce5192144c4310aee17ea032c40100ca0a2435689e913fa07943758a2b065615941a68a4700221744168938b0e6e2252144c6ad051228844ef89f30656091c19981e50b8613a4509938b0e6e0b4427d44e98d5a27cc94b834d147a4a2c265890285130a2435689ef0b860d0437589db0b5e288c21392e285131ab414485af13aa0d042e189e10bbe0fd42138df71ac61fbc03987cd251613a41a6857713b22774322811d0cae44ba144c6ad09ea091c30683330aca0d3414444f593aa1bac35e42898656091c3069305239e1ce43e484fb0bfe13d204fc65b26090196366806513e626d45108a41066a277c51c94450fe61d0427d82c305ba0b9c1688a051396284c10c825f125a0224a17809f2445019620086cd00ca27f452389bf07ea134c08d8a2b066e0a243f5875f149601c42238a4f023a28da223c4bd07ea108c422428994560cdc95d9397149e18f43228a1d0696163410c825f030e039c1604071897a0532032c40100e201944ed85af14460fd421385c11362134c1a191bd1ac63b943f78073048a1f344e385fb0aee53240f9406580ca26a412386c280cb1b342e289d5066e27848de87f30e821fb434d84270b820fd46b18073051216a433b806505ce1bf422389c080cb16a458d867902960cdc1af85630652)))) (q (q (ReplayFast.packedGroup 6 0xf5402a416194ce2c145a28e3b16990306177825f29aa162c908855d1299013e0f3815f03de013c0488d8a811b08ec0f2864520fe0a5c0fe865680f71d2c61140558102030402a8b7900f62e244af8645177200543df8a7c80f707ec060805524ca0b0c9318afb0af201ec00a8bb91766190c81891b680f707ec060805524c62bec2bc8b7924ca0b0c53e8bb322ee1fb434d8873176901560fd80c1068e499403d801511ae0584184854100aa185c9bb864b04b202320b0c07b024e07ea03dc1fb03820304932834700f60c2416180810a82015432581611546311c611834309a616bc05986450cfe1fb43f887230da60a94095817100e608bc2dd825703e601ac12cd53d0bb105860fd80c1068e01ec02a832703c60cb418781610b8209620b0c32d05120584213825999020a6456f41618b5e0cb40b08adf1566133c3d489f10fd612942ed41618b5e0cb408d8b350686134c3f587ef029e1ac44f891cf0ebe1f3412c8c8104024b7c20485fb07ea057c0b084bd072215c42ce8748861f2b5c63c82998236134c4f8428983f6499416185af04af0a242bb87c70f9645ac34d8b350cd61914559407b8182150403d85c1189a07ec9318b4d19ba09140ad8a030b5e3e4c0e1d567081901ee2a081fb24c601ec5518c47189a2c5c1a184d30b5e109c1228ee480f701ec5a2824502b6070c501407b8b5e01ec122815b1f2a083c7c9407b8b5e0cb45338883169a046c59a8343084e1fac3f78449239e1d7c3e6807300f601dc96f84090512049425e81e304021ac40af937904ae1a620e1c405246e3e52060c1fb0182049c0e181fb01820d2449841fd80e64c520e1c1fb01820d249318055064e172c46a81ec818302040fd81c314fa2a8c0608a908387070c5d58b6b067e0ebc5d941c383fa02044168b350fd61fbc3e68715239e0a645e68b05065a0b8c0e1429984760a646238b170b5e367a14cc715239e0cb417181c3260a16bc5a241fd810207ec9318299105a07f214ccb7916d62e248c186450fda1c8c45b41fd810207ec93181fd166a19143f68723116e1b0c62341fd97ba32040fe8c7884c3019c8ca41fb8c0604a414c826118c60cf40fd9409002a235c25f8cb5015632ac32685c10d061fb48e6919d196107ee09481fb18620a645f585df06ea170c25741fb82520984631829914520b2412a81fb02522e5c1968beb19462e5c2d78cab099e1bd2130c12905324a5c65a8cab0b821a34257864304c24faa14cc129061e0a64a0295670d251bae6588a29283632d2349cc6327c61a343228675284a1a4a14cca2918c630c4164868d060e191433a82990d271a4c85e430f861e0d2c44b870c8cfb09143b1430f82522e5c65186eb158107766038173169907060ee830f038112be346849722750c3e1ba82190b560a6a0eec1c103ba0c3c6de864705350c3e30181dd83820774187879505350c3e0e0812703b907ee00a8cab196a170493941dd83820c6c0948beb0d1a19f20e0c1c102522e5c0ee830f0d8207ea187c1c116f204a45cb81dd14fa0c3c8a492650c8e2bec1618b890af2134c24ac6670c662ed2187c1c103f707ec53e41c183ba029c0e0429b8cae322c00341c183ba04a414d8ac1154607045489149061e299a0e0caa304761254533857902b60b8425782f7156605cc0e093fd0ddd12561808f0524c60b2c559429b83ba0a6c30183470eda452432386f1092a2c5a378c32d061e4574591460381e61bc214dc1dd0c060a6c3068495292e2c5a14dc60303ba0a6c180873d0bbe1d0c165882d1e4d1bce033854103ae146401f80928c070774323829a895f056c170857929390c7e81f826f1f0d07760ee8a7d063e04a45cb89e707aa50aa18fc9e703f650ac5d58129172e23ac57d857913ce2de41718bb30b8245dc21387ed0fde158c34d87cd163617ea0fdc79316d5077625781fb063e07741a3876d06d6381c9fd882914cd12be18f89bd15460b8c19681dd03f60d1c3b68ad70c06498c559805504aa0cf419381e315ca18cc25e84ae8c07125453341fb863e180c54885c3047607741ea81fb1565180e18f8aa3152226f40ee80c185c62b5c19685c303ca08ec2d781ff0de6473c06087c9156617f4931883c863f077437f831f0c0602041a3876d06d6381c9fd956726b24d84591882b848a4f12414d567048a15e49ac8f0e8dff180c20093610e850c7e30181dd0dfe20bca43834700aa0c9c0f1882f0686046c196882904aa0c7a414c34706d60b0c3b6834318f216bc64384bd0c6620a44158c80905f0d1c505948514351bfe30186ff105e25f42e193930166320237fca0b14361bfc4fd482f97ba52245e6460383ba0f54301482d8b8651e2301c1dd24c6180c3b6926505860d0c4168495848a12540ad8c470b5e15e478885671e1d20b658b8b53168a12f431985af10522d34415d1bd07ea1fac3f6875f0d362e8420548299e2a19bc788460383ba498c3018bcd061e2c12301c97d22f61fac8e7873d19ba20bc41641dd825228a456093f303ba04a4560825f05360d2c414429b8252180a0eec129158228a461881dd2912318a0eec129108628a4560868d10c2180c65585c122de3dc49c98073238246fc055829b03ba194441546038c062faa421cac11452505465a460392fa32aa094c603025233a2405c80b17651cf639e8aa2907b) (q (ReplayFast.packedGroup 6 0x98c2a093b5061a0cdc3fb807a80ab01545cb8c31009e2cc45f5823714521504186952280ab013c9da807900aa0192041c24304722c12040cbcd07722c1203cc04f061a4ed401785410b5a01e45bc8b6b14fa0ca4405407980f60cac25080790e6d01ee53383b9154501e68b8936b00f20ee44118bcc80f32c1403e8b4c809f013ca35807904c601ec658858d18622b04319863d1a521ae203dc2630b1a019431e813915462b7c57284cf0fd101e6017804f069605f413185410b1a02a442b8265013a192c1fe84b709b611d4328864f010616140ed8091142101d65bc946f1771013ea35802f0b5a01940278055194632ac1fa8beb0ba22b0403e8341110e023c6b18423012601ac64c4055805e16b409c8a9114fa08e41958804809f00bc2d6804f17d62b042f38caa809f013c5488a7d0f7a2b7a027c04f09a60cdc02a8b6b179a303419594290c661cdc39c88a30fd21cfc8d591710e2a02c405686410c7e301c9b582790b8e20d428640558bce2ecc2f384d3066e08e4195835d28a246ac48487370e7201e403a85cf0b9202b48b58715272e18fc4118ced10d218cc2868278809f279c1b189fa805f0154053802f177a29440278b5b00f6323c0408c15011a2bb4a048015097e33ec081844319f1023632282d301664e5c3f686c70e461a6c15280ff035619aa040cb5b046e323c19e864519ea133c2e886be80f704a40178cb907aa0152027c055005e04a465c82fb009e323c8b48e070692305416b864515da4e5c05987ed0fe21c8c36982a502560854105825880ab00bc62b8bbd025232e402a807b16b639ac1708081191e09540468c1501762bb46de88d712a633ea05dc2550c8a0b8419693970fd61c54138408d84aa1914196823703ca229ca4a8720810300bc0948cb90c8e015203dc129005e32e40b08055805e2ef462b812919722944171805516b601ec64783090c8a0cf412a9265182a3f9c39087230f1a1fb49e7407b805e01547358129197201ec932808115da4a5c04588d719f605a415782b303ba190c7cc8f831fda37fc7064081805e04a465c8bbd18ae01545ad8e6b00f6046c1a18541010233d467483f5099e0d1404481530122005c67c883304ca01c40f5821d1aca33ec1fe82c108ea5082040cce9065a04940f18cf90c662ce438c871b0df21d9410087470806012203dc02f00aa39ac5ad8bbd182a08dc67a85df0ba205a47ca4055805e315c52882e3177a0cb40948cb924c6323c322833d04aa01ec60a81e500aa2bb467a85d124e61e5467d407b92be33ec00a87bf15d9015612a811b233222da027c129005e498c65c402f83f6015403d86c12292499432382c3005e2de457d8b890af22ecc2678494805f00bc12281fb00f60154323876d22921b0402785c1189a32040ad8645010202341378dd91f3102362bc824520e216bc66e408182b609148748a031f3215749ac404f805e09140fd807b00aa191c8a486c1009e020413787e30cfa41e42d78c46810315e41229073237e47040b591bb140641d43228c22809f15e412285a9009e17f46118c4d25d21f1a027d0e90cfa4904501402f83f601ec93282c300aa191c8a483470d8203cc58b8b230462191419e804f0fd61fb438a8723054600bc05588d705261f0497f404f8e0a4e5c5ab8dbd14cd00be591833d0c8a08c44418b1705420a8c0b880ab005e235c53382930176078c115822d237e47048dd816b009e3e6203dc055014e079c02a81fb00f60bdc04081fb00aa01ec17b82c303ce02345828bdd293215e4322825b04ae2a4212dcdbd0bbe20b4188425797ba095c5e6408d83f6015403d82f703ce08ec0f2808d04b61d6c611425b83f6079c02a807b05ee079404685df105a150433e408d8526177c046407b83ce01540fd864706d60d2403d808196d62bec11f825a80f701ec5e68b050102056ca4c827c80f708ec0f285c3052601ec146829394ce2c5c591811b09a6264a146c2e102b609f62bc831e84b72dac57d875b1711095e26986670c663032118cb1704aa2c8a0f3c055014e07ec02a816186021bca040cbcd05962f7202ac1fb00aa09ac040834922d2058410292652812005446b83d5058612fc32b80ab03ba079c645857920ea09145c48bb9067a56420f3c9d116462d345ab8c8b067a1ea4a3a81032b221fb412d84430ae61c8c8e6869b27a611b433482090fa618d20eec7e307660a4a046c82d15f62c14591808d169905860fd8081105a177c02a834922d21e540938219014a215c24b8087264a01149f2816107da10341b5956727f5058659e8591226902060fd8161068e01541ea8e0724ca086405293fb01020a0c04485a92ace08c420685b90a0619540ee857903ce091453e8b89016619147658fed051a4ccc15341e7a0ea19145598d790b8232020eeca6716462d145a9834309a6191425e867f0fd61d7c96f8b4c82c301540fd8161284a4fec1b481c184fa174a0b0c1fb010201540e080a50432095c0f3837306d60c84a1e853d23da077402f85df105a07bc0a98160851308fc2b141dd967a164424e91331fb6429c83481f727ee2bea0b0c5df105a05840f793f7008a010c71190a12012425420a81dd19010966452904484af07040fd805505f60864040805d0bbe20b40f781fd82a6024a0f7c1ef01f603dc69e41ef9b3603d474c41e783f6) (ReplayFast.packedGroup 6 0x328c017821900ea2fac1a58a59011202da03ac1e5196212f41a184d30516046c65585d100fa37dc14a823700e901de738866900e618ac4c3822e809f0d0c32188788053002c053808327c60194005802f009e00a409c82191522022442b8451156619149f193ab06562fd418587ff14ce090c22d903d208a1cec24e84790d36017c10983ea80534eac19583610e6e1ce48b5808122d61d7c8b8832b02364d849b5943b272e2cd40a78c79005202b4320863f190e320425e83f5082e01dc05d404fa7c60814027873722d637dc19580790f2e2b7a041c08300ca002c01780e50cea19dc31c863702ae02349da812514b2081c2df412981120862092ca9102720492072c00b010600bc19b825f00ca03949da8125027208643ff8a910112061c073822f258a181c9fd412580160cdc195826b06c21cdc8b581250a922b7c5488323099e29648d5867f0b7618f41fb412586560d8439c875f0e6e45ac8b8800b0236134c484936b166a4e5c0a780b1015a049452c8836824b153c5ff8c0d180e20d431f84bd07ea105c05dc5c701750396072813904322fd454840e58656039456f8a9105d2133c49688bb06c10396195811b0eba134c5ff8c0d11b2301c17484bd07ea12848d589090e6e1ce42e685c7016202b48b887310ebe4dac2228835082e02ee34b840681070194041823903ca00bc005833705160cac13586750cee18ac31b8157011a4ed405d84cf0ba246a402740bb95be04e49c687370e761a6c05d408d85e2060c2c0814b03b1020e032800b066e013c39b873b0d361ce48e781e505160cac1358083276a023433c862b017745ac6fb917115be2d344c1811b02724e5c59a943b072618fc32085c9015a19b4357857509f90236032804f0e72473c11c81e50831020e42b823903ca002c12f832b005e0bc40ac86790c7218dc041806b0b0e0fac1f881df0c1e125c13685a51035020e24e8788809f08e419582e90fb5002e027802f00162de4041945f0d0e0dcc9c2876d0c8e29f434782c3065e2dac5c48afb02e6134c12a864505421c8c3f694108107002c02780f3172e08f45d54081956619143e8407b8cbe3e6203ac3f50ba201f426987eb0fde1fc439687010d3a1b4c10d841f084204ac21184612a95015680193392105002e027802f0a82146402d800b0d0e0dcc99386770eda191c33a82c30b5218ac92d861f031e01546118bcd162e19140b982372001015602a8bdd160a19140ad931306ce35a202ac32d00aa095440387130e321be403d4055865a2c8c59c930f238d002e0278055001630c436687871799002e0278055011a020c02780f300aa0204a31800b00e902363f0804e80170cf412a832d0a32007c07981e50532050c36b808d07a21914678831d0cfe1c4c3f582710f1a05240af800a811b0c3c11e8ac080eb013c079805501020a6c1e880750ff2020c4c587a3158101d6027854100aa518c0798305238601d2041cbeb0fce2ffa02ac02f0b5a0152040cc63047a31e202ac541009e1f8402a8c3115460b645e6405581e600bc28c806100ea1f8402d832d00aa07940ad82e1046e07e437b871704f218ac33a86791f0e182c2e582ab229d01d6598823d168901563d98bea809f00bc02a840100ea013c5c4945f14fa02cc343876d0cea19dc054861f110e2dac92d80990c8a055c8ef8e811d1a4b441068ed280eb01d40178055009e1004343945f0eda19d433b861f06e618ac92d85a9110e4a0416191df01022a8c5e680b30c8a3a04746820b011e3772040c32d04aa09d438987190e3e1be403d8a910c8a22da03dc1e503fe19142554075805e015402786870cee16d433a926d0eda2f741b98c7928be2acc30f830924b6321c05488872502065c8ef80751902023c2f183fb00fa17447078e4b08e6376c7188e111c520e1c3cc4075892e322c3148ec680ab013c02a89e716f22e2403d8075002a257c5dc4075809e01d203dc05516f2013c5cb865b16d501d65c48b7913ce2e5c53e81390631015602a831b009e1504032830727c601ec03a8c3118462c5c5e68083279901d603a832d077202041188777100d01ee017804f27c602ec046807b184502ee0278055060e4f8c4b28657092e322c856408d805e013c9f1808d00f6318a046c32d005e013c9f1807900f70c1c2a0864500f619e430f90451dd63eaa03dc3070a8219bc30585bd24f201ac859849d215501e65ee89571901015602a804f00ca01e46188139154501e603c8c63158232c4322863312824e5a03cc13915662b94322838b0fbe3fc203acbeb166208dca914055809e0c1c9f1854100aa01d46188a0b18462a8c195879680eb013c2a093e3060e015403a8055065a01e45598ac10662512c322873722d64f2456f4079865a52241a184d318c624548d5890906c202c40568737190245c48b585c70b9a4dac9cb8077082e18fc431804880eb28a450d83191379015676f8f05053607dc26c83770a7e3c92027c02f116201e403a8b971862013c598815b14520b7c02a834b04c615041868ac101524a0413291ef1cd24a1c10e81231bf501e603a8b971862013c598815b14520b7c2a0881e80eb015403c89e700ea04e41318a7c80eb015403c804f066e2de419489e705b60c3403a87f701ca29f203cc04f061a4ed403c805504c6150403d813900c901e61958055009e))) (q (ReplayFast.packedGroup 6 0x5444d88a270686081a138c34b030e2322137c1891191097e055845e840304fc002820103cd08f61ea813f000a08f432b82b51431096e48c8fef1f52246212cd1e30d51095e1e290fa849f452c88384651d990566127906e82a3054422e8159081d094e22e86570c8613749f5424f871a372a0acc26b03f2022c13581f9049e05641a7825f0c96296411785d70571093e0a8823d88ba09ea118ceb708ca43ba0acc4dd02a2117409f8927092e3d320a8c23102a20562118c37b02b3056400281e7027e289c1188425148508c625d833726fe19142d68a1882b30dd418b40af815e039400481f9027e0564985845d09ba125c11e833f027e056411880ed0cae093c50989d9024e2872127c0bf29a108f609f834125761fc43c087ed239a190c0ac84c108ba137424b89b90972110c27492432436119c1c2862b073a0ef433a867903e61a1c2e583e7137e20cc12585c30cae44e20acc4c102b2046c19f813d29b22884512821b973e13a40a687f107fe3db20acc9b1116626e44d483412576490c0f28239065623dc3f5862b294626bc8e786750cf20b0c12f815883f3086c1ea81f884630bbc12f926314ba50f40f68231102907e609f821b015e0394004823d08ba195c07684dd0d0e125c0fc885b1d92450447484650f36440c8b5827f205a08343c741f983f226e211ec45d0cae03b426e84971cb2001c2328f4104fe086402085df087508c628487f484370394057813f043625e419980b68437039409f8009136202bc19f8207944a12e405b4201a7d2284a0fcd3e9142d02be100930b015d05461ea8867027e4ae450c40af8316039400480af040e04ec05389e5149e054451e40af81ca062c0fc80a7015e241c527420795aa029c10342178ba2170c5704207815e26ea100c18b01ca00240fc8201014e12ec05789bb027a0dfc5214201831607e405381fb815e289a0fcc18b014e079e09f8a3c83bb1c0c15f41d9827e26ea0c6c13f144d062e053800482c30584120823914fd0586561823b14e103960b080091502062c09e8bc1178a0394a6b8647177e21242128bc683170584072818b1782535c0048a810a8214641a180b72572361402d8bcb177e18f417b819524c622bc3438afd0b2206fa0c5c16116ba0cac0048a81066a0394263854129ae146444982d105ce2efc0308afc83032264a614161814e03960b0800901ca04fc4d584dd07aa00144f689f90d6a125c0768657017e3b1a0abd599173d0396004800501ca04fc4fc89ab13e604f419a80c1897602da004c0090182055c0538bc10302517c5e74181801203040ab80a7178236f45e58643178e10b42828bc882af03040ab8005027e27f44f9846f0d6a249c0c04157a8be030400480e5827e27ba06fca0d015e3122060c18d01be062c0608dbd03b217440ee80e51bee1fbc38085d106820794093823b0ece51dc0ab41dd898a18c462441d98682313c5b981271881037e06080df0317062c0c681ab86920dac08880a30efa024a0c6c0c10012131461486311855062ea2f80c1001204fc5004181897619ea060c0a70181057e2e8894e829f190c42c41278476053a060c00901820dd41a4916909ba049ca2f8497031a08642ef80871c1d030609f8a25144213143ba80c0828f0b5c92440c194461374a2f8349148e45a42ef85c3134a273411f8579028e285494b80c1092e44d2004c00902be2f1425d8181098a0f445e58bc70307203470a418182be00240b0c13f13d5057e0af835309ba1a34306815f0012037e002813f140a282450684bb0c86037a0afc00902be05841e88df70fe61d043f787010ba20ccc072832b0472079447b889508b6085c3b38b09058605c4033816b8a82075a072cb7716e2190c25d80e482c316b45b988f71839057e0048353000a04fc50493e70fe616b43a0852b112a275a0abcc1b057e2c3a0a7c4c50b8616bc8e540098012029c002813f13f227cc4fb8e15118e1fc2095c6570176001a092c2d112890396212867a8013029c00440df8b8610cc33d400989ba0d4c004868d000a125c29c80590cae44ec8a085c30177190c42840098012001426285c50fe21e042d680bb11ee278c4f0877513bd02ee5098a17111a285205bd4c328da1e6a056c64d0e0a14840c0408d867e4422041d4b51b75020602f801680f30fc41d886aa80cb019429080c480ef016c03ac48f075900be1a183ae80531f7c439400b801600bc9858029172e01e40058075171201dc53e8375177250745da4077827250aa03ac02f0b5a00a453e8029005e002c03c8b97027250545dc825f05d203cc5d985e716d60d2c52c89950c961f5c06f82c10c7a194403b898c80cb132c2894029801600bc9858075001600a403c806506ea318c0798cb509961baa032c065005101d603c802900ca03cc9f1800b06ea086432b8c8b092e01d411c808117ea0c2c856408197ba3044a0e8c0c80eb125c83640658b5a00ba014c00b005e00a40408beb00ca19d433b82190c7218dc0448157040e062a032c02901022fac03a8c6315821914269833b001600bc33f87ed0fe21c8c369808300ca4f8c05982a3054a04ac1298171043201cc5fa822f061614f42ea85d7049d020e053800a810300a403a8c631582191419d80790166134c33f8cab0fe201f4369812a80f3002c053840080eb00a4560800b04be) (q (ReplayFast.packedGroup 6 0x2fc58e40ad80ee0024056815102c2338431988130c8e31da0b0c16119c62e7c32187ed0e461a6c48e8c7524c609f45a141618972055646f922b0ef10546569863310262242056c13b00ee00243238c1b1536310c0568c4480f3054454e407780ee01e45c98b8f097605543bd879d025e2e420aac07700f22e3c25d813b16da237c0ec8b9500ea2e3203cc15500ee536403c80090276150428c820300ea058426384e30f3a1e7c38a875f0ef61a6c1128233185a3254217884918be018459682e10af6056c77782131dd108ce0ec8c27065a18cc59c8b2700c2316459b91a0844b08946598275192908960ec8c9b184e16bc219863324e9080e28c815500ee536403c80090276080c271879b0f3a45c48b587150ef608946578b9f1579089611288df0c662afc59c882517ea2cba0aac07900ee002409d8ab91852327c263832d0c66217c3ce85410e2a146459c8b2900c2468c62d4079846612ec03c8077001204ec2a080750a3207cc0ec842f185a212462f806102aa2cb213ac4bb085e13843ce875f0b5e4c74653423380f201dc004813b157230a4263832d0a8201d4a6c8c9f0a3207cc31980291652018462d82cb04aa09d438d878104661382014c63305c215ec0148b38844b2a5c6178c2b11322232101c4c1098e2afa0b0cabd03b22ada06bc3cd036e0ed203bc0d700ee080c25d822506520582112c07701ae080c25d8335027a131c09d829316ea04643ce87a700ea1d7c3bd874116ee467c31586790b524c7414d420382760bcc5b88ba70972058208cc13b16ea07645b740d780ee002406b8a7b001229d403a8a7903b229ca06bc077001229d425d8009027629b453c88df0ef61e744468a7680ef035c08c832b0276150428c88b900ee01d410184bb02c1080e19a813d098e12ec1958203119a1e944498073048608e416182d116260394a2c8c1e84070cd409e84c709760cac0ec87a51126090c59b8061161901de28c81191172028c06b8009027601d403b8225153e2b2416e842f0406139a112c4bb0656076454c82dd098a23fa03bc1190012035c28c80751172028c25d807703e6076416e8203025e2b6a101c79b0f4e45ac3a08895151a1a449278337113e53cc4388aae80eb146402d885700e9076625d842f070e04943ce84e10952129c39a41258ebe1dec45f40778276002408c80d710ae01dc2618a9c80ef2a7c28c812500ee07ca092c8a10f3a1d7c2238a9c81af146402d885701ae0cd409e84c70276150408c832b01e601dc09281d90586045448488931dce353c79984b902b6146c1e5870683b304f40b084b9197a0b743838d4707963c6a092c335027a310c25c84e5044a306c072818704f5035e004813b15361504569851905ba18cc06b8a890eee08f459c8aab00c2297a06bc0090276046428c80d715362b4c319851900b6150426287e9024a18f455581fb0552061c52f81151ac9058619a813d02c1046603c8009065604ec0ec820310ce131428c805b0231080e09d8079054200240ec84c50a32016c10142a1897212eca378c4284070cac08cc33509ba2334101889300e602ac16188b5092604620ecc4c51166138c3d3874105ea21fa03cc2a100121374051885709b601e433c915f07fa2cec25b40798a32016c051884f096e113c28586210cea182c049807903b2124a150c13b09ba1c32149c13b05250a6ea2b8b7285331b4c3c84297866a0caca0f89a304fe1cda14acbb708662e9a149c85f16e90a3659a85bb0e3909fe8b8916b09dd09f62bc82e10cd506ae66585e717ed060e19b91bd0d7a1fca0b0c4c71c8105060b0844a825f130c2d840518ad21aa2004c4c50dfa060c00481ab29b22f9c64f880f194d002625c81830dfa00241e884c5024203cc09d88570a82028c28c874f0efa032400f805b0cae04bc992832f04fa09fc146814f2a0e19fc0a087eb0fe21b643c687810d4a340c68b8d2109c20f2c00c805084fb2fa413e8bd083070f4437e829303060d4c00484c50276137438685ad052a2ebc3188ba6852b08e411e88e51909060e2628c0b18062feca6b818285270f4414a82930dfa0024262849b17621dd45d4429585260d4c37e800907a2131409d84dd0e1a16b411e849b18fe1dd463b429386a61bf400483d1098a04ec26e870d0b5a20fc3f4428d9722203c5c7427f98ba203c62d427d97ca186c5f1423d83ca08e419482c50eee225436d87390c56473c9e3867883f70be45ce4151885a170433d413b827612e425d80a7027e28ea09dc26b014e02bc0a8813b027e001411e89b1135226ec10c8bf5066e38544d387f30e8207ea11ec26b014e02bc00288d701160aec1c041fb8656116a0a8c26b014e02bc22081508317211c382415184d6029c057944704d6029c0578e07027604fc4da84c51352269c07789be815b02fc056413b8316054409e813b098e046c0538a21000a28940fd821b8686086a0c5c1510276048413584dd014e02bca238e07068e0dbc93283d5031608649fd80ed0cae159c24b808909be081c3218ec702463912103ca4f0af2273a077c5af086603bc27041f98cee16d44c641d9891e1aa41f54151814e02de09f826b03f20544002823d040e13144bc8337016e076452c827ba41e36149a494690405076600282010976138c6c2879b0c8645ac44240b7800a076445980b6840f) (ReplayFast.packedGroup 6 0x116022803707d5002626486830fda1fbc8e6869d0012119a0b0c78501b1057e2aa82ec82b7006c29189a082b32fe43568ad0827b4f6c8de870517ad04ee0208fc2826f145c003412f85a2209a093d1bd0fe61d0427d40838106049c88883cb21b5049e1e794e081df45e462740e58c4e175c32940df86965004154832504ce4bac41d40cf82fa516a060c241026d02fe11c8744816f001464540af82be2fb42e08be4813b027405440ad8ac20af203bc03701d501d692d92ae808f13fc3544009895a1072002c077008e03bc05784c70012001403a80ad01ca293c25d8343273210cc3cd87a126fe45c48b587cd13ca19144b58b07143205f44e740ad80ee02bc00480c1001201dc05b80cf008e03bc057807511d602b425d8a051482272c2a0859b13bd02b60ac807781de0024002807500ee039452789e50b5e0a0452140778012033c02380af01de01dc93186430276150493282c30242001426e93970fda1a6c05688270cd619a40f9856f0c5601ac0ed867909b6213c0bf84b7013a005a056c07501be3f8c50e4077801203bc09d854100ea01dc5028a411396277c321815b1406091422a8f9880ef12ec0578009017d011e0238009015e01d41a180ef000a27e40728a4f024e2792023c12f001201dc07780af023601d402389f3140a2904509891f13bd011e03a8077008e12ec03a93e7015a1fb4219872301be247450e412f81de033c0578009000a01d4931812f13f2039452789cf040e10cc2e18288825f033c931800900ee03bc03a812f13e6281452089cb13be4f9c11f832d08d104be00480af01de04ba023c4bb008e27f2097c4bb017f01d405f80ac8183030410040ef819e0024a2380af000a01d407789f901ca204452140ef8012033c9c283450d0e094a067c0ef00ea0024067812f016e2814002946f1479033e09e8009025e02dc0028075019e058450440cf815e00240028075065205844f28a4309760a5c3a982430f36033c4e7916b051a2862060c3430181058625d8159830202ba09ec0af001204bc00280751032002409780af00ea04f44c289f2827b02bc1a180c1025f02bc09e80ef815e002403a8a21097604bc44780ac815f002403a80af02b203bc004816100120d2403b80a923de22042d188d482b3002403a80af02b203be4dc800900ea03bc09d89ac81df002403a80051376110c4da89b701de1e743bd845682b300240b0800900ee1374386800900ee001426e84970b5a0c1c2958657213642b4321815882c300143164159800a01d4521842501c901e610b80791525055e399912a82ab17e47b441518c86213209fc64d031504be002818c82330b8c43941038996040a067c13d019d03be25d812e81cb00140f340d989964cda05fc927080102be4bc840080ef09ac057407581e604fa023c43301590026023800900ea29e4263813b16ea01dc05f8687288e06543478b67170a0b1c57b40bf808e01d45db800914f2131c5d38295097613843cd87e122d648245b3407580ee04ec03a86870d1e19cc1b98195288e011c33a81150222041c92d861f02b2063c8a0835915e101d607280bf0972011c06c8bad068618cc0ec9243174601d45dd40d9808e02fc25c80d922c225243f08b6481b302fc1a180e50972011c004863324861f8406c807517522da44088bb081b312e406c81f303b22d8a072c0bf098e011c09d8b7b16e210cc90d879b22d604645cf807516ed02fe0238009027629b43198047001204ec53680770c8e204c53740ad898e055a03cc21712d1016e92d8678808f02b403b813b00b6511c343864706e61a3c33988570cee19d408a8111020e18ac30f8f611d924f5402390e31fca372c0ac9141003a155a02ac64502e608dc02a405b80f201dc05680090276150428c805b00ea02fc072859102a212ec077815519a22d542bd842f02b60b844248fa505ee00420aac63303b2204c63881f3167e0bdc0df40ef8976131c2d7843301de0a04270879d0ebe1dec20584ad08ae2d220a8c1510053338c5a38029198505465018b430c66204c3238b1c81cb146402d830103ae07840c28942817f131c1a180bf18a231240ec8c3e817f02fc25d843301de049c42480e52292191c58440bf988630d425c84351092191c60d407980ee02b4004813b116601e403a815102aa076405f8ace82ab2b9c05fc4c5017d05464598ad915a62b1406c80291512452452f40d9898a25240b681f280f32a9406c80791529036626282f701b24994072816d103a2a6203cc64500f102b603b813b015a511c343864706e61a3c339865710ae19dc33a81150222041c315925b1ec2438c7f291411b960564764818f003a155c02340ad80ee02b4004813b098a05440b0820302aa33dc31988130c8e32320aac4bb02aa2e7c3f88781025e33ba101c32d097616bc21980ef06721384395879d0fe21d7c3bd840b095a2e7c22b8b512292302a0b0c11b0976058462a821b18a1058625d85af086603bc39587f1173e2c5442492631841054626284bb02a202fc5758ae70c66237c9218783065e1a7c8da8b3914d102fe19684bb0b5e10cc077833909c21e743af877b081612b422b80be82a312ec552843301de212452b9263152902fe546914914c502b603b80090276150428c805b015a1a1c993864706e6195c08a810722820564764883914be))))) (q (q (q (ReplayFast.packedGroup 6 0x19e2073c4d3068619fc59a863d0c8a00440738271015d040e3448004818b04e406280050d1202d40f68cb2818b02d409c8029018a19d4315816103150316659836d0eda05fc67740298052040c65281730d124bea014c0c5044a041c0818ca502e602aca978ad9016631ec05a8ce701de498c08e80291759041e0818ca5020e1a240b94107820e2b640818ca502e613c466f84d519ce1db460082990119041e081808b1949040e062822502e6337c0818ad90d5a30045d68df7065608e43f987410fb6143c214410399c60314112813919be0ba4058936101de179c63d8c0104322eb40c386ba818b031405380ee818b031408180df19cd040e3888172818b05cc65280c502e63294081907b18f5040e6738255020e2b641658102820f2474392878b2392338a081c17312a654ba071c4431005037e00280df017e0374077822502062b9c5db8ecf0d5a004411e8c0e81bf037c05f80e281bf040c05f80df1495040e05f80dd113a03ba06fc0df15ce49a40b640df817e133406e80ef0a32028c16e849b176e037c7f188e5020e0044121826116a9038e07180dd01dd038e26682250a32028c08a849b01bf0b74194845d176e528c7f182390022037c60740dd814e089205fc0bf01ba00443d6941d15cd037605f835305d208a453f832b0996190ca51814108d60d2c0be8ae70fd2098c12f80ee817f038c28780e301ba004416786ad181e2edc19580be81c705b406ec64304c650740558011069a322400240d7866e0d92058c63305b604e419a832909a650a43f488a30e721cec43486c90c8202c438a869b003609e408c852f01ad031626a848d08e1030683e948320ed0196002807f020602ac0328333018a03740608c6d0c86098c63540dd81c6040a062c00500ca1ab42f28477000a0d349458073252e01fc12080c5198e132c1bc8b9a818b00141a6928b00e601fc19984cf09ea18045cc406580ca00141a6928b00e6022c649807f068246f43f787010b662e32032c00500fe022c2e1810318b2031450f80e3192e019464a40d381ba005a062c08b0206034c64b80ab1926031464a4103827a040c00284d7026201cc099834d065e01fc0a184f5288a133c3f9940f0e820c4c1af82d118cd050e0608c68827b001426b813100e604cc197808b192613d46484103800a022c081807e801f003c28c412f86660302081c24104762e3206cc643106101fe045800980121ab403f80d913ee2f9c605833702062f641a6928b04ce300a081c337059e1c143f9874109f62d9a06cc07f0d5a2f9c004807f01b21ab44fb40d98d5a4a5c5ec86ad059e0cdc601812716cd01fe03f80d90206002408fc37509ae02a44ae81f08207002435689f9066e2da408181271809040e167850f17b5036606c8009044a110c35681030a1e2f5a06cc0d907ea109c25e86ad0bca177c264844300fe1704a228d270e5d036626b811f01b204ca08fc6ad069a047c2e0806517a9047e004822480ff01fc26b834d02664a5c3568be917ca036605580c58c86036429091b680ff002435689ef0bca2f445f280af00ca2fa43d487ed0d3604745f082d70c8a209a004c07f0d5a04840ac800907a22ff2004c5c10d5a3b3c5ea8009018a1fb48e6870f10ee2fba03fcecf0d5a01fc5eb808b17a24cfc5af407f8d5a17942ef807f023e0f44602411f8d5a17942ef807f01162f9419e8ecf0c9a04f43f6869b10ee04bc5f8407f867a01fc0ab8733227901fe1fa84cf0b82109c19e8009097a03cc0909445267e13d43f780730d3a44ac20e802d04ca1d8408f8d0f02861d5c03f42658d5a2da20abc5c1084e0cf400486ad04ca055c5f4426587ea133c25e8d270ec100263568c030d5a09947678bd9067a0024605912b04cf01cc27a8bfa84cb21dc3568bf284c7132c35392a8840f02d40f6cb9f0a4203620c8d11524464462004c6430011044608892c881c302d405c8ab481171e5404540b783de3c9a045c0e1016e4c940438519011502de06483810117022c0438921092e02da070c5ab04c6498c1a4801701c2099c13281ed0a2214243298190816f248405b86572232005c13385cb03da169c00185010a1244e41cd91df23ae4384815910108060ef4209820684cf0d248f742539226245c2f885f9228508fe1f18396842f0f2c10b423386961944137418b897a1de48cf417f981e2c0400840ef831603bc552800b124230ca005c17f01e603bc552818b0d5a4a045e792db16f6313c039865c800b00140054225800a100210dc0051001085e0029368842700147004207800a10e2101c005087d0806002843c83cf001463741d9800a2b920cac00519a5050e0028142831f0014566418d800a32e20c5c00518ad06160028a348303001421b4173800a33a20b6c00519f103be0028c5701de30cc344800518ae03bc0b98c3281df2dec077816c82ff2834077c0ef0c1905ce278876d189e13545e78c551602147461240ef800a315c0b98aa50d1203ba0b9c00518ae314443b800f07a230fc1ca91e918aa313c6248387073e108c85f40ef81de30cc5bd816d865628346328c55000a283409c8c5105d2315c26a81f107e612d40028c5709aa2dec624832b26621cdc39c84830ebe1dec2458c3f09621dac47940ef98a203bc62a80050e22315a077c34309a6046c0778c48801317041cf842b0011) (ReplayFast.packedGroup 6 0x3fa413041dd83ba3d72093c337024d05061a98140842f006c10b423d81e61b2a015c02b04790026004800484e74a44002426fa28a001211fc535047d01fe03f800484cf0d5c002421f8696087a12fc2db059e2c2209ec2cd027a271a114c489045201e2124d03b208217cc81f42418492091c1208aee826f04dc72c4253910e126404794c884570a2c32b808b01e603b40598689264107ce129891704be245c2f685f320f107a603887c30c2503ae02e8016806f00dc9f2930d01d5079e72483fc83bb3b1407a8dc8828f15dc005411fa16242742f8903e809f047c0a3804e83a717dc2f890b6839315b42b08070819b033400541ab80f202d4244400d801a023a0cad33b0009062eaa080048107020c1f8800a82ff062c0bf418f8862002a08dc18f023640ea0c7c5f90bde42820c3c57905d642d20c2cac3016a32da0b6c14f01be2142099c133196505365ac80df1665051e2fc892a82873c447a8813f8bf23d8a098c5f30bea3c2a092c5f7080600a208fcf0f0c923d3a08dc5ed2085042e94686a9045503f607e91e8820f01a445a84910112041c91494b10b06183a083c6091f8602fa07ecfc32806475a071c0e305d60b9c16a8a0e81c7050ca6040cd83d209cc6c783c5210902fe1f7816d001501c61f58125001501961c3800a80b3132c996404f9e1617b47894043867a051a005c00b009e07cc045800500860d5c64d404f80b2002c6498059009e002c0218c9b000a2f84032800b0c86505c1ab8ab6809f002c02c8c91000a010c64d8c9307ea1ab455b834309a6046c64a84bd009e1c440a68c96809f002c3568ab7192a089402780658ff6325a02cc00500b20d147d140598086001402c808b0216099c51b4059800a1a2c1b892f5068a0652021c00500b217940058689008604fc0f94043801601643448c910bca010c5f0813f02622ada021c05900161a2464886ad156e0d0c64a84bd0086029c613871111da325a021c0590d12002c3568ab7171a089402194150696325c26a80650152026c13740658bca002c3ae8b270b2220aa02cc5e500b201940f985e500163dc42e084770eda324a005c00b066e061405f95190e6e45ac5188071257600145178711198d02fe03880dd001606145b78329235a2e6a038c00b00ca179419b818505d201c453984d326c2178445180cd16c202ac05f832916de08643ae88cb030e164457a8283246102fe0c2800b00ca29cc26991ab0b822e6a038c2e900160cdc0c295190e761b1c07e80ab00160cdc0c295190e6e45ac1238a3105d201945638cbb198a4d842f09451272e2cd42d786b3019a2fc4039863d0b7630dc43682188017001400580710d0a114c00587fb000901c60058005066e061494883570d0a1c4425f8f5700e232f45628cbb197e038c32184151ce101c6002800b030a1a146899291097e1c441ab833700e22b2c5639179159101c6002800b030a1a147ab8711066e01c48b5827f2576331a038c00500161a1494881850e22344c7ab84bf066e1cdc3bc88e3014e30e461d84a300e1002e19b8185000a041c51b82e9017e33545d1832b19a20d8439b873b22d61b1c07e80ab023e2b3c3cb80b1272e0334005863d043209c40d54107800a1c440834185830a07cc00284d700ca4a44083418592c607ca0a3c2d70c8a051c99587d9093e501a09fc065193503a605a80b31641034e1698c16819b079c06681f300ca0d5c63840cd81a6316407480cd18e1034e04581f303ce04fc34580d2827f079c638806503e61a243b68bd318ce019455486d118d1042e388819481d3079c34281e701a74bd40ca40cd98d228c45bf4043943e31649b08ab6802b010c09f80cd002902862fc9146802b0abc02191dd055e010c05091df002a04fa050c10b027e0ecc157804302e20eac2b6856b02da034c05582c301d207cc050847f097e13540c7818503ce4894367872303ba0a92085c13f055e010c08581c904f6074c26c91dc84f70abc021813f10ea042c050801501d104fe946813e832b195c7e08006827f0ecc13e83ef04f60abc0b880ab05860a0409f819485030abc32b827b076609f41f78fc124d207cc003413f827e079a13ec2af021621d422080ec84f70ecc1dd816d0392382a067c34b019d09e6269866484eb0c94a13426f8c960fea133c1f318e24d84567417383aa16420b6d4c502da05cc6d74265816a02e455642638a06550a130c5951f21025e04b800482ab3d5c0aa8f1884bf41c42f49072831b06346c681990c75095e1fe809d813a12da12acf231dd24c0476f423d8aa649da11ac5e91e2507c60ed81e105624dea0f6ceab212203e46d741e9a10e423c1e08d9283bb19140f3418d83d2400a0bfc17f169d062e2e085c3160505fe11a8a6882e70f0c6e3416d879e095a0b0c3db25ad02be03c8139015d056685480f71d89055e52d8aff0bce2caa0a1c2e911a504f6166929514010496092884b16963a6a099c0df19ed04c63688c92824b212c09283cb077a36c2092cda3078a430a083c0df19a9039e3be92da818b2ca45958b3314b600bc57f408d81ce04e4062810706da0044059876d2b4604945ac8c1319e612245dd81dd011904960738119a5ea0012083c18d25ea32da073c0c5027200a4081818d196e32cc10c84bd023a326c1c380e70fd61d7c3bd812511e6128c31584b10b52)) (q (ReplayFast.packedGroup 6 0x2ec45bb84f506520b7403981a7293e2be2004c043002200245d8802f14f601fc287812f170d00bea2287f30e821fc4369802f02720b9422c8b69053e2e1c18a8b7680130cdc1a98247065616bc99f82e909f61cdc39c916b239e027c0ff8009180a078c56e813904f2514459a8f0518fe01cc2dd81648087336c0088ba9024e060c17480dd1889004603a801100d203cc058808101ae195c021868b090e4e0cad180ed1d1e3b64420883f046e0542021ccaf18c2010c315934281af02c4008806901e6035a040c0b1014a086403a801100d203cc05580e70102035e1ea8106810303cc06b92210d1613ccad1828309320204049803f031a07ea06bcabf01663182058c01100d203cc058820501ae041c0348075002202c410280d7185e0b8c0798657029e0c1c34290bc81af03cc910868b27060dc4279834504a60c22058c069002201d405880d717d22f2c345863306e2010c1a28bda81af01a403a801101e6121c1638043020e3182058ccaf090e302a03ac353002201a407982670d0a09cc96c83370cea12fc315814b0162041c32b8e7900ea035c09c82cf1146001c07482431081041e34286750296215c96c826f04ce041c114805f01020f94042821924b6026c30987f5043e06ea114c67504ce024c0a9812125ca15fc15e81f926ce088c14341218c2604ec03840d780d6510a058c0110d0a19d40a58273097e01a407992d904ce0d4c05880d7208e041e1378267284a0c34129817d0421035e1748068816318ac1a980f31cf201d409c93dc80eb0cdc40b82e9265500465dd801115d6022c2208cb7182608e428780bb0cae177c244907e802333dc5dd806900ea32dc115801107aa1f1203ac4d302420cac058813905d21e5c07780d72356242400882190c7a02ac138822880d3089403480dd0f8a32dc05186d5001e2bac28c8bbb19e617fc9818c1280d303740838069226e057c04982ef00ea09bc28c8115007e075a177c491126a0fa203ac68500ea19d2034c06902be024c34281e882bf028c36a406980d212440af41079ef252c41ca839b0c1e1854083947a85db044c24c42e589a21862167c2e5059e2c82173c417082637a2170cd49052a354216dc2e105b60a5c14a8d9685c3421c6c9800b21390b7e599813914d10b6e6c7827b21150b66594813914bd0b5e14b8f3485ab3ae414b8ea285a70a0414b90f485a30a0475442cd859a09f41468daa859b36e414b90ca8597447414b8dcc85930a540058dbe858f30bc3198cae858b0a5c86e429b8536063c64e40cf819e3532119c233011d0aee15d82c51e6a09f47a142c5852a0a2479742bfa13a421c13f908e85773cfc798827f1e9d0a3e6e2828121f102862fb80a084c3104c20a8e22846317dc10b42158aa2104c2f882ba827b08c488c40d3827a034c58c82c91615034e94a80d283f703a453241f1800e3c843318f5883cb36a413e8db681cb435c87b82811b85033e7a7800b1e6101ee32c8592808b033c0fd80e5272900ae20b8553005608543e740219f1e0b1c1478f91009200842f98f93008a015ea588070808b01241638d5d000a0a3c0108edd04c201ec245849107a6089407a8e67008a3f0a010c2c71aba01ec002848b00920a3c7c880571bf2008410d8f8b07a63e24291801b251a357403d828f1f223ddc8a7854d03c9015e02b81f11f15015e1478f91058e015c8a7819707420b1439391eb1f2a357403d8049004e104c15dc2a505761d420f8c2c7051e015c8a7807b000a122c9464057858e357403d80050916124402b8f7703e23e2c95082bf1ccd07c602b8f77058e3574162807b00920a3c7c8839d0a96009c03894b11f26147c15884f90f623e541d08227028a48cc0f882af054e4ec47cc4057858e3574012828f1f22153403d80571f160f4c7c48523003607961588fcf0f6d015e163828f1aba3e442a6807b073a01c4a588f930a3e0ac43db92b503ca015a163c2c700f50b1603d82c5058f001424582c6858b3e1c6ae807b000a124416242bf857e0892163c09101e101ee03d828f1f22357413d8048857f03d476e407b851e3e44024829505123e247c592c1032601ec7cb428f851e3e2c15f8d5d07ca012413e823f1f110afe15f8048858b089407d8edc857f0a3c7c5828d000a124402581e504490aee3b98200851f01241ec87d51aba0a5c9798f8883cb3b746ae809301ea054c73341d9a5ae0a3c04940b783de02dc6aa80f91cbd015653c81e503b20aec55e876d2b460db45468a6300aa2aba0ecc1d90d160afa0f2c1d90d0a079415fc2bb157907960ec876d151a079454f832d270a547497a8adb068a392492d8ae30cae174455785e30c9a34ac3da42bb866e0764342827309aa2b8c95d86430fda1a6c33a862b0cd20ba416e80dd153d06fe76d85dd037d0ae688d905f222217d488993512232197c15ac66f222d0ace94782a4832313540c8411f823e051c53440538776014a158c3bb0af9080e1dd820284030eec10042ab87760e42154c3bb24690a9e1dd83a680af0eec02b42a587760e92151c3bb074506061dd818080170f3400542a18712002a14dc42b00150a66211800a852f0f2c00542958792002a149c3c700150a361e2800a85130f0c00542818782002a13fc3bf001509f61de800a84f70f3c005411f8af6002a08dc11b023d042e8f1810a84c3) (q (ReplayFast.packedGroup 6 0x2a20e6d1e9039a0ec20f1c29f05ba47a40e6c4ff25e106a613d90d0831f3a9479b80f51b49063607b800681cb03940b8c1e5052e0a34864415982321262079c1790a6e01c201ccd811b6607dc6b04009872a0022015c0391cdd007613c8270801300740158159012200ac00487d501e505660a38106825f024471a4009805600744a1812f001205c4039801d0abe156c181822f1c1e1ff460485f121fe09f486f412f831a00240b88073003a417c105802b02b2157c2ad855d21de08bc88a911908363024097911b222605cc84d8661056905660ac802a831b01cc0494159803a250a004c00911ce00240ac8295031a4b1c812418d80e600243ea809282b300249639012801300740048159031e404a0acc1590012007413e818f202d0566004801d031e4072079ce271c5a09f471a401d805609c430580f3044a00740ac810681e7057c08382f52a2100ae00482670566076200ec27104f20bcc2f286090faa0c440798e0901220c0c0c6801d00da4ac401c82f9045e383c07881f715de066480e901304fa405a00ec303031a065c0e681d5045e383c01583050dce0d6c00e8be317ca0a64866402b8092380c7ef8f7f00563f720c7c561128504de09b8488828f157c4a141359d4e09f4760411186fa078a06ec093072a01c402080dd053e47a206ec0dd093103ae048811309320acc08c896304e60bbc09a811100ba03ac10c81e7284104460628113044a052c936872902224bbc01d803902ba0aec0d482d905be063c2d7927f0452048c52941359286164492d805d04310376020880904d901de1478e490cee0aa412b4043808603740178043028d00de01b877d00ed036e0429377069a036c09a40c5850e031212fc1d900e105061448ea2827334e469a82951a75047e82a827f20950316187831905524a94ab3831500e20aec427831b28420a7c112809d06ee086404880eb0072040c8a891e5045e031409c814100f2047c83940c584be252c062431b86320c5418792a505da01c218cc287254a559c18a861d00110c5ea959084862b182cab38942820f041c18a8da104fa36ba18ac107051a0a5c860419d833a3c1c2018f108627080c96e8fcc86233ccc7a0827d1e9908ee1208af304762bfa187d5670c390c16848909b04fa4222181d05720be09f4826400980124334860828921b5002600490ef04fe4442004c27d052a43ea002c0090009041608280048323064400242f98902001201bc03700090bd6388800485e712cc00242ef8eb20012172cdd70009047608e800485c7547400242dda6da0012169d1fd00090b3e96d8004858f49a400242b389aa0012154c4eb00090a7e24680048537122c002428f89220012143c68500090a0626b800484f31a2c002427189e60012133c4ed0009097e14d8029053232b212dd15104b505860b0813b8276024a008c011000903061be830d0235028606080a1127e449212ecf1102623c3a129c6a9251a08ba122cfcd0c5e05920cecedd1e163c1c6a2819d1de1090e1178531242108e6ac48004846f08dc11c8dc3052a373a11cc00b052e448a11bd0e71b5209ec86b422b800a054c04c811d006d08a67508ea904fe3ae20dcc03b1f8506860dd8d9483370684010819b12c106866b781b90341066e0cd81b31ad9076e31181da814b1854052809283ff52c4309825d00e107ee13e8d36837f353407b8d928377256479080f91cb105a62c882f9080a05a2056c58f0f7602b20b4c12d015a16220acc55f0c3904b62028592824f0b34093412180660aca082c4910449039e0498519008223c2069c04100e10296a588120810752c4041409fa5ba0aa2045c1591eb9003e045800f0009022e002808b014a0dd43be80e7006e024a045c0d3013e0894045830d03f63c12069c0d30096027c045844102d200142878303037e04145798aff0476099c599410588820904069804b000a143c0b4809f01160c0c0df84d7044a041407384850f5602dc1338dd2820b1594096809281a7027c112800502d21104045850f020a0c0c6a381bf04be034a04fc005020a0014045850f060606ec220816909ae089413985df047a024c0a98bc3013e02dc6b785eb1ba5027e3be8485109e36640a980f51d2d00be017809e83f7022c11e41e3861a0b6a0ddc00503760416048810525b506ee04580050a1e0c0c112809302a6069c6be80f51d09069e07d80f71a6105de0bb87690549063688990dd04fa43f20c1c1a3004a3fcc4374165803206bc029415d82ba0594882827d2239059614a827f21e5057687290c5051243420a3c5eb016104be492905e8103020479840dd81ba3702074c0e91ae902c6058904a824f0a3c86c4107a19a36ec14090ee813f027c86840e9a0220a0480a40dd85a6434a06bc22501ea3c2a058cd830502415204fd0f3050236fa040cd4d05023cfa03fcebb1ea203d46df40759efa024a034cd49051a3cba021c02f0bee17a482982971b1100be017827d051a3692017d0c5052e36ca008c0110bca0574004c00900862afc1a18011194200bc0048043157e134c1a1801119422e542d78ca90b82109c0498e390d0209143f78b2f0f9a01ac0a385fa8087143c021838125b5010e004801100fe0d04650802f80e613d465440098022002406e8043005e16bc99f8c4b0d6633aa017c0110012089419b80dd0086) (ReplayFast.packedGroup 6 0xf5c01c806c804301146b38021036606d46c34045808a357c01081bd1f4901160228d97036235f2022c1af289d00f61f481068073008c0af80e70011008e084803d051e02044a18561028e1014096816902be0a7c01c8023072e02c402a80e501d202ec0a7829d048e190c5c340438086051c02240398316020405380a30226045400b86470072024c01f816a815b190c244405984de0a1c04080590232041424c4059850e0b940408059015a0dc41a280ed0cae036400882651db103fe04080ad01ba0dc41a283730eda19d497d925b0a2a0c2202cc0ff066e0ba414381190022333c02c40ff850e0b9455d81190022081c65340f38a96069415887b1231608242cc820505164bb2077c2b304cd0386226849881bb126400440cf81ba4ca406786090102156c0fc826f00ea126206ec0cf0c120462067d3290ab6250c06780dd27f601d206ec55b1286047499480cf0fc6156c06e89430bbe214c5fa922881bb07549018678819f156c4a19329019e19e4901806b29ba075c04980d5807e0862067d1370ab6033c20685df0e9a075a067c55b128601ac3f140cb85e2077a064c4171c3902ce209841b1c3d0206040828f02be039a040c0b30011010e02180808167044c147829f072a07641438126815b09e408c40a5a49a004a022c0cf008a0b8203dc2db01f203dc17081be80e7038464680b315d5019676082951d99018e114806500c63a7a034c34d0a0d015602a8ea105a234e202ac055051a0a5c74f4067826a3ad2032c29504fa3ab2031c141045101861ca92b303ea01c2005c13905aa002c13d8ea080ab07ec69a4045819e09ec16b402b80560afa01dc03b00d9010e034827d052e352a015c05504fa0a548494023822600ac0309311051e0a7c01e951100c601140118069008603fc1ad814f0cae05c2030c28f053e00f4a888063008a00ac011859100f6019c034804301fe05c41ad82cd05520bbc0a74045808a00f202ad08b05124212022c113051e0a7c01580550efe024c0848065008a023c0308287029619d2032c0ad0a6214cc143867080ab0a3c01e816901aa032c00b403d82260a3c06e402b853e0a3c08b810f072a0154015816904bd00ae02a828f072a045c14f802b0b22097a015c28f072a045c14f82ff04be015401e828f072a045c14f951100f6250c0b89567005605b202ac28f022e0e5414f8065014e0152032c09300e202943e180c50c1d01561478395022e0a7ca88815d01de0b3201ec28f072a045c049829f06020bf417b803904f2047c0f44039851e0e54049829f0b2201c402083b72ace15a401580bb046d008e147829f03b20e14011811300e1008e08a8055051e09f4099829f03b2008c1c28113008617dc01482971a963644988835b193e0a8401e8d610072556c0d6953e807b0154147827d02660a7c0ec8023070a044c02185f700524c4414b8d4b1b220d6c6508093007a34dc032890505220e646b94065851e09f4099829f03b20154089809300460e1402185f700524c4414b8d4b1b220d6c650803d01e602b402281c717c635cc1068db50df60b3201ecc9f00e600f406480171572032c410890480470a3c089802280ab0a3c14f813303b20a5413e840300ca008c7a29105021a019c0488eaf0b220b3c717812300a9057606282cc82670a3c0628295052e0e1414f815f1ba2047ea8882cc81ff03fc13e82971b2103fe6c7828d210903be03a80931f8a01d403186fb004600ac02180ef04fa0a346d38597082603fc143859081ff1bec6d381970d6e35c42b08287128503be031804301261bec01180ef218e01a46ce80ff226e3eba07fc019035e07dc7e986e724961b84102900f0e16542412881cb062d03be0118403050e00a2021c04304fa0a5c6c040439afe0a34824402b80ea00ac02181f301261f0c0388075008603bc0f9404380ea00ac2f292271286157c03180428057179403a802b01fe047c0998173025a250c84f800324b609da08fc0ff005601d408f813382ba1bb40f9411f81fe00ac2f2807502e604b491389430006157c92d811f20b609f4828411f8be2074c330914c805700ac07fc23f03e601d4077c3970bca46fa015c5e500ea00ac02d8942805701d416980ff053e03bc02e81f3005617cc2fa847d023d00ae0f9807505a603fc14f80ef00ba00ac2fb904f04fa11f482c402b83e601d416980ff053e03bc02e8197044a433c8308f4f0266073c01583070092407c14593750dba462c2cc817521e21f0c71b4133a13a03dc9408eb881df17942c880ee81ff01d417640ef861a0df412485f50bee427206fc37d0266003c06f84bd0051037e077813301be32dc0c280ff0d8a237a06fc0df115200420c7c1af0185037e06f8aea82f3030c0244047812644dc0b7804729cd05961438614818700647e986df02c901de186837d207501d603b8678805f009c10a402380ea008c031802e80eb008c03a8db31b7e0a246e6407580ea09ec146910480eb447414990f2804701d401182c9059501d62af80748047008c061839521ca54447e890d1058a0a7c0c782248187008c6d28dcd00ff14d497891f08047008c1ca8da4804706a400481cd004609ec23d807e804709ec889827b03c6073422e847908f605e40018ebb0092540c96380230a4a06dc810829d00261b9437491f7253e059c061826b012a)))) (q (q (ReplayFast.packedGroup 6 0x394a01bcd530806352200ec5f10bee3daa001c0031d1a17dc75f400f85020024163800f00d6024c043877d043212144278074802b156401981768017002401b803b017e01ac1f3800b003a00c400a805520be3d3488880f70a96426c15287e50eaa01243db81b10a4a0ac415c85ef222900ee01b82f3003a02ac17c800b002a015401d80091b76417c7a680f721360d540248011027a02e4371901d0ab20664090402b823a002200ec037003a3ada00ac037003a3adc01b8055002a3d3407b909a803b00dc02682c70012017c01c80ef2509005601b82c7006e0184179823900ce012402e801d0056177c034819f002a04f4244911480d30074015803700ba002405f806b1e9a01540348037031501a62ef82df015e08ec832402b80ba002401b80bf00be01ac04b802a80cf002401b805d017e01ac68a83e680c300dc02e80bf0dc618f400e800b20be444480e803300c20d4c033819104cd019e0d285ef29a50186004805f00d600aa02ec01d006e002c026800900d61f8c88a841b025d013601b803b1b75007601b803b1b76002402f803704320024035801d00720df4186909a806f017401d804d1b8a002c01d8037009a34e403380611b26002414d80390552024c034806d00ea027402b85310b42182c2dc406d9b060bc41ea8005016a00ac04494a880cf0b0c0df805c80c3002414d8d390cae03646e1404d806e0024032806b009a018403382a900120a6c01c865702a2428c177830a80cf0134004805f043200241f2806b007201d4184806c80c3002402e806b0536195c03082eb02a101860c68ebe809b00dc026800907ca01ac01c806100ce01d4186806da1d22222033c00900c7017c10c4061809a002403282a907ca017c035829b00720a1c0a68219015201d403b809d0182026c2d0823b043e098c2dc404d80ca0aa4177403780120a6c01c81fd013200da01dc04b03fa013403380610076002c013804b00123a2403683df06aa0124a8181af0186018c75d81cb03924d62036c03b00ce3a2402580610016009c0048eb900ae06f403a8ebb050605e2033c03b008e3ada01ec027007a0022031c0091d1239f406181831d764ca475e404d8076012c0fe804c80c300e4112803b00c203ec0238e5680c300ec7498047809607f201dc03b00aa03d407c8f1e807700e401d80d6807b3fcc2cc403b801200f414d803b035e01240258046807b00ec0d78049009600f201dc04b0076540c01e804b00120a6c023c0090506011a02ec105001100ee01d80558072089201dc0f500763d32021d23323161564033403b81ea002c004829b004e014c35191f723a600e401d8075015216a4a588623002202546858f310092118c230852f048a052415584bd0d2a0fe4037403b801209ac1428283009209a40b3852f0a5a44841ef90d48017002c6d6803901263cfc11280f502a63aa2005c00b211e002487780650552017c03582ef005700e4308400b801243bc03281051e7e0aa414d80f701b63aa2004c03b0016028400480390126010400b80e11189008e29481f7049a1c240b1400b8016008c02a89432ace142c20283950cf2010c928802a8017008c02a89432ace002c02e805b8432016a015c039044a0e54015809280ab0e54038803b80ca002407580c50cf1008e14380228057033407b815300a9008e1ca8065024d002e0058591014209ca005c039044a002c1ca8039004600ec15d40238012002c03083950072008c01d8062804700e401d80f700ca00e41ca802b071e03149fd400b81420bbc1ca800900c2002c01c822500f6008c038809302220c2c94b806c814300e415980dc80ff016403f908f0166428203fc26101924252032c27100fe0244032406780ce4742032c04d01a601941f0829b07ca017c0358105059e039c07280f3014203a47238e1b1c26393c715854b0bf2069429180a5056103a620a80e900b213dc0918ae1229617e484140f38072419c8928e3d1eae408c4bd8123034a29543b68610814300c40508e471c36384c71585f9042a148c0798e4c8143105402c80e902462984570825b014103a67b482131e310396032806b07ca0a6c069804d020a0b3c1ed80e70dc60392073c0e9020e105402c80e7016a048c0aa8cf2820f3d5c07b90a481d3389407b8df481cf0164530818715c103960268011049e119489890830426393a069c06507b60f8414d83e521f2417486591070bf202440828f4b1c661dc480d807f009a0b3c07b812321321b8c88780d31fb2184a069c64315d501fe0328039045500f601e80bf03a23452033c0b9054d019601c8158809b3b040268ea700ca019c29a807f1d6a0a34764923f1a7d01fe0338065009a01fc753406780ca01347538ecd04f60a2469f8eb51d924b040c98ed70cbe3b62032c04d1d4e039c1384035806a034a026c271009a0e1407280650faa019a072ce8f07b60f9475a8ecd042602446ef404d9a7e0a5c00d80391d1e08941188ed104e20a6c07283d901d23ad40cb804d042a490476a40e59a7e0e14766807102b60392074c3d91d6a24bc0678ed481cf0f841ef8ecd07a63ad47608d3f24d60e6c73b853b1f4e17cc76840e5a51a3a0a06fc13104ba17dc7a740d988ca0042058c22726cd029e71090a72122086c84d40a38182037a040c643212d01b67be80410465008e0118498808b) (q (ReplayFast.packedGroup 6 0x440158001045e071407881b1006a0b9c7a382131be1001e01580170026001c00f8d4c802706e409d40078ade0004004800707a60f5c041400780564a34008822f00a2001c1298545003a17e400b8009003e03446a18d490a460ac43d8918b03fa004c696401f802200ac9468546803b004401580170012351402f801d251a3f0c2a3401d9e1a3c2400480171a8a0f94787806505523c2c0158001003a3794427821b096e013c312866f2479007600b80911a89004600e802b001e021401c80010012007403280230c1608941ee806b0a624c241f2801f002200ac09b808a8047008c013800a8047007404880230002007400f804f001201ac008915104aa009c173803580b22d3a013c009003a01ac008805f00560f6c8ec81f08047000400e801f00563c4c7a98f6500463ce40488df104261dc47a3928d1dfd008e004801d0002007c1f08f5c803f00fc032401d802e000400480931a8a353401b8041003e352c10a8d55049652c401a40118002008c0138279003a0044ab393592a42454491840118046009c13c85df007200ac11282c3002e003c01d8f53002229a45328a5506823c4c2fc9590802300e40158225008602d40084043801e005c01582c3004600e4112802704f24e4c01dc17f00f20404244401d8bbe005c6a28d4d003a35542f88dd2804f005c0328d5880470004011824b0bbe4b4414385b700ca07fa011c023002e0024013803b008601940498d45006e3554020801f042a352a021c0090056005c007828702ae0534027824107ca351201fc6070bbd009e01c830d004e086201bc00f011e024a013c0170012017c6a74023801200e41868063003b005c000800f012635148a8936727e2350a00bc009023a008c00080090072007400b860b0afe07e444340178046012c049801d0112005c0238935017a009c011804b012624d4000801d0112092ca588049003600e41128017008e3d1c7898e5f1dfe068c01e80b90021009e01c82250016003c00481ab1ca2085472a401d8046012c0008017003a009c049800f011e033c014c34b0a6208b40f585b8804f012c049800f011e0d2c00080170046025c02380090072161c302822d0c2209d200ec0010096024c00b8023001e023c04b89350016011c0048039003a0414a5880270052161c302915101c6012405b819b1e3a006c49740298002012c0498023126a002c2988047006e14242cf858b009202dc0958197005100de0118001005b14c42dc4029803624bcac140278096024c007808f012e00e4012c219060d0076025801c8047012c0008083002e011c02580930002003c004829b296200d4038808f23b2008c1a582c1064a0962011c04b01260004a58803500120a6c03891d9000e005c11081510432076a00bc04b0126003c9b38223043a00fc8f78016803b0024a58922880030024000801d1a9e008c01280271df23d0408e928c8047000401b801d1a9e3d6c0498009031e3b9c0a98001006e008c00e8d4f1eb608c47998543007208940dd828302dd008e0008f4c803b00047a6800900be000400e802301de03f2011c001001201ac00e83dd00ba008c5a780ef251a248a011c03701220024035805f003a011401183dd00ba00a420b888b023a06e2011cdef024a379a00ec03700860134016801d082e10547a38f450bee3d1401c82250122002403580370002003c3f185df07ce3d0c04b80231a2a03c200ec02d00720134112800f003a2b84a0a8cf2803b0024035801d006d00b60268043001201ac01b800108ba3d0420a802d05461d443b98201003b007402e404d8086016420a80011e81010e04880011bd9008e0d88b4f14d2010c03e8022808729a4599838316b100763f1801c806f3c34000c0090002014c02e803b006e351478783db1e12086c0488de4806f014c01d8001001201d401b80631aa100ee004800b07b6353201bc0610a3e000402e8053001204140338093006e013401d83d303fa05146a58d2d018e350c11083a900861ec2033c00900c601d2030c00100a600247a88d531ec60f6c7a28213012237ba02ec0df0285014e0008009009600dc1e9800b00a6037c09f825c80a70024025829b007604ac000816480770004049800f009a02c4110800900ea0a6c0b2803a809b00240828001006e07f41e9809300ea0a6c0f9860f01aa002c00780090442031c01d80731caa394410a8e5e80770f54065814c806f024c000800900ea0a6c0078071006a058407e928d23b2023c0f98221000e02ec1ea892d0299000600483e507b20f7c005803b0002012401b8f111ed600bc7a24049801600247978f07005e3ce201bc231046a085a000c00b0012354c6a58d491a8a00dc6aa85e9042a149c20981810002027a01dc00907ca024c1ec800b07be003c058803b0092354c6a58d491a8635142fb820306261dbc6a0918b02a60d54696817b1a8d012600483e50126003c058803b07b2002c1ef8105053600e4024804d1e5e3c1c77a80270bee068c101876f2316010c2cc87dd1ca50136049800f016208c410b8527033a3bc42f287af0a6e065c91b404980120f9404983df07b20124082403b80120f6400583e501260f7c08280370076012679b8f111dfa3d1400d81a30066014c0a986a10086397201dc00b0012100c7978f071dea009c0d180c31dc20d5478d8cd702a6) (ReplayFast.packedGroup 5 0x54190801729aa023c020800b001201641a88413057a07b414d92e5275d00560038093001e00440478041001610449b38001007200541b58017044a0adc05b801f00b2038c2098024803f001c049800f0022104401c801526ce0dac00b82b701c6007200bc0070126003c008808f0072221a00ac0070126003c00893670012075c2c39137000e024c0078011082200e411280b7000245a40574011800e024c0a98009002e041414d801500220d2c04b8007012602240008275003e02dc42a822d0016008c0c4802100b2104c013823d004b3a4407a8d90804300248c78020802f001c0498089004a086400b4025802a0044003809303fa09d200bc0150022025c003803910aa0df400b8224802b004404b8007001200e4013830d02fa21540f580150c46076c108802c802b005400880970072009c186817d0696215419282c1004a001c0498089001200a408e9228805347d433c4027800e04a40494025802a004404b80070126022400480390536007c01180250c2200242c381cb005100960038093011200840044023800e024c044800900ae008610c8074803f0d2c8eb91d902160c9443d4015800e07f2008c039002a004404b80070126022400f80250039007e01c82190a55007601c8225000e00040078009002e0a6c1ec80ed001602dc00e80f51d2200bc742401d9a6635f42f88072802f07f40d040158022025c0038093001e002401c80590b0e0c2c0718225023a001407689350cae02dc00584130101004600882870c25004601c8097000e024c04480250072089404b800701260224000800f0432150429581e10042046c16f4007800e0024008806b0386001c004801100be01ac02d840c800f002400883dd00ca017c13c8219000d004603282870022002402f801523ae559c008800900be005402d91d6802b002400883db01dd0046004811d0022040c0324007801201ac01c8006802300e400882250012017c035804b0432028a008c00900be01ac01c8219000f0df4186809100fd00060048001003a001c0118015002e00447a7804f1eca007c7a18413042a00cc02c803500623becab38e5b27be0abc8a88254803f005c011801e8023005c00a80230022000404880650c16090a00bc0150046001c00e802b002e000400480931a9a35546a891510be224d46a08d4b0826085401a8033006206b46a18d2d0766351a00ac023000e007400882050056005c00780090072065c03580931a9a35546a889351a96104c10a80150062350c3dc8d2c8047001c00b80012652009c6a84007800215bc00380570046009e0328607041d008e048800900d60074003800b0bf2))) (q (ReplayFast.packedGroup 4 0x2242f140038002002408e801300ca000c06780008007015c30a4001800a001c049800f0022023c0208003017e002402b8075020a07cc3078001011a01e2002c0070126003c008808f0082000c05f800900ae01d4082841100024fec0f74003800e024c00780110822023c00a800500aa000c0ee8f8d05c5000e0038093001e004400680390152003c008800500aa005c0048001023a06ac03c8015000e024c20882fb07aa02340e18657015a000a00bc005001709e407f400580720894004801b0b0e001c00a8de100720c2c145830d0afe0164049800f0022023c020841126ce000408e8f79000a0074156800b002e007c7398d3d1cfe3a2c00c81990079007e07a84651ba9005e00f8eb08017001c049800f0022023c020800b08224d9c00080090826007c74f8e7b1a6e005c743401f81ea02d4a548d80803b4ea432988c88037001c049800f002200e400d8015001a02a49fd82f10385006e00a800f002200e41a88307002207049fd40178036060a00ac0070126003c00884110002002401c80150b0e089405b80af000e024c0078011082200e400480150b0e089405b936703ae023c020800b00024bf403c801d226e02342f881a6802b06540038093001e004420880010072089405b80af000e024c0078011082200e49b38225016e) (q (ReplayFast.packedGroup 2 0x1410c805f012602242ef40078006083c0004005801201d4000811d0026001406780be800b0004001800900ea46fc08e801300d60e6c3f183e68007002c00485e5023a000400980390006181c304800500d6017c10c830d047a01d404880a6800b0004004811d0026024c05f807100ea0e6c10c84ff0a02) (ReplayFast.packedGroup 0 0x39044a00040048003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38143 : (runProg 6 (evenMask 217) (s38143,get4 s38143 0) p38143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h63 h64 h72 h78 h80 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s38143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R Z7576 u88 88),(R u1 Z3 1)⟩,⟨(R Z1120 u6 6),Z4980,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1935,(R Z5555 u102 102),Z1935,Z1935⟩,⟨(R Z2865 u64 64),(R Z7087 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z323 u8 8),Z4290,(R (R Z7684 u64 64) u88 88),(R Z323 u8 8)⟩,⟨(R u74 Z1343 74),Z5222,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2237,(R Z5682 u103 103),Z2237,Z2237⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7330,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z590 u44 44),Z4471,(R Z7780 u44 44),(R Z590 u44 44)⟩,⟨Z1456,Z5330,Z1456,Z1456⟩,⟨(R u113 Z2507 113),(R Z6001 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,(R Z7421 u80 80),Z3540,Z3540⟩⟩,⟨⟨Z970,(R Z4628 u103 103),Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5445 u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,(R Z6820 u88 88),Z2661,Z2661⟩,⟨Z3713,Z7495,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4099,(R Z7607 u104 104),(R u1 Z89 1)⟩,⟨Z1190,(R Z5003 u102 102),Z1190,Z1190⟩,⟨Z2003,Z5592,Z2003,Z2003⟩,⟨(R u113 Z2927 113),(R Z7121 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4331 u86 86),(R Z7708 u104 104),(R u65 Z447 65)⟩,⟨Z1382,Z5241,Z1382,Z1382⟩,⟨(R u45 Z2298 45),(R Z5719 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R Z7354 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z724,Z4499,(R Z7805 u104 104),Z724⟩,⟨(R u93 Z1489 93),Z5357,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),Z6561,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,(R (R Z7437 u44 44) u80 80),Z3574,Z3574⟩⟩,⟨⟨Z994,Z4679,Z994,Z994⟩,⟨Z1786,(R Z5468 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2713 113),(R Z6841 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3761,(R Z7514 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4208,(R Z7638 u88 88),(R u65 Z127 65)⟩,⟨Z1210,(R Z5025 u102 102),Z1210,Z1210⟩,⟨Z2083,(R (R Z5617 u102 102) u103 103),Z2083,Z2083⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7154 u44 44),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z535,Z4374,(R Z7734 u44 44),Z535⟩,⟨Z1412,Z5263,Z1412,Z1412⟩,⟨(R u45 Z2383 45),(R Z5756 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,(R (R Z7376 u64 64) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4532,(R (R Z7832 u44 44) u64 64),(R (R Z798 u8 8) u14 14)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5382 u102 102) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2557 113),(R Z6779 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,(R (R Z7454 u44 44) u80 80),Z3619,Z3619⟩⟩,⟨⟨Z1011,(R Z4937 u86 86),Z1011,Z1011⟩,⟨Z1822,Z5510,Z1822,Z1822⟩,⟨(R u63 Z2795 63),(R Z6859 u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3821,Z7533,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z175,Z4234,(R (R Z7661 u88 88) u104 104),Z175⟩,⟨(R u93 Z1286 93),(R Z5200 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,Z5657,Z2204,Z2204⟩,⟨(R u60 Z3056 60),(R Z7305 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z555,Z4406,(R Z7752 u44 44),Z555⟩,⟨(R u60 Z1428 60),(R Z5288 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5796 u102 102) u106 106),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3491,(R Z7401 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z901,Z4572,Z901,Z901⟩,⟨(R Z1629 u64 64),(R Z5421 u86 86),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2605 113),Z6797,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3674,(R (R (R Z7473 u44 44) u64 64) u80 80),Z3674,Z3674⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z4958 u86 86) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1859,Z5532,Z1859,Z1859⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7068 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨Z3866,(R Z7549 u44 44),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4072,Z7584,(R u1 Z13 1)⟩,⟨Z1153,Z4985,Z1153,Z1153⟩,⟨(R Z1947 u6 6),(R Z5562 u103 103),(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨Z2871,Z7091,Z2871,Z2871⟩⟩,⟨⟨(R u72 Z332 72),Z4296,(R Z7690 u44 44),(R u72 Z332 72)⟩,⟨(R Z1355 u94 94),(R Z5226 u102 102),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2241,(R Z5689 u106 106),Z2241,Z2241⟩,⟨(R u126 Z3306 126),(R (R Z7335 u88 88) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u74 Z595 74),(R Z4484 u103 103),Z7789,(R u74 Z595 74)⟩,⟨(R Z1463 u124 124),Z5340,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2511 113),(R Z6313 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R (R Z7425 u80 80) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z980,(R Z4633 u103 103),Z980,Z980⟩,⟨Z1727,(R Z5449 u86 86),Z1727,Z1727⟩,⟨(R Z2675 u124 124),(R Z6825 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3719,(R Z7502 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4104,(R Z7615 u44 44),(R u1 Z99 1)⟩,⟨Z1194,Z5007,Z1194,Z1194⟩,⟨Z2035,(R Z5599 u102 102),Z2035,Z2035⟩,⟨(R Z2942 u125 125),Z7133,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R Z4340 u86 86) u103 103),(R Z7714 u44 44),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,⟨Z1388,Z5248,Z1388,Z1388⟩,⟨(R u45 Z2303 45),(R Z5726 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,(R Z7362 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z748,(R Z4518 u102 102),(R Z7809 u104 104),Z748⟩,⟨(R u29 Z1501 29),(R Z5364 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),Z6681,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R Z7441 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z998,(R Z4922 u86 86),Z998,Z998⟩,⟨Z1791,(R (R Z5475 u86 86) u102 102),Z1791,Z1791⟩,⟨Z2734,Z6846,Z2734,Z2734⟩,⟨Z3765,Z7519,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,Z4212,(R Z7643 u88 88),Z139⟩,⟨Z1219,(R Z5037 u106 106),Z1219,Z1219⟩,⟨Z2107,(R Z5621 u102 102),Z2107,Z2107⟩,⟨(R u60 Z3009 60),Z7165,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z539,Z4382,Z7739,Z539⟩,⟨Z1416,(R Z5270 u106 106),Z1416,Z1416⟩,⟨(R u45 Z2393 45),(R Z5763 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3437,(R (R Z7382 u44 44) u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4538,(R Z7839 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5390 u103 103) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),(R Z6783 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3639,(R Z7459 u80 80),Z3639,Z3639⟩⟩,⟨⟨Z1023,Z4942,Z1023,Z1023⟩,⟨Z1830,(R Z5514 u106 106),Z1830,Z1830⟩,⟨(R u63 Z2802 63),(R Z6865 u44 44),(R u63 Z2802 63),(R u63 Z2802 63)⟩,⟨Z3827,Z7537,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4239,(R (R Z7667 u44 44) u88 88),(R u72 Z185 72)⟩,⟨Z1304,Z5204,Z1304,Z1304⟩,⟨(R Z2211 u44 44),(R Z5664 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7309,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z559,Z4428,Z7761,Z559⟩,⟨(R u60 Z1432 60),Z5298,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z5807 u102 102),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3503,(R Z7405 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R Z930 u66 66) u86 86),(R (R Z4595 u102 102) u106 106),(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨Z1639,(R Z5425 u86 86),Z1639,Z1639⟩,⟨(R u113 Z2615 113),Z6804,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3682,(R (R Z7478 u64 64) u80 80),Z3682,Z3682⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4962 u86 86),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1866 u104 104),Z5536,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2843,(R Z7073 u80 80),Z2843,Z2843⟩,⟨Z3881,Z7553,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R Z7589 u104 104),(R u65 Z27 65)⟩,⟨Z1160,Z4992,Z1160,Z1160⟩,⟨Z1978,Z5572,Z1978,Z1978⟩,⟨(R (R Z2890 u88 88) u104 104),Z7103,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R Z4314 u86 86),(R Z7698 u44 44),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1368,Z5230,Z1368,Z1368⟩,⟨Z2286,(R Z5708 u102 102),Z2286,Z2286⟩,⟨Z3318,Z7344,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z605 74),Z4491,(R (R Z7797 u44 44) u104 104),(R u74 Z605 74)⟩,⟨(R u29 Z1469 29),(R Z5344 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2515 113),(R Z6341 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3561,(R (R Z7429 u80 80) u88 88),Z3561,Z3561⟩⟩,⟨⟨Z985,(R Z4655 u106 106),Z985,Z985⟩,⟨Z1736,(R (R Z5456 u86 86) u103 103),Z1736,Z1736⟩,⟨(R Z2679 u124 124),Z6830,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3737,(R Z7506 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4190,Z7625,(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R Z5014 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2042,Z5603,Z2042,Z2042⟩,⟨(R u60 Z2961 60),Z7141,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z517,(R Z4350 u86 86),Z7719,Z517⟩,⟨Z1395,Z5252,Z1395,Z1395⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5733 u106 106),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3370,Z7366,Z3370,Z3370⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4522 u103 103),(R (R Z7817 u64 64) u104 104),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),Z5368,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R Z6767 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3595,(R (R Z7445 u80 80) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z1002,Z4926,Z1002,Z1002⟩,⟨(R Z1812 u103 103),(R (R Z5482 u86 86) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2753,Z6850,Z2753,Z2753⟩,⟨Z3793,(R Z7523 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4219 u102 102),(R Z7647 u88 88),(R Z163 u8 8)⟩,⟨(R Z1227 u8 8),Z5047,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2144,(R Z5634 u106 106),Z2144,Z2144⟩,⟨Z3045,(R (R Z7295 u80 80) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z544,(R Z4391 u103 103),(R Z7743 u104 104),Z544⟩,⟨(R u60 Z1420 60),(R (R Z5277 u102 102) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2397 45),(R Z5770 u106 106),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3464,(R Z7391 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4556 u102 102),(R Z7845 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u127 127),(R Z5397 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2587 49),(R Z6787 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3645,(R (R Z7463 u80 80) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z1030,Z4947,Z1030,Z1030⟩,⟨(R Z1839 u44 44),Z5521,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u63 Z2807 63),(R Z6873 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨Z3831,(R Z7541 u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),Z4266,(R Z7673 u88 88),(R Z218 u6 6)⟩,⟨(R Z1328 u10 10),(R Z5211 u86 86),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2217,Z5668,Z2217,Z2217⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),Z7314,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z563,(R Z4443 u106 106),(R Z7770 u104 104),Z563⟩,⟨Z1441,(R Z5315 u86 86),Z1441,Z1441⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R Z5823 u103 103),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3512,(R (R Z7411 u80 80) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z936,(R Z4602 u102 102),Z936,Z936⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R Z5434 u86 86) u102 102),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u60 Z2633 60),Z6808,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3690,(R (R Z7485 u64 64) u80 80),Z3690,Z3690⟩⟩,⟨⟨Z1099,Z4969,Z1099,Z1099⟩,⟨(R Z1870 u104 104),(R Z5543 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2850,(R Z7078 u80 80),Z2850,Z2850⟩,⟨Z3885,Z7559,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4091 u103 103),Z7603,(R u1 Z38 1)⟩,⟨Z1172,Z4996,Z1172,Z1172⟩,⟨Z1989,Z5588,Z1989,Z1989⟩,⟨(R u49 Z2895 49),(R Z7116 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4322 u86 86),(R Z7704 u64 64),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1375,Z5237,Z1375,Z1375⟩,⟨(R (R Z2292 u106 106) u124 124),Z5712,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3327,Z7349,Z3327,Z3327⟩⟩,⟨⟨(R Z616 u80 80),Z4495,(R (R Z7801 u44 44) u104 104),(R Z616 u80 80)⟩,⟨(R u29 Z1474 29),Z5352,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2519 113),(R Z6485 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3568,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3568,Z3568⟩⟩,⟨⟨Z990,(R Z4660 u106 106),Z990,Z990⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z5464 u86 86) u102 102),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u49 Z2687 49),Z6834,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3756,(R Z7510 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4200,(R Z7634 u88 88),(R u65 Z117 65)⟩,⟨Z1203,(R (R Z5021 u102 102) u103 103),Z1203,Z1203⟩,⟨(R Z2052 u8 8),(R Z5610 u106 106),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 Z2990 126),(R Z7147 u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z522,(R Z4355 u86 86),Z7725,Z522⟩,⟨Z1408,(R Z5259 u102 102),Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z5743,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3386,(R Z7371 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z783,(R Z4527 u106 106),(R Z7828 u44 44),Z783⟩,⟨(R u29 Z1564 29),(R Z5375 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z6771 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3615,(R Z7449 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z1006,(R Z4930 u106 106),Z1006,Z1006⟩,⟨(R Z1817 u103 103),(R Z5494 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z6855 u64 64),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3800,Z7528,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4227 u106 106),(R Z7654 u88 88),(R Z167 u8 8)⟩,⟨(R u29 Z1261 29),Z5196,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2160 u10 10) u44 44),Z5653,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R Z3049 u124 124),(R (R Z7300 u44 44) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z548,Z4401,(R (R Z7747 u64 64) u104 104),Z548⟩,⟨Z1424,(R Z5281 u102 102),Z1424,Z1424⟩,⟨(R u109 Z2421 109),(R (R (R Z5789 u102 102) u103 103) u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3471,(R Z7397 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z883,Z4566,(R Z7852 u64 64),Z883⟩,⟨Z1620,Z5404,Z1620,Z1620⟩,⟨(R u49 Z2591 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3652,(R (R Z7468 u44 44) u80 80),Z3652,Z3652⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4954 u86 86),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1852,(R Z5525 u106 106),Z1852,Z1852⟩,⟨(R (R Z2834 u103 103) u127 127),Z7054,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z3859,(R (R Z7545 u64 64) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z317,(R Z4280 u102 102),(R Z7678 u88 88),Z317⟩,⟨(R Z1333 u10 10),(R (R Z5215 u86 86) u106 106),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2223,(R Z5675 u102 102),Z2223,Z2223⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z7320 u88 88),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z573,Z4451,(R (R Z7775 u64 64) u104 104),Z573⟩,⟨Z1447,(R Z5321 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2492 49),(R Z5843 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3531,(R (R Z7416 u44 44) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z960,(R Z4608 u102 102),Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5438 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2646 60),Z6812,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3707,Z7490,Z3707,Z3707⟩⟩,⟨⟨(R Z1116 u6 6),Z4973,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u45 Z1880 45),(R (R Z5551 u102 102) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2859,(R Z7083 u88 88),Z2859,Z2859⟩,⟨Z4054,(R Z7569 u88 88),Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4062 u86 86),(R (R Z7577 u64 64) u88 88),(R u1 Z8 1)⟩,⟨(R Z1121 u6 6),Z4981,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1936,(R (R Z5559 u103 103) u106 106),Z1936,Z1936⟩,⟨(R Z2866 u64 64),(R Z7088 u44 44),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z324 u8 8),Z4293,(R (R Z7687 u64 64) u88 88),(R Z324 u8 8)⟩,⟨(R u74 Z1347 74),Z5223,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2238,(R Z5683 u103 103),Z2238,Z2238⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7331 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4476,(R (R Z7781 u44 44) u64 64),(R (R Z591 u10 10) u44 44)⟩,⟨Z1460,(R Z5332 u103 103),Z1460,Z1460⟩,⟨(R u113 Z2508 113),Z6021,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3542,(R (R Z7422 u64 64) u80 80),Z3542,Z3542⟩⟩,⟨⟨Z971,(R Z4629 u103 103),Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5446 u86 86) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2666,(R (R Z6821 u88 88) u104 104),Z2666,Z2666⟩,⟨Z3715,Z7499,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4100,(R (R Z7611 u64 64) u104 104),(R u1 Z90 1)⟩,⟨Z1191,(R Z5004 u103 103),Z1191,Z1191⟩,⟨Z2031,Z5593,Z2031,Z2031⟩,⟨(R u113 Z2928 113),Z7124,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),(R Z4332 u86 86),(R Z7710 u104 104),(R u78 (R u74 Z486 74) 78)⟩,⟨Z1383,Z5242,Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R Z5720 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,Z7356,Z3352,Z3352⟩⟩,⟨⟨Z729,Z4514,(R Z7806 u104 104),Z729⟩,⟨(R u93 Z1490 93),Z5358,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R Z6565 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,(R Z7438 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z995,Z4695,Z995,Z995⟩,⟨Z1787,(R Z5469 u86 86),Z1787,Z1787⟩,⟨(R u113 Z2714 113),Z6842,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3762,(R Z7515 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4209,(R Z7639 u88 88),(R u65 Z128 65)⟩,⟨Z1212,(R Z5030 u103 103),Z1212,Z1212⟩,⟨(R u45 Z2084 45),(R (R Z5618 u102 102) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7155 u44 44),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z536,Z4377,Z7735,Z536⟩,⟨Z1413,Z5264,Z1413,Z1413⟩,⟨(R u45 Z2384 45),(R Z5757 u102 102),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3432,(R Z7377 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4534,Z7833,(R (R Z799 u8 8) u14 14)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5383 u102 102) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2558 113),(R Z6780 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,(R Z7455 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z1017,Z4939,Z1017,Z1017⟩,⟨Z1824,Z5511,Z1824,Z1824⟩,⟨(R u63 Z2796 63),(R Z6861 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3823,Z7534,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z176,Z4235,(R (R Z7662 u88 88) u104 104),Z176⟩,⟨(R u93 Z1287 93),(R Z5201 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2207,Z5658,Z2207,Z2207⟩,⟨(R u60 Z3061 60),(R (R Z7306 u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z556,Z4407,(R (R Z7753 u44 44) u64 64),Z556⟩,⟨(R u60 Z1429 60),(R Z5292 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z5798 u102 102) u106 106),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3498,(R Z7402 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z905,Z4576,Z905,Z905⟩,⟨(R Z1630 u64 64),(R (R Z5422 u86 86) u102 102),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2612 113),(R Z6798 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3675,(R Z7474 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z1042,(R (R Z4959 u86 86) u106 106),Z1042,Z1042⟩,⟨Z1860,(R Z5533 u102 102),Z1860,Z1860⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7069 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z3868,(R Z7550 u44 44),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4074,Z7586,(R u1 Z18 1)⟩,⟨Z1154,Z4986,Z1154,Z1154⟩,⟨(R Z1948 u6 6),(R Z5566 u106 106),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2877,Z7092,Z2877,Z2877⟩⟩,⟨⟨(R u72 Z334 72),Z4298,Z7691,(R u72 Z334 72)⟩,⟨Z1360,(R Z5227 u103 103),Z1360,Z1360⟩,⟨Z2273,Z5693,Z2273,Z2273⟩,⟨Z3310,(R Z7339 u88 88),Z3310,Z3310⟩⟩,⟨⟨Z599,(R Z4487 u106 106),Z7792,Z599⟩,⟨(R Z1464 u124 124),Z5341,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2512 113),(R (R Z6317 u80 80) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,(R (R (R Z7426 u80 80) u88 88) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z981,(R Z4636 u103 103),Z981,Z981⟩,⟨Z1729,(R Z5450 u86 86),Z1729,Z1729⟩,⟨(R Z2676 u124 124),(R Z6827 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3722,(R Z7503 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4105,(R Z7616 u44 44),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),Z5008,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2036,(R Z5600 u103 103),Z2036,Z2036⟩,⟨Z2946,(R Z7136 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4343 u86 86) u106 106),(R Z7715 u44 44),Z512⟩,⟨Z1391,(R Z5249 u102 102),Z1391,Z1391⟩,⟨(R u45 Z2305 45),(R Z5727 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3363,(R Z7363 u44 44),Z3363,Z3363⟩⟩,⟨⟨Z750,(R Z4519 u102 102),(R Z7810 u104 104),Z750⟩,⟨(R u29 Z1502 29),(R Z5365 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2530 49),Z6693,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R Z7442 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z999,Z4923,Z999,Z999⟩,⟨Z1799,(R (R Z5476 u86 86) u102 102),Z1799,Z1799⟩,⟨Z2738,(R Z6847 u64 64),Z2738,Z2738⟩,⟨Z3767,Z7520,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,Z4214,(R (R Z7644 u88 88) u104 104),Z141⟩,⟨(R Z1222 u8 8),(R Z5038 u106 106),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2121 109),(R Z5626 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3015,Z7168,Z3015,Z3015⟩⟩,⟨⟨Z541,Z4384,(R Z7740 u64 64),Z541⟩,⟨(R u60 Z1417 60),Z5271,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5764 u103 103),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3460,Z7386,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4539,(R Z7842 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5391 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z6784 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3641,(R (R Z7460 u64 64) u80 80),Z3641,Z3641⟩⟩,⟨⟨Z1024,(R Z4943 u102 102),Z1024,Z1024⟩,⟨Z1831,Z5515,Z1831,Z1831⟩,⟨Z2803,(R (R Z6868 u44 44) u64 64),Z2803,Z2803⟩,⟨Z3828,(R Z7538 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4254 u86 86),(R (R Z7669 u44 44) u88 88),(R u72 Z186 72)⟩,⟨Z1307,(R Z5208 u86 86),Z1307,Z1307⟩,⟨(R Z2212 u44 44),(R Z5665 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7311,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z560,Z4430,Z7764,Z560⟩,⟨(R u60 Z1433 60),Z5299,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2467,(R (R Z5817 u103 103) u106 106),Z2467,Z2467⟩,⟨Z3505,(R Z7408 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z931 u86 86),(R (R Z4596 u102 102) u106 106),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z5426 u86 86),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2616 113),(R Z6805 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3684,(R Z7479 u80 80),Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1083 93),Z4966,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u104 104),Z5537,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2844,(R (R Z7074 u80 80) u104 104),Z2844,Z2844⟩,⟨Z3882,Z7554,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R Z7590 u44 44),(R u65 Z31 65)⟩,⟨Z1161,(R Z4993 u102 102),Z1161,Z1161⟩,⟨Z1983,Z5573,Z1983,Z1983⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7106 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z4318 u86 86),Z7699,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1369,Z5231,Z1369,Z1369⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5709 u103 103),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3319,(R Z7345 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z606 74),Z4492,(R (R Z7798 u44 44) u104 104),(R u74 Z606 74)⟩,⟨(R u29 Z1470 29),(R Z5345 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2516 113),(R (R Z6345 u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,(R (R Z7430 u80 80) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z986,(R Z4656 u106 106),Z986,Z986⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5457 u86 86) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2680 u124 124),(R Z6831 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3738,(R Z7507 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4194 u86 86),Z7628,(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),Z5015,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,Z5604,Z2044,Z2044⟩,⟨(R u60 Z2962 60),(R Z7144 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z518,(R Z4351 u86 86),Z7721,Z518⟩,⟨Z1396,Z5253,Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R Z5734 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,Z7368,Z3382,Z3382⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4523 u103 103),(R Z7818 u44 44),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z5369,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),Z6768,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3596,(R (R Z7446 u44 44) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z1003,Z4927,Z1003,Z1003⟩,⟨(R Z1813 u103 103),(R (R Z5483 u86 86) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2755 u62 62),Z6851,(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨Z3794,(R Z7524 u44 44),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4220 u102 102),(R Z7648 u88 88),(R Z164 u8 8)⟩,⟨Z1254,(R Z5193 u86 86),Z1254,Z1254⟩,⟨(R Z2157 u44 44),Z5638,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7297 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z545,(R Z4392 u103 103),(R Z7744 u104 104),Z545⟩,⟨Z1421,(R (R Z5278 u102 102) u106 106),Z1421,Z1421⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5774,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3465,Z7393,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4560 u103 103),Z7846,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z5398 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z6788 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3647,(R (R Z7464 u80 80) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z1031,Z4948,Z1031,Z1031⟩,⟨Z1846,Z5522,Z1846,Z1846⟩,⟨Z2810,Z6876,Z2810,Z2810⟩,⟨Z3847,(R Z7542 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z300,Z4270,(R Z7674 u88 88),Z300⟩,⟨Z1329,(R Z5212 u86 86),Z1329,Z1329⟩,⟨Z2220,(R (R Z5672 u102 102) u103 103),Z2220,Z2220⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),Z7316,(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩,⟨⟨Z565,(R Z4444 u106 106),(R Z7771 u104 104),Z565⟩,⟨Z1442,(R Z5316 u86 86),Z1442,Z1442⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R Z5824 u103 103),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,⟨Z3527,(R Z7412 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z941,(R Z4603 u102 102),Z941,Z941⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R Z5435 u86 86) u103 103),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u60 Z2639 60),Z6809,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3691,(R Z7486 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z1102,(R Z4970 u102 102),Z1102,Z1102⟩,⟨Z1871,(R Z5544 u106 106),Z1871,Z1871⟩,⟨Z2852,(R Z7080 u80 80),Z2852,Z2852⟩,⟨Z3886,Z7562,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4092 u103 103),(R Z7604 u64 64),(R u1 Z39 1)⟩,⟨Z1174,Z4997,Z1174,Z1174⟩,⟨Z1996,(R Z5589 u102 102),Z1996,Z1996⟩,⟨(R u49 Z2907 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4326 u86 86),(R (R Z7705 u44 44) u104 104),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1377,(R Z5238 u102 102),Z1377,Z1377⟩,⟨(R Z2293 u124 124),Z5713,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3333,Z7351,Z3333,Z3333⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4496,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z5353,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2521 113),Z6533,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3569,(R Z7434 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z991,Z4675,Z991,Z991⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R Z5465 u86 86) u103 103),(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨(R u49 Z2688 49),Z6835,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3758,(R (R Z7511 u64 64) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4204,(R (R Z7635 u88 88) u104 104),(R u65 Z118 65)⟩,⟨Z1205,(R (R Z5022 u102 102) u106 106),Z1205,Z1205⟩,⟨(R Z2053 u8 8),Z5611,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7148 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z524,(R Z4356 u86 86),Z7728,Z524⟩,⟨Z1409,(R Z5260 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R (R Z5753 u102 102) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3390,(R Z7372 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z784,(R Z4528 u106 106),(R (R Z7829 u44 44) u64 64),Z784⟩,⟨(R u29 Z1565 29),Z5376,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),Z6773,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3616,(R Z7451 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z1007,Z4931,Z1007,Z1007⟩,⟨Z1818,(R Z5495 u86 86),Z1818,Z1818⟩,⟨Z2787,(R (R Z6856 u44 44) u104 104),Z2787,Z2787⟩,⟨Z3803,Z7529,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4228 u106 106),(R Z7655 u88 88),(R u72 Z172 72)⟩,⟨(R u29 Z1267 29),Z5197,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z5654 u102 102),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7301 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z550,Z4402,(R Z7748 u44 44),Z550⟩,⟨Z1425,(R (R Z5285 u103 103) u106 106),Z1425,Z1425⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z5790 u102 102) u103 103),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3472,(R Z7398 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z894,Z4567,Z894,Z894⟩,⟨Z1623,Z5408,Z1623,Z1623⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3658,(R (R Z7469 u44 44) u80 80),Z3658,Z3658⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4955 u86 86),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,Z5526,Z1853,Z1853⟩,⟨(R Z2835 u127 127),Z7064,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3860,(R Z7546 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z318,(R Z4282 u103 103),(R Z7680 u88 88),Z318⟩,⟨Z1335,(R Z5216 u86 86),Z1335,Z1335⟩,⟨Z2224,(R Z5676 u102 102),Z2224,Z2224⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7323,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z582,Z4452,(R Z7776 u44 44),Z582⟩,⟨Z1450,(R Z5322 u86 86),Z1450,Z1450⟩,⟨(R u49 Z2494 49),Z5853,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3533,(R Z7417 u80 80),Z3533,Z3533⟩⟩,⟨⟨Z962,(R (R Z4623 u103 103) u106 106),Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5439 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2648 60),(R Z6817 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3708,Z7492,Z3708,Z3708⟩⟩,⟨⟨Z1117,Z4974,Z1117,Z1117⟩,⟨(R u45 Z1886 45),(R (R Z5552 u102 102) u106 106),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2861 u64 64),Z7084,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z4055,(R (R Z7570 u88 88) u104 104),Z4055,Z4055⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4065,(R Z7581 u44 44),(R u1 Z9 1)⟩,⟨Z1148,(R Z4982 u102 102),Z1148,Z1148⟩,⟨Z1945,(R Z5560 u103 103),Z1945,Z1945⟩,⟨Z2867,Z7089,Z2867,Z2867⟩⟩,⟨⟨(R Z325 u8 8),Z4294,Z7688,(R Z325 u8 8)⟩,⟨(R u74 Z1349 74),Z5224,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2239,(R Z5687 u106 106),Z2239,Z2239⟩,⟨(R u126 Z3304 126),(R Z7332 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4479 u102 102),Z7782,(R u74 Z593 74)⟩,⟨(R Z1461 u124 124),Z5335,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2509 113),(R (R Z6301 u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3543,(R (R Z7423 u80 80) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z972,(R Z4631 u103 103),Z972,Z972⟩,⟨Z1712,(R (R Z5447 u86 86) u106 106),Z1712,Z1712⟩,⟨Z2667,(R (R Z6822 u44 44) u88 88),Z2667,Z2667⟩,⟨Z3716,(R Z7500 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R Z7612 u44 44),(R u1 Z91 1)⟩,⟨Z1192,(R Z5005 u106 106),Z1192,Z1192⟩,⟨Z2032,Z5594,Z2032,Z2032⟩,⟨(R u113 Z2933 113),(R Z7127 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 (R u74 Z491 74) 78),(R (R Z4338 u86 86) u103 103),(R (R Z7711 u64 64) u104 104),(R u78 (R u74 Z491 74) 78)⟩,⟨Z1384,Z5243,Z1384,Z1384⟩,⟨(R u45 Z2301 45),(R Z5721 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,Z7357,Z3353,Z3353⟩⟩,⟨⟨Z746,Z4515,(R (R Z7807 u64 64) u104 104),Z746⟩,⟨(R u93 Z1493 93),Z5359,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R Z6573 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3578,(R Z7439 u80 80),Z3578,Z3578⟩⟩,⟨⟨Z996,Z4696,Z996,Z996⟩,⟨Z1788,(R (R (R Z5473 u86 86) u102 102) u103 103),Z1788,Z1788⟩,⟨(R u113 Z2719 113),Z6843,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3763,Z7516,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4210,(R Z7641 u88 88),(R u65 Z129 65)⟩,⟨Z1214,(R Z5031 u103 103),Z1214,Z1214⟩,⟨(R u45 Z2089 45),(R Z5619 u102 102),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7156 u44 44),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z537,Z4378,Z7736,Z537⟩,⟨Z1414,(R Z5268 u102 102),Z1414,Z1414⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5761 u103 103) u106 106),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3433,(R Z7379 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R Z802 u8 8),Z4535,Z7835,(R Z802 u8 8)⟩,⟨(R u93 Z1580 93),(R Z5385 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R (R Z6781 u80 80) u88 88),Z2575,Z2575⟩,⟨Z3633,(R Z7456 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z1018,Z4940,Z1018,Z1018⟩,⟨Z1825,(R Z5512 u102 102),Z1825,Z1825⟩,⟨Z2797,(R (R Z6862 u64 64) u104 104),Z2797,Z2797⟩,⟨Z3825,Z7535,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z177,Z4236,(R (R Z7663 u88 88) u104 104),Z177⟩,⟨(R u93 Z1292 93),Z5202,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z5659,Z2209,Z2209⟩,⟨(R u60 Z3067 60),Z7307,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z557,Z4424,Z7754,Z557⟩,⟨Z1430,(R Z5293 u106 106),Z1430,Z1430⟩,⟨(R Z2459 u64 64),(R Z5802 u102 102),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3500,(R (R Z7403 u80 80) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z906,(R (R Z4591 u102 102) u103 103),Z906,Z906⟩,⟨(R Z1631 u64 64),(R (R Z5423 u86 86) u103 103),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2613 113),(R Z6799 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3677,(R Z7475 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4960 u86 86),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,(R Z5534 u103 103),Z1864,Z1864⟩,⟨Z2840,(R (R Z7070 u80 80) u88 88),Z2840,Z2840⟩,⟨Z3875,(R (R Z7551 u44 44) u64 64),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R Z7587 u64 64),(R u65 Z25 65)⟩,⟨Z1155,Z4987,Z1155,Z1155⟩,⟨(R Z1949 u6 6),(R Z5567 u106 106),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R Z2887 u104 104),Z7093,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z343,Z4300,(R Z7696 u64 64),Z343⟩,⟨Z1362,(R Z5228 u106 106),Z1362,Z1362⟩,⟨Z2275,Z5694,Z2275,Z2275⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7341 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z600,Z4489,(R Z7793 u64 64),Z600⟩,⟨(R Z1465 u124 124),Z5342,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2513 113),(R (R Z6321 u44 44) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3550,(R (R (R Z7427 u44 44) u80 80) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z983,(R Z4651 u106 106),Z983,Z983⟩,⟨Z1730,(R Z5454 u86 86),Z1730,Z1730⟩,⟨Z2677,(R (R Z6828 u64 64) u88 88),Z2677,Z2677⟩,⟨Z3733,(R (R Z7504 u88 88) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4107,(R (R Z7617 u44 44) u64 64),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R Z5012 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2038,(R Z5601 u106 106),Z2038,Z2038⟩,⟨(R u60 Z2949 60),(R Z7138 u44 44),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z513,(R Z4346 u86 86),(R Z7716 u44 44),Z513⟩,⟨Z1393,(R Z5250 u103 103),Z1393,Z1393⟩,⟨(R u45 Z2306 45),(R Z5728 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3366,Z7364,Z3366,Z3366⟩⟩,⟨⟨Z767,(R Z4520 u102 102),(R (R Z7811 u64 64) u104 104),Z767⟩,⟨(R u29 Z1505 29),(R Z5366 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),(R Z6764 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3593,(R (R Z7443 u64 64) u80 80),Z3593,Z3593⟩⟩,⟨⟨Z1000,Z4924,Z1000,Z1000⟩,⟨Z1800,(R (R Z5477 u86 86) u102 102),Z1800,Z1800⟩,⟨Z2744,(R Z6848 u104 104),Z2744,Z2744⟩,⟨Z3773,(R Z7521 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z149,Z4215,(R (R Z7645 u44 44) u88 88),Z149⟩,⟨(R Z1224 u8 8),Z5042,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2122 109),(R Z5627 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z3018 63),(R Z7169 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z542,(R Z4386 u102 102),(R (R Z7741 u44 44) u104 104),Z542⟩,⟨Z1418,Z5272,Z1418,Z1418⟩,⟨(R u45 Z2395 45),(R Z5768 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,(R Z7387 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4540,Z7843,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5392 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),(R (R Z6785 u80 80) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3642,(R (R (R Z7461 u44 44) u80 80) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z1025,(R Z4944 u103 103),Z1025,Z1025⟩,⟨Z1834,Z5516,Z1834,Z1834⟩,⟨(R u63 Z2804 63),Z6869,(R u63 Z2804 63),(R u63 Z2804 63)⟩,⟨Z3829,(R (R Z7539 u44 44) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4258,(R (R Z7671 u44 44) u88 88),(R Z191 u66 66)⟩,⟨Z1309,(R Z5209 u86 86),Z1309,Z1309⟩,⟨(R Z2214 u44 44),Z5666,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7312 u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z561,Z4432,(R Z7765 u64 64),Z561⟩,⟨Z1434,Z5303,Z1434,Z1434⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z5818 u103 103) u106 106),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3506,(R Z7409 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4599 u102 102),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5432 u86 86),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2617 113),(R Z6806 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3688,(R Z7481 u80 80),Z3688,Z3688⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z4967,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1868,Z5538,Z1868,Z1868⟩,⟨Z2846,(R (R Z7075 u44 44) u80 80),Z2846,Z2846⟩,⟨Z3883,Z7555,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4087 u102 102),(R Z7597 u104 104),(R u65 Z32 65)⟩,⟨Z1167,(R Z4994 u103 103),Z1167,Z1167⟩,⟨Z1984,Z5577,Z1984,Z1984⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7110 u88 88) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R Z4320 u86 86),Z7701,Z406⟩,⟨Z1370,Z5235,Z1370,Z1370⟩,⟨(R Z2290 u106 106),(R Z5710 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3320,(R Z7346 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z607 74),Z4493,(R (R Z7799 u44 44) u104 104),(R u74 Z607 74)⟩,⟨(R u29 Z1471 29),Z5346,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2517 113),(R Z6369 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R (R Z7431 u80 80) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z988,(R Z4657 u106 106),Z988,Z988⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),(R Z5458 u86 86),(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨Z2681,(R Z6832 u44 44),Z2681,Z2681⟩,⟨Z3739,(R Z7508 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4195 u86 86),(R Z7629 u64 64),(R u65 Z115 65)⟩,⟨Z1200,Z5016,Z1200,Z1200⟩,⟨Z2047,(R Z5608 u102 102),Z2047,Z2047⟩,⟨(R Z2971 u62 62),(R (R Z7145 u44 44) u104 104),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z519,(R Z4352 u86 86),(R Z7722 u64 64),Z519⟩,⟨Z1406,Z5254,Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z5738,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3384,(R Z7369 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4524 u103 103),(R Z7819 u44 44),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R Z5373 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),Z6769,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,(R Z7447 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z1004,(R Z4928 u102 102),Z1004,Z1004⟩,⟨(R Z1814 u103 103),(R (R Z5489 u86 86) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u126 Z2762 126),Z6852,(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3795,Z7525,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z165,(R Z4223 u103 103),(R (R Z7652 u88 88) u104 104),Z165⟩,⟨(R u29 Z1255 29),Z5194,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2158 u10 10) u44 44),Z5639,(R (R Z2158 u10 10) u44 44),(R (R Z2158 u10 10) u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7298 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z546,Z4399,(R Z7745 u104 104),Z546⟩,⟨(R u60 Z1422 60),(R Z5279 u102 102),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2409 109),Z5775,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3467,(R Z7394 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4563 u106 106),(R Z7848 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,(R Z5399 u106 106),Z1611,Z1611⟩,⟨(R u49 Z2589 49),(R Z6789 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3649,(R (R Z7466 u80 80) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z1035,(R Z4952 u86 86),Z1035,Z1035⟩,⟨Z1847,(R Z5523 u102 102),Z1847,Z1847⟩,⟨Z2817,Z6879,Z2817,Z2817⟩,⟨Z3854,(R Z7543 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z314,Z4272,(R Z7676 u88 88),Z314⟩,⟨(R Z1330 u10 10),(R (R Z5213 u86 86) u102 102),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2221,(R (R Z5673 u102 102) u106 106),Z2221,Z2221⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z7318,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z570,Z4447,(R Z7772 u104 104),Z570⟩,⟨Z1444,(R Z5317 u86 86),Z1444,Z1444⟩,⟨(R u49 Z2490 49),(R Z5828 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,(R Z7413 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z957,(R Z4604 u102 102),Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5436 u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2643 60),(R Z6810 u104 104),(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3699,(R (R Z7488 u64 64) u80 80),Z3699,Z3699⟩⟩,⟨⟨Z1106,(R Z4971 u103 103),Z1106,Z1106⟩,⟨(R u45 Z1873 45),Z5546,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2853,(R (R Z7081 u64 64) u80 80),Z2853,Z2853⟩,⟨(R Z3946 u106 106),(R Z7563 u64 64),(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4095 u106 106),(R (R Z7605 u44 44) u104 104),(R u1 Z45 1)⟩,⟨Z1186,Z4998,Z1186,Z1186⟩,⟨Z1998,(R Z5590 u103 103),Z1998,Z1998⟩,⟨(R u49 Z2908 49),Z7119,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4328 u86 86),(R Z7706 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1380,(R Z5239 u103 103),Z1380,Z1380⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5717 u102 102) u103 103),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3335,(R Z7352 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4497,(R Z7803 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5354 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2522,(R Z6537 u104 104),Z2522,Z2522⟩,⟨Z3570,(R Z7435 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z992,Z4676,Z992,Z992⟩,⟨Z1765,(R (R Z5466 u86 86) u106 106),Z1765,Z1765⟩,⟨(R Z2705 u61 61),Z6839,(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3759,Z7512,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,(R (R Z7636 u44 44) u88 88),(R u65 Z125 65)⟩,⟨Z1206,(R Z5023 u102 102),Z1206,Z1206⟩,⟨(R Z2055 u8 8),Z5612,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2999,(R (R Z7151 u64 64) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z528,Z4370,(R Z7732 u64 64),Z528⟩,⟨Z1410,(R Z5261 u106 106),Z1410,Z1410⟩,⟨(R u45 Z2334 45),(R (R Z5754 u102 102) u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3424,(R Z7373 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z787,Z4530,(R Z7830 u44 44),Z787⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5377,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2555 113),Z6775,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3617,(R (R Z7452 u64 64) u80 80),Z3617,Z3617⟩⟩,⟨⟨Z1008,Z4932,Z1008,Z1008⟩,⟨Z1819,(R Z5499 u86 86),Z1819,Z1819⟩,⟨(R u63 Z2789 63),(R Z6857 u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩,⟨Z3811,(R Z7531 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4231,(R (R Z7659 u64 64) u88 88),(R u72 Z173 72)⟩,⟨Z1278,Z5198,Z1278,Z1278⟩,⟨Z2189,(R Z5655 u103 103),Z2189,Z2189⟩,⟨(R Z3051 u127 127),(R Z7302 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z551,Z4403,(R Z7749 u44 44),Z551⟩,⟨(R u60 Z1426 60),(R Z5286 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2435,(R (R Z5791 u102 102) u103 103),Z2435,Z2435⟩,⟨Z3488,(R (R Z7399 u80 80) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z896,Z4568,Z896,Z896⟩,⟨Z1627,(R Z5418 u86 86),Z1627,Z1627⟩,⟨(R u113 Z2603 113),(R Z6794 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3671,(R (R Z7470 u44 44) u80 80),Z3671,Z3671⟩⟩,⟨⟨Z1039,(R Z4956 u86 86),Z1039,Z1039⟩,⟨Z1854,Z5527,Z1854,Z1854⟩,⟨(R Z2836 u103 103),Z7066,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3861,(R Z7547 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z320,(R Z4284 u103 103),(R (R Z7681 u64 64) u88 88),Z320⟩,⟨(R u74 Z1336 74),(R Z5217 u86 86),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2225,(R (R Z5680 u103 103) u106 106),Z2225,Z2225⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7324 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4453,(R Z7777 u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1451,Z5327,Z1451,Z1451⟩,⟨(R u49 Z2505 49),Z5989,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,(R Z7418 u80 80),Z3536,Z3536⟩⟩,⟨⟨Z967,(R (R Z4624 u103 103) u106 106),Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5443 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2651,(R Z6818 u88 88),Z2651,Z2651⟩,⟨Z3710,(R Z7493 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R Z1118 u6 6),Z4975,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R Z5553 u102 102),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R Z2862 u64 64),Z7085,(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z4056,(R (R Z7571 u44 44) u88 88),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4066,Z7582,(R u1 Z12 1)⟩,⟨Z1149,(R Z4983 u103 103),Z1149,Z1149⟩,⟨(R Z1946 u6 6),(R Z5561 u103 103),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2868,Z7090,Z2868,Z2868⟩⟩,⟨⟨(R u72 Z331 72),Z4295,(R Z7689 u104 104),(R u72 Z331 72)⟩,⟨(R u74 Z1353 74),Z5225,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2240,(R Z5688 u106 106),Z2240,Z2240⟩,⟨(R u126 Z3305 126),(R Z7334 u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u74 Z594 74),(R Z4483 u103 103),(R Z7786 u64 64),(R u74 Z594 74)⟩,⟨(R Z1462 u124 124),Z5336,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2510 113),(R Z6309 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R (R Z7424 u80 80) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z979,(R Z4632 u103 103),Z979,Z979⟩,⟨Z1723,(R Z5448 u86 86),Z1723,Z1723⟩,⟨Z2673,(R Z6823 u88 88),Z2673,Z2673⟩,⟨Z3718,(R Z7501 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4103,(R Z7614 u44 44),(R u1 Z92 1)⟩,⟨Z1193,Z5006,Z1193,Z1193⟩,⟨Z2033,Z5598,Z2033,Z2033⟩,⟨(R u113 Z2934 113),(R Z7130 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R u74 Z497 74) 78),(R (R Z4339 u86 86) u103 103),(R Z7712 u44 44),(R u78 (R u74 Z497 74) 78)⟩,⟨Z1385,Z5247,Z1385,Z1385⟩,⟨(R u45 Z2302 45),(R (R Z5725 u103 103) u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3357,(R Z7361 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z747,Z4516,(R Z7808 u104 104),Z747⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z5363,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R u49 Z2528 49),(R Z6613 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3586,(R Z7440 u80 80),Z3586,Z3586⟩⟩,⟨⟨Z997,Z4921,Z997,Z997⟩,⟨Z1789,(R (R (R Z5474 u86 86) u102 102) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2720 113),Z6844,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3764,Z7517,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4211,(R (R Z7642 u64 64) u88 88),(R u65 Z130 65)⟩,⟨Z1216,(R Z5032 u103 103),Z1216,Z1216⟩,⟨(R u45 Z2090 45),(R Z5620 u102 102),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z3007 60),(R Z7162 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z538,Z4379,Z7737,Z538⟩,⟨Z1415,(R Z5269 u103 103),Z1415,Z1415⟩,⟨(R u45 Z2386 45),(R Z5762 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,(R Z7381 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4536,(R Z7836 u64 64),(R (R Z803 u8 8) u14 14)⟩,⟨(R u93 Z1581 93),(R Z5386 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R Z6782 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3635,(R Z7457 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z1019,Z4941,Z1019,Z1019⟩,⟨Z1828,(R Z5513 u103 103),Z1828,Z1828⟩,⟨(R u63 Z2801 63),(R Z6863 u44 44),(R u63 Z2801 63),(R u63 Z2801 63)⟩,⟨Z3826,Z7536,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4238,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u72 Z184 72)⟩,⟨(R u93 Z1293 93),Z5203,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2210 u44 44),(R Z5663 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7308 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z558,Z4426,Z7757,Z558⟩,⟨(R u60 Z1431 60),(R Z5294 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z5803 u102 102),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3501,(R (R Z7404 u44 44) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z907,(R (R Z4592 u102 102) u103 103),Z907,Z907⟩,⟨(R Z1632 u64 64),(R (R Z5424 u86 86) u106 106),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2614 113),Z6800,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3680,(R Z7477 u80 80),Z3680,Z3680⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4961 u86 86),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1865 u104 104),(R Z5535 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2841,(R Z7072 u80 80),Z2841,Z2841⟩,⟨Z3880,Z7552,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,Z7588,(R u65 Z26 65)⟩,⟨Z1158,Z4991,Z1158,Z1158⟩,⟨(R Z1950 u6 6),(R Z5568 u106 106),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7100 u44 44),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4313 u86 86),(R Z7697 u104 104),(R (R Z352 u69 69) u103 103)⟩,⟨Z1363,Z5229,Z1363,Z1363⟩,⟨Z2277,Z5698,Z2277,Z2277⟩,⟨Z3317,(R (R Z7342 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z601,Z4490,(R Z7796 u64 64),Z601⟩,⟨(R u29 Z1468 29),(R Z5343 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2514 113),(R Z6333 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3555,(R (R Z7428 u80 80) u88 88),Z3555,Z3555⟩⟩,⟨⟨Z984,(R Z4652 u106 106),Z984,Z984⟩,⟨Z1735,(R (R Z5455 u86 86) u102 102),Z1735,Z1735⟩,⟨(R Z2678 u124 124),Z6829,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3735,(R (R Z7505 u44 44) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4108,(R Z7622 u64 64),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),(R Z5013 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,Z5602,Z2041,Z2041⟩,⟨(R u60 Z2950 60),Z7140,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z516,(R Z4347 u86 86),(R (R Z7717 u44 44) u64 64),Z516⟩,⟨Z1394,(R Z5251 u106 106),Z1394,Z1394⟩,⟨(R u45 Z2308 45),(R Z5732 u106 106),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3368,Z7365,Z3368,Z3368⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4521 u103 103),(R Z7813 u104 104),(R (R Z771 u77 77) u80 80)⟩,⟨Z1553,Z5367,Z1553,Z1553⟩,⟨(R u49 Z2532 49),Z6766,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3594,(R Z7444 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z1001,Z4925,Z1001,Z1001⟩,⟨Z1801,(R (R (R Z5481 u86 86) u103 103) u106 106),Z1801,Z1801⟩,⟨Z2750,(R Z6849 u44 44),Z2750,Z2750⟩,⟨Z3774,Z7522,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4216,(R Z7646 u88 88),(R Z162 u8 8)⟩,⟨(R Z1226 u8 8),Z5043,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2133 u106 106),(R Z5628 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3041,(R Z7172 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z543,(R Z4390 u103 103),(R Z7742 u104 104),Z543⟩,⟨Z1419,Z5273,Z1419,Z1419⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z5769 u106 106),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3463,Z7390,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4555 u102 102),Z7844,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5393 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),(R (R Z6786 u44 44) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3644,(R (R Z7462 u80 80) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z1029,Z4946,Z1029,Z1029⟩,⟨Z1837,Z5517,Z1837,Z1837⟩,⟨(R u63 Z2805 63),Z6872,(R u63 Z2805 63),(R u63 Z2805 63)⟩,⟨Z3830,(R Z7540 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4264,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u1 Z206 1)⟩,⟨Z1322,(R Z5210 u86 86),Z1322,Z1322⟩,⟨Z2215,Z5667,Z2215,Z2215⟩,⟨(R u126 Z3195 126),(R Z7313 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z562,(R Z4440 u103 103),(R (R Z7769 u44 44) u104 104),Z562⟩,⟨Z1440,(R Z5313 u86 86),Z1440,Z1440⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z5819 u103 103) u106 106),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3508,(R (R Z7410 u64 64) u80 80),Z3508,Z3508⟩⟩,⟨⟨(R (R Z934 u66 66) u86 86),(R Z4600 u102 102),(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5433 u86 86),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2628,Z6807,Z2628,Z2628⟩,⟨Z3689,(R Z7484 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z1096,Z4968,Z1096,Z1096⟩,⟨(R Z1869 u104 104),(R Z5542 u102 102),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2847,(R Z7077 u80 80),Z2847,Z2847⟩,⟨Z3884,(R Z7556 u64 64),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4088 u102 102),(R Z7598 u44 44),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1170,(R Z4995 u106 106),Z1170,Z1170⟩,⟨Z1987,Z5587,Z1987,Z1987⟩,⟨Z2893,(R (R Z7111 u44 44) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z420 1),(R Z4321 u86 86),Z7703,(R u1 Z420 1)⟩,⟨Z1374,Z5236,Z1374,Z1374⟩,⟨(R (R Z2291 u106 106) u124 124),Z5711,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3325,Z7348,Z3325,Z3325⟩⟩,⟨⟨Z611,Z4494,(R (R Z7800 u44 44) u104 104),Z611⟩,⟨(R u29 Z1473 29),Z5347,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2518 113),Z6393,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,(R (R Z7432 u80 80) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z989,(R Z4659 u106 106),Z989,Z989⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z5459 u86 86),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u49 Z2682 49),Z6833,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3741,(R Z7509 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4198,(R Z7633 u88 88),(R u65 Z116 65)⟩,⟨Z1202,Z5017,Z1202,Z1202⟩,⟨Z2051,(R Z5609 u103 103),Z2051,Z2051⟩,⟨(R u126 Z2979 126),(R Z7146 u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z521,(R Z4354 u86 86),Z7723,Z521⟩,⟨Z1407,Z5258,Z1407,Z1407⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z5739,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,⟨Z3385,(R (R Z7370 u44 44) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z776 u77 77),(R Z4526 u106 106),(R Z7825 u44 44),(R Z776 u77 77)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5374 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2552 113),Z6770,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3614,(R Z7448 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z1005,(R Z4929 u103 103),Z1005,Z1005⟩,⟨Z1815,(R (R Z5490 u86 86) u106 106),Z1815,Z1815⟩,⟨(R u126 Z2771 126),Z6854,(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3799,Z7527,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4224 u103 103),(R (R Z7653 u44 44) u88 88),(R Z166 u8 8)⟩,⟨(R u29 Z1260 29),Z5195,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2159 u10 10) u44 44),Z5643,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7299 u80 80) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z547,Z4400,(R Z7746 u104 104),Z547⟩,⟨(R u60 Z1423 60),(R Z5280 u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2412 109),Z5779,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3469,(R Z7396 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4564 u106 106),(R Z7851 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z5403,Z1614,Z1614⟩,⟨(R u49 Z2590 49),(R Z6791 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3651,(R (R (R Z7467 u64 64) u80 80) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4953 u86 86),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,(R Z5524 u103 103),Z1848,Z1848⟩,⟨Z2820,(R Z6880 u64 64),Z2820,Z2820⟩,⟨Z3858,(R Z7544 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z315,(R Z4278 u102 102),(R (R Z7677 u64 64) u88 88),Z315⟩,⟨(R Z1332 u10 10),(R (R Z5214 u86 86) u103 103),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨Z2222,(R Z5674 u102 102),Z2222,Z2222⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z7319 u64 64),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z571,Z4448,(R Z7774 u104 104),Z571⟩,⟨Z1445,(R (R Z5320 u86 86) u106 106),Z1445,Z1445⟩,⟨(R u49 Z2491 49),(R Z5839 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3530,(R (R Z7415 u80 80) u104 104),Z3530,Z3530⟩⟩,⟨⟨Z959,(R Z4607 u102 102),Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5437 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2645 60),(R Z6811 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3704,(R Z7489 u88 88),Z3704,Z3704⟩⟩,⟨⟨Z1108,(R Z4972 u106 106),Z1108,Z1108⟩,⟨(R u45 Z1879 45),Z5547,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2856,Z7082,Z2856,Z2856⟩,⟨Z4053,(R Z7567 u88 88),Z4053,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4096 u106 106),(R Z7606 u104 104),Z88⟩,⟨Z1187,Z5002,Z1187,Z1187⟩,⟨Z2001,(R Z5591 u106 106),Z2001,Z2001⟩,⟨(R u113 Z2921 113),(R Z7120 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4330 u86 86),(R Z7707 u104 104),(R u65 Z446 65)⟩,⟨Z1381,(R Z5240 u106 106),Z1381,Z1381⟩,⟨(R u45 Z2297 45),(R (R Z5718 u102 102) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z7353,Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4498,(R Z7804 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5355 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2523 49),(R Z6541 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R (R Z7436 u80 80) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z993,Z4677,Z993,Z993⟩,⟨Z1770,(R Z5467 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2708 113),(R Z6840 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3760,Z7513,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4207,(R Z7637 u88 88),(R u65 Z126 65)⟩,⟨Z1208,(R Z5024 u102 102),Z1208,Z1208⟩,⟨(R Z2056 u8 8),Z5613,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7152 u44 44),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z531,Z4372,(R Z7733 u104 104),Z531⟩,⟨Z1411,Z5262,Z1411,Z1411⟩,⟨Z2382,(R Z5755 u102 102),Z2382,Z2382⟩,⟨Z3425,(R Z7375 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z796,Z4531,(R (R Z7831 u44 44) u64 64),Z796⟩,⟨(R u29 Z1567 29),Z5378,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R Z6778 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3618,(R (R Z7453 u80 80) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z1009,Z4933,Z1009,Z1009⟩,⟨Z1821,Z5509,Z1821,Z1821⟩,⟨(R u63 Z2792 63),(R Z6858 u104 104),(R u63 Z2792 63),(R u63 Z2792 63)⟩,⟨Z3813,(R Z7532 u44 44),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4232,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u72 Z174 72)⟩,⟨(R u93 Z1281 93),(R Z5199 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2203,(R Z5656 u106 106),Z2203,Z2203⟩,⟨(R u60 Z3054 60),(R Z7303 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z554,Z4404,(R Z7750 u44 44),Z554⟩,⟨Z1427,(R Z5287 u103 103),Z1427,Z1427⟩,⟨Z2450,(R (R Z5792 u102 102) u103 103),Z2450,Z2450⟩,⟨Z3489,(R Z7400 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z900,Z4570,Z900,Z900⟩,⟨(R Z1628 u64 64),(R Z5419 u86 86),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2604 113),Z6795,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3672,(R (R Z7472 u44 44) u80 80),Z3672,Z3672⟩⟩,⟨⟨(R Z1040 u88 88),(R (R Z4957 u86 86) u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1858,Z5528,Z1858,Z1858⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7067 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z3864,(R Z7548 u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4287 u106 106),(R Z7683 u88 88),(R Z321 u8 8)⟩,⟨Z1337,(R Z5218 u86 86),Z1337,Z1337⟩,⟨Z2236,(R Z5681 u103 103),Z2236,Z2236⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7328,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4470,(R Z7778 u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1453,Z5329,Z1453,Z1453⟩,⟨(R u113 Z2506 113),Z5993,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3538,(R Z7419 u80 80),Z3538,Z3538⟩⟩,⟨⟨Z968,(R Z4627 u103 103),Z968,Z968⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5444 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2660,(R Z6819 u88 88),Z2660,Z2660⟩,⟨Z3712,(R Z7494 u44 44),Z3712,Z3712⟩⟩,⟨⟨(R Z1119 u6 6),Z4979,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1925,(R Z5554 u102 102),Z1925,Z1925⟩,⟨(R Z2864 u64 64),Z7086,(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨Z4058,(R Z7572 u88 88),Z4058,Z4058⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38143 ok38143)
