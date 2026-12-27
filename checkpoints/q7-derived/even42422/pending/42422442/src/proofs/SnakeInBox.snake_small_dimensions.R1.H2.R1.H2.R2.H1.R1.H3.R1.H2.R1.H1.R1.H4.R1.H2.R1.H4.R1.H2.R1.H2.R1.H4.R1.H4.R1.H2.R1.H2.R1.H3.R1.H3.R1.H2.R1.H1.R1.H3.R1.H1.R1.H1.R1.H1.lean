import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27358 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 3288719405) (lf 14227767312) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412361) (lf 1135007169977909302) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 101166076067876) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863553039) (lf 7516741648) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 136347495825436) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 13690847308) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706483601589) (lf 134154915053656) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 253979) (lf 105557948653632) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 9298023798844391161900) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 16845553686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238745) (lf 6789149499130388987926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7046897713) (lf 774706000279355408) (lf 7046897713) (lf 7046897713)) (node (lf 47834058006599) (lf 136351119769646) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 8560262135479863541828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703057) (lf 1008900880973791260) (lf 7583703057) (lf 7583703057)) (node (lf 101553901283135817486237712) (lf 9150503900445091135552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407344877742) (lf 127554489745446) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1225023080250851340) (lf 7516741660) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076626847213796245654) (lf 98966650126366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1117009263874179150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298276040562678857908) (lf 6789140486433576091660) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579351) (lf 136347495497795) (lf 14966579351) (lf 14966579351)) (node (lf 16980123837) (lf 11543363628) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 16846094424) (lf 16980353237) (lf 16980353237)) (node (lf 8389501021) (lf 7231952429390097743908) (lf 8389501021) (lf 8389501021))) (node (node (lf 90671650296583557193433100) (lf 1116987273641295888) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852101) (lf 98963563282484) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 107761535320076) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 9076897081329353392216) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 12214255644) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 9298167925027583557696) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 108863999754296) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283269) (lf 10940039198) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705081) (lf 116558836432926) (lf 8120705081) (lf 8120705081)) (node (lf 8120901717) (lf 9150593983432754987092) (lf 8120901717) (lf 8120901717)) (node (lf 1117028513516142774) (lf 8707836057283482812428) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 3557138469) (lf 138546787237955) (lf 3557138469) (lf 3557138469)) (node (lf 1581121) (lf 7896026214343152943150) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 936833944174329870) (lf 15101305049) (lf 15101305049)) (node (lf 8121098305) (lf 8781532981377116962864) (lf 8121098305) (lf 8121098305))) (node (node (lf 130304007577741) (lf 1135006070465789968) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 963869283820683316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 127552879132686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506497))) (node (node (node (lf 24740957921293) (lf 3244417) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859493557) (lf 1135019264605519900) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007206597) (lf 116555749425224) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 114362497499206) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 819754099167117364) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 680011) (lf 1117015860944175200) (lf 680011) (lf 680011)) (node (lf 8121131113) (lf 6789149498030877360148) (lf 8121131113) (lf 8121131113))) (node (node (lf 127005875364007) (lf 1135043453861691459) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 1135002771931119662) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1130500274499485732) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 9076689898154307928120) (lf 3375377) (lf 3375377))) (node (node (lf 97318524510375) (lf 5235081232) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 963870381587365942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 135249863294996) (lf 16040960235) (lf 16040960235)) (lf 3539273)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 3288719377) (lf 15033171984) (lf 3288719377) (lf 3288719377)) (node (lf 53331750412305) (lf 138550679928886) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307497500845) (lf 118758262374436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 1597456) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091751) (lf 16912449564) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 116561923440716) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641205973) (lf 134155988795496) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478020865789331144716) (lf 12886237248) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 963864884029227052) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 16845684774) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933528) (lf 7305739397988488773654) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3154485291) (lf 86866653331472) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 9150404814656219037748) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 1130534362313244752) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 8560226107782356140102) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 2483200005) (lf 2483200005)) (node (lf 11879694508) (lf 1008901980485435420) (lf 11879694508) (lf 11879694508)) (node (lf 1712332) (lf 105560633098304) (lf 1712332) (lf 1712332)) (node (lf 62129856946281) (lf 135251071254566) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 138551552344092) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 9150404802561591132190) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 1117015860944044110) (lf 1777753) (lf 1777753)) (node (lf 13798705064518622167094) (lf 6789194529629104635916) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1573022) (lf 112155421147203) (lf 1573022) (lf 1573022)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 16846258284) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054703836) (lf 9002839860469435924516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 90673421238057828838834188) (lf 95662746484752) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101460473106039095364) (lf 8265060178308352278580) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7986798631) (lf 127552744914956) (lf 7986798631) (lf 7986798631)) (lf 3506485))) (node (node (node (lf 13355835527) (lf 3228023) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 954868679756480540) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 12885819456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161873) (lf 129754720993336) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087049461892) (lf 107213927022636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184567) (lf 1116979577060458526) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509781) (lf 1135023662652325972) (lf 123709622509781) (lf 123709622509781)) (node (lf 1112522164304265398) (lf 6493929531958414721038) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229502117) (lf 1135023667417153620) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 864786793483468846) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 698140415546802196) (lf 843877) (lf 843877)) (node (lf 1729450434685042752) (lf 8781587024572645507120) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 8707655931444491223180) (lf 100060793061392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 123157382692916) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121098345) (lf 90169885884436) (lf 8121098345) (lf 8121098345)) (lf 3227973))) (node (node (node (lf 81000834017446539126980612) (lf 100066497314832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996881045) (lf 963886874261880860) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 14362001480) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528305913909) (lf 130855172161606) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963870385950048390) (lf 954862087988478004) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 810742498443296812) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 138553498501216) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 7231952420594004721684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1035923583015338118) (lf 16912769148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 954858786031042606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1130537657895387172) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 8707836081472738623544) (lf 3490065) (lf 3490065))) (node (node (lf 97318524477583) (lf 112157702848528) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1008906378532208694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 101165136543766) (lf 16040943787) (lf 16040943787)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 4362477613) (lf 16643981328) (lf 4362477613) (lf 4362477613)) (node (lf 44535388905489) (lf 963875879145504832) (lf 44535388905489) (lf 44535388905489)) (node (lf 1067481769849749676) (lf 134151425392676) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95668115988618) (lf 105557613084700) (lf 95668115988618) (lf 95668115988618)) (node (lf 100617327796375) (lf 94568603549726) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 117661435084876) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 135255768875116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663780156267462668) (lf 10939383880) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 11543314476) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 16845832248) (lf 6241820701) (lf 6241820701)) (node (lf 1121531562716496056) (lf 8781478923887937257494) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11745452171) (lf 783720896249823248) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 7822284277342989189172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 1130537662458789992) (lf 15906676901) (lf 15906676901)) (node (lf 3424553) (lf 8781623065464292442182) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3260783) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 918833285130780700) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 954868681635692608) (lf 5839167571) (lf 5839167571)) (node (lf 7584211049) (lf 114361021104176) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013723795) (lf 774708756708950046) (lf 12013723795) (lf 12013723795)) (node (lf 466999) (lf 963857187447832606) (lf 466999) (lf 466999)) (node (lf 5973401685) (lf 138546787516494) (lf 5973401685) (lf 5973401685)) (node (lf 136905775538391) (lf 8560117989505461846028) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1835200) (lf 112163273179212) (lf 1835200) (lf 1835200)) (node (lf 4228309023) (lf 123156845821996) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 16846323828) (lf 15101321431) (lf 15101321431)) (node (lf 9335178535360133824700) (lf 8707836070477622345764) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 130304007577771) (lf 1116988373152940048) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 1008905279020580916) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 82472901722126) (lf 15638257863) (lf 15638257863)) (lf 3391803))) (node (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 116553870278684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 112155421147208) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111225344864161882050265136) (lf 108864805060676) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3691241495) (lf 954857689941966892) (lf 3691241495) (lf 3691241495)) (node (lf 1116998273120780468) (lf 136350046027806) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570708) (lf 138552693194836) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528440393817) (lf 8781695092272004923406) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1026919682631049378) (lf 15033720928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 869299194305118384) (lf 95665028399150) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942183) (lf 828743703551475732) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 8707908134668730171440) (lf 3318163) (lf 3318163))) (node (node (lf 1433647) (lf 12214255632) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 136351522422836) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080093924) (lf 107762072190996) (lf 136355080093924) (lf 136355080093924)) (lf 3211591))) (node (node (node (lf 112159649513604) (lf 13086818320) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002857885867424759956) (lf 1135023662652096540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 136347495825480) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 112434676557187077582258228) (lf 127557308317776) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5973155863) (lf 12080144436) (lf 5973155863) (lf 5973155863)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 138555109113976) (lf 1827019) (lf 1827019)) (node (lf 8120901689) (lf 8560117993903508357140) (lf 8120901689) (lf 8120901689))) (node (node (lf 3825524773) (lf 98959536390160) (lf 3825524773) (lf 3825524773)) (node (lf 117111747289221) (lf 1008901981559586862) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1130504672680280102) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 9076843020541638803512) (lf 3424537) (lf 3424537))) (node (node (lf 131403384938639) (lf 117653516173328) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 116560447045686) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 118757322850326) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 1335435) (lf 1335435)) (node (lf 62126769446957) (lf 10603446300) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 918839882334961728) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856700463) (lf 107763280150566) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898509) (lf 112163272884252) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 9150368773764572102686) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 13691125836) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298276040563618513076) (lf 6789068428839538032652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613777399830) (lf 116561319460936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 918828889500385324) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 16845946950) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 9076734915458884042774) (lf 2056435) (lf 2056435))) (node (node (lf 26941055082509) (lf 94563234840592) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 90169349013516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440941) (lf 8781695128555888640080) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 1135006070465789980) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 963875880890449984) (lf 16309215443) (lf 16309215443)) (node (lf 7584210993) (lf 130853695766576) (lf 7584210993) (lf 7584210993))) (node (node (lf 5704491029) (lf 918823944785068062) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023605) (lf 86868935426078) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901719) (lf 16912449614) (lf 8120901719) (lf 8120901719)) (node (lf 136905775308983) (lf 7674728317161321299980) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368227) (lf 13690830915) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 138550008840236) (lf 12953575583) (lf 12953575583)) (node (lf 6510288977) (lf 828747552983023628) (lf 6510288977) (lf 6510288977)) (node (lf 8389533793) (lf 7674674293757002055728) (lf 8389533793) (lf 8389533793))) (node (node (lf 97318390243469) (lf 98961281417232) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 8265096207105371308084) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 101164599672846) (lf 16040911015) (lf 16040911015)) (lf 3375425))) (node (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 99517816152213) (lf 954875276826345500) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319253) (lf 123151745400904) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662515) (lf 129755526299716) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 11544059948) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 7822203208151649861676) (lf 516157) (lf 516157)) (node (lf 761939) (lf 1135024762163953750) (lf 761939) (lf 761939)) (node (lf 8121147449) (lf 7674521155976508391444) (lf 8121147449) (lf 8121147449))) (node (node (lf 1368103) (lf 138551552344176) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 963865983540903982) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1130537656821645332) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 7969876246530466807864) (lf 3383707) (lf 3383707))) (node (node (lf 25841409253391) (lf 105560632983568) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 864791191529979958) (lf 130306155323533) (lf 130306155323533)) (node (lf 16644907238) (lf 127553281785876) (lf 16644907238) (lf 16644907238)) (lf 3375433))) (node (node (node (lf 112161729912964) (lf 13086867472) (lf 112161729912964) (lf 112161729912964)) (node (lf 1499191) (lf 123152819290140) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 16643981384) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641320661) (lf 135253889826896) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1261056277933637652) (lf 963870386754863158) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1466539) (lf 7822284272944942678060) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 16845488142) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 7969930269934786052116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7046897703) (lf 7516422160) (lf 7046897703) (lf 7046897703)) (node (lf 1026932878448541828) (lf 1116988373153480750) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 972878684984377400) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 8560181070686570725444) (lf 3375389) (lf 3375389))) (node (node (lf 8781505959783715651726) (lf 638992) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 134150485868566) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391829))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365777) (lf 1135024762163740688) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434569) (lf 12214730806) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 107763145932836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863667727) (lf 13087146000) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 138546787516444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 8265096220299510841420) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 135254426697816) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302683) (lf 918839888039215168) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 105564659515436) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 11007123492) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 7674638250666331865110) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1333122668064800806) (lf 810734797835190288) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 98531217785703672605851654) (lf 138550143057966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1107986673805738040) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 8707836088069808390212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 62126769446929) (lf 94565516541980) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298487312) (lf 9298077853035035983936) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407344877742) (lf 129753513033766) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10035389090457605750796) (lf 136347495456796) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653869361651826838) (lf 819741998432305182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 14227767374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 7969732107153134878732) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 138546787188803) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 8265096202707324796972) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 15570526312) (lf 16980353229) (lf 16980353229)) (node (lf 8389500989) (lf 7305739405685070168100) (lf 8389500989) (lf 8389500989))) (node (node (lf 90673421238059478307651620) (lf 1135001672419213328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 1135006070465953844) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 108861046964236) (lf 7986864231) (lf 7986864231)) (node (lf 3391797) (lf 8781713156148537688168) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412517) (lf 105557948629020) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 123158187999296) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194641) (lf 114361557975096) (lf 7584194641) (lf 7584194641))) (node (node (lf 98966046916740) (lf 10603749406) (lf 98966046916740) (lf 98966046916740)) (node (lf 991289) (lf 9150548917749667250206) (lf 991289) (lf 991289)) (node (lf 6510288969) (lf 9298167936022699835476) (lf 6510288969) (lf 6510288969)) (node (lf 1117028513516011702) (lf 9076770938758344933388) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 3020201989) (lf 639043) (lf 3020201989) (lf 3020201989)) (node (lf 4362543153) (lf 8264961095818015064110) (lf 4362543153) (lf 4362543153)) (node (lf 15101305041) (lf 1130517865209397262) (lf 15101305041) (lf 15101305041)) (node (lf 8120967233) (lf 7969930285327948841008) (lf 8120967233) (lf 8120967233))) (node (node (lf 130303739076749) (lf 12080021520) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 117659824472116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 129751902421006) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 42333143965709) (lf 89620801110032) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973625493) (lf 13690830876) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1117009263874179144) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 118760544075846) (lf 2007157) (lf 2007157))) (node (node (lf 819742003734659206) (lf 98966985834548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 417835) (lf 810742495758942252) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 1135030259722092640) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121131097) (lf 6789194534027151147028) (lf 8121131097) (lf 8121131097))) (node (node (lf 127005338427527) (lf 16644333688) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 11677581358) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 828752501791981604) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 7969930289725995352120) (lf 3408145) (lf 3408145))) (node (node (lf 97318524510351) (lf 7516782608) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 1135007169977581622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 90170020102166) (lf 15906726091) (lf 15906726091)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 7583703087) (lf 138546787516432) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434513) (lf 918839882200711232) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127393965) (lf 127554355527716) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 89620801110044) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505339063) (lf 6420241643651337650206) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 8265105227498765598796) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641205941) (lf 135255500439656) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164980977407000588) (lf 12885450816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 1008900880974020652) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 11812429872) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933496) (lf 7674674279463350894614) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745468587) (lf 1116979577059786768) (lf 11745468587) (lf 11745468587)) (node (lf 126458200121538) (lf 864790089333997620) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241445) (lf 1130531064315183192) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 8707800060372300988486) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 105564995961004) (lf 11677319196) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034097868) (lf 1116998268757852224) (lf 15034097868) (lf 15034097868)) (node (lf 7584211053) (lf 101166881374256) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 1335324) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 100066161770526) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 1135030259721961550) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798705064518622036022) (lf 7674638245168773726220) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1835166) (lf 954875282128011340) (lf 1835166) (lf 1835166)) (node (lf 4362592311) (lf 117659287601196) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 15973179502) (lf 6376054863) (lf 6376054863)) (node (lf 1139548161054703804) (lf 7969876235535350530084) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 90673421238059478307602444) (lf 954858784151683088) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12101532530700077023300) (lf 918833287546896436) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6912794663) (lf 129751768203276) (lf 6912794663) (lf 6912794663)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 1116998268757737500) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 9298276011418640646208) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161841) (lf 130854232637496) (lf 7584161841) (lf 7584161841))) (node (node (lf 954862087049461892) (lf 918828892922937388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184565) (lf 1134993975838375966) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762043093) (lf 14227996756) (lf 136903762043093) (lf 136903762043093)) (node (lf 2039929) (lf 6494001589552452780046) (lf 2039929) (lf 2039929))) (node (node (lf 125905692565637) (lf 14227767363) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559225) (lf 105564793733166) (lf 12953559225) (lf 12953559225)) (node (lf 876645) (lf 1130493676355878932) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 9076734929752535203888) (lf 3187075) (lf 3187075))) (node (node (lf 8707709976289488486540) (lf 100063074762768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323595) (lf 1116991671688364084) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584161865) (lf 91269397528596) (lf 7584161865) (lf 7584161865)) (lf 3260741))) (node (node (node (lf 112711552835723) (lf 105564055535632) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322458773) (lf 1008922871206674460) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 123152819290184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 134153707094086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419851398) (lf 963869287243235380) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 1135043453861691504) (lf 2056413) (lf 2056413)) (node (lf 66528305946681) (lf 7305739396888977145876) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1035927981061849222) (lf 16912449603) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 116559910174766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1130500274633703462) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 9002983986652628320312) (lf 3522833) (lf 3522833))) (node (node (lf 131403519221927) (lf 1117004865827602448) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 1116992771199713334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 107762206408726) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490125)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 3288702993) (lf 16912449552) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192781) (lf 105560633049152) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135037413930401964) (lf 135250937036836) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 95668115988614) (lf 10939334684) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968418983) (lf 783713201815928862) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 1008918474234003532) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 134156391448686) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 5235081283) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 918828887218683948) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 13154607172) (lf 8389369933) (lf 8389369933)) (node (lf 1121530463204868280) (lf 9076626829067826954262) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15772016811) (lf 864785690750451728) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 8265006135112823734324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 78074720927756) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 8560262142076933308496) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 963869282075574300) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 9150539929242110165056) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 118759067680816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 10603790366) (lf 8120639543) (lf 8120639543)) (node (lf 53332287348809) (lf 917582) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775538359) (lf 8707691942095406694412) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 303139) (lf 1135019264605519939) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 1116987273641852972) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 16510050422) (lf 15101321375) (lf 15101321375)) (node (lf 8389599345) (lf 7674674288259443916838) (lf 8389599345) (lf 8389599345))) (node (node (lf 95119232770189) (lf 1135002771930857488) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 98963563331636) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 90169483231246) (lf 15638257831) (lf 15638257831)) (lf 3473723))) (node (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 7516782620) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 954875276826345544) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 114362363281476) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838725143) (lf 94565516730412) (lf 5838725143) (lf 5838725143)) (node (lf 136351858475188) (lf 138549069316126) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221012) (lf 1008923971792142422) (lf 136354006221012) (lf 136354006221012)) (node (lf 66528440393785) (lf 6124994653782087483412) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1026915284114751620) (lf 15033172035) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 11677532206) (lf 565315) (lf 565315)) (node (lf 876611) (lf 1130504671472320532) (lf 876611) (lf 876611)) (node (lf 3449251) (lf 8781695110963702595632) (lf 3449251) (lf 3449251))) (node (node (lf 26941189316623) (lf 105557948629008) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 138550545711156) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355080093924) (lf 108861583835156) (lf 136355080093924) (lf 136355080093924)) (lf 3227975))) (node (node (node (lf 918828891447050372) (lf 112163272884240) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 14227767324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 138546787516488) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 129756331606096) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5973155861) (lf 13087703092) (lf 5973155861) (lf 5973155861)) (node (lf 1564843) (lf 864785691287486508) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 10403020812) (lf 2056415) (lf 2056415)) (node (lf 66527500640313) (lf 7969876226739257507860) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7046750245) (lf 100059182235664) (lf 7046750245) (lf 7046750245)) (node (lf 125907840311429) (lf 9150593962542034059310) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 1130531060959739942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 9076897063737167347768) (lf 3473689) (lf 3473689))) (node (node (lf 7010555477762724118670) (lf 7516831760) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197523471) (lf 9150548930943806783542) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 127553416003606) (lf 68727060930605) (lf 68727060930605)) (lf 3178833)))) (node (node (node (node (lf 1597579) (lf 3228003) (lf 1597579) (lf 1597579)) (node (lf 62125695672337) (lf 819749693805658140) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750363153) (lf 7822338327135587500096) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503521126143666995246) (lf 108862791794726) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 44533509398543) (lf 5235040284) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010591510958326464662) (lf 9297942726354516951070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 136353133035596) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618382004) (lf 7674512144379207122956) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960982613777399822) (lf 10939662408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 9150503889449974857772) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 13959913552) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 6789149506826970382372) (lf 2056427) (lf 2056427))) (node (node (lf 59926672416805) (lf 954857684640038928) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852103) (lf 105565196386356) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 91268860657676) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 8781713142954398154832) (lf 3457325) (lf 3457325)))) (node (node (node (lf 882795696851353733) (lf 3178869) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12282388627) (lf 12080021532) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 9298122889031309770816) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 134152230699056) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704687637) (lf 963859941058854942) (lf 5704687637) (lf 5704687637)) (node (lf 466997) (lf 1116979577060179998) (lf 466997) (lf 466997)) (node (lf 53332287332425) (lf 963886876006727764) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805995245751) (lf 7969930265536739541004) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 698139315632504846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389533761) (lf 8707691961886615994416) (lf 8389533761) (lf 8389533761))) (node (node (lf 130304007577765) (lf 954862082686615568) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 954862084565925940) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 108861181181966) (lf 16577781959) (lf 16577781959)) (lf 3408193))) (node (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 1008918473160097820) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 7516831816) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 130855037943876) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 11543273516) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 8264925065921484406828) (lf 499755) (lf 499755)) (node (lf 761931) (lf 14362214486) (lf 761931) (lf 761931)) (node (lf 66528440295513) (lf 6493992585651732906004) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3691372583) (lf 1335408) (lf 3691372583) (lf 3691372583)) (node (lf 1614019) (lf 1008901980485697582) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 738675561106538518) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 9002893914660080746552) (lf 3178765) (lf 3178765))) (node (node (lf 61026049777679) (lf 1135012667535654928) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 9150449851752004452406) (lf 130306960629957) (lf 130306960629957)) (node (lf 16644907236) (lf 129752305074196) (lf 16644907236) (lf 16644907236)) (lf 3408201))) (node (node (node (lf 1171471) (lf 116559171977232) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1117015860944044060) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 16912449608) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320629) (lf 127557845188696) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 153937533927446) (lf 1135007172595253302) (lf 153937533927446) (lf 153937533927446)) (node (lf 1466523) (lf 8265006130714777223212) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 10403086356) (lf 1728667) (lf 1728667)) (node (lf 136905775456473) (lf 9002947938064399990804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825606693) (lf 136347495137296) (lf 3825606693) (lf 3825606693)) (node (lf 1026937276495052932) (lf 1135002771931398190) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 1130522266074546232) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 7969930296323065118788) (lf 3391773) (lf 3391773))) (node (node (lf 8781505959783715618958) (lf 116555749425168) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 9298167919530025418806) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630434348) (lf 135249997512726) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 62125695688749) (lf 14362001424) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523123217) (lf 9298276005921082507318) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590605) (lf 108862657576996) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81605370723237347941498886) (lf 1335312) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101717107957927) (lf 917532) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 954875278705459276) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028053) (lf 129757942218856) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 105558351306816) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 918828887084433452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 16845668388) (lf 6510321749) (lf 6510321749)) (node (lf 136905641107641) (lf 7969786155846221561878) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1333122668064800804) (lf 819741997224149008) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 98531217821732469624815622) (lf 7084369478396991160372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1130517868967493702) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 9002983993249698086980) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1409392645) (lf 1409392645)) (node (lf 106114751783085) (lf 1116987273641295900) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034097868) (lf 112163071557696) (lf 15034097868) (lf 15034097868)) (node (lf 16040935598) (lf 130853024677926) (lf 16040935598) (lf 16040935598))) (node (node (lf 1225023082331250702) (lf 138549404860444) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 9076653868811560468630) (lf 8264961087021922041886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 14362001486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440148023) (lf 8707601870102859120652) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8191210140077751713934) (lf 589891) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 954857686519414828) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 16846225512) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 7969822192339821985828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 90673421184014633310388236) (lf 11543085072) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745221) (lf 12080185396) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 114358605185036) (lf 7449927751) (lf 7449927751)) (node (lf 3424565) (lf 9076897090125446414440) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3162487) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 918839882200645660) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 1116998268758130752) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194609) (lf 118759604551736) (lf 7584194609) (lf 7584194609))) (node (node (lf 116558232961156) (lf 94568939323436) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719541) (lf 117658348077086) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967257) (lf 123159530176596) (lf 8120967257) (lf 8120967257)) (node (lf 9150697582724241866934) (lf 6789068429939049660430) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414894044026257412) (lf 1597518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 100067235512366) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101272273) (lf 1071941932995690510) (lf 15101272273) (lf 15101272273)) (node (lf 7584096321) (lf 8560226095687728234544) (lf 7584096321) (lf 7584096321))) (node (node (lf 6936768500368374268044) (lf 864791188308672528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 1008905280094470196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047258185) (lf 130851414065166) (lf 7047258185) (lf 7047258185)) (lf 3178821))) (node (node (node (lf 42334217707533) (lf 95668450738192) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025317) (lf 7516831772) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1135023662652096584) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 127556637229126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 963857191810515078) (lf 98966985883700) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178124558540946620442) (lf 7822230229749414133804) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 15033303136) (lf 1827037) (lf 1827037)) (node (lf 8121131065) (lf 7674638249566820237332) (lf 8121131065) (lf 8121131065))) (node (node (lf 819750800901554310) (lf 16643981379) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734412161093) (lf 7896161322331974303790) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1130504672546062372) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 8560226100085774745656) (lf 3440913) (lf 3440913))) (node (node (lf 131403519221931) (lf 138546787188752) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707800064226900869260) (lf 12214403126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 91269531746326) (lf 15906726059) (lf 15906726059)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 35737416622097) (lf 917520) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395977) (lf 105558351347776) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135037413930598604) (lf 129753378816036) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 86871016292486) (lf 98966985670684) (lf 86871016292486) (lf 86871016292486)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 963882477960216652) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641074869) (lf 130857722298476) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020038606868) (lf 112155286896707) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 94565516771372) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 16845766704) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521802424) (lf 7969822184643240591382) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11611234443) (lf 1134993975837704208) (lf 11611234443) (lf 11611234443)) (node (lf 117661100425350) (lf 7527136372163099492404) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443613413) (lf 1130538760896692312) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 9076734941847163109446) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 12886352046) (lf 864790088797028380) (lf 12886352046) (lf 12886352046)) (node (lf 1835217) (lf 1135012667535769664) (lf 1835217) (lf 1835217)) (node (lf 62129856946257) (lf 107763951239216) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 548892) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 864777994706092062) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603593) (lf 15033172046) (lf 48934106603593) (lf 48934106603593)) (node (lf 113038991888536552793096246) (lf 7969786150348663422988) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15033958558) (lf 954875276826345539) (lf 15033958558) (lf 15033958558)) (node (lf 4362592287) (lf 1008900882047959084) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 16846274670) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054572732) (lf 8707745998485074772004) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 97318390292645) (lf 963865983540641808) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 9150503893848021368884) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 134149814779916) (lf 16040927463) (lf 16040927463)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3277175) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 12885426204) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 136352327729216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 134152767569976) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116560313360516) (lf 918841537910636588) (lf 116560313360516) (lf 116560313360516)) (node (lf 105565532897460) (lf 10604118046) (lf 105565532897460) (lf 105565532897460)) (node (lf 136904298930391) (lf 9298276022413756923988) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147509) (lf 8781587005880947834894) (lf 8121147509) (lf 8121147509))) (node (node (lf 125906229436549) (lf 14228676692) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559217) (lf 918829986596061230) (lf 12953559217) (lf 12953559217)) (node (lf 942181) (lf 747682760227078164) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 8560262124484747264048) (lf 3195139) (lf 3195139))) (node (node (lf 8707709974640019669132) (lf 1116992771199516688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 1135006070466281524) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032777) (lf 96766955749396) (lf 8121032777) (lf 8121032777)) (lf 3293509))) (node (node (node (lf 112711552835717) (lf 105557613084688) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 116555749425180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 1117015860944044104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 112434676557187077582389332) (lf 135253218738246) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3825393685) (lf 98963563241524) (lf 3825393685) (lf 3825393685)) (node (lf 1548443) (lf 7527091331768779194412) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 16643981424) (lf 1810587) (lf 1810587)) (node (lf 8121032793) (lf 7674674278363839266836) (lf 8121032793) (lf 8121032793))) (node (node (lf 8486322024707295297670) (lf 16913031292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 8265105211006091182126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 828753594659684379) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 9076770962947600744504) (lf 3375385) (lf 3375385))) (node (node (lf 105015240155279) (lf 1135019264605519888) (lf 105015240155279) (lf 105015240155279)) (node (lf 61028331806791) (lf 954863184077553718) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 108861718052886) (lf 1941613) (lf 1941613)) (lf 3539277)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 7583703085) (lf 774706000279355420) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395921) (lf 1135012667535720512) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135037413527748780) (lf 96768163708966) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 783713206178758790) (lf 4832387100) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 8264925058224903012382) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 9298167931624653324364) (lf 135804116164759) (lf 135804116164759)) (node (lf 134705544077493) (lf 135255903092846) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551816850382935736334) (lf 13086867528) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 7822338316140471222316) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 16845930564) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 7674737329858134196246) (lf 1024123) (lf 1024123))) (node (node (lf 8633859947400709554314) (lf 94562832187408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 864790092018352180) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 81373255860236) (lf 16443547813) (lf 16443547813)) (node (lf 3375405) (lf 9076770976141740277840) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 1008905279020367900) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 9298113881832055013440) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913457) (lf 127555160834096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 819744752982736926) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 112160789856286) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1135043453861691470) (lf 6510288983) (lf 6510288983)) (node (lf 136905775440087) (lf 8781478918390379118604) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 11543642156) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 16846340214) (lf 14967038111) (lf 14967038111)) (node (lf 8389599329) (lf 8707691956389057855526) (lf 8389599329) (lf 8389599329))) (node (node (lf 130303739125925) (lf 11677319184) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 12080234548) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 91268994875406) (lf 16577847527) (lf 16577847527)) (lf 3506491))) (node (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 589852) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 112157702848584) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 118760409858116) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 107213927350316) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 6715398563727063498796) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007636) (lf 123159664394326) (lf 136354476007636) (lf 136354476007636)) (node (lf 8121147497) (lf 6493929535256949604372) (lf 8121147497) (lf 8121147497))) (node (node (lf 1026919682161262724) (lf 15033983072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 8265060175009817395246) (lf 581699) (lf 581699)) (node (lf 942147) (lf 972862741596012564) (lf 942147) (lf 942147)) (node (lf 3482023) (lf 8781713125362212110384) (lf 3482023) (lf 3482023))) (node (node (lf 61026184060967) (lf 105558351282192) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 864791189248278582) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638249700) (lf 114359142055956) (lf 15638249700) (lf 15638249700)) (lf 3293511))) (node (node (node (lf 112161729912970) (lf 5234778128) (lf 112161729912970) (lf 112161729912970)) (node (lf 9002857884217955877012) (lf 1117010363385823260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 917576) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434676557187076642734132) (lf 130855843250256) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 153935386165268) (lf 100066497462326) (lf 153935386165268) (lf 153935386165268)) (node (lf 1564827) (lf 7527136367765052981292) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 16845471756) (lf 1826971) (lf 1826971)) (node (lf 136905775554793) (lf 8560172037099036901396) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3825606695) (lf 4832067600) (lf 3825606695) (lf 3825606695)) (node (lf 1026937276964839618) (lf 9298167915131978907694) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876069) (lf 1130531061630828592) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 7674737355146901635140) (lf 3490073) (lf 3490073))) (node (node (lf 8781505959783715651750) (lf 136347495546896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100948774286038799349235726) (lf 117659958689846) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 129752439291926) (lf 62129722466349) (lf 62129722466349)) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3342691) (lf 1335443) (lf 1335443)) (node (lf 4362477585) (lf 94562832187420) (lf 4362477585) (lf 4362477585)) (node (lf 62127843385361) (lf 8265060184905422045248) (lf 62127843385361) (lf 62127843385361)) (node (lf 110620845065368920025317422) (lf 114360350015526) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44533509398541) (lf 116559171977244) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 95668115193886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 138552156323916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9150688575524852891828) (lf 8707538819708075819020) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671546511) (lf 7516782659) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 112161729380396) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 16846028880) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 6789194542823244169252) (lf 2072701) (lf 2072701))) (node (node (lf 59926672416781) (lf 963864884028997648) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 918833285130944564) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 96766418878476) (lf 7449944167) (lf 7449944167)) (node (lf 3506477) (lf 9003056061838852423768) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1105927) (lf 3195253) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 918834384642424860) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 117660629778496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 135251742343216) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801187861) (lf 89620801781790) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 1134993975838097438) (lf 8120639541) (lf 8120639541)) (node (lf 6510288981) (lf 117661971955796) (lf 6510288981) (lf 6510288981)) (node (lf 135805189939383) (lf 8707800028486463782924) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1466531) (lf 116553870327875) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 810743597954924590) (lf 12819292319) (lf 12819292319)) (node (lf 15101321433) (lf 891797947900542990) (lf 15101321433) (lf 15101321433)) (node (lf 8389402689) (lf 9002839867066505691184) (lf 8389402689) (lf 8389402689))) (node (node (lf 103915728511117) (lf 98963563118608) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 9298113875234985246772) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 114358739402766) (lf 16577781927) (lf 16577781927)) (lf 3440961))) (node (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 112157702848540) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 639048) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 134153572876356) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488007) (lf 13087637548) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007677) (lf 783720900679024684) (lf 1007677) (lf 1007677)) (node (lf 778323) (lf 136353804124246) (lf 778323) (lf 778323)) (node (lf 66528440295481) (lf 6789140490831622602772) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811120685952352403462) (lf 917571) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 95665028448302) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 828747553654112278) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 7969885253729721565240) (lf 3244301) (lf 3244301))) (node (node (lf 91277957943850287122169894) (lf 12885426192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 9298023804341949300790) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 130851816718356) (lf 1925227) (lf 1925227)) (lf 3424585))) (node (node (node (lf 25840603766799) (lf 123156241842192) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 1135030259721961500) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1008918473160114252) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576213) (lf 129756868477016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 153937533927444) (lf 12215148598) (lf 153937533927444) (lf 153937533927444)) (node (lf 2056371) (lf 864785693971841068) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 16845537300) (lf 2056395) (lf 2056395)) (node (lf 136905775456441) (lf 8560262109091584475156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7046832165) (lf 138546786828304) (lf 7046832165) (lf 7046832165)) (node (lf 8412670172895966150788) (lf 11677859886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 1130531062167699512) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 8560226106682844512324) (lf 3440925) (lf 3440925))) (node (node (lf 8781505959233624260750) (lf 1117009263874179088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 123157516910646) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623227781164) (lf 91270471270436) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3473749))))) (node (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 4362477615) (lf 123152819290128) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192783) (lf 136351656640566) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 114360215797796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 548880) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669491) (lf 16643981340) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 9150539935839179931724) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104933028021) (lf 130857453863016) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269899) (lf 954868679756505152) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 954857684640268332) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 11141341222) (lf 6510321741) (lf 6510321741)) (node (lf 136904835801273) (lf 7231952421693516349462) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1400875) (lf 918821190502694928) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 8264961099116549947444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 1130534361642156102) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 7969930297422576746566) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 105564995961004) (lf 11543085084) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034097868) (lf 954868679756595264) (lf 15034097868) (lf 15034097868)) (node (lf 16040902830) (lf 134151559610406) (lf 16040902830) (lf 16040902830))) (node (node (lf 1225023082331250700) (lf 138546787147804) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 1515577) (lf 819742001116659742) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 123152819290190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798705064518622167126) (lf 6789149493632830849036) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 15101075615) (lf 1597512) (lf 15101075615) (lf 15101075615)) (node (lf 16980091053) (lf 9150539918246993887276) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 15838961772) (lf 6510338127) (lf 6510338127)) (node (lf 139104664527037) (lf 8707691955289546227748) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 90673421238059478307651596) (lf 864786790262095888) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333810761) (lf 7822338320538517733428) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 118756651761676) (lf 7986798663) (lf 7986798663)) (lf 3473717))) (node (node (node (lf 11208351879) (lf 3211639) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 105558351282204) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1135012667536048192) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 127555697705016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 116560313360530) (lf 94562832375852) (lf 116560313360530) (lf 116560313360530)) (node (lf 136901614297269) (lf 123155906297886) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901705) (lf 1117009263874408532) (lf 8120901705) (lf 8120901705)) (node (lf 1117028512710705334) (lf 8781316789903305113614) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99517413499013) (lf 116555749425219) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 864786790799114286) (lf 12953575609) (lf 12953575609)) (node (lf 1013431976714764496) (lf 1130534357884059662) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1729450434685173824) (lf 8707800048277673082928) (lf 1729450434685173824) (lf 1729450434685173824))) (node (node (lf 8707709976289488486564) (lf 918834384642424848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 9298167918430513791028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 82473304375316) (lf 66528037642313) (lf 66528037642313)) (lf 3195205))) (node (node (node (lf 42334217805837) (lf 98966985670672) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 639004) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 14227767368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867061) (lf 129755660517446) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870386419851410) (lf 98961281540148) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564861) (lf 8264952087519248678956) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 136354475212896) (lf 1810643) (lf 1810643)) (node (lf 66528306077785) (lf 7969786154746709934100) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1035927981531652258) (lf 16644595832) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943860034904130) (lf 8265096203806836424750) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 1130531060825522212) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 8560262128882793775160) (lf 3457297) (lf 3457297))) (node (node (lf 105015240155303) (lf 589840) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 112162400469046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 96767089967126) (lf 16040943819) (lf 16040943819)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 62125695688721) (lf 1135043453861691408) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418185) (lf 954868679756546112) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930598572) (lf 130852890460196) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95667109314694) (lf 100066497314844) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669479) (lf 7895981169550786134046) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 9150548943038434689100) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461525) (lf 134156257230956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606860) (lf 112163272884296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 1135001672419442732) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 12349300792) (lf 8389369941) (lf 8389369941)) (node (lf 9187586568371679461560) (lf 8560117995003019984918) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15772000427) (lf 10603446288) (lf 15772000427) (lf 15772000427)) (node (lf 126457193447558) (lf 864790089736650804) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676933) (lf 1130533264412213352) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 8560262136579375169606) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 12886352044) (lf 98960878764060) (lf 12886352044) (lf 12886352044)) (node (lf 15034097868) (lf 12885540928) (lf 15034097868) (lf 15034097868)) (node (lf 62129856946225) (lf 108863462883376) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 1597468) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 105563719991326) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882133) (lf 136347495825486) (lf 66526426882133) (lf 66526426882133)) (node (lf 13798705064517816729654) (lf 7674674273965792755724) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 15033958558) (lf 112157702848579) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 9298167914032467279916) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 16375832692) (lf 6375989279) (lf 6375989279)) (node (lf 1139548160517701820) (lf 8560262117887677497380) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 97318390292621) (lf 95665028186128) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 112162266251316) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 135249326424076) (lf 16577798375) (lf 16577798375)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 112155286896668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 138551351017536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7583965233) (lf 135252279214136) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 94563235029036) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780468) (lf 9298275992726942973982) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904298930389) (lf 136353669906516) (lf 136904298930389) (lf 136904298930389)) (node (lf 66528440393833) (lf 8781623034677966864398) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 810742502000967812) (lf 14362001475) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953526449) (lf 95662746697774) (lf 12953526449) (lf 12953526449)) (node (lf 827459) (lf 828747553519894548) (lf 827459) (lf 827459)) (node (lf 3219847) (lf 8707836077074692112432) (lf 3219847) (lf 3219847))) (node (node (lf 8707709976289488437388) (lf 1135007169977434128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 12080513076) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205487820872) (lf 101165002326036) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162439))) (node (node (node (lf 94567463469188) (lf 10939334672) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424759972) (lf 1117009263874179100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 15033172040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582389300) (lf 118761215164496) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5972877333) (lf 12080930868) (lf 5972877333) (lf 5972877333)) (node (lf 2056381) (lf 8264961094718503436332) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 16912449648) (lf 1827027) (lf 1827027)) (node (lf 8121032761) (lf 7969822183543728963604) (lf 8121032761) (lf 8121032761))) (node (node (lf 3288653861) (lf 86863432089616) (lf 3288653861) (lf 3288653861)) (node (lf 125908377247941) (lf 117659421818926) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 828753601303609382) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 9003056044246666379320) (lf 3408153) (lf 3408153))) (node (node (lf 131404458762415) (lf 13690830864) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 9150539923744552026166) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478797) (lf 114359276273686) (lf 68726792478797) (lf 68726792478797)) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 35737416605713) (lf 918821190502694940) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418129) (lf 12885491776) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 101166210285606) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 112155286855708) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 783713204097630238) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 123158993305676) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618513108) (lf 6493920523659648335884) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960965571011592206) (lf 116553870278723) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 8265060173910305767468) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 13288824902) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 7969930271034297679894) (lf 2072827) (lf 2072827))) (node (node (lf 1417261) (lf 918828887084204048) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 9150449850652492824628) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 82472767504396) (lf 15369543845) (lf 15369543845)) (node (lf 3391789) (lf 8707908152260916215888) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 98963563118620) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 116561118134336) (lf 14295916691) (lf 14295916691)) (node (lf 7584211025) (lf 129754184122416) (lf 7584211025) (lf 7584211025))) (node (node (lf 3557007381) (lf 107212987498526) (lf 3557007381) (lf 3557007381)) (node (lf 4362543157) (lf 1008893184392675358) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 16643981390) (lf 5973401673) (lf 5973401673)) (node (lf 136905775440055) (lf 9076626823570268815372) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1351843) (lf 13691543628) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 136350985551916) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 698139315498287116) (lf 1843297) (lf 1843297)) (node (lf 8389599297) (lf 8560226090190170095654) (lf 8389599297) (lf 8389599297))) (node (node (lf 103915728511141) (lf 864790088797028368) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 7896161325630509187124) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 96766553096206) (lf 16040911047) (lf 16040911047)) (lf 3350935))) (node (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 112155421147164) (lf 134702591025331) (lf 134702591025331)) (node (lf 117112149942421) (lf 13690830920) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 127556503011396) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 1135014320024813612) (lf 47832447049751) (lf 47832447049751)) (node (lf 136352328261812) (lf 783720898397323308) (lf 136352328261812) (lf 136352328261812)) (node (lf 778333) (lf 1117010363386036310) (lf 778333) (lf 778333)) (node (lf 8121147481) (lf 6789077440436839301140) (lf 8121147481) (lf 8121147481))) (node (node (lf 8412526040113556504708) (lf 138546787516483) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 112161863598126) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1130522263658627092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 7674728341350577111096) (lf 3514795) (lf 3514795))) (node (node (lf 61026184060943) (lf 954868679756480528) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510062301325) (lf 8265006136212335362102) (lf 121510062301325) (lf 121510062301325)) (node (lf 136355080093924) (lf 118757188632596) (lf 136355080093924) (lf 136355080093924)) (lf 3342663))) (node (node (node (lf 918828891447050372) (lf 5235040272) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 14362001436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1135043453861691464) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028083) (lf 134154378182736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 153937533648916) (lf 954863187500105782) (lf 153937533648916) (lf 153937533648916)) (node (lf 2056383) (lf 864785691690139692) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 10403037198) (lf 1728715) (lf 1728715)) (node (lf 136905775554777) (lf 8781532965983954173972) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7046832167) (lf 116553869918224) (lf 7046832167) (lf 7046832167)) (node (lf 954875284410613892) (lf 123156980039726) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315726437) (lf 1130534360165761072) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 7969885260326791331908) (lf 3522841) (lf 3522841))) (node (node (lf 8781442908838841073806) (lf 138546787237904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 1008906379606097974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 130851950936086) (lf 68726792233005) (lf 68726792233005)) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 7583834161) (lf 918828887084204060) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192721) (lf 918839884616663104) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040935654) (lf 118758396592166) (lf 16040935654) (lf 16040935654))) (node (node (lf 1225005488064806924) (lf 116553870237724) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9076653869361651925142) (lf 810734801861902366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 116555749425230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298262528114529304756) (lf 6125057699778824273932) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12819095703) (lf 13087146056) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 963864884029276204) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 14496784472) (lf 14832804045) (lf 14832804045)) (node (lf 8389566573) (lf 7969786163542802956324) (lf 8389566573) (lf 8389566573))) (node (node (lf 59926403915789) (lf 94565516541968) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 954862082686779444) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 101164465455116) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 9076843038133824847960) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3228021) (lf 4764852231) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 1008906378532012060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1008911877164236864) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 107764488110136) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283283) (lf 1134996726899245086) (lf 117110136283283) (lf 117110136283283)) (node (lf 532537) (lf 10603839518) (lf 532537) (lf 532537)) (node (lf 5973385289) (lf 1008922872280514644) (lf 5973385289) (lf 5973385289)) (node (lf 1117028513516142806) (lf 8560262104693537964044) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1351717) (lf 13087146062) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 98967723868206) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 1130512367651176462) (lf 15101321425) (lf 15101321425)) (node (lf 8121098337) (lf 8707746005082144538672) (lf 8121098337) (lf 8121098337))) (node (node (lf 130304812916909) (lf 1116991671687872528) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 116560312827956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 118756785979406) (lf 15503777959) (lf 15503777959)) (lf 3473729))) (node (node (node (lf 1155085) (lf 3211649) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 1117004865827602460) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 1008922871206674504) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 135253084520516) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 11678277678) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 95669054717996) (lf 516147) (lf 516147)) (node (lf 778315) (lf 138552827412566) (lf 778315) (lf 778315)) (node (lf 66528440164409) (lf 8707601874500905631764) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 100617059360903) (lf 1597552) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1116988373153202222) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 747687708499165220) (lf 1876163) (lf 1876163)) (node (lf 3244303) (lf 9002902921859335503928) (lf 3244303) (lf 3244303))) (node (node (lf 91277957943850287122169870) (lf 112155286896656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 105565330604086) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 134150351650836) (lf 7449976939) (lf 7449976939)) (lf 3457353))) (node (node (node (lf 43432789811215) (lf 10939662352) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508503) (lf 15033171996) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 112157702864972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 130856380121176) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 237595) (lf 12214362166) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 9150449846254446313516) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 10403102742) (lf 1663131) (lf 1663131)) (node (lf 136905775325369) (lf 9002983966861419020308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7046897701) (lf 229392) (lf 7046897701) (lf 7046897701)) (node (lf 1630279) (lf 9298276001523035996206) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1098979474550980664) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 8707800059272789360708) (lf 3473693) (lf 3473693))) (node (node (lf 1450033) (lf 1135023662652096528) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 1116992771199991862) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639757) (lf 96768029491236) (lf 139104127639757) (lf 139104127639757)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p27358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b12863c28f0dfe0b520b5c13902d541a62dd90688ff3215c3fc477b8ef60d1283ad0390a0202cc21e4463a0ea1afa22bc46308ad0dae1a9836a900704e41478802a18b01247fa5087a10e1fe20b5c5bd02d5430e0278ff2a18314d425350bf8e3e33aa428c49710a10e46026839090a717bc336482590a6209285ec57f088e19ca85dc19d0af60ef484f50b98b12422a85bc11d01c9422e22e908a8f5f21743d782e4a16b0d3c11750b38ac6174a858c6550d7d42be2c2908ea15b16941f98382a15704e440144718d720a82236c46d09ce11c2854c6b909450dee1ad837aa14f02143af87d2a14b13dc278849ca1470be40f950a185d607ca84bc35b0066425a84fc5df0bf10e462d88390a13b0474046509b83d240aa84cc5670ad2008284bc3df06f10f761ee83d10a0121462488500908b00bc03848358cb20c1240cc5b10ba91f3642988190aad1d463a887cc9013214442247d58b6203aa0d7c7d50c3a202441a4055805e01540d7806ea12b16248455093802e01da848c5850ba5423e2f0861082d70a3c0b5508d8caa1b02845c35b21151abe3b487868d57064c18245518d5e1544355508b806e0dea844c5b308c1421e42b9085901a14ea841c13902d542061ad858906f541fe0178078a0fb001400a859308b60dea83dc0050022117406241bd837a06bc18250798f8e1f4283bc267019141d62b58620891312242428500894b0d4c2bf844106d5128e25184ef09493ff60278ffca0e710cc25050718caa164c2b9462586b61892151c34f02510a8615082f1054541be2c387010bad41b62c387030bad1d7e425875ea0d7002400280e2871f0014072438b86ba0e2a13bc049071d09ce13b82e904e5200e0278802a0d3122c1c550678aae1a9c40c8853108d03ae2c485d081cf03ac00880e6a0cb04dc018814e8d430b0c15f8b968d3702ac06146158d42157434d46138c2a156c309479b90721e6a831c6670cd230d20abc59702ad115e22b8500a0c31784310505f80a601ba82ec0651d79416e19d829a9e9302ac0724a5b8816107c20b8c7c8d8f019452d46c38d8615943634f479e8e3d243148f44878f0cdc1e347ad909e1eb282cc05300e1415e0838070a0ab10d4330483d90a620f2829c0530119414609d818d0041413e69786d11a3d41362d5838386aa0e0a7b9cf730dd21b9c7b64f739ee61bcc7d0484190662102825c23506093d9e36986d11ecd412601b80c4a08f04e42dc8572a08b02cc242843ca0870bb428049c1a086270433289baa087199c33489fea05300448145041873a34626c0c18b03e535666c082451ab11fee42787faa07f15cc38c865b0a0140f62d685d286d30d4c1b447cf90a21f3a81cc719207140ee1a9857907460da281cc6570a0140de349872c80f302ac062407580ea001c03c503582020cc406881188d1f040419980830235136e347867d0ae50f1e0c5822503f10f0e1e184db078d40ce296810101a6045c23fc47f0ea61e223a7cce50e66339a397cc4319ca1cec67440cd8a461cba063c0c7001203323a6c03706ed007e21d801f0022128424f85bb071d000e001874f0e99179e2f383b2872701341c95031901e1dc6427877087270d7424d85bb072540be2c48374a05b162c2ea4461827211821c8c35d07211186146816a88ab11542308500a05704e42d98168a053005c0465027847a0c12812c51f07cd408e11a829ca03f047480f808aa04300dc064501f802e0392512c9a114be0194512438d86ba0e3280ec35b026e00e4010501b88661402421c58f07b60dd2416c85110591d463a888429a8b351c6a28500a033165c01c8378a02f20243e65015823a0242362c6550d890e36246838ca02716c48064391891a0e42800c0ad0609079e08e900080bb041c02e41e183ce0784182501180c60194511405b80b60232807c35d071940361ae838ea01716dc804c5bf03e93ff61ae8ffca00f2cdc39a8b38a00b0cdc1a8500387ea1d563aa878aa003023400b80e29fff178430f4ffd8b7e0e3a7fdc5bd02d53fe605580e29fef147c2344ff586ba0e4a7f9c35d0b7e0e4a0b6c1390b7e05b27f8c43308dd3fbe3e4875d90961d723f7c85d0fdd209e42588269fdb146c1f14861909621827f5c51d1fd30c947f3c7170e5d1f1e42987c6900716fc0b5480190ba20023f8c76910191d563aa87f08f2f215c3cb47538ea6200a7f2c31f1f913f8e3d2884f0ef93f86081810701193f7e2da861e9fbb062c0fa4fdb8b5e17427ecc5590d81176e2608c608bb317642ac85da9faf15942b5861e9fab15642ad861e9fa71e0442c4fd18b6a1b0241bc755106d3f3e1528fcd85f207f27e5c13b027a0c127e4c18b03953f1e1d885009f8b1c5c193860b0e613f0e022808c9f831d543b380a28ef71eec3b4c8570ef51d5e3ab87689f7f1eec3d1c8570f453ef61af83610a013eee18c85171f593ee6218847e9f6f01b40a381cc9f6b095440b4fb3846a205e0c5832306091d6607f85170219189e3ac880108fd18962c9837a812718942b186268123024400780928e971d2c40b85568f4320e43d0479f90ba1e7a7d8c43308d5215642b88548f731ee43c2c85d0f093ebe174829c8f031d5c3c04fad81fe01840878fab814627ae3bd88570ec526864f58b1b00c626824f5c06100ce27aa7d4c3af07c13e9e2f582ff0a01) (q (ReplayFast.packedGroup 6 0xbb427683d320de1cb430951d3820603928e8c68508d5473e68591cf1a4d28764ca8a1d00c62c128e7c2ed05fe072c679819d202d01a6028809700d147361ca8d16a39705ec0be8d0f21c2348a8e4c1030a8a04aa80bc64516693fbe1de8fee905720ac80b8368a38f344c01c8d02a38b041c0818094a38704140838153026e157c01051c19a0605bc68351bf81a6045a08ac521064a04528dec26502a146ee033810ea3730fec2838067021e455c8d751b78a6a1ae407084a0a36b142c8b451b381b6037c01051b18946129c21984d4a35f141c8c551ad8cfe1a442b951ab8aca156434e51a98a16469a40ac76b10290b6e10980a6835713dc27884a0834b06ac16d81a4a34f0c5c030810ea34b0e5472051a38bc60eca8d0c431096211320fdc663089907de0fd82f303ed08061008189034d467e28e8fe6a33b16f40b3519b8cd609428ccc3211fcd465e27384a0a32b011c0b24205840a06242fa8067034d3fce1c98ff30539464e3d2824ea32316440a9518f8b220542088c79d0f0204428c6c189040a069a8c5c3ad07894626343872ca30f1374226518582be416a8c1c23504e146063429178a2ff13c41f3517d8b1e0dea8bdc4f707cd45e619391778a3a1cb23d6c7ad0f1145d62dc8166a2e71e0c3ff5171838a45be2c88154a1d710cc24f43f7875a0fda3d9c04700411e862da90ea83bb08cc0ad87b30f4207728b6c5bb071545ae2f683c4a2d302dc086516785f2071a8b2c43308cd458e17981c69507137c1e245db8bb631c425f8cc6848717dc54141a9848606a28b0d1570781457e188850d00ce02f4088515d9faa456e2d685d4a2b3454407a51578fd21dfa8aac59502a1454e1d98500a2a31da43b7514f806e3e9a2edc4c70bb5453616485d8a297162c0a8514998b617346575147809a403a8a2c7670f15450e2c485d4a0f3102c20b9078a28301248664ab1888e2ac289fc597103944f60188152a0f30da483c8042890f165c2435129806a44a289dc3052273196411f40cb805e032a89bc03306ed44d6057843ca26700d41359112a26309940aa448780720dea240c48709021402897c3c90a014276022909ca25b162440e5071806e41c240ec033103944ae017806ea253162c893c26302a944960269012a2470ebc2f55121846a0a7a88fc049202544762d887070bad446e13180c2a23316fc0b45117835a0c1288ac5370261272606889c8a22716540aa51118ab24032887c3231f9144362c58152a217165c0aa510985e6072a883c59702a544160dc815287d70d3c09843e587ca13a41f55103867a0a7a362c5bd0d89440633b85728d8b0a6436250a78ca6129435688070f95415619a8350807f00fc82a81d7214d43fe11a826ca1fb16f40b450fb832615ca87cc31d04dd43de23c86aca1eb158c3064f678b6a3d9a879c68d08cd27c61f789f09fdf15ec0288027033a01a47f78368a07716b48484383a0760e0c21050f18a36151a877c11321db14dc09550eb9fae1b22874c51d0e51439e089812884cf099c23350e58a3211a2871c51b07c1438638385d8956315fc1b54aa395462ac40688be0954703540698aa2a1bf16241bc50d9846a09ba868c5af0dfa175a1c3c0d3070d42ee02b8070a16313bc2a350758b5e1bd485845498a920da21c1c7f70f91000e0018382a0e31194312405d876201727e7c33b1f9d40de380846ea03f16dc7fa4fad8e2619543884fa78b1e0de27b3cfd70d7d21760f585b902d1215e2d88ff4909f3ef483a484d862e3eb2425c02f21a1118e2da84629073011480f41e7808a079a419c71b1f4d20761ad90d8903718bc85d481386b641c23e1c6cf1ecd045638b9036821b03fc08641018202045208dc10102351c9638a8724828b04cc0a2410f81fe043a088c0ff0221042607f8108821703fc085436786a60d9a1b6c35306d904660808118822f040408b415d826a05721c2c35507090e1e1aa83868f071f0c3c147778f861dda3b5c7c30ed51fae40987ea8eeb204c3ba47e990721fa23efc8390fbd1e4e41c87928ecf20e43b347dd909e1f723d2c84f0f491e4642787908f63215c3d847e590ae1f92271c85d09c51eae42e87aa900f20cc42647f790961fda2abc81d0aad1ed640d855689c7201c27142e58f6a0b923d9c7b305c91ec63d882e4a1bb15ac30750ad8b6e0e2a82ac03f215909de1ae827682af04dc0ab504d8e324152822c3612089010e021904c8bcf0d7c2f340cd8e2e0332347c52f0d1d1d361ad874c871b01341c6484386b6210a817c35b205d11860258460a1b716cc81646618e3219820cac13b032905a609c816882cf04e40b343b386be0eca0aac13702a9054609b815082a704dc0a94165827205921bbc35b06ed0df61ad837c8bd71c6c2f5472d8e2e1cb2395c7170e551ca638b8728847f04f411f443d86c210f20a7c137029d049608181248e631c5c398437986b60de21bac35b06e91f4602587d0a113012c844509b808e426a0b6c04f02d940661ad90189f8b148c7e250d987aa0de286bc2d3063a0b5286ac4330939073e2a5861c8393072417581cea1a716ec80650d18186433e00b806ea19b16dc80650cb8bc2183284bc58f212d43261168817045d3ece19d8fb28f6f18d42e7478f8f6e1e3a097c33f025d3fee14283048fa304e414c8ffa8007000c3e846c58dee) (ReplayFast.packedGroup 6 0x34ac0fa81d521a20212096c013002a16b45b44051807e000c67b8d0b00a2348a042ccff1a0e345c27a82f505f613ec69982a5094e11ec1408b4080a3011c0bb8d068007342c01f80031a2e013c683805102ee348a028cd0b007e000c68b804f009a0bfc0b18cff000a0bb4042858500a204b40e24163a012341a096d11d2252347c054c0ef19f50216685803f0006345c02782ff000a0bb4034c1cb00a344348e040039a16058c68f8003010900961db84e2800716ac685806903ae34ac0e89175007e012c67f835519e601440f8803d070a348c2cf838719f602a4012812d1a360fbc1ce8875000504b62d58d0b00d2075c69581d122ea0e1469185b902c6347c1bf8cf303e204b468991f308410e1e56c81811a1d0e1601f804b000a005417f82ed221a0e140e5412d9a1600fc00282ff05da477c0e59107010b472c681406982c6347c8e4803f0b5601a40af804b19fe07c40818d1b07de27244c4406983e2152401f85ab009633fc679805103e200f40818069010a1d7c3e9812d1a5616941c38a92825b16ac2dc90611a1633cc17f82ed0396349c0ce8ad680d3058c68f8545020604b401f85ab009633fc6798d0b07e634ac2dc806919f633cc68582ff05da040c83081cb1a4e067456e8a8b0c8203440768d2315aa453468740698a8a00148f0907b08be10fc6898d2f004e15fc3ad87c90eba4184693819d077a01a23adcd1306da0ed421245ab82c6347c03d8d0b03e20bfc17a8d0703e6074c081812b0a8a152668d83ef1351058e254837f03e200fc27a84fb0b56341c0258cff093e11dc0b189f11a35058e01f85ab1a0e012c67f8477095213d427d837f093e33cc68582ff05da040c0b181d103ae34ac2a481cb1a4e06745478083163d15262dc9060870b17842dc82f505f61614870903b208e1acc14f4163807e16ac683804b19fe12a427a84fb06fe127c3eb816308ee33cc68581f105fe0bb40e58d27033a26720b1c2ff00f60bd40fc803f009633cc685800502c60e140cc91911a050e168478d13072e33fc23b84a909ea13ec1bf849f1611058e17f807b05ea07e42f0803f02c6012c67f847719e6342c01e8013000a005417684ed032e07142c88155070a47d43064385876a0f4c6898027072e01a43ad875d0f9e1f242a483848faf00fc0258cff08ee12a427a84fb06fe127c0f889ac8b5712a403d8d0b03e200fc00282ff05ea13b427d815903a607cc8e0817702ea348c687858b2252055467d82651a5e11ac22289aa884341847f78d2683e3342c0f8809719e507c66798d0b007e00f417682f50206027468d8cf70092011c0228d171a0e33fc2d58129025615141a88d1f08ee10843eb878f041207c40ae82811a65108668385ab05fe0bd40818385073e0e5c0488d231a2607d42c4915a83e3341c68591c102ee348c2c590d0839f157c2b0802081d7277c4ba8067132900fe0758d1b007e0ed46858b51229e348c8e782ff020a0bb40838cf31a2e02741dc8d13203a071468190af0332266201fd1cf1a162d44075914f1a4613fc08284ed020e33cc8de8d03203a0f8c689803f0b5a178409b8d170c46073c1f78cf703e2341c327893116d240220e7c64f18fd00fe68b8395004e027408381031a5618ec1f685a5007e108467b87f50fe602543e3882d03a2073c1b451bd85da0bfc09f81c519e6342c0cc809d229e345c8f689999a560fb44cc44218c760fb4210514f96a2404c691511b8cee1982870c13916d3161417d84fb0bc240ec2b987030dfa19825b2c6770e592b660828035223503ae5a88d2323da342c8e782ff05da161407581c50baa34ac0838105203a0bfc17a85b30b6216bc84c8d0703ea00d40ea8ad921c247e256cccfb1a66345c68984f509da13ec68f849d08d2110c23a8b6481d7473c56c858509da13ec1e9914f06ea1844309856323aa47440754ad9a3da33cc8e785851a1604140838ad90c1e15b42b7856300422da48e28d0702ea47048de8d0ea38b342c8f691cf0b0a2b64307856305fe0bd48e24b6985fe0bd45b491c59fc207e40b44b699a560bfc17a8d0703ea07548e28cf7012e47046978d1309da13ec01a8cfb08de111c4d54ad99a2634ac2c282ff05ea13b427d91f72386341c0fa81d523f646f48948d2f19f611bc2238ad9042a2da28fdc5852386341c0ea91f99a1e0bb417a83510c720d0c5a451c385da0bec2d985d32296470c8418687006a0b1c13851f78b0a0bb42768d0323f205ec8fb51f98b6647028fbcd0f0ba61c0c39651eda39e17848f68b511a4547d68d6872ca3db16b430f500982ea343a5a8d1cf05fe0414176810716a240248f691f5203a071484751f5a19a47ce68b83991a2547b65a88d0b020a041c8f691f19a360e8c6895009a01247ac685500996a2342c17f810505ea041c80e8d130732345c80481f902ee4464683500985fe0bd40838103012a402413b51ef8b6e187a847c58f211d2d468f78d2b1a1618d47f08d2b05fe0bd467b81f903ae2d4201fc051012e0fcc01f51efa39e178468581771a0e16e430f51eda03a47ae0be8d02a3d300dc34d508f87a6423a8f3c105006a03128f2c5e1208d099e08284ed09f6031413380c2a3c70414081848d01c9478608280c4a3bf163c1e98378a3bb16142ea51dba0de1cb28ecc6850e59426608281072131475e2d985d4a3ab))) (q (q (ReplayFast.packedGroup 6 0x20465651ff82b60ac470b51fd868204c240bc33f102d3ee62588fb8a3f7033c09251f98d72038414f51f7898e12fc66051f5800a05920b6d19d02da059402584a2a3e701f405251ed846a471c7d9871923d947c603f852f152532a611b826e96eb2dd45fd45fd810232a22fdc77b0211152e2fe854b0bf547b611a8fb306761c6c8214cc39552330a8f1c40b23c547ae1ff8ca69917105c64551e3a16e01fc7e04fab80c63eaa8f0c40b0145073617981cca3ab0c344d04b7582b62dd28e8c32d216d473e27384f707d1472e09f8272a26304f4898517f89ca45fa8e4c71b031e0c128e3c32302921a2c1375079a0f22cc28e2cb2d209e29e27e0cfc10f15470e05191c18eae1e7279ecf3d15dd46fe199811aa37b041411b8816a29f02248a751bb810246e61018061209e46be3bf8767013d467e3cd877e9e7b413c51f4f3b9e761c7c79e50fb84e62d0423650a78a2617dc85342eb85f20bac17f90faa2eb02340fe5169881602928b3c2f905d609ba8a7c0870041198611c8660a28709bc138803502a51f0607c87750f8144c611b8020a2471a2c385511d8322008288cc1f5220607e288bc19103f943ee7e590fb0609441e018910c97d32fa40408b42a20b1d9c052416b808e05aa881c047210529ae53589a1190542ce1828fcb031e15ca5adc32321652ade55b8b5b00fe2a5255bc07d01022ada3dcc7b9068943861918255222d42f632d85729f6b062c19180231f6a071285bc07f0a5e046a859c1c7215f095418250a780ca424e1ff918aa11f10d42334fef8bee3fba83dc18f224504060688100a0f3413c53f45eb831e17aa673c73719cd41a60189104a0c3035c2968118a0af13dc1f0504f8a2e469a821c5732012058414e501d839207340c5822ca0131acc35b85729a8b0abc6a24fef80ca069a3f5c7eb0f393dce11a91029af3019416d4d45843a0d126a0c41d20f12c262918b089a7b0c5c8dc43fb87f646ba695c52d237d340e189916899ef011485b4c7f862e2b623d9c3250f6527c618d89f0956301348f146c58b62450a015c02b1561123e24786c496d3162c0aa4b5186ba41a236dcf730d9e1b7436d8f6a933309744cc4b418072441a58fc321233d055e01c815696131c5c1e983c920863f9a56cc51523752b5e28a877b23752b5628780b906360432237c3e107ca13dc02f846f016a0422554c511234d268628a89a088ff11fc08c4a93823645140524a8f8a5a034c08c4a8b843621323d9c6870e55014e0fa81f900a61eca541c32322ce09ba4f8c517021d272620b80a2935b145403180a30ec21d8c3c287e51506046a4d4c60b01992686031810e87b70f3c1ed8500933b14bc8018116819700bc84980ca933302b489c49958b5e1bec2eb497b9b6a36dc0bb8dc092eb36d40b78db292e3034c06a8aa8894b041408384a490eb17848f7485d800a40323f9c0491fc11f5602390528f9f02ec05c8970894b04dc018802084cf0f4c80c40239a4e008c13380031a16348c0e191ea84cf099c00181c38062070a133c75f012b470468540239a4e008c04a40a980960392011c75f0046347c1338cff0152099c67f8d070046347c2c284f505ea0bec27d87c50fea434425082a51a660a0423c8bf484cf341c25282670fea1f1601a85aa84cf008c68f8585020a13d427d810321a244a46998d030b521fcc13c87c51a26099c3e7802d000a0394239849d0b62174c3658703214e34ba3e2c2790b0a434469985a92252340c68f8105006e1f1406280c31a5e413c21f82410b02194c339883b10120b1c35687d508ea345a3f9c4f509f6040c7fc80e7009a1272252c0231a3e0bb427682fb09f633ec25285dd0fea340c3e282751a5e11ac222824b177d1f1638185d88bbb00e42d544a599f6008c68f84ed09f611a46898443094a17740798d0e8bbb347c2c284f509f643443818d330ba616c468b849d08ea32f2252c7cf0046347c67d844300560d4c68381350b0a34bc2bf84a50f8a1f2c420885d21a234cc2d4904f0ca642f4336874b04961c742ee87f31a05217617682fb0fea09c40dd914a8f9f008c68f83970eb6345a04acd2709c602521dcc1c107b201d204ac0950707343c3e78d22812b008c2d580351a1e33ec0798d1e804713fc17684ed05f6472427188750b2216ac0dd8035006200e40a883e304e20e0c0b1809500450e0e3ae87012165058e6918d0702f2343a011c4ff239213b443a85ab007200c41f18005027e21744ba81630046346c8e38cf719e634ac1dc83f11a4618cc8f8838292eb06ec2c891c30c2521d627187f51a1e1f3c3af8d228feb340c68381711a1d1f4e3e98d228fe706ec30747d78e0217623e9cd0702e6340a3e7c17f1a05070e2c881c302a504b603f812c8f9303bc6bc475f8b0a475a3aec5850c211d6e2c28818839f041408381ce8b5706ec8c845a5808a3f822a4c5952261138e08182a2884300cc1ea9056876f0bfc176810700e201d401881c6870f071c27f84ed020e01d4037803307c102560f481070206011c04a4385809e44621bfc7bb0689075e4d0897a82c733dc67980991a3504b627f84f509da13ec6a08d4507da34f2042c103025101a6382872c80a3040c0954003807e0014685800319ee011c02882ed05fe01a4028803f000633dc0248047008a16146838d0b05fe0bd40ba8d0f025a) (ReplayFast.packedGroup 6 0x45643b880b5246e03ec34684a921f549862c5858704e548869108130a41b14bc03f840b24194886674922124c149ce1098b2e81bb03748c25271843a084c57d4c6b880a31aa937c58d0c1d49b609d813903e91f560fc87d503e949ae136921502a549a62c8860ea4c34984098467b846a1a2c33d90428d571c6c355523b80fe102c7e0923aa4cf158c307526581ba03640105263a2a2012c0f9526183be497e18e9004a23b0cdc18e8fcb04e20c1405f911ca4770cc485b51fb805e00c413951b984260884596515183f207cc2dc9082a0370c948c44ce78a3e406a363c6c71442018c58b4adb99ce33a20efc131025e077c15382cb2372045456d8b31247a01441a78347058a0c9438b91510a46033439685ff04ae0c140ca800f02ca38540ad8bfca2a348f403a8d9d0d8f01843634b6780f647ea56dca2915b62d9c05c8aa922a248ea92eca7f0172331292dc43b0a0149663c492578ee203e28fcc33d23f144f690a913d04d94856136859504e1339e6738c4288ff14b4258847e97d3144c2f8872496e309bc2c8914283bf077c53f4a6b867204aa0efc131025e2dc45f4832503be0454395872d0bda148c5358b3096e304bc56d8b71043601845f4832503be04543958b670bda2aa43bf879b034a04fc13782f1242929ae18b8061040606245359251a33e069a5f4cbe914fd493e157834497d304c46748b77063a077c18d924f00c2080c0c4904f0efe1e6c0d0813f04de08d45f451cb858603f28d7c4cb1f612fa607f87150636493c0308189209e1de43bf879b034204fc13782310f5e0cbc5f44cc3816a472a5b9c5350249077e0ef813096db413c66141df94fe46e4349812f03be4804598925100c2080c8d744518a2202e4260845083bf46e40ef83390d261a1c18e8663025e2b6c5b98b6700c2144405c8aa909821dfc3be87670ee21fec5b6853524ae049403d835103fe027a92bc0cf01c203e41598b42a4ab147c1f052538efa1dc407b524d858603ea90ac22906a146e653f8b77249e48548dc8ce8958f14d407081248f3f0cbc5fe41dfa49e2ddc349924d158e29fc03e818904060c5c0308ce5198a1444554884d0ef21dfc3cf879b03be18b40d3525195523312535c317155229aa927c12f166148963c19224a49b0ccc563524b965e018453e524994fe018459852479c2e37f40bf8e20a48b13e42758468a4870184920c77f0f36069291fc77f00c206243cd81a0a47b08241098adaa4772d9c5b984c101f948e626e87f9089948d61ff8081014504be0978130a45727ac0535227a2a203f28fec51123f9459e8b38e34a41b0cc45494821904e2082902c511061a47f605c810ca2c70be412d81c699c3338465f8a790566130428880fd22a2042a0ded16306a104be09781bd064626a4112842b19ca088452d8e30837b06f41a781bd064604bc4d482c523fa46540b2800f000a0fac038842b242d47f691381bc836b0c8c12a81b4a2cf37fc0b98e1496db2d9c5148b6d20eb02e48d041bd864606f45aac3370bfb08941a844638ace15b430f41bd82560ce40819235025e1c5c19189a924562d5411a91fd037a0c140d68b770bfa118c8b3811d085633066dc8d9f0132390a231c235053a487c08e80e108c6385c72581db1b7117f611a832304de33048b3921b023a17f2660c235053a487c08e80e120ea17f616185fd24192d565aa8b7717f248148ca92011b7129ee66080b914f548de53c80b9197d2fe61588bf896ab04bc19189a9022a1a1c3d991fd0376070411b8273018a00140b2920516862d5451482b100c6367a91ac323246704ac19c8350a46314d406f8124a4570c8c34886070e55486e2d985d2a3fb0c8c34387b3037609ba765c00f02c926b620b89ac952b018c08543eb841208845b8412f87d62a5419b812e956f0c6c4d04aa5a4561e223acc31b0eb12a5609883eb068e0fac19a8ecb23fa46540b2804b066a0ce454a8b43154a01f49184a95952a2adc9184a95a4362a52918c2091b6d198621c86b10cf61982765c3eb066a0ce45fe91fd24622b1c5bb815b00fa0824765523187d60ce404851fd86920faa23fc43108fd0fae1f591fd188548be03f9168a45b1d3c6745229873239821f5cce907d64886165874ea43f08d414d43eb87d6089490f43eba3fa0fac910922918860b140b2804b245a2ddc5fe8ac7041203446f3522d82ca012c8ca81250a6a2ddc5fe8cd5041203546f3522b8ee203ea914d1fd18860fac9109227858a2ff49138b7697d32fa490752278412056c70a522590b61c920dac1b50609488e71d871f1c6d488609883eb243f0c8c1a8521d9a1a34440c08d24a4370ac40688de8a42f36dc6ce80991c612fe61618bf8a4170be40e243eb87d6482a906cdb31b7205fc6e0520b8256485c905920d22cf040c11a8323053e16f40b48011000a011c09284f30a6a0c140d6916704da1954062868d0d7d483690b920b19d20374070829920561d3c38586630d1a335453f8cc50a2e2b5405c920ca43316f40238168a42f482c8ca9213242b48045bb521397fa0ac46dc520ba41604aa780c0d51e01484621e8500a41f46bc4f8520b99d2040c904920b0e9d48368b991a0a41708d414e83232392471c4a88955201148269028b76a40f1c7c7265159863645643ac5205a3fe2ff2901c25906091eae3d58778a403)) (q (ReplayFast.packedGroup 6 0x148c5354ac78a2a424a53ec5ed233129ee190872c94d7181434187289443148c066872d0bfe181488047a98b6215ca3d3c6850e511e5e002808e8eeb01ec338c33d158d17f68c6919f15b10fae290869c862b01fc695424fa4ae1df20eec7750f51068602a81dd049e07fc0d08bc714fa2cbc9258ce306260aec05b814102121dfc3b387930f360b6c0c2863f0349068612781ff03ba1e5c15d8a7f0f021dfc3be879b0f4a2cc418a81a0849f077402a87a703ba19c41278a210576084c715424f83ba19c43c0877d0f4a1dfc3cd831505762cc410981a18282018412782e3034107761f581dd066a0c7c2fe4a3f83163f240e3803116d128d611e867920991d963c8876487d733a453f80551792145c6818b7719ca0fac3bf8767195a02048b44999816e456242cc58b03911e9e5e382bb0f4d07760ee81308ceb0dbc2cc4307817a466a154c5870d3d07760ee8055063e0d344cc81dd069a0c7c02a8307146a28fc51082a90426050478e9155231e3cea183c1dd069a0c7c183805514d629ec5778f3d04260504030877f0f36068417188590ce929ee0ee831f069a29ac1548a7b1c551e0628b8d02849f05043c0871f049d29ee0ee831f237129ae02a8ae7042629ac7154a798b66440a514c6890e2526665e38bfb05521e9a3d6c3130a2202f408647a7978e49cc597924b02823aa48328f1c8f3f0cc4830474f8ab21a620eec13103ba015419b8351044a1d3c5e38a7d17f62cbc925823305520c4c0a080b705ca04223a7c1dd066e0d4411281ff0e9e29ac3cb82331662050453f8675862a19d4827479780aa28d45738bc500c2413c3bf876705b6102c5d8478180c24904827474f80aa2e1c51f8bf715de3cf42f9814124851b1e01c910a83bb07746744675816e0b963be87a5049907765fe81dd16ee1d3c17291fe81af035c29682830f5a0462172d19d02ce16cc38541dd83ba198c1728aef17f628fc03084d10be62fda172c05503ba0b94331867524e21b1c3c08bc7165e3104119814106220cac1a28fbf049d1e0602a86c70cc619c453f831504661e0233ac663066e0d440ff867504660aa43cb8b2f2496338c0a08311049e1e9c3b3879b034a190c16d47978cc619d418a82a9046629fc3c0cb31028229e4827467580aa2f1c51a8bc515ce01842f984d085cb04c40ee923d24660d2453580550256040c3c086750f2e0c541728aef16863cf451f8141247d1e5e597924b16ea050475390651e350b9633180550f2e1e7c0ad89991ada28840c482e48ceb059c0b286750ac6003c0ca499981fe056c3cf8d7105ca061c1828999016e3b823c0c055178e28d45148b3a85cb0c5438a823305ca1e0483c4a79a3261df2535c05510b128a657391bb1761216615882bb170d07760ee81308d8f1b1c5c382b517ad1b1e15482ad172507765aa8a6b06a207fc09586c7030e06c40ee4797967628a418a82a90466145c05b8d030e433f8c12841dd99d201545bb879f17fa07748ca92012425077638a815b17920c5415482331ada3cd40ee87af0e4218ac3bc8d0314f11b1e02a867524111a4642c87811a0519d6081919502ca012c092801109e644ea338c0551791140e344857289a3145c18d922513e109760e581c703cb00c488941e38032002c03841df806200bc13641a38cea1534338412f8616068a090c30b034d015602a813081bb38c43248e3480ab04bc02a91b9069e048402a80dd064a04bc8dc811505960d3c03a80cd07b213542818b6d1e8504869248d9c81b30014062405580aa037409781df066e01441928717046a0c140c886ab1f9604ac3cb81e103c604540f2921f053a2b1c09080d914b61a442b285590d6e10f4268850314f6148c363842b04ba3aea53dc7172332140430883cb16da39ba52dc07924d51e5e19290048d230c9400691ad077309c401a826e83cb44ac89e405581ba0c9409780550e5a148c3638075085609740f28eae84bb296c8f58c9283cb10ac3cb8a5b1b490156097924901ba0154343825d022a07945fc925d1d31079606e81df066e0c941a8805504721a1c348825d03ca2fe408a83b909aa140c5b68f6283cb2fe406e8115064a04bc0668c9500ea1b1c81e8fd11d323ac475b86d514f5015606e8325025e01545b8872a80ab077c19b80dd064a0d4434380510e2e0c140f28115025e32542f6805524922fe45fe8eb518da18dc2168eae992b2fe406e8115064a04bc06680750d8e3ad47598bfd0c5631b653c8cbf01723382635c3250d2614843984055a27a0154011830498b30dc40608ff696db2db4653841d18b12db62058c6a8f2f0ac45fb4503a3ee317c2608c6c88df0afc1588bd681bb0374674414d8c7a34a206ec1310256077c2379221025e1d3c11a831d058a0cec08186ab0f2e0374281914304de09c42af814d12a2078488e8079243d2546698871f1a511e5e9378b708cf71e1406781168a070cec4a889550cf511be0988ce90e9e48841a781ff025e43ec597924b14fa338c18b8cab08160b6c3b187690f2e2db48d3810918fe17b43468503016a32541398b41085a11ba3cbc3170ed21e5c5b68109034a1a3466150fba4420d3c095812f03fe077c19b90fb1662492483c8cad0efe102c8e2c76705b543ee0978b2d17ee29e487d8061019e03549078cd300f62dca87dc12f17ee29e48e282b10efa) (ReplayFast.packedGroup 6 0x18ac93687d11be9281e72d8e0f072e05c47348ffd1c492796724862b1c95188671f83971c8113a67048e7d1c6605c43158e1f1cfe07ac31041bda47e27941108a07037a49bc58784e91745281e365834d247e281c15d82b1174643645f14a07a47e39147248e011c7e393401684410c560dac72587cb1082068c0a08b0f044a1882274c14105763c720b4c1690b0a162c37e86f50df613a492149bd9c3a05c472146238c46212c0b8920690971c7c70846238e3e39747138397218639aa274c71f1c2239340b880f11c4e1f446fc4293846a43e20b4c6fb0dea1bf42c585850b12188c92584e9044a16bc936919d02d240ac35c8011000a0c7c936919d052609bc19a884b140e04ac93687d1024a10b427284f11ce60f84206484b8d46049c061846d15d226f45d08bc1167a2a7c5dd84ad086201f481944e98df61bd437e858b0b0a15742d7884b063a09cc13780ad046a13a493687d1210642ac00286c9018a14c487544e990961bd437d85850b12188c503927109d210b492a840d1ce549c69388cca881b49cc4f1840d13d149ce20d841518a949c663a84bb2485212e37e858510962ba615d8e48940f0684503484b8df61bd42c285890c4649c42368ae9137a212c51b80611b5549c637d86f50b0a188c5d08bbb097e490a937c31d22c60d42936ce0d1c9205c4711524b9c1a39240bd92228c4716142c586fd249649742c2858b0ab61bf437a85af0c45147e28f84668c47188c32292231d271c7c3158e4d1c223a4c0b881eb1c4d188e38f862b0c463a4a4efc419083e277a92ece0d1c9205c471187d101e237d292bc6b92155492e2c286f50df6490a924c71f1ed5491e00880d8837b0c7c0de52439cfa1c7c74051658a324592920c10b0fe214ea91fc3210e55186e2d1861aa47b0ac407d50878a0a149484391a09f6314642648fb08d5f1d643578118a46f340c3578a8ea45b16c41c55225899a04aa086c313021940ae023902a952b145454a4a7f864e29fa8dac3132369488617f80230bda0bb40e54053a4da014a7f9c04d1fe5484e81f8e32a42339541d18e7aa41f09bc838826ca413005c062520186520c128fdc18102f6382a89ec589227947de22d8270a3d70cb45474f4980963d228dfc07d237d025e90b8097013636926c9c09d1b2547660268ff4a38b003c002806ea38316fc2b951bb89862c428c6ce33231a36fa8dcc7d1093944068808e32a3371a2c0a48598a25739548958e7aa32739ec0bb8e1ea31b025c6d35169864a1cc28b1c2f105ce09ba057c0af018945660b78e1ca27704dc89d505fa3f641620efc1df20bd4556285884ca0c3121c0dc83e490e721cc20688709e6b418479a513d80660dea89dc13b038d44ae1cc8e62a23b27bc20689e6a22717b40115103a0320dd43a6859304e5440672281811cf543ee8a185650d2d42f62c3858b04dd42ce25e8a72a15f367c715809d1c85424e191916295af0c5c1088ad6a0f30c948d68730a0c341840bb81811c2d418671081751c8d4136062926a847308dc17e8239242140fe70f816f1c1128560318a149d6f098c75b44e989d213dc34a858908cd40f619190b2a00b1da463f4fe38b1e0dd27e8c2f105ce09d250bc06500c2285a7dfc25f215d3d8e7b18fbf1c0205cc9234fbf9ec605e49234f639c16391c0b892469e7b39ec70481731c3d3cee2c986969e6b385471a81791c553c7e7fa856508793c6e26284bd0986318a75bd01904ca11b275ac5650ab21a5a756cead033e3c7a281c6790a051e9e29087a69d63019c2fa924118fd17f603385f50bf93aa61a78edc998b040c662812494fb13b453e80229d4f148426d872c99d312e40699259151d33963348720972705045c94aa581a62a9234cc5950d31331618280b1852a02c264bd11302aa16443954797800e1e5a621c007000a02325fecfbd217a14024d6c33300fa26b25e4c5930d3d2cc611f830494ff181c341872a8f3345548c787288e5f0cb454940b18162197632e823e81af0cc406b4307a38a1dfa0d0c12b00aa2f240d08c4306122cc4672822114fe0c1c39741a1966233941108055179229fc18981a1060f26a45968c968343339411081a1245a0a9c53f8ce90a2e01545e4833905922ff44cc8233019e0354172830719aa04fc66285350866132c09284a10f321bf40b59166966301545e48b3119ca49240c2c14104420aec0c24d7182e639c26b6c07d15252cb60318417245626823cec53520e51e661a781a08f2305045964765a2aa463c39547578d7203920c2c765034a1e643ce87910eae061432482da8ecb18f432181850eca0b6a670c42b1c0d330e1908b2f866a2cba577c32115dd32fe1848250995b03842384cab8d6210e424e4ca78b7640fa64ac0bb2341324e26380fc83bb07741284c6da382069a3d1c7a304a13106155825097f71ae4265870c97f340e434f4b65864e2d925ebc32706091a262c9869c8ceb1a2433a4bc7838a17842c8860c8e430c4c39087ac9763005c008808e85070aac1414b879fc6340a172c313016e0b946814b77805e030a183c3130f5a3f8c183465f8cbe10ec11f4b75847a0a725b8c017001201c25b6c01700e10fae32c83ea9393083c4e44421884211a24d4c32713512d0e35c871096770ce41698350965f0b241a84aef8a424762390c0bd0e412b663b4810894d7)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea469285c5009e345437a85b71a5a13cc1ae813709d61c6c27e83030b2e329c69a85ef1a12121c21f9019076a1b1c1208b41032e1ea4692874b0aa615542d08d1d074e18cc690845b1a621b3c339883f104e17e435645a18e9615540278d15026e165c2f78d09090e10fc36382410f5234942d08829108217340bc86731a220994698474b826e013c68a85970bde342409a86f50b6e34b4279835d09d61c6c27e8303194e34d42cd848700721ea4692874b1a3a099c2d08d29104e177c3da86531a6244cc2a48d1108b633f40798d208e9704d4243843f0dea166c3638241074e348422d8d310d9e194c339883b0e96177c356cd2902ee177468645a18dea16dc6969019076a2d040cb85970f52349418082ef04ce20740e58d2913ca427a027c35d0e360c0427e8719060613cc17b84eb05fa04dc02785ef194e15cc2db85a1009a012468082a503fa33e46848d351a5a0a040ed8b448b432b5c09b804f0bde0e9468481350e321c6c1ae85730b6e34b427984eb09fa0c0c6538d351a42166c2bc8353071a403c68084730502155c2e681791a221a6469886530d5a211c3e685df13b634a22abcd0902ee3432027cad7074a00f62ca85910ab215e41a982f705fa09dc888803d009a013c6808d091a4234a46988cf90b422a7c69685df03b6057469a8a430536212a0aec1350ca60a042ab878f02b92b5e69287a9826e162c3d44a9f8e3647ba425c7190b76212a2f7c71b0e320d748e040018bde00043e64a83890e11748fb4a538c9a18cc6bb4a438e321bfc5214a0b8e321c5c5054a438b76122c35f4a0780720c041778a068d331c6438b82650e0a1a62505c2650d31281e89f91df0395280e8148cf68f531c6c38c835d0f5127b61ae8ca686d30ef41b449e988b61a5a4edc71b0e2e276a4f2c71b0e2e18a469489db837649a2425c48b0d9120ae13e86d9180d206e6908d15072e34623a8c2af18891bd638d8719026e0d6c2cb85728c4705dc6cd462183363a8a2bac5931f6113a62748a0b0bee27a2274c5f50be627b225dc26320c912ce05c824f23f9125e192851d2311079613281e4884b125c8b642938d72038a0dec1b9168105a60dc910682870ef4013882b1035032e06581bd0b1216142c586fd0dea1bec0a1816924864974311884b0d7205ec0b892230e3e3a4c0b68e2682d31bd437e858b0b0a050c37d84b3240e49720a1c1bd0b0a1bf42ba814303fe0a4c21280cb037a05a42c2858b0b5e1bec25d855b09d112ee15884b718761ae45ee4143852610940de81690dfa050c25d8e2a82870a4c21281bd02d2050c25dc22113b5050e149842502d216142c586fd0dea050c5808a8305762e620a1c6fb1c6616242c586f51bfe18840a14293884a12ec59c8751037a087c37e8e2b0dfa109414949cf84963bb23a8c6fd0b0a05a40de8425045e15d4149c2b5055a2f4c1498c088aeb3f544f244bb837a087c0b4858b032e12ec4e7822f028706f42c485850aea1bd43658e37028605042fa8e2d1c760db43a881a2939f087c1178dfe89771bec37a858902d206f410f8197097608bc71944bb8976188671684411c7512ee0cb822e884b032c0de81690b1216142c586fd0dea1bec3d987a714fe29ac394851d0976087c21286210e8a280c15a89ce94072ea41b285f5045e3cfa310c6210e8a2ee2310c2b502823c9c2fa8745190510962128745164510962128745162d109621282b50e8a2b9a212c365081e10947ab44bb8c422b8457c8afb15ea12ec1b28f851eb2091c7954621842a18845c88c1b1492050475846218c4217d45c68c1d0282106467046218c420d945c68c1d028212ec79846219f063cb425d8b92819706f40b485850b1618845018c150f661e9c53f8a6b14862e2c6078af3181602f40a080670bea3b7c0658ea494071bec37a86fd0b1616142c481bd0c421e443a282b518f61e9c53f87290a3a317c58589cf82823ca479084411e491e4663d87b3174918860de81690e76305a149c235238d06f663a86fb0dea1bf42c585850b1205a414981bd0c420afc1588bd90d7230e425b92428c43188437d86f50dfa16142c5858902d20a4c0de871f1c91188637a86fd1c9912ce9248f6885271ecc3d38a7f0e5629ac394851d052630fc60f8b9515fa304c6188365028212ec79542938526294c5d08c61161a315415a80bd0282019c76e80cb1d410a4e14982b5179d0a4e149832b0966273c310879109762eea4e7cf291e4211045368b2515ae3212259cf591e4a12cc0a08b2506ca2c62259cbbb06ca2eaa149c29309663d623c8c791178912ce64c836519950a4e1498bed09762fda149c6b905262a7c3108bc109662f12310c1410f2212ec592429385ce0ba41c990c3053506f60b485890dfa1bd437d8c4718e60afc72284c3096e12fc6718cd922ca33220b4c5890b0a162c37e86f50df648fc0b481bd18e60a4c7228621098612dc25f8ce319b2273c664429385760ac45e68293180106f637d86fd037a281c72249cf8922146423341bd95d21bec2d786f50dfa15d42ad858b0b0a16240b481bd247e2c3c25b82b114061ae44e74b0f8df6162c70486fb0b5e156c2c5858502f613a2574c6fb0b5e1bf42ad858b0b0a088450384e91c892a7e79083971e45281e37d85af0dfa156c2c585890dea16140b48575037a3f544f28a0701e2) (ReplayFast.packedGroup 6 0xdae19b8d80833306647604367872e0e7c72b428992be1ce44b6427d851209f4216836686c3148c396427d84fa10b4144c35b06ba206c1b0827d06d60e5c689828887db0e94732436b86c209f41ad835d1036345c144436186b60d7440d8d1f06ce0a261af836105110d9e1ae835b1caa398c1ca8e6e851f203c3b8923c8513150c29f850084fb0d741ad827d1ca20e6c729427d87420e5c73041f5956e0796031916083ab149c4a241cb816a1d620dec77d0ff6112a0b4c2891ff505362ac85630c21013e73d8e0902fa38ca021c17d007a05fc79c403d9eca05ec7a2402b8a3a29ea000c00100563472000c0010d8e165c38c8717029a44cc1328043009e1b2c34b803d02d106be35a849c809f000424380010d8e0534346804f18f105a637886ed1af9010e0a680010d8e010c346816904ca35ec37a804f18f21b643778d8d0b5e362a0d1c6e1034505360008169029a165c2e284eb09f211ac24341a38c7a42fa0c0cd351a4211d468c414d830234940008b4104ce0c041778597103a072c0ff814c830300040b486f5009e1ea468882fd05ee16bc2d9829d09e613e424e8d091a6a3464690827d08ea2f820b4c0010d8e0bbc17e8a830056347402780010d8e099401c91df0e2e254463d414da0320ed400086f50b362d040cb804f0e9634c40a6871f0aee0d9c410854a8087121c000403d8b421762015c001005600f42cb81371a5234642ee87a9030100ae015871b00020d6c38c859702d2411c37a85b31a4a34b4529804282d3000437a804f0aae0c0417b8d0d1a1234942d681f51a5a0fb40ea8b4e807b00042cb8137005600f40c081691a3106066868d250bde0da20b4c02b007a34946868369007a349431f80010b2e0d6c38d8719208e34b4021c3ed196500f6000802b0dea166c02785c30f5216b42d9803d0085050e1f783ed1a8d010e68c8d0d1a5a34242ef83ed03aa06bc021403d8c8e18b46ba85ad1aed00ae1fc81bd0001009e1f88d3e800305a40008d250f523462000c001091e2a7c69640018b860004015921d08860004247802b0c5216742218577009e3444013881f0b9e1ba436e86f31a620dac69040279a2a110c2bb85ed009e1f1c41e802719ea06e483490650b2a00f41208d310de611044a881a28057167422186290aee013c0a1881f0f8e34340c08d151a62009c0158cf519fa06e425d41818e321c5c2ca91330301050e2218577009e173c3658a0b0dc234c2000cd15091e167422186290aee17b402781430aa633d40f28d3100021f1c40f85cf06d21b2c367828f1a6900061a9859d009e00ac67e85c5007a11040008d3502ee200c684455383fe170c90e448f82d23462221c1691a321ea46928ffd0e960da60bb8d0883031a642474027804e0da20b4c1691a4a15ec25481810d961b9c69885950aa5060668a81810af612a438c87171a22110c2ca9133091f0994922869e888715ec254859f030234442bc804f0e3213ac27c8467088617b42c885c51a621d2c67e844102ee00ac48c8d090f8e479440f87b71a59110e2bd84a909f213ac233804f0e2e34c4220895118c906060b4857b0952013c27e84eb054e05e40c086f3243a3454684874b13b6123c2ca913320d2491467e83e919ea110c1de8c52891f345415384a909d613e42338d31088203c46318d010fa21c3a1b5c1791a1244cc69a8cfd091e03b4680428f8e3216f414786c086cf1b842e740018af2194c36785cf103e1f1c41e836b06ce19b40008d288af715ec0b48d248af715ec696871b1faa187c2dc86ac8e9734a44ed8d0c8d5b34240bb817909fa13ac38b8d211a2a343468889db20d21a6469483e919ea25441de8c9c8b8b00d4893457b8b8a15ea319d10510211716027863118e915ee0b48d8b009e15ec6c885c51b1e276c6ba863918e915ee02786990af6276c6c7862b18e915ee6be82ef05ee35d41a88639068631222a9c7190e2e44cc92286968387317430c8c7482d305a44ed8d0d0b16013c18082f722b6436c6968d0903ea07545a941699a5234542bd81690bb234c468a858b0e361c64275871709f204dc0e18d350b5e1bec2b984671a4225442208948838734c468a804f0ca6070c67e803516d209044a8879083871b2c698802b088e1f2c42089510cd905a62c587190e2e44cc3eb8cfd248a348434b870301e63442027c2f705fa013c2a9858b02d2406440d89951a6a456c0e185b31a1234b43198d290b8a34c43808699053a20ac68846338e361c5c30645c58c561c5c38f8cee87c734741ca8d14838740b42a941698aa613f427583e3090e070c4ed816907d1070e2a9804f07c6121c40d81c30a8a0bbc17b86330e0e13520e1c4fd09d6070a1f1c4fd09d61ab42e281c387c6070c1f045c5809e1ab440d85c50aa600d4894858b02a60bbc2a2874b037248cc098474b809e1ab440d85450b8a154c01a912909fa0bbc17b84eb07d216ac31946ad8b8a154c89491330dea42e42d7870d0bb117162a985c50bb118ce1a881308b8b154c02784eb09f2168436390371035168617784eb05fa13e4346846b0e0e09c22a9cd25009e16842a98d19073e15146904553809e168417782fd1a320e7c1cc8d211a2a1b1c243855308b61174098834f04e116868208d1c837b06f480c4553940e2d020dec4fd09d617740de83e68607177c31485f8809f)) (q (ReplayFast.packedGroup 6 0x30c47782bb03c60c4c00582a303b202dc74c8063126e26a43e442a3854622c4236c56100161a141bc846c91630a8c0f183130e2e04ec09e81371162018403188b9119624ac08183270f5a0c140e28769024e0ca40ff87bb068a240a458c1e311610a8e0f183130a3a26a415185330a8e1ec43e488b1816e36523e4c061118a234425f86f28f631e9c34283d308d90a8e45888bd016e018410d82a31d2d078e005801900de26a40f146f784460d1214dc0b91119076628e87a70d0a133c236846b23be42c2091c75711de22ac09d827b027a0074005875701860ac405b8d53060a0c4c07f823300261bdc14d832902723b846a8833f0246237c76281d903a61ec41bf46f78dee0ce448446f78026007414dc0e31dae0344460427b8016004c00e81030eae030c14d80e311c209ec45980d119fd09ee00e801302060a6c0718139026e09ec6b78d631aba353c140824b1b0635fc37b87c884f704e409b8949048a356c13d8d5e9293353413d8d4891c3007400981030536038c0058757018622d444788e1016e353c6a480f101a6355491288f885370bd408181390026007409e829a8eaf002c00e813d026e09bc136868d0189106609c8013003a04f419d905b053a3f2c35c91d285370a6c3ab829c850708cc14143f787fa0fda203c40113c6101c4f044018836106420089f2928b485c04b8d931b7924fe0328063144d13a62748997133e17c44d1493b8442029a438cdef1baa03b472141f983f221c40f9493586ce3942498c00f000a01c2493c2352309036e21d80db0941247e29491be9233018492891a891e746844798a8e88cf11ac8f48466922b147429885470f4e1a147d8848f006e477a08cd2590231243e192872c8c53144405e862888ff034c23f48f38ff61e2243ec1a110f923760df8321045d235e1938b6514fe3f9c300857291ab012480748cd8bc216dc2b9410fa072115434f409f813e27ac08748c985fa1c5c177800104da1a7a45bc53121a906be2988433035d0036006903c915f003483c48a9801a44c244cc00d1d4d140e0068502911300349324883801a288243cc00d229d0bae00682ea90e700348f64053801a014a438c00d23c9212e006904290830034804483f801a46ca415c00d2359206e00690508faf003482344db801a136a2b9c00d0ae5008600680208fa3404c00290de8f230b1c811475da1fa0a7c0b2424980021d746b28d690492352a3aecd59048e092c6a946f5800205f468246dd8e321c5c2c989e88cdb05f40b78d728ba3000418082ef038a425c0a1456d82de34222a9cca516de186466d41c383862d4a252c5590d7d123e21984c908cd042e05c810a87c729f4182438f80722d04887910a86bb17642d7835b819617520d2c14103490a2600684a5007d0756004838e825b12f459440158ff61f9a006c015001a04c200ac48f025a249c2a28014825b123c2a085450a7a3ef4081812c803714d48d8401586ba0d6c1f1400d8aa6003400a89550512006c57789a90cda1f444a68769097a20340ea853a8aa700542a989548acf08840524073866a01ca2afc2c52045118e19b82251fb90fbe16d88150a75003600a8955003600544aa88af07de00341fc8aef08c6253425e850b0db9118e1f787b30f22406a1f7c00d07f200544aa888907de22a446b83e18a160f821f7c01512aa222400683f90a1222bc46e83e1a34e0d7e030830684fb0c5c8fe4073858a448200dc9670e7e257a006c927001a00544aa801b0a460a2200dc00d003609f42b6855f06be0d6c1f0860f064201ca00dc01b0de901ce2b391da803700544aa8401083224fa006c01512aa206c1f78e73001a15b43ae400d8ada157c30883ef06ba0d6c7c58f7f1f2e0e6448788c9001a006c039905d10e10fbe1f786f508c50fbe2f685670abe0fbc2e8923f0e02123a231c8c9121e17d448f414386021f5a00ac48f0a820052013c39d1ca10056247854508c6049c2478015003614f4046812d1f7a251401381431b120fcc6a1402788c60d746c380271b0904b600d8015011a118c1ae882b116e2454096887090570d741ad8d1b239a344a1f1c3e31a3120a670391591c61209e1a78f62904305bc0be8e20903f00040e2481b90e6105420d890e8f731ee48f545a1863a168236ec945115e23cc29386dc8a9712f42a5480380fa080c76447918ada157c3c886108fe3149c29d43ef87de256446b85f512691f5e00081c68fa3222449d88af129a1f2e05c8a948bfb0c5c2fe47b780020c041778225038d1ed67e0811a8f5317d469e436b844a0daa3c8c5230c1d1e3e28586dc8e970c7434c42e5816e08cc1728ed502de3b4a2a9c553080e107c43c470f846a49aa206c40d0826277a37ac35b0dea39c41cc8e528deb0d741ad8f7524523e22379d1fd0172489a378d00510191ba61938fe68dcf0d0488a4043897a14ec3f891fc807b010c01e46dd8a761fc48da46ad866648da34cc2cb06a11a5e05b80f88cdb142c28388988c7f0ccc6b6462d8f0a46fa314c7ad22e611322f7c3fd2315173e10591668b430b1482a459f8e0611b22bdc31d0af5166e291901a88d31484234457b846a0b141384579846a0b142abc3350535154e4418409127d152e05c924089d708947f244bb8a621272247c27d124d110e34f871287df0fbc49885f711a90fbe2f885f31199) (ReplayFast.packedGroup 6 0x1b1c3468486915739140b88e08915308bc19f8899831607f2178c2f11f9922267848f1308ea3c32441c883016e02ec5284883945e02e45cf46d18ca61b4487b487f8b1a178c091400b8016233243ec00b11ad21e600588ae9083002c5fe483f80162262281c00b0a0520d600589ec9057002c44448278016220a409c00b10f115be005856e8ae7002c41344db8016210220cc00b107d0926005882a8277002c40941378016136a091c00b0ae500860058020807f20d4396400b827622ac09184190016092409b88a9007e237c104820b10fd092612481378246106409b800b063e0d4419a82b111f9092609184191a1a0d1c124417b82ea05ec6fe475781de379a2b4ce0d1d0a05cc7114561864a1a72210c45309a5048e3ab887d027610642b48561069e0d3409185d308411d5e09d8756915721f43abc9690e72256a091c757024522a61658122914b10cc26484a0913b0cfc09c4137826e38aa449c433099641cc92b849e911f42ac8dc488d8a461cc214bc14711510a4614b82910609222e2cb85c4910b1acc11e829e90f7032c51448738a42161c2c2872881d3002400280e8807b00f4703486f86760be411e81f887c710241f1486b8e3223220d7c4cf035d042e288810a902f040c40b43038aee0c0a434c3a32451025e03d8096811714640454867899222da06dc53501b5157e18f8b54891f0cd42af42f38a32123a175c2f305d5050e177814290cb180c83d484b80023412413c33b109508e617d8238900706ec83041b5800206d23e4c3191fdd15c600090e08adf0b1c439430180023efa175c30105d504e638b8bd6826f04e409b85579c0205bc70b42498492002a09ec0630aad04ee09d813c87c7080c040915483c70c4c4d0413d826215bc484813b83c61c5c09d813d064215c41a483e28c1f10f48a9456f8c1e15ba3d8c4170d333eac8ea466d86760a92307c497024515c609d813706420714005456f92b61d044b14557923e01f47e0403f863e04e42318225066e44ec124903b007d108609c8137104d0da68cb8546869709d4382826c853710c4314427b82e63422045c5310992151a00ecad90edd00660308108802710243f8400b8116002c19b83350672004c00e88d900322302045c00b066a23f200cc0e301a2237c00980190116200c442407788a60f72005c8d9001601dc09b88ef02823584109888480ef002c177869900ee15a42b085d680ef002c01fc139026e00fc6ba8d6102e635aa01fc139026e0da43368d668017002c09d8013027a006413d8321060a008c01f85ed019a01da13dc29b04f60d2c46c800b0032155c03784208aaf04dc0cf819d1bfd108609c81371b3a066c70081751d3d09ee09d813d04f60c1214dc02305363f2a172c1771c150a6e1a58137027215bc2b0860f24d90a4e7158dff02e2385213dc00b00260064037803e849304ec09e831f2276444c18241d980fe4782091c1d90ac2002c09d801d0ae204f43e480c302461a7c149834f069a0d2413d8305049223ba149c123003a002c3e480c3027204dc14988e905360b946e78dc902e2372a172c34706961082149c123003a002c3e480c303b20a4c1a3834b05ca02dc210c139027604f409b8095060a34342b68d4a85cb002c2b085710d3e0074061889d114a0a6c3d84293803a002c06182e5113a0a6c14942e5816e0a4e09c813705763804771816f1dc1048e00e800b0f92030c09381d90272004c09e829301ca2194210888b117e22ec28b812305ca22d4164855685cb04e415580d505c9048e1a7834d10ce048c45a4421803a004c093829301ca133c4428421069e0d341a48867024609ec447886b1f9602dc6ab442180260064093808d003a0a4c07284cf0a3221bc597887b10d213d4210854690f70ca41a38123111e23ec47c8517246d21a6009801d05260394434486f801600641a5831f10ce01bc8c6886b01a20aac6f4486b91f212dc47a4869965e3f2c47e80d11a01108627d842103e1219e09c813d0aad219600e80130526039400c8867116623ac069808d11ca01fc6d8429390ca13342988013003a43ac14988b690cb15a4009900c90c7198c12847c983b210664b4841912111ec63358dde88db12c437944198e76256a151c519099e151a14dc0b9017622320ecc1d90a8a002c00982a30ad213347fa84cf0ac20dec00e80c908da238c14d841888db151400580130ad213347fa84cf0ac20dec09c8137017610644378dd31ba237246e58dd5005a160c6a0891a8833374c6e883951ba90a8e0ec84cf003a002c06488e910f622740f180b70f6236520ecc8ef0016007406181d9022611b41518419016e1c5c09d813d03c621ec3d88d3702520c841828335068e048c47b47b180c2018c46889a91255106618981130e2e04ec09e80bd083235540948321060a0cd41a3812311f91066089871723fa12fc3bc878502520c84089801300320234488852f0d1e40d43d8886510d20b2420c47b1827604f403f90b71a764802236c51d0d0a11ac23690b085470764089801d0016030c47787c9113a02ec15187b08f932bbc09447b18e2e04ec09e8d5502520c841828335068e048c44741d983b222aa151c4bf1125076600e800b018623bc28e831303b20a8c43185330a8e11b443d86f3097e21ba236c7b108d90a8e4318127056e21aa0ecc01d0016))) (q (q (ReplayFast.packedGroup 6 0x11261fb8cd483eb08940fa43fd883e1054646435f86be413a1fbccdf0e72336a1dfc07d0666082454943a981a22fca1acc0731e92123a1abc52f0c32020c347875507ed0d4e004843c82430b848cf812083eb0b2c92f40bd864e26a41ba8fe30b261caa00ec59306e9005605e801d00290796190883e817b02f400a896b0e72257208dc68d0af502f623e88ad002a142c1908aef02361dfc3be87e90ff6252c05e81e51272148c80d872d11e2198c1d441e5915a005420981f5110d02f623e8aef0236252c3be87fb0e3a0ff436588ad002a142c2aa835306b2153c3a3885f107a02f433781e5089102f64a5801503ca02f208dc47d15de252c23e88ad002a142c1a983570f5a23c43d982cb20361a1c2f68523127231fc46d8a7f0c02257420983bf0fce1fec08d84a909561c341d5894e823722b400a80b9023511f61fe890a889f08f488d43fd802a1d144ae40bd802a22b43d680bd0efa1fec08d43ab8d6a1ac40914015802a254a1d4c8ad06a60d6405e844e86ab14d420c812483cb12f44a5411b86a60d64282844a803b257439f8964802b0074485801506b20d544a78925024e230c443852d01a612dc23e88050fbe0ea4202894281b308942d04015910e036426484a903ca0ff408d8015125a0ea43ed87f90a1e225a00ac11b07fa036426484a9002a0ea43ed87e5113e07d61a9835700c614541e0401587fa036426684a9002a07d43fe850f114e0eac45141f582360ff406c84a90fb1046e1fe81e501b21324254890d122e00540fa8922802b143408d80d909520d4c1ac8357163e00ac2f6866300290ff60f2876b121a0ff448e476b8822107449741f591be22520f2c0d90992252c06c84a903ea237c0fa80d9099a12a428787fd0ffe1f7c3c1876b12c224841d489a904fa07923b5c1f50a1e1ffc3bb80d90952144e05c91ca8a1f144406c84a911a107d606c84cd09520074451889503ea0ea43ed87f90756233445343ab86a60d6428741f5912a101444d41e591a61074463411b803a240408d886d080a241208dc0d9003a132448384a9003a24041a983591122144405c83a911ee112a06cc0d9003a242a06cc0d90236221c20889248237221c06c895d02362c7c2f6835306aa0d5c49288ad0a2a018c1df87e70fda1f743b583ab0c96029a08dc3b5023625ac456835306ae07d206cc939024e14c428d854707f2079406c85131142127a289c12707f210cc21d851301de0d4c1aa8dd32092394206cc1e512ba0d4c43b8881086610ec24988d701de233c6e880d92199235e1a98dea919f0d4c46b88cf2026001406280ef1ba1235e1a986311cb5233e1a98e569103220409385310a36151c1fc8011201a16ec45084a0910321dc09385310a36151c1fc81e512ba22041d783cb06a6144c06780f10942396471f85bb0c5619141a7861f1e81220609385310a36151c1fc88811143033c28948819ffa14c428d854707f2079425085bb201a0014093851b110121de7fe85310a36151c0f283c910ee12441c985bb201a004400283f9024e220628981270a6203bc44080c30af223fc06888c2910333f467d850090ef14c428d854707a607941fc812712ba144c06780ef01e22294250843b2092376c6e78645069e3732289c35506ae230c44388d712850796298851b0a8e144c21981e48fc30ebc09145138a62146c2a3835503ca144c2488e628a270d5473185310a36151c0f2843b1ffa124c289848720923a0c6f88e1f1bae0a0407688ff1c8a453479e451386a639520f2c3531a42395468f912e8237144c453851512650076492811b098e00740f28403080a22020f2c1e502360b041d487e10eee324c3a087371142255c05b88ec83cb046c3a088ee803b226c08d84c711c624f443b82c1061a0794494801d0e6e250200ec1151352239c46780b700c2007464948a58a6222923a9c75308f91fbe3498fc487eb00cc312411b910e25741fa87ef02350fd63f78909128625942998925115a23fc19e83f5129e133407086b90f3a23a44a54909924a0abc19587ef04460d4c1aa88ad061a0d143df87df0b960eaa1fac52b07e91fbe20e840b12251f663ef83a887eb0d641aa8357096e0ea43ec87ef10020fd45b3847c92070e2c8078559000a0de2477c947097e23ba47ec04d2019046e4618943065a046a47dc5bb04ed23e60029110823701fc08d41e5924a22b40f2888691db045447641e5882207921d4c35306aa0ea247bc7f90fb523be47788a091eb0dd47f185930e5123be4718946802b0efc00a844891d70c3415b877b1a050ff620783fd122523a625f88e291cb14742a346298cd218a2471c35306b206f628880b9037a4812470c23523f1237e28b835306b202e40de8ad491b345cc8fe48d186a60d6446841e586a60d5c8ea851503c9046e1aa83570a5e400c08d48d780fe2672289c5170a26225a468c0b9089523361a98965121600ac33184511159143e332850f0891232e29a90ea91930aec07e48c5863a412a460c8c1010201f455c48c196ba01fc54b47ab95b61eac39e874319e11eae56d87ab189d22fe33886be836706cc18047ab8e6a3132141cd030f560a0a45ec5ff024522ee15582af172d22e60178b6d018922de1e98fe2916b01940c4820323861f223f5c2030312429c3f587c8916711e423a8f08916331bc39c8c7a915f) (ReplayFast.packedGroup 6 0x2cbc09581030a6a197c09a86ff0fae15fe0f3889a826b0c7c0c58225165e04d2265c4eb11b6071a0b3c31f031604d60fa83370206197c29a8225125a079c44d849f0d6a44647ea88750cba071c004815481b704d453f857f23ae14dc06d857f070a04d44d48167081a10bc26580bd14fe230c32c80c7110637522bfc0db026a26a488a8537063e059c919840d085e15fc380872b037624da2bfc167026a29fc2bf86598f661a1c30083ab0e1515fe06d8135222a14dc18f8167246629f47b18c97037606b4912834900121cac09c8179995a44e20b3c0db222a04d44d4831f059201a4489870709ce13941a78167070a24040b24167881a14dc217891a826b036c26591150d960c7c239853702f21c1c38086fb2466024c21688e1026a426c2d9865902cd04d64de8e071c3a39e473b8e750376121c09a85a90ca6394c2bf8e730f93177c3e446598ce248920bcc0db099614dc48b842d11c205e41c284c31186247435c92250e1647e44688659179124768ce816520fa1c2a0bcc8e10a6e10b40bc491781b6445429b82c9122e10b4470891b232a05940078005244a0d1c1aa49138d622472473c07d124122c6458807d122522c655f80811539167e00b800917620d520c7c49d0941036e88a831f031e14dc06d923282eb390c0ba8e30898714dc4588c7481b714dc21680da81c72db407140db8126063c29b84c30b3e219409588a10a6a239c06d88ff023a01ac03689448b3f445426188e1063e063c597816d059620a449c86c72252167a49cd115063e063c597816d081a246a48ec6b50df224723ffc7110ffe1c4a49bc9bd1c0d063e0c790ec86b71ad41ad49339c0e24cc0bf81711e6d24ce7b281731e65096e12d8304923b20fc3954503923a332a0c7d115122e0ce429a831f098610cc0c7835d0f3a1276892849c831f10cc8db853502061c4438986b510f6140c346871b031e19745d88cc48987238429b842d098639ba497c2210b963d12496c2250ce21f5a495c22503160c7c8b884ea925338cc71580f31b9913c627284f107d124962ac90f49247157440cc5650ba9190640c84a28c6b3d1c3178f970c6a3e6a317c62f0c823e62490c07f16c1247e0829000898712f42618c6688873eb422146f58dea3492172d16710420b946fe46238c4636a20bac1751c3922ae4558e1e923b1ce466847ff8b2a0eaa3ebc337063e0f1c1b587ff1fae3f5435587d68fff0cdc0c59151078e00443ff491b9c6238740bb8e70855340e41544917869e445232fc4f90cbe0c12489c07f16c519761d5865d23912446040807d157508ce11980b7188124361d28e528087142c021473d921a1d1439e8cee8fb302ec25e87d90a7524366248739189d242e624873f1899242621984cb21e5241e1918fb6920b139c82b49018096129a44fd06b00f11a5634a889e91ff10cc24e804d20e523de2628c9a91e3099480e48ef8172322243cc52310f123b680c8e0691d310cc26591b691cf132c3ce88a189961ad445048e3890e072234ec32709ce10e4396869d1fcd22760c5889c91c31024200c401083e316a46fcc2100c6292a46dc03120b1233e4e088ce91af0c3c1868a88919f233c4fe481b820a496a035c81b00d60082469c7cf12ee02dc4dd48bb91ae22ec4698bda91af22ec16082b71711234e15e8b848ccb19945cb8c4b0cd630ca332d063173219945c848d1858e2382467ca0f0cd626fa45dc2b31175233611a82a48c07182430181229037206c01041799c8638740bc8e70918f000490141c38126070c73a48c39ce221a472948ad88721282453c1e908e1228e2ac869e914310cc28183ab113f0dbc28f481b9036017220dc41b08121054628489b894e225e7fe91411fb91a76303869c912b2254567873f1595225639c873515912246566873915a5221e508873514252206509873914190ff643b85fb08922bbc502853713520ff44438cc303fe29dc4408cbd2456042a443c4490bf62bbc50289a914ee220465e8bf5017212f408582b1244d220653b8063192103260088005019121de66e873f19b51f6681888c887fb1f641fe8cd28f6b1df43b888c88cdb0584336465b80fe1ed22fdc65b19b50dfe15b80b70bf50ae615c8aa919ca1da416f837e90bf01848f1465b940a1124098865b187a217c24b89a914ee2cac0308185178521b60308b2a8cb7336c32d8c3d10bf1d0466e465b99b611240988c3d140a324424b885f044621b417082df14ee2f0c8ea80b7056e1dfc3be879b0f4a196c65f8b2b0cc645e2436c22314ee2f0c28a88ea90bf0c341848a328cb701942fa81a68167196c059843c907f181c3008122900b30f43a28cda8fff3f5c11f413d882a04f23fec55d21b91f9e386835d0e251f7e49890528fbb3f5c59841b7835a06dc18247db8e7206823ecc41f1915112666f850f08910d4e38c902682bb0d4c1bd4015802a05723e6c0150f991f2600a90668eef0634415450f8e76336a224c449187912ae86780e48893112453b84ab0a1e28140938ac519b6329403f840b0eee157c1648bf5044248323bbc51715162caa255c449140a049c04880930aa62b142558dc48ed703445fa4755816e02e45db47478312080c0d3468f867e0492337c9eb0141155610181890f91153e19880d101721aba287ccdb0e663372255c07d00fe2d6223ec23b1025)) (q (ReplayFast.packedGroup 6 0x7ec91f455595de006c3238b29144e18343ba854a827b180419787b7031204f44a483390bfa0c5c1db915519da17b403d84c5233219c45b985210f5e033c66582b309650cbe59a873f166d05b600d816c835b299c20a8527035906a60d48a63035227bc00d8b1d07c6320218cc5f719dd080659c87db166906a60d4820112fe2a243f58a668403006c51341a9a22a43bc40a840d0402006c30687dd0efe1e6c45181a907c6155465c41a9862e062407f8a13131e27442fb8339065e0c640d481ff0e96270a451c01b081a18343ee8769101a1dd48dd83848eeb149c5904201803608045448a2712fe28643ba88b48403006c30687dd0efe1d9c3cd88a3062e35e400d860d142617dc10048a385922694548867123f201ec17480a303fe2cba40ac01b110e401c39a8065082a0c1c63f47dd93e231fc59c47d781a20acc08c47b7950a1cfc54347af98061cfc6034715979e1cfc5e846978bda1a5a268cc990e72327218ccc7f00ce49420d4c3190bee1c5463f80670ef21dfc26887af0f3606a20d9c1b319da1ce46784735950e1cd4544472b897a0ac437ac3170de51bbe53687d9146d1aee6bc90050ec51a7603980c68d2f198c91f468b80ca2852330c4c51701197e25e8cca8cbb0af434b4647882a4472317c4bd1945183649f897f00ce2692300c203041e2cd20b6c97f134a17f45064041916205b200ac041002916f64ba8db686b70d6c2ec45b98c8e18ba203c8e1080d08ce189823284d309a446345b5866a23122cfc5851fb50ff600d83fc889f1acc227457f844a497a087c593021d00562d480148a5312d484344cb82862d6a216c4cf12290ede18b8918870b142c29d437d94e602ec51d423f97a6234460441ad8a7620540328203246905e605c8b9082cf2cd42f88b3881b7198434581228037445400d8225063e036c0d689a902ce2cbc44341678a6e445400d81ad02ce26a40bc416780a2089418f833706a2062c165865f0256059c49641ada22a006c112831f01b606b459781b4835b445400d853700a2036c0da8225063e0cdc1a8818b0596197c3eb81672052310c0d6892b00a63f547eb85e1047e04e43064167866e089429a81670dfe15fa0d6c337044a062c18f84eb0f6e1f743ea417580460edc910416d936a263c04189f8826f465426540df8db63e72025c9b1010627d200dd115063e05d41c2842d135205b421985211fce1cb430081370b7a006c0d68091202a430200dc17502da10b488a831f0a423f9c300872d026e16f457780db135214dc1c2816501be012c00d416d81b610b44d4853702ea0e1488a837d02da06b406f9015243214d4039869c82db13540b6437d81b610b44d4911d0a6e10ac0ba8385222a29fc06f833909961e5c815837d1186279a12dc8a30e1505d606d8175036906b606d867101bd05e606d888682eb036c88a8179085a26a453f8aef0a6e1034217882902ea0b2c2e288d31ba905e688a80db063e14dc1a4834f085a26a40bc842b223a24da0bcc051037606b412d872b0f6604e400481790255132e3388ecb0cb9130e3b787710ff2203c8c3853a885b036c44041b5941a1cfc50840df81be26d20b5c6bb16e9037e50689f9131e0d5c4f740db8a6e445406d80df02d626a4112842d11c206d20b5c5370256445406f8225066e157c26184cb023a14d429b80db112e46c40b584630b6a3ffa261d11501be0cdc2af836b078e16e42308b7321d9070e37a8d0c836b176426181b3125e33b206fc1b501be26a406d85370296070c21682091c610fae30c8cec8387102420f8cb10e6a32ba0dad11501be26a406d8537085a23842ec85291a3634747388339069e390c377817f05620aec4a18e070b9606b45e588c517fd06ce39f873519dd037e29b80df0255052e49e893881bf445418f81c306720d4448980db0a6e106c215859f01be1e5c82c814b0b4246544148265036a1cac7188e731cee0884104871f16f5052e061814a81bf036c88a85370856106c18f81c306720d4429a89130ce2049459d80df02ca25140d988288297106c718841b07d61cfc0a543eb950a32644a38bce8297083c5c041478e2e0c7c0dd81ad04b6466439583050296051c1f548db92222d7c03f8a988387445420d85370856036c18f8349069e01440e1809117621e5c80a85351242236c84d893691b7236c4994921835a21c446380c2838714dc09581c3222a0d2429b8051069e106c21580db063e14d42cf8671024a037c0b28937000206b42c583051c86174c2b285af047e39e40a386d91241070e88a83490a6e0d3c215812b083614d4338812501be05940e18f629243096c49041c3a032070c461848d1cde24364868e7092932b3439f8ad08d3b1a74253425b8e2e06ec0d6825b192d251e03180b71d35250e638873918ed096e12d872a9283018c75c4895866a0d4a294c529112924f639a873f16f524864908739180a47fc5bf492196f247fc5ff45298a5224841df893996fe1ce45bc49218a521cfc39a83bf16f5247612389ce8cb3058432c44cb844a062c18f84ca922f03cc6ea4913804607c41dbc5ed076d2406110820916f1152e285854a88d310cc23448598b0a216246dc385243246c244dc55d1fb1197633891f506a9196635e82a081c741ac49880e2826b0f540e440dba22a0c7c29b80db031607d411283370abe) (ReplayFast.packedGroup 6 0x32e430c8cee8d4310245d9418983120eda34bc6b314691a1e19687b88cc3145c4754157a0ca055a32fc3e5204a0dbc3f046478cbe3842313c6470c4d197e74481731c4d191e48683a1074e395a314ce711cde0e7c7304627a42239ba2f7c03706f1039602680e48ba7392c73f80f31bb914ee05590488a5338cc3ab8dcc8a0f03a434d44dd800a030a26cc5591faa446212ec52104b91346126900c825702dc07c812b035113160a69090895f0b1411a90bd0ba6486c2d7848e840b0c5c10244678866119a095c12b0ed911ae00880052099064e0c98fde82af055c8c783e88897181443c442b896212ca20dd0a30549105618d866b0f5a3f4c5f44413886212bc31443fb899243aa1fbd09708b61ca20d2c213233e0692147c51908d507e6147838a82730f1c3ea83f680cf14542fa806718fe455c2f7403f80562c7c2c683210a3a1c5c19b82250316157c0ba8139007e049c12b81f90fbe0fde621892a84bb0c9c3988c6b04b90fbe849825c85bb0b5c20d82d4851f2354126424f926a44aa126c5b704233ff40fb41a9849e340a095c4d90c4d00960128a3101762962012c0b701722e9a00dc0251932006c3a28c248037009400d8c9102562f9c64c80d5096a149453189ef083e0a3c1c2412b804a134464c873f19362bbc644801b192212d4292853714c623bc09589ef083e152c3c7852900c22ebc33182111639063605a811a815b02b43bc416581d201e20adc77d0ee2472a096c9c700c22bb2062c33d180500960129114815b20047dc402580360fdc32f8507004a02b4577815b0826031430685250a7604b440685f50ed21f941fd8c7f14cd056e577865f0a0e0314292815b12f2288c20a901107dd056e2928507141a105429d86f109b9031632f850714ee28140d48cbc815b141c43b832f0f6e149463f8769101a14ec20a81b4804b006c1fb865f21da0ce4081850707fa14940ad84130e7e14ec405880d10221da43fc876702ca2bbc126818d0596406c34387b30e9613940d881bb027209cc05680c501d2049403d856712fe0094500424d85ba09320b2c44b0369056e1fe85250cbe0ce40818507098a1b2c577842b03ea0634165901b0d0e1ecc3a584e5036206ec0ff813904e602b4062800501d20594092807b02b61054319853a82b726bc4e582b102b63c02215c5250a0e283420a86ef082a141c0d4878f085513161fe85250a0e06d420a853b101620343b487f90f6e340c0128715022a332a1fbc507003606cc1fb8525096a191c29d880d10221da43b386610e7218bc3c78c7f17a62ce426288808cc3191c00d83f7096a149454286610a0e14ec40688810ed231fc1004661950a006c1fb84b50a4a06cc283831f1102105429d8063101a204440787690ece1dc40538ab709be07fc5978c00849f02dc127465f896a12f4402887715de32f2323c415110118be542873915110ee66598739197109a6824827284230c8c081833d058e08d48c183b904de47248e3826909b608422fec0b9177d17de10d8afe8bc70b1487f455585b22682206c0d501a6261207fc755146602ec534402581fe10c48fe810b01720092171c3230316207c40b418d846a0cf40818139031a0c8c8e4840c849b270c8da897e84231ddc7b9412f861208440a0812f05c6093226fc0d5247913160fa8063014e08841048b7c85bb105428382dd150a28ec39c87d915122bbc539444b950e33b4031893a85bb018c0f180a704422f3a012c44b05ba0092054c0730152123a215cbbb15de2f2a206c2c70d0e471c1dc84db10564482032c0d50087034c555401ba22a019402190ed0036103458e84d115de17f46448be70e56298a206c06519361cfc64c413d822a321a032c40d222a010c876801b0a6e10ac26285e315de01d42fb812d00ca17f42aa85ed027a086c755834f1d5e137c1588a4089bf34f431784de827b141c5428ccb0cbe04f22aacebd0aaa17d454245fd8ce2038466182c9114d04b6283812c8bef2694506897f0f5227e22f1c5370856220400d820100ca184c03a8ebd0d7605b2262c5370856006c2628075065e1edc3068c7f0efe1fa42aa85ed07f632cc39f8cb68aab466475e85210bea197c26f44c5a00e221c03286130a6e10ac28380751d7a05b42fa85f718fe32c467587690a4e131484244df8a0e31fc09e8769194620343f844dd944640442a58b24825b18345138b29025a04f2226c5e30c21080629b820088370cec82543c592de019c4c0424392e6019450d41fb92161d0c3a28cec82970aec350404380862d5c88a814b03f62bbc283804316d612f44da81a91455080e5c1873916f907ee0218b831456010c00d8adf0bee34f45b1414b80862d5c2838043222a052c00d89b50cc22b7c5158065082a0c8463f81a90efe1da45b587e9101a148429d8fe709be45aa0d6cb810e7e2df2021c0430a0e142c53141a9882a018c09ec0b90a96042c26f84dd0efe1df43f487fb027905b62fa8242827b0f1434b844c8087006c0218b1d13de06a488a816d15de103464484bd027905b600d8043163a27bc0d4911511ee106c09ec1890406298c8d383b70efa1da42f687fb101a466491f853b0a42198c26e8c8911de1132021d1150352191c0b6801b0c0204f45778555008642cc0d64043831217f463f8317076e197c665877d008617b405c87fb09ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68414b405580aa0a5a0efc0a713d604220e3c2e118d906262ac926682eb37d472480ed1bb505b62a281679bd237c40798dc682933ffc0c4412d8c1a0184531409582ce02542fa8534812b0c6464c4053943e17cc5304051944605b452e404781a603545534045808a008c2f682ff020a0bb419b805102ea48840e3806d0512014c0238095029204b20bbc5ed09da0bb43988d23034634ba096d15b02ed01460838103011a01148e28002808b089485a8fe103d20894395833700a204b417682fb008a11ac49386c90d861a348a1412d83be13fc2769023004617b43fa8b4114fa0fa42748d0f19e60ac409641df85da0bec0ef40518e56089417682fb0b4a127c7f0846b0992014224fc4f509f61fcc24f472b83d2089485a872a812b025439c800505110e1e17f82ed004617b41c34739812a2da40bbcd231a0e05dc685472b8fea452c0b1464d841e18fa31dc92523b916e62dc86350c7619347d1446f85d2482a1b3c33b0d7a0d9a009c01308dd1c660098c7c8dd7004c3a444238026108a2e8c5d10792043a00cc31700311b7e070812887fb20ac7e143ed87fa0ce61f683388db7062c5e38fc88d430af40954633893e434c250447f88fe23cc3698ce88c5f161486545f7a26e369229cc7190e36048a29bc2bf05622712291c30d0ef64812103c20b040e2762285c51d10f91416173910889870e2c8b685b10e21037e26180df0db63dbc36f8fa48987198c3e186db1f3e1bac7b8432f865e17dc62244bd87aa44da108c277042112d60098c6e88fb390c04d8db8883f1b847cf43fd99e2313439d8cec87db1cdc3998c488673313c3a08cee865f088c10b8b3284b70e2c2d8825a80ab004c02a42e38e762b3214bc0131411068600981a084a732cc4fc841d18b906d60c5832305c60a5c0e241b3867e20ac0b08fcf08fa0a9200dc98d00362a6a041c8e70105069609c89fb042e2c9209cc2230432266a03ec18b044a04e200dc08100fa2af2009c01300361a840d9401b834a006c31981a5036a1dfc3b3801b14762bac03082da836b006c51d91a915d506ce00d872a834b270c00dc537026206d40d281b315de0c84129801b040226a42918b290e5a12f433188c90a0a1dbc2618769083e04345114253836606945778201036a090406383210482065c3b281410576084c7548eda840302dc05d8a72836b06940d98aef064209044bf88d3003646d44d485230efa269439687a504a506ce31790ef11220ce48da877d0ee202dc28588810576232407a8539096a033c22483fd16e6080403d83ec834b1edc0d98321003606d406689a90bda0cbc03081a5235112be79e84791bc50c462578a768107020c4d9424380fe028c8a28116825b04b4121425b871645b42b2825a84a7198c18881410576094a39ac86110911cae5e7873917a505e635d81788e2b31343528bde8d7702dc05d8a48895f2a1c3528a408887110c40c869e87df0c7425742f985f20fba1fbc52107ed1a2e2889074836f00040db462184461ec22cdc10311390ae618682b88987141426145098a122a72121c243147906660cc8ead033a18820cccf3103323d3a2a5c17d1ce10ad6640807f13dd04be15a812e8a6b17cc64e452788f217ea102d15f233e0812292c4791e05075e51281d68a07473c7fb44d5875e2142225c60d13dd102678c8f9508ee3e320b3c1671639101e3458a171519100622983da87db084c42643b985f2402a096c06302590d9e0b088cc8027004c87643078ab2156c22541899f52187a09bc21f042a264a009c3070026090409b801b03ea0622183c367022a2204100862f077246a40308409060d0d9e00d80130b360d9c29383b886cf004c2cd862f0a062204100806111c2152a127d12b049e0d9c1f643e1a01643121c2ce831be211ec731435589ce45ea0fdc70104e5061e78b847b1f0d004e0c383550a4a090409b81fb044a06d419784b50f6e142c8d48769101a0e14009840083c308d418e81e10af10ede861871503ed061e88a81b300361c5c18e8241026e0cfc1a881030a4603344d4872d0bda095c1828187036a0cbc10983b686ab006c43b81b307fa0f841aa807b09aa06d43db832f042645521aac241026e0cfc29b811506aa101c78d8e6e876f06d43db83b7065d135647081b486ab2dcc29187170a6a040c24484d507621aec060835487c30ff41fc81b50f6e0f84197471583e63f5c7ea85b705d501760c8805c8de310cc62c46c98aba156436446e7800206dc9354509957e18645664203858e2d0a041c08300fa27da09bc13721d906b63ae8578826f04dc59f8137003606b42cd820287c715943a74137826e14dc1f185090d4326a400d4633883e1a82284c881179e1f6c5e943e3826e2ed44e18aeb07c628ea056c0ad23f9062639e85230de104de0c486e7003604dc291901b0f6d04de19c897f15121cd428482cb0e9607fc09b8449096a299c20480810c66004a09bc8d1026e47fc52046e78dce062452646018c3230ba0c4c189003618044408523203606d2300c3e30c0226a42cd832e8c0302041f184090a1614dc0d9873d04020ff4165831d096a48cc00981ff0c65062600d83b9064a148c4d480cd203617b40da832f0c020622378d01b0e791aee29186ba8ddf2cac3528af08d771a4c635843307b63fc2156c2ad18050fae1f58cb68d67) (ReplayFast.packedGroup 6 0x6861278018825f0d9400cc12f0032305a0b5c453120904860708671119623ec3ce41098a6210cc0458b0908d103ae7f480c6803312d409389e7096a068400c80eb1352143408440eb94aa03ac55984b503422c7c2f681cb16220c5c03091a70e8e135c3168794803306840b580eb14aa220c54a801909be04820e5c1a102d603ac52a81cb1106006413e84df93522c1c3d68ae2839706840b58a55039609f405b8ba484fb03ac25a8a55152a00645a6803f1609094605b87388397068408484b5163e1c5c298808b079629f467341a1834205ac5d241a194aa03ac3c08c7a82d705ac0758a550342279c63380b904fa2a5458889a918ad06860b58a5501d631ec56a8c6682d709440b5811501d629540e581a082d72954075816b016a1d64128c11518f505ae5598be5096a094408a84490f3e1e243b8816b17ca31e425c84de84a312d47d886930d1a06820b5c5190d1a0b2c08d84cf235e1dea075c4b502d614743be877101d6406c08a8c7914aa319c3db8512841f083c4d6416b82d606860d08c7882b7130405c815a831f02e426091ca82d705ac239810882d705ac3dc84b482d71de43c2844902d613a45f2416b896a133416486b90e221c342c380eb23ae123a075cba5021212d40758be50ef21e1409384e9156503ae25a853114aa0c4c120877d0f4a142c16484cd0d721c3438886630b0e03ac28d818f09ee13ec219843917f2220c58f8cc3135217fc114857304620aec12840eb899a0b2435c87110e1a161c19a824123ae133435c87110e1a161c0b580eb0a1b10a404540eb825e03ac34f450b98f212d40938ab318ba2954189877d0f4a1de43c284b518ea279c39980b7057a42dc63d82df0fb9063e16486b9031e1c42274c5e32069107e0318ac686ff2dc45bb41a198ea1ccc63d412f86fe31d409784b513ce295403084e9092e06145d2412f825e2acc4f38b1118ea1cec0d089a918f504be588812f06ff1f7c63d412f896a0c9c4d48c7522ee13a4342812e85530dc420c421984321b8c366841e843308647d286d71f39086636a86ed1f41081638682a90e2103ae09784971106031c6338a5501d6081410c8c1318162ab43a28b468433144458f802b0bda198c1198be5198607fc4f38c7515662d4c4d68c56840b125c5d240eb81d600fc60b412f94aa125c093812f18262e2c6078c0b13a60c4c28681e30efa1fec1028b4704322bcc10d8b2c8433049c24b8b8b22f2142c2cd8663046208cc64a872117ca304415380e10cb1081609389d3092e2e2c0f1877d0ff61dfc3b380630a1a304c10289c915e601ec8bc8663046632545f28671182104be63a849714aa319c0848c57174a279c2868621044623ac03d86710b7104865ce87ad18a5042652a876d18d212d431a8c7b092e31d45d280b70626042463384b123fa0a6c3bf877d0cc61e6c3d2802b22f243a460b8b110bda04ba084c4b5092e2e9418980b715de46043d38c17162217b410c89e700c20424090837e8c6b1db463484b506361f7c60b8635174a0b2c0938ab301a61fac3f08c668fd712c405c925323f91f86267868d0fcd18d625a87810ef21e140938ab30c6a279a3efc73b18e910ae06a82af08551db663c876d182e1d0463a47dd90c600aa3b6c4b50eda1ee60938ab28edb279c6348c790972034c926876d0f0a18d618a8c5c89cf139c85843698a620da2307c38b0aca158c307440786ea3f8c31a43c5880e0f144c347659c5211e46f2460fa01e003c008860e8d0f0ac45c240eb81d601d46ca40eb81d62872184d23f21d204c20d0c1a10e7631ea0d0c1a104460d042748497174a0c2415b86870bf610a43d84757890e483a250c6fd094118d634190e88aeb0de42ba83768bc714bc62e45b986562f92231c6350b7219243218f50827304e44eb413b8c4a164c09d8455075e0de21f0c225063e28fc81d858507c106b611a83350359112e18e85e28397072c08d43c1979e112c675866b198d08ce5c38232853b0cf4150829d023a0bc21d6c3ad07fe0f021f0d21b08c50ede1f083b68c5318a43ab87651cc519a6805900c8ccf2b4c3998ad0894b1574252444b8cce19a4664419383e6064c0fb441b8676106a096c197025a112a075c1970f7203ac0308a4e8fb71c5c1f647d9941a277439d8a128f6f31e42608c668d771edc508417982f21aec51641a9979e02dc0d447c38c7a18c474647b9927e03aa3dbca0d0e8227723dace631c8203c46f640b18992219c05890ea8f67306c0318a488c0b181445e47b18a62133447247af818e0b5c77847a999a2148c544478f9d0a190c738477b81ce2a8c0b347779b8236d40b98db28eeb26a41f647658eae0e7473d475d9c0e35c470e47578c520e9c1cd8e648c031804624453b88ba14ea3aace0502fe39923a1c8b31ec1073617381cc804f1d0c4618869004d1d3e15f82c305622f6a3a5c4811e3d09b6136834b05a91d265ab861919011d161ab8c0c8e87230c72b83951cc918063008b4a8e7f45f41bb862511191cf62ac90fa8e730af4674437f861a0dfa395c32b1a8906a65e780bb14d904ae09584d703511bde04584330a6214748cc87170a020f2c21445a58a3a243a29ac68d1f6113a63a08c78893f1ccc65c446b964a12fc5864319816e1ed43ac42ff86560abc37b42fb966a2cdc3998b3882230c5c08881a68513)) (q (ReplayFast.packedGroup 6 0x1f82044c01f085101b638991af0eda0bca00fc1310d0e07fc28d842f0d26062c00f85d90fb60b540448013215e01b409481030a66135c40981cb004e0f441ee881b084102262a2801f0fb61764349842f0a3607fc04481b500da0f341ec82f90252062c08185330b36205c0a185010c2a10dc40941b5885e1a4c0c581ff0252135c0d082670f91022600f82d50fb6176421786930316146c34381ff025214cc26b8143010e022425081b503421b1c3e444a1867e040c7e2806d07aa0f3440985cb0a0246f421b84a0803f04a426c842f13521a4c0c5851b03fe040c299833f09ae050c0438089003e01b40da82cd0a8a1f9c2e8881f0341050e19f92630249007e34984d903fe10bc0c584d70a66040c4d4851b0d0e021c0448813028606d4166854503ce1f9c00f85d10bf606841ae847682871a4c40984d903fe10bc0c584d7067e14cc081851b0d0e0f341ec8143237a206c28082cd0a8a079c2fd843708ee04cc1ae84ad22011366217869303161a1c0ff80130252021c19f808909ae20ac036818b09b2207c40c482ba15e06d4166481fa2ba29e47ee48198396009c267837a8d0f0d0c11082b117b111f615d8686849f0ac45ea40138d2610bc0c5812903fe0cfc23e81250a66015400982cd049d20566d383a71b51204686886fd1135201674587f3874a397a3e8ce5b074a3a1a3e6ce51074a39923e4c1ff085e10a41e981c884cf07fc5a086c704ce443c34947ab9b42368c1cb8da68d8339e4332c39b1cd9179e1108c288a3f397c1ca8e6c89e3397473583951ced13a601983d520b1128610e8664877b0ef46134209844208241098adc892b1fcc601442f843a08841098afc884f39b474183d7872e397a1dec12f183104ce10e8221186101c6217922d085e1f2440284c71bfe449421385290b62403400290811c5a160c0168ffd1c2a44946f38e37002204cc03890d11c7a0f5c83b8e3a80e316c48068005210238b42c1802d1ffa38548928de71c6e343468581330ab6161c71d8441077a0f5c0388e3c87af110414085a90ca61b4442387c7107a1f34429836c877b38dc71688591b3a0ef40cf8b15164e13c48e784a080e316c48068005001e125442883d700e112561e683b2884f10bc3e484c70b62449488f8d0b1a1a202c37e842509d2147c2138671024a4234360834705e612543d54427a23e343468585b1201a003c7fe85e710a2146421345e79b6e179c0fb804a8a3f10cc836851e89d313a43e8480b914a0a223e4c7c91015203e0458288901748b421747c98f920a24045853121e240ba402c75b085d1f2671883a11c59167e04584e70a620f6c7f1442f898e201471783971c5a44b46ce87c9116e0f4c405859f1c7a11d42178867101b323c53a80631409202e1cb8e2d100a22dc37e8e3d08ea0a2443380828f9338bc1cb8e2d0b12131c6ff81331c6e15f42ec86fd0e0638f471d84750b4e194c8ad87c91c712016718839b1c5d20062988ce68ff300141bd47f5858617642e38e468fe71a9467647438c6e19243218fa288ef222423b8f5d08f63db223bc4770e851fc62028a0c8a1f337c2878c3c8fc312dc1c247df899e45f21ddce71077636a23eec127052d12ae0ea91c5095518fe202863e8f87391c72183a70746391422e8e3e8f730e8472247b7874239f23d6c4bf0de5061603081848f4b16dc8ec46598396116c013460d8b8e006466b45cd803228321ffc5c70b9900562ef80148143018c03f83ff01421d843b187850ed215562aa90b68b9b006456442078d26081c4d345cb9ed63d6c1cb8f5e8033172c00c43a5874a0062208c4110031100e2018018898f131c00c441d883a00621d1c3a3003112de25b8018895b12b400c439f873e00621cec39d00310e6e1cd801887330e6400c4397872e00621cac39500310e9e1d380188b8f173400c45218b8e0062121c52f048504b6306812c8213132408441ad858a06b2058c5310161081e104820685f30ba417c44958a421962059c495016516962d280548a1b14348b44497892e015215cc2170571003629c800c8f3b14e4420473799361cdc64e4795996e1cdc65c477ba45a189a3b6c5890bdd137600884dc8e8f075434d40838bf62bbc224401b8106006a1d0c3a1003116e62dc8e428e8b41cc219849c8e5342f489144bf897e00622b0cfe70ac21ca2390c5fb23321122358c6b111590c160c5831f066e0c1230cc61914191bb63e18e870c563a12233c0c70a0e146423346e382e2384a36bcdb91b6605c46da465d8032104425f8e6e8bc70f34673446388c6283224cc49309320f6a0b3c65d0bc6059a096c12d16391a4e10e86928c3327e430c89b48097236c025898a8d2708841048b4889ef13ec27b885109260a92316c62d149919a605c8c3287d70fac5c0465d82ce39140778dce8cb319f484745bf8b7e16cc01342ab8556006231ace7f1bba03bc6fb46278c4e0062207c40f003118b605c8c368c531d045434621998e02e454045e381da03c46eb45b99cde03c46f7451381e237da286c51d00a9142e0009019090e13a61e48ce687030e0400c44df89721972202c4050031135e19f900b0cd207e413b9230896b02dc05c8ae488fb0cfc0f3926288d3340c05b922686cb284c508873713b90aae72191a51c7d09f61558998849f11f471541cb8c520062013c0270031) (ReplayFast.packedGroup 6 0x39e41d18e8a887f0e7473c4431864623c42864423858a234a20ac7170c2a34946988cfd0dc208045e8440f80b61402138c27105110b8e2a28288852711940d0423185c62aba0a1c143046227ba0bdc29302f6155a17cce3305f238ba1e2c7f708450d5e219888f11250a6e1ca8dec81871074053402f923e030c01a802f08dd0a5e3338acc8507105c326405b8092016a137c4050cb508ce91589f0837b10c425881bc8463103c0a18a0c836f2514231418d874e38c209fc7371849043600c83c081af0e6c1d08e508183347c68d83a71a45003634b82c9066a133c093831d0d1a08d42d0811b094203041ac882b04de1adc43d85ab221a003426d855f09fe024c2f5406d81ae0b240368aef141a27bc28a8a13063617c40868a0517f6128433189c30d221c92086c9ef141a01b4577829701ae284c2f88127131e0b2426785150a5a034c086855f136a0ccc35686af031a270a086c0750c2604b425b8ec080db01b44e8813f141a27bc0868cc3036d043609f8297141a27bc0db802b0cc604345028a0109620a6c4e1410d852e27bc506813f059206dc0ff84cd0d721c4450085c3052e1ec41fc802b0a3a46642f6813f11a6031c50689ef0a2a270c086877f106e194430b866a836f0d5c500413f941a27bc18e82cb092e035c5978a13066a0c742f8831b03fe08d428a8a0115aa1e0c42d87250cc6460c137813f23ce06dc75889a481af2744036c2970462133c5778519141a1f744f78233063a0b2c346870d131e01b435189ef140a035c5094233931e0a5c267851904f2145419880d1138648dc1198283140a198c35191af08ce2292118ca01052e049c118435793861054509423193de08c405c83c503ea28344da898f06ae27e21e2c2cb04f201d4158843f01a20f146cf443f859610fc4f79103025e3ba444f8f06846308c42c6843f018e1f3c14b89ef00562834335c43f080e12fc0978ef71de618c43808ef48c23157c049458d852e08c428e9199005617842c68611007e024a138c545004d08c64e189ef0a2a08cc3358a1281af0c6c06a83310a5a1e7c3578787016a21545f4866304e208c415880d690c31d0450648598e662832429c93f1626018452b410186620402426c19d1b31212e0c5889703e5021e0439116801b471c00648498e763022420d0c3091d116622c913484f7349413d884a82e338546ff916702e238ac38380711c6511f615f847c8bdf17bc7394457879200dc22b9080840f081c10f8a0c907b3a7476080f11d6520ae26787128d6739cc73b8e750e3e1aca1b6c4c7009500b6016836c903f1914506481b9ca639841cb8e6e902f067c6ce481390a245b23fec0d501f51f363f88cb08bdf399c1ca8e5880a717bc22b855900a6003c80647c986ba1d123d9ce0302e638623d1cdd9073a374a3c8ce431c7e0e8c72346a1803239c2128c0d30a5a12e412880b7057a137c35082df0ede1b343d1442187ca3fb40c487fd075e0e2c210812283f71c1c0fd42e385c62b4a398c115199d1c665688741155d1a1e0d08fa70bed19be8b690ad228e3f3a334c3a31ced182e25289948c0f0e8c73945f79d0a399c1cf8e7c8bcf179c3e68e628bcf0e7c1cc8e548ba339f472c83a51d09172e7338e7d072e39622cdd26104e63ad42eb4495a35641ba1d9c49519b5014e2ad836f076501460288a270bea014a185c30d0616289a2bcca71016e15b65de80b9147112d625a8a26804b10a41ba85931fc6165c01288d3082239dc73985f71c0e1c7c031893f049602f451c43bb87763a1226cc6691495135e35c8790891f15e41c9848e89430b1c3468bfa81f712dc07d4437909615b4686442f8caa1a22210c585004d0c06112833703160c7c1e387d5008a310c7e481c5060245ba204c3c908ad0fee18f8b2e85f30e5c71642dd85ce428212eced10c923b320a0c215028105be2ff90e8828305046ff413388aa3cea098c129016308741098b03043a2934110821d02621a4c0ff80b102de311c28e859b064e04ca0f1c3130f5905be2f680b10442087434981030026311c38b860b1f6632645e781e30efe05bc2f340b18d26040c009871d016215bc1f640b1816208745cd831b05761eb2099c2f90e6102c609881330d2610bc0c580b10a66004c0ff84d704ba03841fd425d83fe004c34982dd043a17ec25b825d148e0c645c742dd820615bc3ed8fb284bb0e0420281f91cc21514731423d896e17ea058c42f0442087462386930316004c19e810303fe1c5c099859b064e460412e8fb3047a0b74303883f10de0584805811d1fba02c47b382a084cf12dc1c08e62836b0e042028e60830f15140b3416f8fd2107a045c409030e11e423a8f148113091477d405582de384a00fc8170251004e0ff8687003e02240098055011642bc72191371c7e0e8c1ca8e47223e3902045c1b50822022a0dac2d5059a125c02a801f0d0e087460d8c23148a0c6c3d6408b85aa0b3424b80550112004c03d801f043a022c32e812f0e0e394c2a588ec811730d452487b3063619bc4d04055811606d402a82cc836b022400f86871c86104420287188117022400f868701160b540da408b8112007c343808b059a06d67218143883a104464c408b8112004c00f868703fe1a34045905f215d022e2678089003e3adc0a1808b0bf5050e25b81ff207e013c85590890dfa))) (q (q (ReplayFast.packedGroup 6 0x91c22d84c91d1e1c841c089f50d9a26547484247850203bc8bf817506aa05ac00785ef01e6399c739839b1cfa42e46ed9081048e0de4469866b06ca049c211881120d6129a1bcc00f01de17bc0ba816b01e6399c739839b1cfa42e46ed88d3090e19ac2cd424781de05d40078e671ce60e6c2698e7c82eb05ac00780ef0bde03cc7338e73073639f485c8ddb0e0e1e520b5c00f01de17bc0798e671ce60e6c73e90b9083a05ac26787070e02121c72482731d1e38341238bce82d7003c73380ef1ce60e6c73e80f30bde05ac184866b08b612520b5c0ef1ce60a0400785ef01e6399c1cd8e7d1a52349c0ba8033210205ac23783dc82eb03bc7398405001e17bc0798e67073639f485c8dab013202746e18e3706f2420426486c1024e0d3c501817486f3310c09386c0850303bc0a18e7281e703bc0078e671ce60e7474240ef801e399c17185cb0bee39f407782810d961c0c37e8e8f1d2203cc32985a708ea121c8408e0d006e16046ed8445049619cc41d88090d4d0a0600782e30bb217da079c5191d22151423a872081df39241718e7d001e17dc2e58d291a4e03cc6ed851b005b115c3b6400f80a60d8c00785d105c6003c02986071d09003e91685b1224a014c1b1837907e214f400785d90852032c1f4400fa0260de400791251bea39f4016884501de376a016c37900a616c4694922d07e214f48928df51ffa349c1da83cd0bb22144748902d1c460a042d48e7d1c1a160c2ba8e8f0da2110442387c7005915d638180f11c910fc63db8e7286f348b426685d880db01b44bf41db8792203a065c4cd0a621ac41d781ab0196048a029c0531cb23a142c485b103b621741bc41db897616246948d27245a404c298800506f6132432683c90a7d014e72c81db1cfa0e9c7398d291a4e0fc474884250ad216ec8b68053201a00142ba456989760f2440943f183b639f41d38e730b86349c1f884bb1ffa1b3c298850b0ad11b3e390914708f237d21f8c5c320320fc20edc1db0992121c2e183f19ffa15a20edd0c31c460b8c3fc8e73099e116c74788d51b860e345a890ad1bea3a4474682810d9e076c1f88beb0cde2d7a029c0530e991fe6807838b0ab21fe23d7c2d702961ebc776839d1dd520163d181a900321e3a3d1c7a31ba91e5623782e321720a8c380848704e6234a360c795185d10fe74580551d060b8c21f8e6c80ab01543608e6d073e3a2a360c055096e1b044028863089217ec01581270a8241c48ef8de103aa03bc6fd48638a6201543608ffd1d1620146998e290a1605cc70946c19cf2109e1d38e8a80ab015491684a90a621d1402a9013224a37ec07792471bc10156254880d097612dc3608e6d1a66109c1cd85891cf20f4c2ea87210b660f5c298850b1c52015403846c18d82146c254880d097612dc69a8d331c9e109c07983d3079237843908ce721292036406922d101a3a0c2d89125101637ec0778de1248e4032406ce83096e131c736839b084e39e4817912d0a8a020c4068dae8a3f147c73c41bd8702299464f81bd1851216e16b88cd05a921562dc839b0f6920de8bf853e9057146425d91369037203c91647f18fe238ca40cc81b10022062294c2f9224a14a240dc81b10023d4240dc8010c723e8a40cc64b0c623d52400c62b0c8a18f47a947f79ffa212a135c65105e609ac26e47f19c5e0e7c71a47e38be230923efce691cb60e5c73f4251996e3294533825117691f7639d8cb88f9f052c16b87908f7337bc6f583a31be519a674486691cb91c962508e348dc71b8c40789028dc740bc1ba83770ab221740e543a1896e0e047c3428987420a2206bc81b01ae206c72a83951cc515ce17885728ccb26a411743d787ae176439286650b6616b42d785591d2a38a43dc834f0fce393c45786e28f731764116822f03161e7c45b908106ea3a4401b89070c5606a46f0479f8a8a12dc0414737831644b42d985ad116e42042438007000a07348ba43d78e4a16bc1eb8e6c8e4b16bc74146658b5e3a0c33285af1cf119962d786648c8323045064089923a0222137c52f04dd17ae2ec835b07321902037c79f1931015e037807500ae17aa1d0c3a1074e1c921d0c73707360e847bc47378e6e3df23cfc79f19391ec6298853e8f3f1cec6124737872e3e22392c289073e0e947ba46f788061fc2083c4bb020e3f1a2aac41f0fc61fb43c287830aa9194621986508d5b390c3dc8e3e8d2f38ec73b809d1b591a461c08f5c8733161c065870c85130a247bd8f77073a3e02144c2891f0e0e647c94289872a0e8c7c7400d801a0a22335cfeb0511108621082888ccf1f7c144465b90320a222cfc59f051105be0b782888ca34394144464d90020a220c3c187051114d629a82888bd7438c144428f851e0a222c6d17705110426084828889cf139c14445758aea0a221b4c3690511101e203828885470a8c144442d885a0a222abc6f7051105b60b682888a8f2394144403f807e0a222a2c867051106be0d7828885e70bcc14445439f620a22015c02b0511150658f82888a6314c414444c989920a22267c4cf0511133626682888a33146414445338a660a22093c127051114fe2a382888a7b150c144451d8a820a2228dc53f0511143628e82888977146c14444a19c660e94716446f8a7a0a22108c5b104211006200917c88cf12ec14444659cbe) (ReplayFast.packedGroup 6 0x10840158683071a1c0432d41bd899a0754267908103790bde10085fd06f902ee2b68241017615e214fc381053710141718e608533375c6ec839f1ba50a3672189171cdd0a066f88deb074a37ca13ac5310e221c4c35a86b920e2164c29c816720d604ea05fc4c90c4e094c0d08651017e0bcc21985190a6209d41e584dd099219440d0900d0b76202c34d803505e60f8c2a08ffd025204841688f6284eb140438b83e309ba403205fc2f30d0210cc264851921e602fc34a86f10a6217640d08ffd048a094c280871b0a721f6c09388350712123c7fc880a84a7348c68f83a51a2509161d783b102460e2401041f5899214c43e441c58122071418f8337008a08940c587d50b5a07d47ff8a3e83eb062c112833703ea15fc81d84ca838b0244621892b063e08940c581c5000213ac2f683371f6a15fa0a4c4bb0b6e05220dec2e30051052e23d81459be60e746f7413f8f4606d443880ed1be60e746f6409d8052133416b814b053e122c0da402981e600a403b809d091a14ec3d180e1090e051409f80e1090e1074094844b035104fe469844b025100a60798077013a04fc3d28487005205167388e070eba05fc14681b4805303cc03b809d027e1e9424380291cca38143aa8173036a0a3470d402981e606f4007813f0f4a190c28e872100ee027429d87a309a6121c1c0839d1c1600a42be8253036a091413a83f50c4a36a41dd8009033e33dc0a28dc10f1a02641e242758e1609b614c8f6284a703cc03b84871c1606f4007809d0a7604fc3d287a309a61c1416383091d121c7c125856c837b03cc03b809d0a7604fc3d287a308de1474269848706c63f8c33390970b1e0f3c2f0800903aa136c67b8103024e17ec12982c7051a234c136875d083a06f2129c70b10d6213a09fc07701e60e3404e848709a604fc312917d0a7620140dbc2c704e504fe0798077071a134c237851d013a121c0048033006e075467b8103024e06dc1298fe30b1e0f3c09f8501109e02cc3854253858e0a34129826d0eba1ddc1ce80991b5109b66d18e61013236ea129c8d30f45091e1178899045906de0db822f045a15bc402413f85fa1c5c17784fd0e3614e41a584db0b822fe4146870a81f701dc269409d81e601dc243851d013a03a407384d30c4a45f41bd81270e420e3429d8559001e0c2406786c90e160a9c230813f01f61dc43d187bd048e29cc3168bf1061a1caa123c7bd017229043168a890e461caa09fc00f0f4604fc4ff80b912f904fe38f8646813b11bc28e809d01e601dc266848d090a04fc123853b04a6049c015906b0c49094e38b812905aa1d3c081811d19820f6c33588d30f5d091e03b80f3099a123404e848704a641ac312917d06f6079c123853b1faa09b44a28805069e09ca136ca0d0e861a82129c127023a091e1b282d50e9e330209fc48706ee0dd447a800520d61564841812705aa04fa0bac3cf1fc5027603b80f3090e20ac1fa913707a241fc04e84cd028e12241c384e30705051e17e82ef04ea105204ec07720fe11bc019837b0aba411489b83f5090e039c2698103024e0f7436482fd05de027438540f3871a009a04ec26d0599025e69283a31a2901de264807705c6025c0938175004e091c1a78349013a1ee4072c0e501ce08ec7f9409d80ee05d41718097048e0d3c3c884c9028e112409384cf01da034c0798dd91ce2117c37b809d1311051e28c84cf012e05d426482e300ee009c8618115048e0d3c1a48f6302c6051c3cc424785c601dc0ba80270992430c48d81778dee094a0b5c29b1bd5025e04b84c9245a0b8c267817705ae0454264816b0bf505de04b82e300ee133c2648177218616fc155906f0bae13c443985850dca003c38f82bf189505de267809705c601dc26481770556052c3a78129067a182c8114177812e1324916409785c601dc26784c9004e1f3c04b87910e9e05dc19e812882ef08d48618ff3243d025e17184cf00ee1f3c01382d502520cf4123407788b6133c14082e306f205d403b834f012e02767388e891c8e101420e86e5195d025e264845d05020b8c093846f06f201dc1a7809708b600ac22984cf02ee0274202841d2291027668e8e771a360f6c04e417782863e9c73b809d8346003a04bc37103aa050c438407785020b8c093837902ea1324267807706e200cc0ea8143013a03cc6f74077850211bc0ba845b0056133c04b9097001e05dc03b82f71a4901de22985190a0201dc85d42f7834634c204bc28105c611bc093837902ea132422d802b0892133c04b86970006027407981a307fe003c69587891f4e1dc420080fb05de0a9c17b8350813b39c471a809d1b510de626785d90952133c22d845d050213240158449024e0de41ca85cd1be50e5617183951a46346c558839d1a2d0e5623782e308a617345068e711a4a1e3c1ed814286f300ac20680d30af6262c4c1896f131a0b0c28b846885030b8c22d84cf0a320a0408a83f706121cb416b814b11ba42bc35d4281899e0fb2123c4c921862d448a388cc836b390c720839d1c8d05d626785d8827f04fc1b28411126d05ae36081b506c903be0778e3081e7183406983fe81df38b41ca8e2e801f05ac14084bb001e399c0778e73073639f407985ef02ea00cc84084c90e420e044fc417582d60a0425d800f1cce03bc739839b1cfa17bc079858902ea)) (q (ReplayFast.packedGroup 6 0x32dc24b89a90f322ed41178141164107ee25d8ad115a6125c4d48799154208bc0a08a90837b28346598c49159a1bdc03f852f043a1cba0a5c6a307da00243ec81ff037a300c6598c4919de0ab419586f723e20c3c56683450a661ef454287710f5a19843fe8177179e052c22441bd845a185c35183ed001218ac318800f037a112425b8e7b245a1d7c3f080e703ce22a20dec6a30c56003c318808507da002425d85310a7e0f2c0db8177097e39ec3ad84a31cc6079c6df83f30fba30ba0dbc5310e8a3494326417799a2332c39d8c3682970d5c3a2814a80ab015474141759ffa08b4166812911d22354337416b9ffa1a7c2ac8277048e08b419d82cc829726a41f687090e22095c116827b003d05262b288fd0d6105162ec80be81ff1c943ad82f881df090400487e7069e03cc07787090d720b32079c129059a047433840ef86b6457425d80090fce42d41a7822d031626a43ec82f30482031c0ff84a3035616c413b8ffd0eb60fa40fe800f00be0ca419f823104de0024659862b0c6903b64b883a9158503a6195924e81b714fc062c533025102ee06d826104ae1aaa057c427074e11e46f940898eba02243bb40ab882204bc4a040999cd239d41cd8e7e811f14c4319408981322052034c0090a8d00ce21a8655051d00968b388211c0a0e7470540178a66049200ac54b1c61002617180170e0a1c1c26780150e2e143403484970612023c1768025080e0bdc8be8005001205d43d1846f0e960f6a012c017002a023c24b8707099e0094044825a804b005400b8705011e125c1718707099e19a47298dd5088e08045df401585c6005c38384cd099e0054012803322fa11bc0558449015e39c443a838d11aa39d43dc81250c62035406240af899e005c05586f7024e0a9c25487d9083a006a055c015099a0094267803322fa02ac05782e3002e1c1c07487b8815f0b8c00b8707005102ae17180170e0e133416480f3089201943dc4033899a00148074025802a0b8c00b8707004e133c8be80370f46210c0ba84870dfe10fc38284cd08de00cc081812700861f6428781b71fa208e4012801300520bbc0a590c91c5d00ce17180170e0e009c01b87a3099e13340ea803301d20b2c164806501fd010e0d480bb0e7605e200ac0170e0e0b8c00780150c7a1e3a00ac4cd002a0b8c00b87070892003c3828a0d053e32c438f80359d1239dc1ce8e6a804b133426782390695006e5328c9f19620c6c3794015899a133c00a87f9001e190c17180170e0a1c1c3e6871f0cd1005600782e3002e1c1438384cf02d6005473886691ca618f438f8c99025e332200ac0170dfe0b8c3838465001e1334861870502920e343dc8e710cd238743598e750aee005200bc2e3099a00d4916801705560afc01a84cd004a005c91682ab003617ec29b829f049d009601a80250b66005c266922d0e0213c4155801b0bf6477400783090e3e1f6415f829f1859009600b84cd006a48b415586fb0036009481182bf05762e6a012c017006a1c04012801b05ce0cec1b0822d0fb21a4c0774035802e133426780270f220e343dc80ed05fa491c80740258a3a02ac2668025099e00d408185330c1d00d601a80af099a009400d916d21860a842fd80d5008617ea074c3650a1d02ae1718025099a005c91680971a3900d61c68024804302ac01a8020815f009400b834905c61ee2047c4cf007b125c0634025802e006c26684cf05c617ec0a182ab057e398472983810779005e267816b05c6005c81791030e9a00943d14033828a37b200bc033002e00f40b582e3099e031c09f403d85c600cc014401782d60b8c01980e9092e00f4171846f037a133c00d8037248e4124057837b002e08dc3ab91c705de0f743ec822b011e251201ec16b05c600cc0da846f037a133c243801b02ee125c1b8862504e6458c82480af046e1d5c17783dd219207ec37b803c86e300dc07441fb8a3a0b8c243862522fa09cc8b1800f07ce412427e91bd057e07ea0bbc4cf018e05da0fdcc29185a17cc57b417785c605ac01980e9805204fa019c2e3217200cc0bb887080670dc42679081006642e424381fb0b121bec171801b099a047c074811d22ba17541bc85b3053a091c4a2861886f337740448e7486e3006c094436581a608c20dec01b010905ae26684cf0ff1006e26684cf02d61fe41b2801b05c606f43dc436582d60d26266922c837b006c17184cf037a00ac24b87010f2203b406382fd90e2096e6e883a31bb106f609384cd08920194266816b099e210412d416b8036049c17184cd099e0bf401387010df600ac28f8449037a05ac34e806482d705ac6f741bd855621c40de816a85fb006c09382e3099a133c24382fd0e0242e40fd802b10e2112437b80891b8e034c4c7841d15710bf6267848700360b8c09f81c1a0e2031c824831d195106f623d80ed1ba502260d4841d11a5006e17184cd099e049c0ea80e700f20cd40de80e5004e1c042bd84cd05c6049c0de80e7066a03940138701005613c415584cf03aa01e400d814316d218ec703800f01121c7c5e9401b824e06f426680e7099e075403c82e305fa157c1fd8803135220e40798701072213c4155861106920704007871f0176006c677862b1d8d0d261f2875f069224dc36b82bb1b2a1bdc04c89b8869306a4469841d126d0bf626681d50956) (ReplayFast.packedGroup 6 0x8c1e480530002121c2cb80390d8e054c03b8865024616ec02385310c9a23fc84c404780ee0f4c25d91470e4203040938841096e39ec6f88019008d030646a8ffd011308b4123833f0251008e02984bb004602242cb848720d201dc41b408980463ff404440afa2da2d443d840898eba1bdc3a18cb280473ff425d83cf0b1e1774011800900ee422c11c86dd028d008e7fe85dd0eba17b401190971e7a0e9c69280c1024a23548b68089015e2812092c3a71a4a167a060c499228d014e7fe843700a617b41e983cf0b1e008c06080390d8e054c24387ef0c0601dc32685bb02fe451c22480af123503067fe84370976459c4108239031a382a029cffd0182014c48d82e51ffa3cd425d8039090e152444580770a8605fc8b69147015e1c82029c24f06c6014c7fe8f35103a0674243803902a61524445838f00ee1414147854309de23548a3897b024a2004320419d849e20741e4836300a63ff421b87d322ce0724311819d041207e40fb853119ce0dec6218127016220645064209a2ce082450685cf1321093e7fe84370ab2165c2c982770fa6459c2de81f7049e15a417182072426049c384836c849f459c3ae809b08c50306060855b23dd03068668005002242b42988ffd086e0dec1228ce70992030440e80028017163c00542419e8614947a542078d26081a11cc00900ee134c24387d3090106360bf83a7123505fe8c9818d1e990406080817da3f637fc0bf8e3482033804723817d1c5501be82981c5238901460378b1d13de01d40808257028639cc6d2806100a101be0378239044a024c037812700de08e41128241193204041274257848201bc11c8c990202184c3178225024e093e0a181c50e9201047664241847232640378101024e093c120878e849f040464c863d0c9239cc0378239024e0906309822519320404048809300821d2412e423993de32640808239048238c431b86431c7218bc71b42418c9e191431c8e730c5e39d211ccc99020208da06ec0dd0c9e192c738423784420372115c127188504060378101024e2ad2080c101193905b63c587670acd04061158c9907f2298c0b68baf0f021dfc3b3810117ce0b244f7823707f6157c0ff91f316ad08de53189ef025a2c7410d823282031e043bc8785056a04020b6c16d0a5e3202101c31d05960cd411a86b90406135c39491d682db0b2c53189ef07f205b400685a119122b543bc877f0f0a1d9c8df8b57044a04b416d8b1c82db044c5f383310a9e03443578c89016a14d4073816c8457326464d8733193908361598750831b06347194201861219ac21741fb939a10745ff41f19e7a37cc23c8e8a83cb1adc38841dd966e018454341d18e66284a0dfc5410bca07920dec615119e3a22065c0f905be0772047c5ed0cd50156923808e806f059c01b80550e9a10a43564055806e059c02a86ad0eda1f0a02ac429006f059c01b80550a36032c72383a51a1e34442048e3e819701540b38d0f1a2200b471f83971c8248b42d8864d0196176202ac16710aa206c3e1403782ce01542dc86ad074e00dc8408e4680ab059c28d81bd00aa1ed41cb8d0f1a2200b471f405580aa059a0dece47073e0e947208e3f1ffa121c7b141b7824e039a0d9c3351f5e2cba0d8ce7f0a26392a0d7c20d16f9065e75f86d51d85052e28d850081ff001c904408f9ff2023a06dc2e31b7d032655a80631431015692390128077015421480870bb20d74406803b141a326432e8ccb037a14cc15140878c4e1b8c0e540558976036c25d8617019203fc043862b0076003c02a83cb07a60d740d881a0810f185c11789a907da2194043800f02960d7473d84b7097e17ec4508cca8297177c116822f13520ce40cb81d1076a01542d1861b105e20c40a58825100e09e42fc854d0d5103fe06480ff07a6003c3158a0d036604c471985d90d8a162425b84bf0baa17ec0d78cca81ff06dc31c862b01fe003a0dbca0d036e312410e82bf1c6614a4715912900e106de0988e348193170c31880c9141a06cc09884a083670f541e481f1026238cc3f884b71ffa17ec29881c322ce339c24340c98b3a170c043800f0bbe12ec1da8617045a08bc0e881971352219418183ed104620b430d861d00aa03241ea83c9036206cc13385fa836708bc1d586b90b26165c3f3901d06460b320d8cffd22da109424888fb04f6140417a82468193170c2f3916d0b760e4c1d586b9114240348cd80c9059a059a043ca0d07960f4c0ba822f0376021c2e185e71ffa3cf41d287b282eb04c407f40878bda008c30b822f1352219430483ed010e0d741d5916d0341021e116822f13520fb402a8c4919de0afc1878a8502961eb42b78177179e06dc4cc8527063100ee35186390c5618c431b800f040200ec011808702ea0f4c07f822d045e26a41f6823103f630bc627920d245e2f7c3b1856f0ed22e6c3c08a4c82eb12ec7378e310a7e199425b85310891021e2148e711cde1d6c2ec858501ae1e7c1ba403b8c6e18ac00786310a6600ec214853f1ce2143431d403b8a6618ac011800f0c72185c35184bb0a7e0f4c1ec80ff045a08bc0d881bf03760cfc4d4814b06a60fb42b7860302c2021c0fe829d0366427401d80c720e605d43f085fa84031f6435d81290a6601a421489a907a608bc07f41fb8e821cec0fd8201065a47c2100c4bb1972)))) (q (q (q (ReplayFast.packedGroup 6 0x34847318d1f1cf60e0400c8ab914ca32c40698319248637c45e7868d0a36213a001c013002a049c00081a103960f541e9800f079214c400d8a0d003e0b2c1a786c70fe2070c02780030392084c673846a803f09d438988af0705006e0d080190c8a348c3f8834f04e9005600980010342072c1e9854107aa007c00d84eb002600040e583f9002a00642e685c719d62a041af8b32803f004c00081a103960f4c25d8721096e398c73d83810032452200dc013000206840e583d30a82005400c85cd0b8e24046578b79024e2b24297863e802b14c40d081cb07a6003c1e48d251cf6348c32684c7097e04cc666871f1d11004e000802304e20b8c0118077090e004c00a81010012009486b80010386007c010812702fa12a437b801b0a821cfc1ef8c43128a0374506401b81ba006a00ac0151c0d00960118001002601dc24381010386007c0108009058a1a2401a802b021a0f0411b81bc804300a400580770012008416b90c70a62129c27d828507da0c1c19289a9019a0dec0b486050bfe001c3368194802701dc2438023001200040128f630fa60d3c16a801305ad00960148077004a0d3c09f84870381009600580090fb60084116822f067605840af81eb03d221940918373039e01ac7d9823b013900863a782d50369007e0128828802708b419d82352192176413d40118636311a005c00901f5001609881371419000625d8ffd001600e40238013003e3cd4002800122da0e2c8a38721024e156415084b720d20f9417180651be100167fe8f350b5606ec3e2918f000a123c80685bb0312049c24b906b030e1ee423287910db209fc0fd86a117fd000601c8ffd008e007c79a800b000201dc171880307ca00c402b40018026004401c8047003e002c7fe8163000212ec010871109aa1ffa010cffd1e6a0d342a0800f0a62000405f87f50092013424981070042174c3158cec8093059c0d880c7248e09641f5857f0e7a4032008c0391ffa011c00f81630002002c85690cd009a0044135924702cd00468668005002242b425d84811faa091200fc013069e004c01c801f000a08ac7fe812709a2012200fc0130072007c7fe8347024e212c0488049808225ea00fc047002600e40058ffd029e054c8c882cb0ab2003c1c5900d017e47141f282e30e4a464c32285da8027002c01c80470026007c7fe8f350eea08ba00fcffd1e6a12ec004822f037606e41f483af003e45b4388401f80121ffa009c0470072002c7fe84bb0092002405d80530026007c02d81bb03720fa41d780f323de06ac37c86ed01de2f3a02dc009017626a439287f70676030200fc15111f2053a009c0090176000425d82c704aa242400f822f0e4a464c0098a0d097e04e2029c0011ffa403c46a90ad071607e400282f10ab208bc00f81548093011c01c800b0092403c1c580fb000a156405d815502a607e40dd81b908620fb2024c2d50dbe011c16b825505aa000401c800b1ffa12ec0248253017603b419d836711f622fc864814680930b5c131826505aa02fc7fe8b5110b603b419e82e3012201244bd804b0b8e395c7108e891bb2246c71a81d3088e026c4d540499006089a023c0391ffa014c0238b51071a01247b182d510b603b419e80910eee012c2e38e0b104208b48b34049808e049c005803900a602247fe84bb1ec61f4c171875d012e120402d8777069e459c41080490096171c7054049866e052a023c03900a63ff47b18f3d024a0d3c0238337024e052c13b8049011a0644805414b9ffa09340fb81f31faa0baa023cffd024e024402341479ffa051c0a5885108360a941dc8276829706ac02d8192828f14c40268493081e1342092c00b0072014c0448ffd0fa63d8c05d8147024a1b7c16a41478c4e1f6c7fe84bb0b7623ec42883af0796048c2cc908d05160a1c16b90c90325049607682cf0a6241cc25d83ed0d7626a41838561045e05d2076c33b10b502ee11682070e4902267fe916d228e02ec07d80890bf502ee07d88d5024e3ff43bb91471e7a0a041b684c70cde03b2029c03900163ff425d800900a6403c8b6877b228e00443e9808908921c840418717079610f40a5408985023cf40f884790fe5014e004803900163ff402985b701123d8c79e834f00761f42044c0391ffa0b92029c089001200e40058ffd0976403413b853902461f4c7b1804d0eee0ebc42880bb0e4a014c04985e903e60b7420d8337104e030600987d8817714e409183af0c9a002485a834f13522194116870903de02ec34f40898072002c7fe855904ee3d8c3bb8fd500a642d41a786031352466c2cc867502d5014e00481f700a61c9201ccffd0b6209dc2ea858b22ba1764004803902f616f4108921300e2014e1038127008100e62c3800922ba1f9c1a78088804700242ec400b8d8a3ff402980230b6e42b4866800b000a030409287d3007214c41b7865f086614e41ee41258b2e121c834865e8183433400290ad0a623ff406084870a16058c2a4888b0a85030654f83c9219a00148568ffd0fa6193401ccfd506f5008e0298ffd0976008c1e9803905c63cf4060916d228e1c840f8876502e612bc70940c19ffa1f4c1718f3d1ec60f541e983c9097614c485a81cd069e091c80e82e904ee1564177864d0a020dec27b8f63059a3d8c4838323031640743cb81270596011e1b687768073) (ReplayFast.packedGroup 6 0x12402781a10d8e10a41ea83d30bee0d3c02c80068007008c11e80090092013c0d0842907a6000c011801300ad000e024804f00120c2437c8002800f0b2c0048049009e0684363834f0fe219140038b3480270024024804f03420f2400d8023002a1be425b80130c9a1c6c4504057897e05da011c0570092013c153802300b60024690801b034214f428d8129067e005c21483d30792140403587a7001e02cc001406b80d60136526804d150901ae00481a107a617dc1e48d21003639ec31e80110de605dc67380290105016e01180090092013c1a7842903420f4c1ea805b0bed008e0048049009e0684274802305961b1c03587f108520f4c02c85f70332405a035c34f00470024024804f034213a400d805708520f4c035806f004607b411785712039008e0d083d3071e008a037cd2100360ba417390c904be008a035c009009e012402b842903421b1c01181e91e79008e0d080590045015e02b8049009e00240358090805300242fb801b03421b2c73d863d0051015e024804f0012068421483d307aa17dc02d834f00ad01ae093805680b71fc48c6881e80b30f4c09a4057845a081c3f8404980ae01641c580490851016602b805900920e2a02cc009009e021a029c67700a5015e298804f001205240008429010d013e491804f00a70004214404f80121c0c37e8053002648b4027803b0fc20b240db405389ce14c424e8368809f4574004922d0131007629680d3097202e4288847f05b2007425986d30159013639d8a88809315940004011861a0042023c5910b89010e1068bff05822f6201ccccb189248145424035954a34aa018ccb30e8230ba012c4c70d9600c473780770d96131c0188e6f067214343ed84d30072176473880350daa39e40948483004a080201cc3390d96131c0188e6f09a602f42ec80359ce2009c36a848b08c900c635d841d0dee32ca016c41d0dee32ba012c58f0a66040c28083db089900863148ccf003b236434540158a8a11240c085190396006c0d0851b002a00841e48428802b072c28d85450892006c0d0870907da049c25b8d21003a10242a2870907da049c00e828f086a005200ec449096e39ec1c28e8103aa068c343400f8e2e22dc47a830907920082001c1cb0a7a06842a28467116e10e40018711001e0c242c98560801f000c38881a10396151445b800f08ce10ec21c801b0a36142c79d826901be1c44810802d097e333a001c1a10a8a119c21c84a3004a00c4001870900020072001c3ed024e0b14835800306ed00c60128467087613e4852801b0396146c0d085450a7a043c810870904320a640d081cb116e003c31086450fe20d3c021402d805a3bf47978f9d04962f42016c63d034606a477f40258342072c2a288b70036146c285853d01d623d433589a90342072c45b800f004a06840e588b7001e12f47058da90532067c25a40258c7a06a414c4021a072164c280845502b9006e6918d17073e347a005c1a105c6002c14440198e322b32009c5fb00561122003c0070336205a003c84d1bfd000600a8013007600540098019003600040108a0d22ba0d743ef8e7f07a612fc25b85fb0a8a001c10f89d68043457401d8098803700648ae8013002a006c2fd84b7003f00ec73f401b80320d740098001004a0084110801b000f004c000801906ba128c2a2801522ba176400f858907aa121c84085d5000e16cc0b8822d045e062c0e6909d03f9007e00c915d002a004c000801e804b00648ae8015002600048ee85b3004a0f4c00f402586ba128c2a280d7227a04a408e811f048e2512010c01906ba004c00080210037006c06b40218026000400c835d08ce13e42a28531002a0214010822f02620be4719802d090e01c449440218026000400c835d08ce13e42518015010a457400f835d0a8a14c42c483d5005a121c47185d5203a08b439b832301c206a423e82cd1b9d006600980150002072c0d083d307aa0f240118021004a00642e38085005217ec298864d0a160bbc80e4029896e34847318381195e1e9c658851b08aa490a012c001002600540e581a107a60f540118021079234940428e7b0c9a08f2011c22f000a1fc2010c1a1090e40741918327018e0a640bc81a9003200845e48e88804339ec0d084871c16092c222873b1779007e01d87de80371514233913d06a9005600a8531002612ec001853f07f2049c0fa915d003612fc560801f038a0f1c5008ca30a5e0efc5b5401f80060054009853103ea049c00d84bf158212ec29f83f900020d7425180cf194614bc00f807f022e1e2c3b38567014a084c592401f803612fc00a800303ea280200dc0030026005429884bb0a7e0fe409381f522ba00047318e7f003636fc02083f3078e299c65989f919462c8431c80b900c20c5c0ef401b8026000400a80030a620d7423384fb09f212ec2ec8127214a128c0fa81e7038a310c03783fd229a080c0ab908107d20164386820511561c9c14840158026000c00084bb0bb20d748ae8127002a47742d9801b003e39fc31c86371c6639bc1e983d90f5600843f080e703aa45342d588aa804328142248a77135221b200fc4b7097e020c65e401b803612dc25f80831975006e7318cdb070232ca00ac00f0e4212dc7318e7f070218ac65940038026000425d81cb03420f241e98541002a049c0018721096e)) (q (ReplayFast.packedGroup 6 0x112442b87e08037002401a801b008e050c214828c808f005c004800d036e44946558000807b005c015805300d100d600487110e260034093803501ce45b4005907102cd00d6004800d024e1c44389803502ce01548388491034100d6835849b0c4a0682006c009001a1ae438883990e1a11cc13c86cb0682080c2ea85b30b6206cc2a283d708861c742a887350dd5003619a800d110a000401a800d001201d4498855f035a0dfc0b34035824e003400480350abe011c0b3803d0892014402b852d00da018c54282831455015e064898e808f00246cb8d9f01e2369a01ac00d001200d401e8613025a025441e403d95de00f201ac00d003700240b3400d866a002409381d5001a039450180470036174c01a80090aa612dc02b4035824e003400481d5066a039450180470036174c01a85d51246158c0b085728037005c00487e722ba1c440f2801b034214e409d4057808236fa01ac1d5006a015c004826d0e21011e19a800907321c4c3888593052a011a02bc00902aa162c2ca8712806b185c00681d5066a0c742d08235242a112c01a85ed0dce005c27d84ed020a13fc41984db015100d611a831d242a002408d80350b41011e7f981a0806b112c420837b0b56172a006c1d50e8e003403c402f8602157a00bc46f002e14c466d8017196600bc28d8405096e39ba017ca0d002f14c400b8a0513f211bc28d802f1422100c02b83a0805f005c062897f005e0d3c2378533131e14c450280d309720074500803505863c3201ac531140a12e44bf853303aa00cc4e1869b057a02dc7774033822a0742017c46f002e14c450284b7005e14cc00b898f0a62031450280d31e0a0754073897f0b42270c34d80b71dcd00be0ff8531002e281406284f509e600cc19a85a1138608544d2831f07f62844237820b097217244bf89b5016e0c140c583e1005e3bf2019c1ff002e14c450286390c9e00d40198215134900d629980910126010404440338a66031429880e7066e062c2af846f0a360edc18087a10115005e1108017018a14c46528a670a3614cc55f80d30066107402381d501ce16845da869b016e3b92019c41d002e03142988ca514ce14cc55f80d3006601041128b2100c20c5c3f581df0466328c05b8cb9022a2ed2019c0170a6232942998abf02da34aa00bc40b006601fc00b80970a62027453b4017802e00d2023c51b1e0500d60198531006a29dc5958bf50662016a00bc0170a6213bc01a844914ee2cac22780670002324201ac40b006601fc04b40178066031400b831d008e088401a40478066102c59b821b0119005e03280c50a6614c40238017066a00cc205806b058a08840468221006a00ca032c533018a14c402380170066102c27a84f303fe08a40468035063a01940f083ef046a0b1425281d50726296c8a1870f00ee0a4a019c047081614c4062853309ea2b14019801715a201c40378a91043628640338061062e0b0c55a823308da00045698ac10aca06fc44a406f818a021c19b853309ea13cc112830503160364550802f00dd00ce2058087018a14cc110851b00662a441128e30806714cc205808304422864004806700c20c5c55a81df000202d405c80331581021e29980910126142445880888107102c043404788161a8c0238083010f14cc50c80c50442021c18f831d1522061455040878a660314043809905920194550851b0576390a04cc5330a622b1406280e715560354158851b069e3c2a043c5310a662b140628009165e039c28d82408107102c298807f013201fc023840b0a62021c04d8b2b01062a2c2888cbc813701fc2058096810f01fc20580aa808f102c023807f010e026c055c097013b14c427284490e4226a42f685551921026e023807f081614c404c4087808e01fc2058531010e026653b809782da0c52043c0470d4614c404b821b166e2cac377808700ca2baa04bc0470d46102c046809900ca025a04cc40b0a621bbc030923b0486034c5fa403580fe14c404b8a77147612e415d8034812f102c04c8096811b14c466e81dd011902662988087030a2caa04bc53115d62f0c030808d81a6090a044c51b1d99021e18a80d30f121dc426f40478d46102c29880c50a662b1456884b90d4a2aac0328aa100e2011c0ff8a19016e0c4c2098ac1010e2a4411280910126142445880771d9d021e205806103bd01c6062853306420a5a023c53315a214c406286a3158a1a94555806515420af419a84b900de02d403580470282472c11085c915221dcc3b38793014a060c03d804102b20daa023c0470b8a44a47ea881880df14c42998ac50972286405b8413158201dc1108ee680d70d440624065818a0cd4298853309ea01cc1ac8235063a0b140ea90ff0dce0d4202dc21b10bd01663988bd080af002429880030985013e03a812d02860b8c6d240498bda00240248c9915022ccc63f877f0fd2107c65740498012075c309814300922c6c52f821b062e077c05b80b9027a2eb2024c0750092289c03b80091fc62c9c17180aa8093002449f83b500ea105c2fa821b009205342628da90a42030c3b187690fca31fc1e18363025e29bc264838b001501261718ebc8047000c3894017802e008c3b58ac48047019400bc6c301ce37ea00ad14711aa005a009c533020e0aa2003c2c30f59000e004804f0092072c00182cb0012) (ReplayFast.packedGroup 6 0x341188051002e0132009c00700020034046873b1972100c0098231065a012a009c007000200342fd873b1972100c046804d0026014400d80550209004e39d80350012000c25d808b11ae040c39d808d006e01ec04086711706043c043832b01be033c3d487bd0ee2344407a864d01de004c05a83cb0a05001e000800d0bf6002403e8cb30082000c04280070136013403d8671021e0cac157809d0a4605dc688864d075e22840758046813b01f4000800d196602c4003c231065a028c003409b8006002401b82b7055e2f3c468810e806f36e4722811d006d0106000800d0bf601f4659814300a2026c02a8041009a02c4082405580f601fc1188671010e013408780cf00c6145405e82af0efe1df43f4877101ca0d8c07a80b5017201540bb404180fa00040068231065a050c020878b0ece028c052409b80fa0004006801b009901060558cb28037000400685fb003601440a180bd020a1da403d80410f7619c404e810e80fb00040068c48805f04740d8401980020034617401780d60432000c017003233b40008127052d000600082fb012a32dc678840300fe03ec543400180020ccc04a8007196d000604d8113005e01f404a809f04f20c7c0898001124a03440598b5f066e08940c591191bce038c36d409f84f2349c0598b5f066e157c112818b09960b4a04dc113005e01f404a800100a217c40598cb4805f15942b5861f005e2e0203ec09500fa18f46038b81044a03641f08e3480fb301c19a8113196e2a1c5c0810d01b201f402880679fae0002024c0b9097e03da00cc3ed002f005c2fd8049003210a4407401980ee00640248067012f01942f68cb70196326c05480e7061a1fb461b87830215019e0a180dd03ae025c085877f0ed21d9c3dd809b00f6019c338809d180d019e6158c451842019c57f409d861a03a204bcca1198e321c0338b2680ef045c5254049813a045c04b807b1352006404e830b01ba007404f80490a2201dc6674097812e027601689a901ba292c57f831700c2038405a810909b1025e4d48019061619c406e8117003a0126016809d01c21d9c05a80b90f7e04240748bee803300646578c45159214bc03f832d009226a406e802d01e501266228caf018a1e1c3b48c99017a2a0200cc0970286006465b804900fe02ac3c587670199025e4d4802d01ba00640248cb7009714bc03f80f280930cb46264017805a33b400b8cdd1352049c2a085ed01122a1c59b8061062e025c060804900962b02060cca1009702e40704049812e0c5c0308049038e030200bc429024e1504286808b002e00fc025809107d6024c76640cb8196045c0318c9a822f18a4540410f9092300a054c0a922ae039a01ac2b7055e08fa003c035000d016e3e580068093016c00340178092001a007c017001d00b60168006821b155400341078536001a034c01700d1041634c8006820308cc00340fb9f76001a07cc853000d03ce54980068143028400340f18262001a058c0b1000d03be00b85e281db107400340eb802e1d12073c41f000d03961d6800681c3077c00340df85fe001a06ec32f000d035e18a8006819b159c00340cb91be001a064c913000d03168e8800681870ae400340c183b2001a04fc09f000d02fe00b8454817b475400340bb802e1e72059d20d000d02b69178006815742dc00340a99342001a052c0a5000d01860308006814f085c003407f80fe001a051c21d000d0206040800680c7018c003409d814e001a04dc0a3000d026600b8500812f086c00340958442001a046c223000d022e00b853e80e7005c00486b1000101ae3f18c4e8067083c003401d83ba001a00dc007044606ba003c01d0116284c093898f00d628444bf801b140a001c5008a7d0aad001e003801d13de25fc28a80331386340c3be87fb00d628440458a130056198c0978450806700740358a110116284c093898f12fe006c502800713de1454019811514021304161802b0cfe0b1433185410e2e023406780730d7a092441f85e500ea04b469c85b4811b02e425980f905b21dbc91c8118806700cc00e408b80d62164508401d803a2772035c01d001a277200ec017000e022c4308a11085201a2003c01d00d6001c1a089f9011a1aec04a842d0006270c502803d056e12dc3484095822a1f6200ec08d140201ac003801d092e000c4e180c711a612fc15b8eee811b001c045c3410fb101ae004801d800e0d0435d4007800e1aec00e8009007a281400389d50702000c25b87d9092e26dc15d8f5c807b000c916916d008d007601e8007003a038435d800300d63ff4238401d8252001e0068a11003a25fc42c8a131352269418b80891402001c4bf4089802e0034219880f1612051200eca0d140a049c4c7897f03a2006e00e8a010056045433189c3016e006a01ec9dd0067049c04489d1131e25fc2638a0d13f214bc01e80b70172270c0198a00811300345084087802e1a3a041c33d002901e600a8e62802710cc009407789920482038c30d0855008e004802280df00241cc406d89921bc2035c0092151019628686e880af195c22c40558992194201fc9a9007d014e004870c808f0024388403d86621f5a01ac40523e1006e15e87390972034c16c80ca801b000c00b800d0546002421487e70cf20002006c00d001200d401e801b248e049c7fc85eb06ba))) (q (q (ReplayFast.packedGroup 5 0x2c26c8007062e2bfc4d48096800f004c1fc8003000e32da009c00300ed003e001800d07f2004c6264007800e03740074007800626a403280071841004e08a8003196e0c345e880b7002626a403280071935004e186808d0006003e00e80e0801b000c676400b800600040468117061a333c01080b90a22198c184858d0b4a17b41938bd1003a2cdc47582e102210026004833d0a1a004a004c50d011612a4001800108e6301c06a8009188a010c54083b300e204ac6638115179d0026001850d180e022c0048cb70806002c08f800e8017000406a847300061b0c76c8f19062202dc05c80588013002c00a80090019005619e850d0016004e0458003196e003e0008473070200540834009800632dc201850d011612a405a800108e61b0c60380d500123c640b281150a0d00260008003180e035423980088017000c000847305c6002c3618c0701aa00340098507001d004e28681030e2e000423981150cd6169402b8099079603fc8d1400f8006000423984dd05a222ec23b85d9203e3c3c3188f10801b00040018c0701aa11cc3618c4500862a041d98071198e045428382d11e25002e00084b7067a0b8c0018cb7000211cc1c0807880130c4438a830d01be0abc3e040078bda02a2001c0030012001c214808a800f001c286800d0a3205dc02680030286002400084b1017214f477c400780061434028800d009a018c28c81770286002400088b9096214f475d40038006001c0008473007a0024133800e8007019c0038003001a05dc0008473007a30bc1c084ad001200ec7c84003800211cc01e80090976022c25b800300160f241e980288007000425b800d0012000c2d6801e8007000c03785d4801f1f7465940078006002425d808b001a29ac04280070d0a1e9c0b7802300a60f2c2d780ba800f0004239803d001a002425d80850116003c4d4800d001203c411782f880030004004800d000e004c2fd842d186e125c0638179097e375a009c007002626a4000800d0bf610b424b8017011a0d0c05381a5179e078c51340178002002400685fb0026001c4d48003092e10b4063822f1251004e0008007085201a2003c001001a001c0098019009a005c028801b01520c6c627401b801a01aa00bc001001a17ec00380130032005c01780b1003500be0008003001a17ec00380130032005c004809316961804040802f1b89006e0038001001a17ec00980190806005c006804d189e040402f801b0efe1df43b38771014a01ec338805d010e2f7c20c80cf009205dc036827d1735006e00687810eb22e6c05a85350c59005e006823100fe14bc00b8095015a1d8433d8072802f) (ReplayFast.packedGroup 4 0x2c161800518622bf426086f4800b0004161800b061a332c01c8005166a148c3bf806101860b843cd8bcf011e069a007c001098e03f2005c00f0852002a007c00f0002312416084c7025202140098e450002000c2fd8cb306720e0408a8e6301060b42009c0030fb619340ed80030289003e171800b804a0002003c003001e004c00381130dee028464c84bb002a310c00585d9000239c436a86e11cf239dc05786590c4a009a005c0010006044c00380151886024400984c7001e028464c812905c601142ec80011a42002c36a86e11d063a0447d81a1079202fc31240158002131c00386f700fe036c6de4013950a003e0008003000e100c004c4c70a42003a003ca670012001c00040098006004c8738009022a00540448b21062e094200ac00121ce002400982c3005619f42a087170a3201d407c804f029a21fc00a8433013203241a78d38802b0004001814d0d7e00542628196802b000425c8ca480270024651801300c22c82009c00102b6042a007c5d9001b39c4005c2e31cf5002600080071966000403285ed001200c4640803f00662d8a004c0011352001e24f8cb280071b2c000c003196e00042958003005a12dc1c0800701a601fc06b899d0f1213843a94007800e000c0938ad0800f000c1f68129000600240068013001e)) (q (ReplayFast.packedGroup 2 0x1bdc55c4005801200145264009800200143a08a84800b000c000800501da0022002c00b000a003c0bb818f0001003e002801100161dbc3b491fd02ed00160058005001e30c4009876f0ed2016c4d48c9880270004007800b031e30c2007c005001626a464c80bd0efa1dc46658001058202e400740058002) (ReplayFast.packedGroup 0 0x1409380070006000426385d90b8e0032003c00701da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27358 : (runProg 6 (evenMask 217) (s27358,get4 s27358 0) p27358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h68 h72 h76 h78 h80 h84 h100 h103 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27358 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1202 20),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2035,(R Z5703 u120 120),Z2035,Z2035⟩,⟨Z2769,(R (R Z6795 u4 4) u68 68),Z2769,Z2769⟩⟩,⟨⟨Z310,(R (R Z4035 u72 72) u120 120),Z310,Z310⟩,⟨Z1380,(R (R Z5187 u78 78) u120 120),Z1380,Z1380⟩,⟨Z2217,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2217,Z2217⟩,⟨Z2982,(R (R Z6866 u4 4) u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4515 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z5462,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R (R Z5968 u4 4) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3092,Z7321,Z3092,Z3092⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4769 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1770,(R (R Z5585 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,Z7748,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1220 20),(R Z5097 u78 78),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2053,Z5722,Z2053,Z2053⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6812 u4 4) u68 68),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R (R Z4175 u78 78) u120 120),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1410,(R (R Z5246 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2238,(R Z5820 u103 103),Z2238,Z2238⟩,⟨Z2998,Z6948,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z757 80),(R Z4579 u100 100),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),(R (R Z6004 u4 4) u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3172 64),Z7512,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z1116,(R Z4810 u72 72),Z1116,Z1116⟩,⟨Z1829,(R (R Z5613 u100 100) u120 120),Z1829,Z1829⟩,⟨(R u49 Z2579 49),(R (R Z6721 u4 4) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3540,Z7830,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1307,Z1307⟩,⟨Z2150,Z5745,Z2150,Z2150⟩,⟨Z2853,(R (R Z6830 u4 4) u68 68),Z2853,Z2853⟩⟩,⟨⟨Z505,(R (R Z4250 u63 63) u127 127),Z505,Z505⟩,⟨(R u12 Z1432 12),(R (R Z5297 u63 63) u127 127),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u12 Z2258 12),Z5844,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3047 u127 127),Z7017,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4643 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1606,Z5526,Z1606,Z1606⟩,⟨(R u80 Z2474 80),Z6138,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3282 64),Z7648,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z1137,(R Z4836 u72 72),Z1137,Z1137⟩,⟨Z1946,(R Z5639 u120 120),Z1946,Z1946⟩,⟨Z2626,(R (R Z6742 u4 4) u68 68),Z2626,Z2626⟩,Z3618⟩⟩,⟨⟨⟨Z261,Z3889,Z261,Z261⟩,⟨Z1346,(R Z5163 u78 78),Z1346,Z1346⟩,⟨Z2179,(R (R Z5770 u100 100) u120 120),Z2179,Z2179⟩,⟨Z2942,(R (R Z6848 u4 4) u68 68),Z2942,Z2942⟩⟩,⟨⟨Z557,Z4422,Z557,Z557⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R Z5863 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3063 64),Z7216,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z980,Z4723,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6356,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3392,Z7703,Z3392,Z3392⟩⟩,⟨⟨Z1175,(R (R (R Z4860 u72 72) u100 100) u103 103),Z1175,Z1175⟩,⟨Z1971,(R Z5666 u100 100),Z1971,Z1971⟩,⟨(R u113 Z2708 113),(R (R Z6762 u4 4) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1207 20),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2039,(R (R Z5707 u63 63) u127 127),Z2039,Z2039⟩,⟨Z2779,(R (R Z6799 u4 4) u68 68),Z2779,Z2779⟩⟩,⟨⟨Z343,(R (R (R Z4048 u63 63) u72 72) u127 127),Z343,Z343⟩,⟨Z1391,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1391,Z1391⟩,⟨Z2222,(R (R Z5801 u63 63) u127 127),Z2222,Z2222⟩,⟨Z2986,(R (R Z6871 u4 4) u68 68),Z2986,Z2986⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4550 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5467 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R (R Z5980 u4 4) u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3099 u128 128),Z7344,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4776 u72 72) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,Z5595,Z1811,Z1811⟩,⟨(R u113 Z2551 113),Z6616,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,Z7770,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5110 u78 78),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R Z5728 u103 103) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120)⟩,⟨Z2841,(R (R Z6816 u4 4) u68 68),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),(R Z4184 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1415 20),Z5255,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2242,(R Z5829 u103 103),Z2242,Z2242⟩,⟨(R Z3021 u63 63),Z6971,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4591 u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1553,(R (R Z5493 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R Z6012 u4 4) u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3205 u128 128),Z7519,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1120,(R (R Z4818 u72 72) u103 103),Z1120,Z1120⟩,⟨(R Z1840 u4 4),Z5620,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u49 Z2590 49),(R (R Z6725 u4 4) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3853,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R Z5141 u78 78),Z1323,Z1323⟩,⟨Z2157,(R (R (R Z5749 u63 63) u120 120) u127 127),Z2157,Z2157⟩,⟨(R u64 Z2857 64),(R (R Z6834 u4 4) u68 68),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4332 u100 100),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1446,(R Z5307 u120 120),Z1446,Z1446⟩,⟨Z2269,(R Z5848 u120 120),Z2269,Z2269⟩,⟨(R Z3051 u127 127),Z7056,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z927,Z4668,Z927,Z927⟩,⟨(R u80 Z1640 80),(R Z5538 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2490 49),Z6170,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R Z3287 u63 63) 64),Z7663,(R u64 (R Z3287 u63 63) 64),(R u64 (R Z3287 u63 63) 64)⟩⟩,⟨⟨Z1144,(R (R Z4841 u72 72) u103 103),Z1144,Z1144⟩,⟨Z1951,(R (R Z5646 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u20 Z2646 20),(R (R Z6750 u4 4) u68 68),(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3635⟩⟩,⟨⟨⟨Z270,(R Z4002 u72 72),Z270,Z270⟩,⟨Z1350,(R Z5172 u78 78),Z1350,Z1350⟩,⟨Z2184,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2184,Z2184⟩,⟨Z2962,(R (R Z6852 u4 4) u68 68),Z2962,Z2962⟩⟩,⟨⟨(R Z562 u76 76),Z4442,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5439 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,Z7238,Z3067,Z3067⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4730 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1735,(R Z5568 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6392,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3397,Z7713,Z3397,Z3397⟩⟩,⟨⟨Z1180,(R (R Z4872 u72 72) u120 120),Z1180,Z1180⟩,⟨Z1975,(R Z5682 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R (R Z6768 u4 4) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1212 20),(R (R (R Z4902 u63 63) u72 72) u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2043,(R Z5711 u100 100),Z2043,Z2043⟩,⟨(R Z2783 u120 120),(R (R Z6803 u4 4) u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4147 u78 78),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1400,(R (R Z5221 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2229,(R (R Z5806 u63 63) u127 127),Z2229,Z2229⟩,⟨Z2990,(R (R Z6876 u4 4) u68 68),Z2990,Z2990⟩⟩,⟨⟨Z696,(R (R Z4558 u100 100) u103 103),Z696,Z696⟩,⟨(R u29 Z1505 29),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R (R Z5988 u4 4) u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3103 u128 128),Z7349,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4799 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1815 u100 100),Z5601,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2555 113),Z6664,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3510,Z7778,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3822,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R Z5118 u78 78),Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R Z5734 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2845 64),(R (R Z6821 u4 4) u68 68),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4194,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5271 u100 100),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u12 Z2246 12),(R (R Z5833 u103 103) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3028,Z6986,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4608 u120 120),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R (R Z6020 u4 4) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3209,Z7547,Z3209,Z3209⟩⟩,⟨⟨Z1125,(R Z4823 u72 72),Z1125,Z1125⟩,⟨(R u109 Z1906 109),(R Z5627 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),(R (R Z6732 u4 4) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R (R Z5150 u78 78) u100 100),Z1330,Z1330⟩,⟨Z2162,(R (R Z5753 u100 100) u103 103),Z2162,Z2162⟩,⟨Z2863,(R (R Z6839 u4 4) u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u12 Z518 12),Z4342,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1462 u76 76),(R (R Z5311 u63 63) u127 127),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2291 u76 76),(R (R Z5852 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3055,Z7159,Z3055,Z3055⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4706 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1654 u128 128),(R (R Z5547 u100 100) u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2496 49),Z6191,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3326,Z7673,Z3326,Z3326⟩⟩,⟨⟨Z1148,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1148,Z1148⟩,⟨Z1957,(R (R Z5651 u63 63) u127 127),Z1957,Z1957⟩,⟨(R (R Z2675 u100 100) u120 120),(R (R Z6754 u4 4) u68 68),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4012 u72 72) u100 100),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1356,(R Z5176 u78 78),Z1356,Z1356⟩,⟨Z2188,(R (R Z5783 u100 100) u120 120),Z2188,Z2188⟩,⟨Z2969,(R (R Z6857 u4 4) u68 68),Z2969,Z2969⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4467 u63 63) u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1489 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R (R Z5872 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3071 64),Z7242,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4755 u72 72) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1756,(R Z5577 u120 120),Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6408,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,Z7721,Z3434,Z3434⟩⟩,⟨⟨Z1193,(R (R Z4877 u72 72) u103 103),Z1193,Z1193⟩,⟨Z1987,(R (R Z5692 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2748,(R (R Z6772 u4 4) u68 68),Z2748,Z2748⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1216,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1216,Z1216⟩,⟨Z2047,(R Z5717 u103 103),Z2047,Z2047⟩,⟨Z2797,(R (R Z6808 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨Z357,(R Z4156 u78 78),Z357,Z357⟩,⟨Z1406,Z5232,Z1406,Z1406⟩,⟨Z2233,(R (R (R Z5813 u63 63) u120 120) u127 127),Z2233,Z2233⟩,⟨Z2994,Z6906,Z2994,Z2994⟩⟩,⟨⟨(R Z747 u16 16),(R Z4564 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5477 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R (R Z5996 u4 4) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7375,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1107,(R (R Z4805 u72 72) u103 103),Z1107,Z1107⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨Z2574,(R (R Z6717 u4 4) u68 68),Z2574,Z2574⟩,⟨Z3530,Z7804,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),(R Z5125 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R Z5739 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2849 64),(R (R Z6825 u4 4) u68 68),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z472 12),Z4218,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1426,(R (R Z5288 u103 103) u120 120),Z1426,Z1426⟩,⟨(R u12 Z2252 12),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3035,Z6993,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4619 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2452 64),Z6058,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3278 64),Z7635,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z1133,(R (R Z4830 u72 72) u103 103),Z1133,Z1133⟩,⟨Z1937,Z5633,Z1937,Z1937⟩,⟨(R u113 Z2614 113),(R (R Z6737 u4 4) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R Z5158 u78 78),Z1341,Z1341⟩,⟨Z2172,(R (R Z5763 u100 100) u103 103),Z2172,Z2172⟩,⟨(R u113 Z2928 113),(R (R Z6843 u4 4) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,(R (R Z4366 u63 63) u127 127),Z550,Z550⟩,⟨(R u29 Z1468 29),Z5424,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),(R Z5858 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3059 64),Z7180,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z936,(R Z4716 u120 120),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6224,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3341,Z7690,Z3341,Z3341⟩⟩,⟨⟨Z1160,(R (R Z4855 u72 72) u120 120),Z1160,Z1160⟩,⟨Z1966,(R Z5659 u120 120),Z1966,Z1966⟩,⟨(R (R (R Z2679 u84 84) u100 100) u120 120),(R (R Z6758 u4 4) u68 68),(R (R (R Z2679 u84 84) u100 100) u120 120),(R (R (R Z2679 u84 84) u100 100) u120 120)⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4020 u72 72) u103 103),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1360,(R (R Z5183 u78 78) u120 120),Z1360,Z1360⟩,⟨Z2199,(R (R (R Z5787 u63 63) u100 100) u127 127),Z2199,Z2199⟩,⟨Z2975,(R (R Z6861 u4 4) u68 68),Z2975,Z2975⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4490,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5457,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R (R Z5960 u4 4) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,Z7265,Z3082,Z3082⟩⟩,⟨⟨(R u20 Z998 20),(R (R (R Z4764 u72 72) u78 78) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1761 u100 100),(R Z5581 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2525 49),Z6506,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,Z7735,Z3451,Z3451⟩⟩,⟨⟨Z1198,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1198,Z1198⟩,⟨Z2030,Z5699,Z2030,Z2030⟩,⟨Z2757,(R (R Z6776 u4 4) u68 68),Z2757,Z2757⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1204,(R Z4892 u72 72),Z1204,Z1204⟩,⟨Z2036,(R (R (R Z5704 u63 63) u120 120) u127 127),Z2036,Z2036⟩,⟨Z2770,(R (R Z6796 u4 4) u68 68),Z2770,Z2770⟩⟩,⟨⟨Z320,(R (R Z4036 u72 72) u120 120),Z320,Z320⟩,⟨Z1383,(R (R Z5188 u78 78) u120 120),Z1383,Z1383⟩,⟨Z2218,Z5797,Z2218,Z2218⟩,⟨Z2983,(R (R Z6867 u4 4) u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4518,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R (R Z5974 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3093,Z7335,Z3093,Z3093⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z4771 u72 72),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1788,(R (R Z5586 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z6526,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,Z7749,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z1221,(R (R Z5098 u78 78) u120 120),Z1221,Z1221⟩,⟨Z2054,Z5723,Z2054,Z2054⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6813 u4 4) u68 68),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4179 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1411,(R Z5248 u100 100),Z1411,Z1411⟩,⟨Z2239,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2239,Z2239⟩,⟨Z2999,Z6952,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z758 80),(R Z4583 u100 100),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z5489,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),(R (R Z6006 u4 4) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3173 64),Z7513,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z1117,(R Z4811 u72 72),Z1117,Z1117⟩,⟨Z1830,(R Z5615 u100 100),Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R (R Z6722 u4 4) u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3564,Z7833,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1316,(R (R Z5138 u78 78) u100 100),Z1316,Z1316⟩,⟨Z2151,(R (R Z5746 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u64 Z2854 64),(R (R Z6831 u4 4) u68 68),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4251 u63 63) u127 127),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5300,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u12 Z2260 12),Z5845,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3048 u127 127),Z7020,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u20 Z895 20),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u64 Z1624 64),Z5527,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u80 Z2476 80),Z6140,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3283 64),Z7660,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z1140,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1140,Z1140⟩,⟨Z1947,(R (R Z5642 u63 63) u127 127),Z1947,Z1947⟩,⟨Z2628,(R (R Z6743 u4 4) u68 68),Z2628,Z2628⟩,Z3620⟩⟩,⟨⟨⟨Z262,(R Z3982 u72 72),Z262,Z262⟩,⟨Z1347,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1347,Z1347⟩,⟨Z2180,(R Z5771 u100 100),Z2180,Z2180⟩,⟨Z2946,(R (R Z6849 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z559 u76 76),(R Z4430 u100 100),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5433 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R Z5864 u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3064 64),Z7227,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z981,(R (R Z4726 u63 63) u127 127),Z981,Z981⟩,⟨Z1712,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3393,Z7705,Z3393,Z3393⟩⟩,⟨⟨Z1177,(R (R (R Z4864 u72 72) u100 100) u120 120),Z1177,Z1177⟩,⟨Z1972,(R Z5670 u100 100),Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R (R Z6765 u4 4) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1208 20),(R (R Z4899 u72 72) u120 120),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2040,(R Z5708 u100 100),Z2040,Z2040⟩,⟨Z2780,(R (R Z6800 u4 4) u68 68),Z2780,Z2780⟩⟩,⟨⟨(R Z347 u72 72),(R Z4122 u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1393,Z5208,Z1393,Z1393⟩,⟨Z2223,Z5802,Z2223,Z2223⟩,⟨Z2987,(R (R Z6872 u4 4) u68 68),Z2987,Z2987⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4551 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5468 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R (R Z5982 u4 4) u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3100 u128 128),Z7345,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4781 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5598 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),Z6632,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3464,Z7771,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z5114 u63 63) u78 78) u127 127),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5729 u103 103),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u64 Z2842 64),(R (R Z6818 u4 4) u68 68),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1416 12),(R (R Z5257 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2243,(R Z5830 u103 103),Z2243,Z2243⟩,⟨(R Z3022 u63 63),Z6974,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4594,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),(R (R Z6014 u4 4) u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3206 u128 128),Z7524,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1121,(R Z4819 u72 72),Z1121,Z1121⟩,⟨(R Z1841 u4 4),(R Z5621 u120 120),(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u49 Z2591 49),(R (R Z6726 u4 4) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R Z5145 u78 78),Z1327,Z1327⟩,⟨Z2158,Z5750,Z2158,Z2158⟩,⟨(R u64 Z2858 64),(R (R Z6835 u4 4) u68 68),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4334,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1452,(R Z5308 u120 120),Z1452,Z1452⟩,⟨Z2271,(R (R (R Z5849 u63 63) u120 120) u127 127),Z2271,Z2271⟩,⟨Z3052,Z7095,Z3052,Z3052⟩⟩,⟨⟨Z928,(R (R Z4671 u63 63) u127 127),Z928,Z928⟩,⟨(R u80 Z1644 80),(R (R Z5541 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2491 49),Z6180,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,Z7665,Z3318,Z3318⟩⟩,⟨⟨Z1145,(R (R Z4845 u72 72) u120 120),Z1145,Z1145⟩,⟨Z1953,(R Z5647 u120 120),Z1953,Z1953⟩,⟨(R u20 Z2647 20),(R (R Z6751 u4 4) u68 68),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3637⟩⟩,⟨⟨⟨Z283,(R Z4006 u72 72),Z283,Z283⟩,⟨Z1353,(R Z5173 u78 78),Z1353,Z1353⟩,⟨Z2185,(R (R Z5779 u100 100) u120 120),Z2185,Z2185⟩,⟨Z2965,(R (R Z6853 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z563 u76 76),Z4446,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R Z5869 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3068,Z7239,Z3068,Z3068⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4731 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1736,(R (R Z5571 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z6404,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3399,Z7715,Z3399,Z3399⟩⟩,⟨⟨Z1181,(R Z4873 u72 72),Z1181,Z1181⟩,⟨Z1976,(R Z5684 u103 103),Z1976,Z1976⟩,⟨Z2731,(R (R Z6769 u4 4) u68 68),Z2731,Z2731⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1213 20),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2044,(R (R Z5713 u100 100) u120 120),Z2044,Z2044⟩,⟨(R Z2784 u120 120),(R (R Z6804 u4 4) u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4150 u78 78) u100 100),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1401,(R Z5227 u103 103),Z1401,Z1401⟩,⟨Z2230,(R Z5807 u120 120),Z2230,Z2230⟩,⟨Z2991,(R (R Z6878 u4 4) u68 68),Z2991,Z2991⟩⟩,⟨⟨Z724,(R (R Z4559 u100 100) u103 103),Z724,Z724⟩,⟨(R u29 Z1506 29),(R Z5473 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),(R (R Z5990 u4 4) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3104 u128 128),Z7351,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4802 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5603,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z6713 u4 4) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3512,Z7797,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R Z5121 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5735,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,(R (R Z6822 u4 4) u68 68),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1423 12),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2247,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2247,Z2247⟩,⟨Z3029,Z6987,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4615,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5503 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R (R Z6022 u4 4) u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3275 64),Z7580,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z1127,(R Z4824 u72 72),Z1127,Z1127⟩,⟨(R Z1920 u103 103),(R (R Z5628 u103 103) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6734 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,(R (R (R Z5153 u78 78) u100 100) u120 120),Z1333,Z1333⟩,⟨Z2164,(R Z5754 u100 100),Z2164,Z2164⟩,⟨(R u49 Z2895 49),(R (R Z6840 u4 4) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4355 u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5312 u63 63) u127 127),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5853 u120 120),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3056,Z7175,Z3056,Z3056⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4707 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),Z6192,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3333,Z7674,Z3333,Z3333⟩⟩,⟨⟨Z1154,(R (R Z4849 u72 72) u100 100),Z1154,Z1154⟩,⟨Z1962,(R (R Z5652 u63 63) u127 127),Z1962,Z1962⟩,⟨(R (R Z2676 u84 84) u120 120),(R (R Z6755 u4 4) u68 68),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z4016 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1357,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1357,Z1357⟩,⟨Z2189,(R (R Z5784 u100 100) u120 120),Z2189,Z2189⟩,⟨Z2970,(R (R Z6858 u4 4) u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4468 u63 63) u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1490 93),(R Z5454 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R (R Z5954 u4 4) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3072,Z7250,Z3072,Z3072⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4756 u72 72) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1757,Z5578,Z1757,Z1757⟩,⟨(R u113 Z2521 113),Z6428,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3436,Z7730,Z3436,Z3436⟩⟩,⟨⟨Z1195,(R (R (R Z4879 u72 72) u103 103) u120 120),Z1195,Z1195⟩,⟨Z1996,Z5695,Z1996,Z1996⟩,⟨Z2749,(R (R Z6773 u4 4) u68 68),Z2749,Z2749⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3769,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1217,(R Z5090 u78 78),Z1217,Z1217⟩,⟨Z2048,Z5718,Z2048,Z2048⟩,⟨(R Z2809 u63 63),(R (R Z6809 u4 4) u68 68),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z363,(R (R Z4159 u78 78) u103 103),Z363,Z363⟩,⟨Z1407,Z5233,Z1407,Z1407⟩,⟨Z2235,(R (R Z5815 u63 63) u127 127),Z2235,Z2235⟩,⟨Z2995,Z6909,Z2995,Z2995⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4574 u100 100) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),Z5478,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),(R (R Z5998 u4 4) u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7490,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1108,(R Z4806 u72 72),Z1108,Z1108⟩,⟨Z1823,(R (R Z5607 u63 63) u127 127),Z1823,Z1823⟩,⟨Z2575,(R (R Z6718 u4 4) u68 68),Z2575,Z2575⟩,⟨Z3531,Z7808,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3842,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u93 Z1292 93),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5741,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2850,(R (R Z6826 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z475 12),Z4230,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5289 u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2253,(R Z5839 u120 120),Z2253,Z2253⟩,⟨Z3041,Z7009,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4620 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),Z6102,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3279 64),Z7638,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z1134,(R Z4831 u72 72),Z1134,Z1134⟩,⟨Z1940,(R Z5634 u120 120),Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R (R Z6739 u4 4) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,(R Z5160 u78 78),Z1342,Z1342⟩,⟨Z2176,(R (R (R Z5764 u100 100) u103 103) u120 120),Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R (R Z6844 u4 4) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,(R (R Z4367 u63 63) u127 127),Z551,Z551⟩,⟨(R u29 Z1470 29),Z5426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3060,Z7203,Z3060,Z3060⟩⟩,⟨⟨(R u20 Z941 20),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6238,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z7694,Z3372,Z3372⟩⟩,⟨⟨Z1167,(R Z4857 u72 72),Z1167,Z1167⟩,⟨Z1967,Z5660,Z1967,Z1967⟩,⟨(R (R (R Z2680 u84 84) u100 100) u120 120),(R (R Z6759 u4 4) u68 68),(R (R (R Z2680 u84 84) u100 100) u120 120),(R (R (R Z2680 u84 84) u100 100) u120 120)⟩,Z3653⟩⟩,⟨⟨⟨Z300,(R Z4022 u72 72),Z300,Z300⟩,⟨Z1368,(R Z5184 u78 78),Z1368,Z1368⟩,⟨Z2209,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2209,Z2209⟩,⟨Z2976,(R (R Z6863 u4 4) u68 68),Z2976,Z2976⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z4506,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5459,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R (R Z5962 u4 4) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3086,Z7269,Z3086,Z3086⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4765 u72 72) u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1762 u100 100),(R Z5582 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2528 49),Z6508,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,Z7741,Z3452,Z3452⟩⟩,⟨⟨Z1199,(R (R Z4885 u72 72) u120 120),Z1199,Z1199⟩,⟨Z2032,Z5700,Z2032,Z2032⟩,⟨Z2758,(R (R Z6777 u4 4) u68 68),Z2758,Z2758⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1205,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1205,Z1205⟩,⟨Z2037,Z5705,Z2037,Z2037⟩,⟨Z2777,(R (R Z6797 u4 4) u68 68),Z2777,Z2777⟩⟩,⟨⟨Z323,(R (R (R Z4046 u63 63) u72 72) u127 127),Z323,Z323⟩,⟨Z1388,(R (R (R (R Z5189 u63 63) u78 78) u120 120) u127 127),Z1388,Z1388⟩,⟨Z2219,(R Z5798 u120 120),Z2219,Z2219⟩,⟨Z2984,(R (R Z6869 u4 4) u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4523 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5464 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R (R Z5976 u4 4) u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3094,Z7336,Z3094,Z3094⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R Z4772 u72 72),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1789,Z5587,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6572,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,Z7751,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1229,(R Z5099 u78 78),Z1229,Z1229⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5724 u63 63) u127 127),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6814 u4 4) u68 68),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4182 u78 78),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1412,Z5253,Z1412,Z1412⟩,⟨Z2240,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2240,Z2240⟩,⟨Z3009,Z6954,Z3009,Z3009⟩⟩,⟨⟨Z776,(R (R (R Z4587 u63 63) u100 100) u127 127),Z776,Z776⟩,⟨(R u93 Z1533 93),(R Z5490 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R (R Z6008 u4 4) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,Z7515,Z3183,Z3183⟩⟩,⟨⟨Z1118,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1118,Z1118⟩,⟨Z1832,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R (R Z6723 u4 4) u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3566,Z7840,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3850,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,(R Z5139 u78 78),Z1321,Z1321⟩,⟨Z2152,(R Z5747 u120 120),Z2152,Z2152⟩,⟨(R u64 Z2855 64),(R (R Z6832 u4 4) u68 68),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4330 u100 100),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1440,(R (R Z5302 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u12 Z2261 12),(R (R Z5846 u63 63) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3049,Z7042,Z3049,Z3049⟩⟩,⟨⟨Z908,(R (R (R Z4648 u63 63) u103 103) u127 127),Z908,Z908⟩,⟨(R Z1627 u16 16),(R (R Z5531 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u80 Z2479 80),Z6154,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 Z3284 64),Z7661,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z1142,(R Z4838 u72 72),Z1142,Z1142⟩,⟨Z1948,(R Z5643 u120 120),Z1948,Z1948⟩,⟨(R u20 Z2644 20),(R (R Z6744 u4 4) u68 68),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3632⟩⟩,⟨⟨⟨Z263,(R Z3994 u72 72),Z263,Z263⟩,⟨Z1348,(R (R (R Z5168 u78 78) u103 103) u120 120),Z1348,Z1348⟩,⟨Z2182,(R Z5772 u100 100),Z2182,Z2182⟩,⟨Z2958,(R (R Z6850 u4 4) u68 68),Z2958,Z2958⟩⟩,⟨⟨(R Z560 u76 76),(R Z4438 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1483 29),Z5436,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3065 64),Z7230,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4727 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1723,Z5566,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z6360,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3394,Z7706,Z3394,Z3394⟩⟩,⟨⟨Z1178,(R (R Z4866 u72 72) u100 100),Z1178,Z1178⟩,⟨Z1973,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R (R Z6766 u4 4) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1209,(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),Z1209,Z1209⟩,⟨Z2041,(R (R Z5709 u100 100) u103 103),Z2041,Z2041⟩,⟨(R Z2781 u120 120),(R (R Z6801 u4 4) u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4138 u78 78),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨Z2224,(R Z5803 u120 120),Z2224,Z2224⟩,⟨Z2988,(R (R Z6874 u4 4) u68 68),Z2988,Z2988⟩⟩,⟨⟨(R Z694 u16 16),(R Z4555 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5469 u100 100) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R (R Z5984 u4 4) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3101 u128 128),Z7346,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4782 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5599,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),Z6648,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z7774,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5116 u78 78),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R Z5730 u103 103),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,⟨Z2843,(R (R Z6819 u4 4) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4187 u63 63) u78 78) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1418 20),(R Z5258 u100 100),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2244,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2244,Z2244⟩,⟨Z3023,Z6975,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4595,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R Z5499 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R (R Z6016 u4 4) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3207 u128 128),Z7526,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1122,(R Z4820 u72 72),Z1122,Z1122⟩,⟨(R u45 Z1873 45),Z5622,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2602 113),(R (R Z6728 u4 4) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3855,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1328,Z1328⟩,⟨Z2159,(R (R Z5751 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2859,(R (R Z6836 u4 4) u68 68),Z2859,Z2859⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4336,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z5309 u63 63) u120 120) u127 127),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2274,Z5850,Z2274,Z2274⟩,⟨(R u64 Z3053 64),Z7148,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z929,(R (R Z4672 u63 63) u127 127),Z929,Z929⟩,⟨(R u80 Z1646 80),(R Z5542 u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2492 49),Z6182,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3319,Z7667,Z3319,Z3319⟩⟩,⟨⟨Z1146,(R Z4846 u72 72),Z1146,Z1146⟩,⟨Z1954,(R Z5648 u120 120),Z1954,Z1954⟩,⟨(R u20 Z2648 20),(R (R Z6752 u4 4) u68 68),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3639⟩⟩,⟨⟨⟨Z292,(R Z4007 u72 72),Z292,Z292⟩,⟨Z1354,(R (R Z5174 u78 78) u120 120),Z1354,Z1354⟩,⟨Z2186,(R Z5780 u100 100),Z2186,Z2186⟩,⟨Z2967,(R (R Z6854 u4 4) u68 68),Z2967,Z2967⟩⟩,⟨⟨(R u12 Z568 12),(R Z4455 u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1487 93),Z5445,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3069 64),Z7240,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z988,(R (R Z4732 u63 63) u127 127),Z988,Z988⟩,⟨Z1737,Z5572,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z6405,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,Z7716,Z3432,Z3432⟩⟩,⟨⟨Z1182,(R Z4874 u72 72),Z1182,Z1182⟩,⟨Z1983,(R Z5689 u120 120),Z1983,Z1983⟩,⟨Z2734,(R (R Z6770 u4 4) u68 68),Z2734,Z2734⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1214 20),(R Z5058 u78 78),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2045,(R Z5715 u100 100),Z2045,Z2045⟩,⟨(R Z2786 u120 120),(R (R Z6806 u4 4) u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4151 u78 78) u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1402,Z5230,Z1402,Z1402⟩,⟨Z2231,Z5809,Z2231,Z2231⟩,⟨Z2992,(R (R Z6879 u4 4) u68 68),Z2992,Z2992⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4560 u100 100) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),Z5474,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R (R Z5992 u4 4) u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7362,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1091,(R (R Z4803 u72 72) u100 100),Z1091,Z1091⟩,⟨Z1819,(R Z5604 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R Z6714 u4 4) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3527,Z7801,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R Z5122 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z5736,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2847,(R (R Z6823 u4 4) u68 68),Z2847,Z2847⟩⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨(R u20 Z1424 20),(R (R Z5284 u63 63) u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u12 Z2249 12),(R Z5835 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3033,Z6988,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4616,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R (R Z6024 u4 4) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3276 64),Z7583,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z1128,(R (R (R Z4825 u63 63) u72 72) u127 127),Z1128,Z1128⟩,⟨Z1924,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2612 113),(R (R Z6735 u4 4) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,(R (R (R (R Z5156 u63 63) u78 78) u100 100) u127 127),Z1335,Z1335⟩,⟨Z2170,(R (R Z5757 u100 100) u120 120),Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R (R Z6841 u4 4) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4356 u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5419,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5856 u63 63) u127 127),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u64 Z3057 64),Z7176,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4708 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),Z6206,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3335,Z7678,Z3335,Z3335⟩⟩,⟨⟨Z1155,(R (R Z4851 u72 72) u103 103),Z1155,Z1155⟩,⟨Z1963,(R Z5655 u103 103),Z1963,Z1963⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z6756 u4 4) u68 68),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4017 u72 72) u103 103),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1358,(R Z5180 u78 78),Z1358,Z1358⟩,⟨Z2197,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z2197,Z2197⟩,⟨Z2972,(R (R Z6859 u4 4) u68 68),Z2972,Z2972⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4474 u100 100),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1491 93),Z5455,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R (R Z5956 u4 4) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3080,Z7251,Z3080,Z3080⟩⟩,⟨⟨(R u20 Z994 20),(R (R (R Z4758 u72 72) u78 78) u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1759 u100 100),Z5579,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2522,Z6472,Z2522,Z2522⟩,⟨Z3437,Z7733,Z3437,Z3437⟩⟩,⟨⟨Z1196,(R (R Z4880 u72 72) u103 103),Z1196,Z1196⟩,⟨Z1999,(R (R Z5697 u63 63) u127 127),Z1999,Z1999⟩,⟨Z2750,(R (R Z6774 u4 4) u68 68),Z2750,Z2750⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3774,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1218 20),(R (R Z5092 u78 78) u100 100),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2049,Z5720,Z2049,Z2049⟩,⟨Z2810,(R (R Z6810 u4 4) u68 68),Z2810,Z2810⟩⟩,⟨⟨Z369,(R Z4162 u78 78),Z369,Z369⟩,⟨Z1408,(R (R Z5234 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2236,(R (R Z5816 u63 63) u127 127),Z2236,Z2236⟩,⟨Z2996,Z6927,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4575 u100 100) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R (R Z6000 u4 4) u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z7501,Z3158,Z3158⟩⟩,⟨⟨Z1111,(R Z4807 u72 72),Z1111,Z1111⟩,⟨Z1824,(R Z5608 u100 100),Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R (R Z6719 u4 4) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3533,Z7820,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z88,Z3843,Z88,Z88⟩,⟨(R u93 Z1293 93),(R Z5129 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,(R (R Z5742 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u64 Z2851 64),(R (R Z6827 u4 4) u68 68),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z478,(R Z4238 u120 120),Z478,Z478⟩,⟨(R u12 Z1429 12),(R Z5290 u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u12 Z2255 12),(R (R Z5842 u63 63) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3045,Z7011,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4623 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5517 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2468 80),Z6134,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3280 64),Z7640,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z1135,(R (R Z4834 u72 72) u120 120),Z1135,Z1135⟩,⟨Z1943,Z5636,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R (R Z6740 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩⟩,⟨⟨⟨Z244,Z3881,Z244,Z244⟩,⟨Z1343,(R (R Z5161 u78 78) u120 120),Z1343,Z1343⟩,⟨Z2177,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z6845 u4 4) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z555,(R (R Z4368 u63 63) u127 127),Z555,Z555⟩,⟨(R u29 Z1472 29),(R Z5427 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2302 45),(R (R Z5861 u63 63) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3061,Z7204,Z3061,Z3061⟩⟩,⟨⟨Z962,(R (R (R Z4719 u63 63) u120 120) u127 127),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5562 u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6250,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z7698,Z3375,Z3375⟩⟩,⟨⟨Z1170,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1170,Z1170⟩,⟨Z1968,Z5661,Z1968,Z1968⟩,⟨Z2681,(R (R Z6760 u4 4) u68 68),Z2681,Z2681⟩,Z3654⟩⟩,⟨⟨⟨Z308,(R Z4030 u72 72),Z308,Z308⟩,⟨Z1369,(R Z5185 u78 78),Z1369,Z1369⟩,⟨Z2211,(R Z5791 u103 103),Z2211,Z2211⟩,⟨Z2978,(R (R Z6864 u4 4) u68 68),Z2978,Z2978⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R Z4510 u63 63) u127 127),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1495 93),(R Z5460 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R (R Z5964 u4 4) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3087,Z7272,Z3087,Z3087⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4766 u72 72) u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1763,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2529 49),Z6512,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,Z7742,Z3454,Z3454⟩⟩,⟨⟨Z1200,(R Z4886 u72 72),Z1200,Z1200⟩,⟨Z2033,(R (R Z5701 u63 63) u127 127),Z2033,Z2033⟩,⟨Z2760,(R (R Z6793 u4 4) u68 68),Z2760,Z2760⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1206 20),(R (R Z4894 u72 72) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2038,(R (R Z5706 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2778,(R (R Z6798 u4 4) u68 68),Z2778,Z2778⟩⟩,⟨⟨Z340,(R (R (R Z4047 u63 63) u72 72) u127 127),Z340,Z340⟩,⟨Z1390,(R (R (R Z5191 u63 63) u78 78) u127 127),Z1390,Z1390⟩,⟨Z2220,Z5799,Z2220,Z2220⟩,⟨Z2985,(R (R Z6870 u4 4) u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R Z5466 u100 100),Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R (R Z5978 u4 4) u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3098,Z7343,Z3098,Z3098⟩⟩,⟨⟨Z1042,(R Z4775 u72 72),Z1042,Z1042⟩,⟨Z1791,Z5593,Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z6588,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,Z7769,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5101 u63 63) u78 78) u127 127),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5725 u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6815 u4 4) u68 68),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4183 u78 78),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1413,(R Z5254 u120 120),Z1413,Z1413⟩,⟨Z2241,(R (R Z5828 u103 103) u120 120),Z2241,Z2241⟩,⟨(R Z3020 u63 63),Z6960,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1535 93),Z5491,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),(R (R Z6010 u4 4) u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3202,Z7517,Z3202,Z3202⟩⟩,⟨⟨Z1119,(R Z4815 u72 72),Z1119,Z1119⟩,⟨Z1835,Z5618,Z1835,Z1835⟩,⟨(R u49 Z2589 49),(R (R Z6724 u4 4) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3852,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R (R Z5140 u78 78) u103 103),Z1322,Z1322⟩,⟨Z2156,(R Z5748 u120 120),Z2156,Z2156⟩,⟨Z2856,(R (R Z6833 u4 4) u68 68),Z2856,Z2856⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4331 u100 100),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1443,(R (R Z5306 u63 63) u127 127),Z1443,Z1443⟩,⟨(R u12 Z2262 12),(R Z5847 u120 120),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3050 u127 127),Z7049,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z926,(R Z4659 u120 120),Z926,Z926⟩,⟨(R u80 Z1638 80),(R Z5532 u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2482 u128 128),Z6156,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u64 (R Z3286 u63 63) 64),Z7662,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩,⟨⟨Z1143,(R Z4840 u72 72),Z1143,Z1143⟩,⟨Z1950,Z5645,Z1950,Z1950⟩,⟨Z2645,(R (R Z6748 u4 4) u68 68),Z2645,Z2645⟩,Z3633⟩⟩,⟨⟨⟨Z267,(R Z3998 u72 72),Z267,Z267⟩,⟨Z1349,(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),Z1349,Z1349⟩,⟨Z2183,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2183,Z2183⟩,⟨Z2959,(R (R Z6851 u4 4) u68 68),Z2959,Z2959⟩⟩,⟨⟨(R Z561 u76 76),(R Z4439 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),Z5438,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z5867 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3066,Z7231,Z3066,Z3066⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4728 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1733,Z5567,Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z6380,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,Z7712,Z3395,Z3395⟩⟩,⟨⟨Z1179,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),Z1179,Z1179⟩,⟨Z1974,(R (R Z5679 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R (R Z6767 u4 4) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1211,(R Z4901 u72 72),Z1211,Z1211⟩,⟨Z2042,(R Z5710 u100 100),Z2042,Z2042⟩,⟨(R Z2782 u120 120),(R (R Z6802 u4 4) u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4142 u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1395,Z5216,Z1395,Z1395⟩,⟨Z2225,Z5804,Z2225,Z2225⟩,⟨Z2989,(R (R Z6875 u4 4) u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z695 u16 16),(R Z4556 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5471 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R (R Z5986 u4 4) u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3102,Z7347,Z3102,Z3102⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5600 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),Z6656,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,Z7776,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5117 u78 78) u100 100),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z5731 u63 63) u103 103) u127 127),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨Z2844,(R (R Z6820 u4 4) u68 68),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1419 12),(R (R Z5267 u63 63) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2245,(R (R Z5832 u103 103) u120 120),Z2245,Z2245⟩,⟨(R Z3024 u63 63),Z6984,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4607 u120 120),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),Z5501,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2397 45),(R (R Z6018 u4 4) u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3208 u128 128),Z7546,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1124,(R (R Z4822 u72 72) u120 120),Z1124,Z1124⟩,⟨(R u109 Z1905 109),(R (R Z5624 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),(R (R Z6729 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,(R (R Z5148 u78 78) u100 100),Z1329,Z1329⟩,⟨Z2161,(R (R Z5752 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u64 Z2860 64),(R (R Z6837 u4 4) u68 68),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z512,(R Z4339 u103 103),Z512,Z512⟩,⟨(R Z1461 u84 84),Z5310,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2280,(R (R Z5851 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3054,Z7154,Z3054,Z3054⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4691 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u80 Z1649 80),(R (R Z5543 u100 100) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2493 49),Z6190,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3320,Z7668,Z3320,Z3320⟩⟩,⟨⟨Z1147,(R Z4847 u72 72),Z1147,Z1147⟩,⟨Z1956,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1956,Z1956⟩,⟨Z2649,(R (R Z6753 u4 4) u68 68),Z2649,Z2649⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4010 u72 72) u100 100),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1355,(R Z5175 u78 78),Z1355,Z1355⟩,⟨Z2187,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2187,Z2187⟩,⟨Z2968,(R (R Z6856 u4 4) u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4466 u63 63) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1488 93),Z5449,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3070 64),Z7241,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4751 u72 72) u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1755,(R (R Z5576 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6406,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3433,Z7720,Z3433,Z3433⟩⟩,⟨⟨Z1183,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1183,Z1183⟩,⟨Z1984,Z5690,Z1984,Z1984⟩,⟨Z2742,(R (R Z6771 u4 4) u68 68),Z2742,Z2742⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1215,(R Z5064 u78 78),Z1215,Z1215⟩,⟨Z2046,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2046,Z2046⟩,⟨Z2787,(R (R Z6807 u4 4) u68 68),Z2787,Z2787⟩⟩,⟨⟨Z356,(R Z4155 u78 78),Z356,Z356⟩,⟨Z1403,(R Z5231 u120 120),Z1403,Z1403⟩,⟨Z2232,(R (R Z5810 u63 63) u127 127),Z2232,Z2232⟩,⟨Z2993,Z6905,Z2993,Z2993⟩⟩,⟨⟨(R Z746 u16 16),(R Z4563 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5476,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R (R Z5994 u4 4) u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7370,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1095,(R Z4804 u72 72),Z1095,Z1095⟩,⟨Z1820,Z5605,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R (R Z6715 u4 4) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3528,Z7803,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),(R (R Z5123 u78 78) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z5737 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2848 64),(R (R Z6824 u4 4) u68 68),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4216 u100 100),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1425 12),(R Z5287 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2251 12),(R (R (R Z5836 u63 63) u103 103) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3034,Z6990,Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4618 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5507 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6034,Z2435,Z2435⟩,⟨(R u64 Z3277 64),Z7606,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z1132,(R Z4827 u72 72),Z1132,Z1132⟩,⟨Z1931,Z5632,Z1931,Z1931⟩,⟨(R u113 Z2613 113),(R (R Z6736 u4 4) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,(R (R Z5157 u78 78) u103 103),Z1337,Z1337⟩,⟨Z2171,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2171,Z2171⟩,⟨(R u113 Z2927 113),(R (R Z6842 u4 4) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4364,Z531,Z531⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5423 u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2297 45),(R Z5857 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3058 64),Z7177,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z934,(R Z4715 u120 120),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5558 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6208,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,Z7689,Z3337,Z3337⟩⟩,⟨⟨Z1158,(R Z4852 u72 72),Z1158,Z1158⟩,⟨Z1965,Z5658,Z1965,Z1965⟩,⟨(R (R Z2678 u84 84) u100 100),(R (R Z6757 u4 4) u68 68),(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,Z3651⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z4019 u72 72) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1359,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1359,Z1359⟩,⟨Z2198,(R Z5786 u100 100),Z2198,Z2198⟩,⟨Z2973,(R (R Z6860 u4 4) u68 68),Z2973,Z2973⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),Z4486,(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1492 93),(R Z5456 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R (R Z5958 u4 4) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3081,Z7253,Z3081,Z3081⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4761 u72 72) u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1760 u100 100),(R (R Z5580 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2523 49),Z6480,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3439,Z7734,Z3439,Z3439⟩⟩,⟨⟨Z1197,(R (R Z4881 u72 72) u103 103),Z1197,Z1197⟩,⟨Z2001,(R Z5698 u120 120),Z2001,Z2001⟩,⟨Z2754,(R (R Z6775 u4 4) u68 68),Z2754,Z2754⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1219 20),(R Z5093 u78 78),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2050,(R Z5721 u120 120),Z2050,Z2050⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6811 u4 4) u68 68),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4163 u78 78),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1409,(R Z5243 u120 120),Z1409,Z1409⟩,⟨Z2237,(R (R Z5819 u103 103) u120 120),Z2237,Z2237⟩,⟨Z2997,Z6946,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4576 u100 100) u120 120),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),(R Z5482 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R (R Z6002 u4 4) u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3169 64),Z7505,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1114,(R (R Z4809 u72 72) u120 120),Z1114,Z1114⟩,⟨Z1826,(R Z5610 u100 100),Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R (R Z6720 u4 4) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3536,Z7821,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3845,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,(R Z5133 u78 78),Z1304,Z1304⟩,⟨Z2136,(R Z5743 u120 120),Z2136,Z2136⟩,⟨Z2852,(R (R Z6829 u4 4) u68 68),Z2852,Z2852⟩⟩,⟨⟨Z495,Z4246,Z495,Z495⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u12 Z2257 12),(R Z5843 u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3046 u127 127),Z7016,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z883,(R (R Z4636 u103 103) u120 120),Z883,Z883⟩,⟨(R u93 Z1593 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2470 80),Z6136,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3281 64),Z7647,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z1136,(R Z4835 u72 72),Z1136,Z1136⟩,⟨Z1945,(R (R Z5637 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u113 Z2617 113),(R (R Z6741 u4 4) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3617⟩⟩,⟨⟨⟨Z247,Z3888,Z247,Z247⟩,⟨Z1344,(R Z5162 u78 78),Z1344,Z1344⟩,⟨Z2178,(R Z5769 u100 100),Z2178,Z2178⟩,⟨(R u113 Z2939 113),(R (R Z6846 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,(R (R Z4418 u63 63) u127 127),Z556,Z556⟩,⟨(R u29 Z1473 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3062,Z7210,Z3062,Z3062⟩⟩,⟨⟨Z979,(R (R (R Z4720 u63 63) u120 120) u127 127),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5563 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6350,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3385,Z7702,Z3385,Z3385⟩⟩,⟨⟨Z1172,(R (R Z4859 u72 72) u100 100),Z1172,Z1172⟩,⟨Z1969,(R (R Z5662 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R (R Z6761 u4 4) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3656⟩⟩,⟨⟨⟨Z309,(R (R Z4034 u72 72) u120 120),Z309,Z309⟩,⟨Z1370,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1370,Z1370⟩,⟨Z2212,(R (R Z5792 u103 103) u120 120),Z2212,Z2212⟩,⟨Z2979,(R (R Z6865 u4 4) u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4511 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5461,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R Z5966 u4 4) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3088,Z7275,Z3088,Z3088⟩⟩,⟨⟨(R u20 Z1004 20),(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1765,Z5584,Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z6522,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,Z7743,Z3455,Z3455⟩⟩,⟨⟨Z1201,(R Z4887 u72 72),Z1201,Z1201⟩,⟨Z2034,(R Z5702 u120 120),Z2034,Z2034⟩,⟨Z2768,(R (R Z6794 u4 4) u68 68),Z2768,Z2768⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27358 ok27358)
