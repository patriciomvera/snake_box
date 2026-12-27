import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s25379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379481342685233922078) (lf 57349) (lf 57349)) (node (lf 1071952929991475342) (lf 1107975678689460260) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510288983) (lf 90170020102166) (lf 6510288983) (lf 6510288983)) (lf 16712114393)) (node (node (lf 900812293645844612) (lf 9371765739143089799212) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135801968418983) (lf 1071965573368102982) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114587295) (lf 129753378816036) (lf 17114587295) (lf 17114587295)) (lf 3211559)) (node (node (lf 118208171532435) (lf 9298276011418640646208) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 12349145096) (lf 4228243487) (lf 4228243487)) (node (lf 16174882985) (lf 15973417070) (lf 16174882985) (lf 16174882985)) (lf 3506553)) (node (node (lf 100617059360903) (lf 1098963530625744908) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270217) (lf 747675608838094862) (lf 14564270217) (lf 14564270217)) (lf 62129856716849) (lf 100067638165556))) (node (node (node (lf 1409392645) (lf 112160789856286) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 1071947981182058534) (lf 1466419) (lf 1466419)) (node (lf 123159866687688) (lf 882787995705966614) (lf 123159866687688) (lf 123159866687688)) (lf 1139548161054703836)) (node (node (lf 112711552835717) (lf 7379517380278345973806) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184565) (lf 14496784472) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990887) (lf 1107976775717748774) (lf 1990887) (lf 1990887)) (lf 3359035)) (node (node (lf 153937533648916) (lf 139654083887216) (lf 153937533648916) (lf 153937533648916)) (node (lf 175926223028284) (lf 6051171644292049518604) (lf 175926223028284) (lf 175926223028284)) (node (lf 1941613) (lf 13288210502) (lf 1941613) (lf 1941613)) (lf 94568603549726)) (node (node (lf 92919941079177) (lf 972862741193359374) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 675621313334919188) (lf 130305886822541) (lf 130305886822541)) (lf 8389566517) (lf 139650191573046))) (node (node (node (lf 1105927) (lf 7379481348182792060968) (lf 1105927) (lf 1105927)) (node (lf 134702322573477) (lf 130852286480432) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 7305658340891777351716) (lf 1827027) (lf 1827027)) (lf 3162371)) (node (node (lf 783713206178758790) (lf 9372062977818008420398) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 828740405888663560) (lf 2056381) (lf 2056381)) (node (lf 16443547813) (lf 13153894448) (lf 16443547813) (lf 16443547813)) (lf 3227975)) (node (node (lf 1843359) (lf 138001058430984) (lf 1843359) (lf 1843359)) (node (lf 125358017388676) (lf 101164465389580) (lf 125358017388676) (lf 125358017388676)) (lf 139104396091565) (lf 100066832859176)) (node (node (lf 15772016811) (lf 1071941933398343700) (lf 15772016811) (lf 15772016811)) (node (lf 12396716473473078755400) (lf 891794094777827348) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 66528440148023) (lf 139651667968076))) (node (node (node (lf 11208351879) (lf 9371846801737359360040) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 891820488761327684) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 12349374500) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 98966046916740) (lf 7896125297933001785398) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107765) (lf 7305658325498614562824) (lf 8389107765) (lf 8389107765)) (node (lf 16577781927) (lf 1062957276547874884) (lf 16577781927) (lf 16577781927)) (lf 3408225)) (node (node (lf 125906229436549) (lf 1130484879725854732) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 118756651761676) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735787) (lf 117659287601196)) (node (node (lf 846771849111306380) (lf 1098963531296833558) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311441748167) (lf 107762072190996) (lf 119311441748167) (lf 119311441748167)) (lf 140204310192311) (lf 138555109113976)))) (node (node (node (node (lf 1106053) (lf 9150368773764572102686) (lf 1106053) (lf 1106053)) (node (lf 26941189365801) (lf 137999849750566) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120901719) (lf 91269531746326) (lf 8120901719) (lf 8120901719)) (lf 1121531563521802424)) (node (node (lf 13624254603) (lf 7527172396562072010796) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 16845946950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348688) (lf 11140464678) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457321)) (node (node (lf 118209782210711) (lf 136352864600136) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 891787498379329544) (lf 12953575599) (lf 12953575599)) (node (lf 1080990369708572840) (lf 972885277557784644) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3375485)) (node (node (lf 1035927981531660455) (lf 1130485979371716622) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13758980235) (lf 1071957875914293262) (lf 13758980235) (lf 13758980235)) (lf 16175194349) (lf 1474612))) (node (node (node (lf 4630814725) (lf 117658348077086) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 11141341222) (lf 16308936883) (lf 16308936883)) (node (lf 136354476007624) (lf 972859988790345750) (lf 136354476007624) (lf 136354476007624)) (lf 9335178535360133824700)) (node (node (lf 9961448981879698046982) (lf 9150404811357684154414) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1116994424628740264) (lf 1099008061853302892) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7315693637) (lf 130853024677926) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 1302683) (lf 9298276037806919712880) (lf 1302683) (lf 1302683)) (node (lf 12953559225) (lf 6051207673089068548108) (lf 12953559225) (lf 12953559225)) (node (lf 68726792233005) (lf 1062968266563715152) (lf 68726792233005) (lf 68726792233005)) (lf 105563719991326)) (node (node (lf 11342766217) (lf 698140415546802196) (lf 11342766217) (lf 11342766217)) (node (lf 1062970472097464460) (lf 828752501322055700) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104933028069) (lf 131954281152576))) (node (node (node (lf 4764803079) (lf 9371729708147047514152) (lf 4764803079) (lf 4764803079)) (node (lf 101716973625493) (lf 1269808) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 882795691481890852) (lf 1728715) (lf 1728715)) (lf 3293443)) (node (node (lf 1155209) (lf 9150449850652492824628) (lf 1155209) (lf 1155209)) (node (lf 2056383) (lf 7305577260705321746440) (lf 2056383) (lf 2056383)) (node (lf 7449927719) (lf 13288128560) (lf 7449927719) (lf 7449927719)) (lf 3211601)) (node (node (lf 29140078370853) (lf 1130512367248523272) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468229558448218118) (lf 882806691430170636) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 130307497500845) (lf 117659019165736)) (node (node (lf 26941055082509) (lf 747682760361295894) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309182611) (lf 9932505108) (lf 16309182611) (lf 16309182611)) (lf 136905775538359) (lf 2031736))) (node (node (node (lf 13356032135) (lf 9150666016837537234984) (lf 13356032135) (lf 13356032135)) (node (lf 11437512780695877238806) (lf 972885282054144068) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 8781532974780047196196) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 98966046916740) (lf 109964048269376) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980123837) (lf 882780298319101960) (lf 16980123837) (lf 16980123837)) (node (lf 16175128745) (lf 108863999836230) (lf 16175128745) (lf 16175128745)) (lf 3514795)) (node (node (lf 1026919682362613892) (lf 747682759690207244) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933166964745) (lf 828744804337893390) (lf 48933166964745) (lf 48933166964745)) (lf 140203907735727) (lf 139649520484396)) (node (node (lf 1062952877763625100) (lf 16845553686) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804250415303) (lf 1062930883168305172) (lf 135804250415303) (lf 135804250415303)) (lf 9372063017957968232630) (lf 6715371534432717832222)))) (node (node (node (node (lf 1204359) (lf 7379517371482252951582) (lf 1204359) (lf 1204359)) (node (lf 62125695688745) (lf 891803996086911014) (lf 62125695688745) (lf 62125695688745)) (node (lf 729161) (lf 10066722838) (lf 729161) (lf 729161)) (lf 2089211)) (node (node (lf 1155085) (lf 7896125292435443646508) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 130852286480464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305049) (lf 1071957877524906022) (lf 15101305049) (lf 15101305049)) (lf 3211569)) (node (node (lf 963870386419851410) (lf 117661435084876) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325175) (lf 1062924286098538504) (lf 17114325175) (lf 17114325175)) (node (lf 1925227) (lf 13153992772) (lf 1925227) (lf 1925227)) (lf 3506557)) (node (node (lf 1384489) (lf 1130494775464869902) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 1071934784022380558) (lf 59928820162629) (lf 59928820162629)) (lf 16443662515) (lf 138550545711156))) (node (node (node (lf 13221568645) (lf 8855401012569777553438) (lf 13221568645) (lf 13221568645)) (node (lf 29140480991253) (lf 107762541953072) (lf 29140480991253) (lf 29140480991253)) (node (lf 761883) (lf 10066984982) (lf 761883) (lf 761883)) (lf 14093884496544365527102)) (node (node (lf 1215997190170861574) (lf 7896107279136445759534) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 499763) (lf 1099009161364930670) (lf 499763) (lf 499763)) (node (lf 1941733) (lf 118759604551728) (lf 1941733) (lf 1941733)) (lf 3522881)) (node (node (lf 10551816850382935736334) (lf 698140414741495816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940561512800755716) (lf 738667307924226060) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132507057873069) (lf 15972810832) (lf 132507057873069) (lf 132507057873069)) (lf 117658348077086)) (node (node (lf 12416524425) (lf 85222083657748) (lf 12416524425) (lf 12416524425)) (node (lf 62127843418185) (lf 9002749779680795328532) (lf 62127843418185) (lf 62127843418185)) (lf 1135043461982863588) (lf 112163608428616))) (node (node (node (lf 2617434119) (lf 7379517376979811090472) (lf 2617434119) (lf 2617434119)) (node (lf 6936804533563976614036) (lf 138001998348358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 1107975676205858852) (lf 1663131) (lf 1663131)) (lf 3482023)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (node (lf 1400987) (lf 675614714117668872) (lf 1400987) (lf 1400987)) (node (lf 1958119) (lf 655408) (lf 1958119) (lf 1958119)) (lf 3391829)) (node (node (lf 10773348927599102173188) (lf 1062934733338279944) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 118210990497927) (lf 7969876222341210996748) (lf 118210990497927) (lf 118210990497927)) (lf 8855504637150434525356) (lf 139649252048936)) (node (node (lf 90673421238059478307651620) (lf 101165472858134) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7852302357) (lf 972878684514615316) (lf 7852302357) (lf 7852302357)) (lf 136905775440087) (lf 131955757547606))) (node (node (node (lf 4899282953) (lf 95669054717996) (lf 4899282953) (lf 4899282953)) (node (lf 135802102669491) (lf 1107993270875504708) (lf 135802102669491) (lf 135802102669491)) (node (lf 8523604055) (lf 8707755005684329529380) (lf 8523604055) (lf 8523604055)) (lf 3408159)) (node (node (lf 5838659603) (lf 117660629778496) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 1071931485487235080) (lf 1564735) (lf 1564735)) (node (lf 16712081637) (lf 129754720993360) (lf 16712081637) (lf 16712081637)) (lf 3244399)) (node (node (lf 10846928735012546469894) (lf 138001058463756) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 48933703852041) (lf 828752500919402510) (lf 48933703852041) (lf 48933703852041)) (lf 9372026984762366017710) (lf 109962840309806)) (node (node (lf 61026184060943) (lf 137999715532836) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804116066455) (lf 129752305074196) (lf 135804116066455) (lf 135804116066455)) (lf 2039929) (lf 9150341752166807830558)))) (node (node (node (node (lf 872488965) (lf 105563719991326) (lf 872488965) (lf 872488965)) (node (lf 62126769446957) (lf 972868789379727398) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622509769) (lf 972878684648833046) (lf 123709622509769) (lf 123709622509769)) (lf 14020088513050675347548)) (node (node (lf 13758472331) (lf 138550008840236) (lf 13758472331) (lf 13758472331)) (node (lf 106115288719529) (lf 1062968269717995608) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 891803991053746214) (lf 1892581) (lf 1892581)) (lf 3522869)) (node (node (lf 5972877333) (lf 131955757547606) (lf 5972877333) (lf 5972877333)) (node (lf 9371810785588483047582) (lf 118756383326216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906726059) (lf 130855037943876) (lf 15906726059) (lf 15906726059)) (lf 3441023)) (node (node (lf 26940786647049) (lf 882790748645785614) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 130851414065166) (lf 130305886871749) (lf 130305886871749)) (lf 2007157) (lf 117659958689846))) (node (node (node (lf 11074183301) (lf 6420241649148895789096) (lf 11074183301) (lf 11074183301)) (node (lf 11363716799950764785684) (lf 118757658394672) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810643) (lf 134150485868566) (lf 1810643) (lf 1810643)) (lf 1148555360443678910)) (node (node (lf 11745222791) (lf 117659421818926) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 16510050422) (lf 1564861) (lf 1564861)) (node (lf 16443613413) (lf 891820483057057840) (lf 16443613413) (lf 16443613413)) (lf 3293509)) (node (node (lf 10671546511) (lf 1130494775062216712) (lf 10671546511) (lf 10671546511)) (node (lf 125358017413317) (lf 7969732107153134878732) (lf 125358017413317) (lf 125358017413317)) (node (lf 139104396091621) (lf 134156257230956) (lf 139104396091621) (lf 139104396091621)) (lf 139648580960286)) (node (node (lf 11745468587) (lf 891797948303196180) (lf 11745468587) (lf 11745468587)) (node (lf 1513262256791060552) (lf 747678907372978196) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1135043461982748852) (lf 1671244))) (node (node (node (lf 10134560903) (lf 7896107275837910876200) (lf 10134560903) (lf 10134560903)) (node (lf 9002857884217955877012) (lf 138004548485228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 972878685588357156) (lf 6510321741) (lf 6510321741)) (lf 3227913)) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 82472499068936) (lf 4362575925) (lf 4362575925)) (node (lf 16577847527) (lf 16509747248) (lf 16577847527) (lf 16577847527)) (lf 3490135)) (node (node (lf 99517145063557) (lf 10402988040) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789254) (lf 972854491232206860) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 13503584177088541573222) (lf 105564659515436)) (node (node (lf 130303739125901) (lf 137998776270870) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106488855) (lf 12349243412) (lf 48934106488855) (lf 48934106488855)) (lf 140204310421687) (lf 131956428636256))) (node (node (node (lf 11342520453) (lf 98967589650476) (lf 11342520453) (lf 11342520453)) (node (lf 101717107859607) (lf 138001997496390) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114603743) (lf 8781623046772594769956) (lf 17114603743) (lf 17114603743)) (lf 3195173)) (node (node (lf 30238650327059) (lf 139650862661696) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523358271) (lf 101164197216264) (lf 8523358271) (lf 8523358271)) (node (lf 16711983273) (lf 1062968271664152664) (lf 16711983273) (lf 16711983273)) (lf 3252619)) (node (node (lf 100617059377319) (lf 972862741059141644) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512009) (lf 8781388847497343172622) (lf 13490512009) (lf 13490512009)) (lf 1144045712696983726) (lf 131953073193006)) (node (node (lf 131404458746023) (lf 1130512369127571492) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076770979996205891734) (lf 7231862349700968775702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130805) (lf 9150359766565317345310))))) (node (node (node (node (node (lf 90117) (lf 7527055295275178770462) (lf 90117) (lf 90117)) (node (lf 1071961176664260750) (lf 11007123492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 729175) (lf 828753600967917590) (lf 729175) (lf 729175)) (lf 16712114361)) (node (node (lf 1006739467) (lf 7527136367765052981292) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322663) (lf 1130534361642156102) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 130852890460196) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 118209782145171) (lf 112163608428616) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 882780299124572168) (lf 8523341871) (lf 8523341871)) (node (lf 16711753897) (lf 16376070260) (lf 16711753897) (lf 16711753897)) (lf 3539321)) (node (node (lf 127005875364007) (lf 10403020812) (lf 127005875364007) (lf 127005875364007)) (node (lf 972888033719779464) (lf 91268994875406) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129722499121) (lf 105565196386356))) (node (node (node (lf 2483134469) (lf 7896125284738862252062) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 1130534359494672422) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007638) (lf 8707745990788493377558) (lf 136354476007638) (lf 136354476007638)) (lf 1139548161054703804)) (node (node (lf 918828891447050372) (lf 100067235512366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614280873) (lf 16846094424) (lf 136901614280873) (lf 136901614280873)) (node (lf 1990891) (lf 11140726822) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 153937533648904) (lf 139654620758136) (lf 153937533648904) (lf 153937533648904)) (node (lf 1441187619047702576) (lf 78074720927756) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 68727060930637) (lf 118760544075846) (lf 68727060930637) (lf 68727060930637)) (lf 95668115193886)) (node (node (lf 11342766245) (lf 1062934733740933134) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472097464516) (lf 82473304375316) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104933028083) (lf 112163071557696))) (node (node (node (lf 1006706695) (lf 7527055300772736909352) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573461) (lf 138004682096688) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 7969741127546529169444) (lf 1827019) (lf 1827019)) (lf 3195139)) (node (node (lf 9597722761) (lf 9372080992216517935150) (lf 9597722761) (lf 9597722761)) (node (lf 1564851) (lf 666607514862911496) (lf 1564851) (lf 1564851)) (node (lf 15369543845) (lf 108857020432432) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 1843393) (lf 882790748243132424) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 891789696731316236) (lf 1630279) (lf 1630279)) (lf 132507057627309) (lf 105564391079976)) (node (node (lf 15771984011) (lf 10403086356) (lf 15771984011) (lf 15771984011)) (node (lf 712787) (lf 81369229557780) (lf 712787) (lf 712787)) (lf 69826975031351) (lf 1753174))) (node (node (node (lf 13355835527) (lf 112161460944936) (lf 13355835527) (lf 13355835527)) (node (lf 11437260579116744491030) (lf 1130512371275055172) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305037) (lf 7305793448880598712356) (lf 15101305037) (lf 15101305037)) (lf 3162383)) (node (node (lf 10000416900) (lf 117659958689846) (lf 10000416900) (lf 10000416900)) (node (lf 8389107757) (lf 747672310303211528) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 1098986073566904388) (lf 15503777959) (lf 15503777959)) (lf 3440993)) (node (node (lf 810742502202318980) (lf 698140415009931276) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 40136939708425) (lf 6051198666989325418510) (lf 40136939708425) (lf 40136939708425)) (lf 132507192090799) (lf 131952938975276)) (node (node (lf 1062952877763674276) (lf 1107970730551590934) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311441748119) (lf 891794095449096212) (lf 119311441748119) (lf 119311441748119)) (lf 135805189939383) (lf 139654620758136)))) (node (node (node (node (lf 1138821) (lf 9297942726354516951070) (lf 1138821) (lf 1138821)) (node (lf 35737416622125) (lf 101166211096614) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510288969) (lf 101165136478230) (lf 6510288969) (lf 6510288969)) (lf 1024123)) (node (node (lf 11476787339) (lf 109962706092076) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 118757658394704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457315920) (lf 882806693175001126) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506473)) (node (node (lf 118209782145159) (lf 139651399532616) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114341567) (lf 8707754990291166740488) (lf 17114341567) (lf 17114341567)) (node (lf 1117019166727536808) (lf 1062957271447371844) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3391869)) (node (node (lf 1035923583082487942) (lf 738675560569667598) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15772246155) (lf 12349194254) (lf 15772246155) (lf 15772246155)) (lf 16175186156) (lf 117659824472116))) (node (node (node (lf 9463472261) (lf 131951999451166) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 16845684774) (lf 12282388627) (lf 12282388627)) (node (lf 778333) (lf 1062931982679932950) (lf 778333) (lf 778333)) (lf 2089087)) (node (node (lf 1215988393071165446) (lf 9371765740242601426990) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1116998273120780456) (lf 1108015261108060268) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7315693605) (lf 107764488110128) (lf 7315693605) (lf 7315693605)) (lf 3440961)) (node (node (lf 1269907) (lf 698134917183275016) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 828744804203675660) (lf 106115624304824) (lf 106115624304824)) (node (lf 110016382146554406048989228) (lf 1108004263508508752) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 109961766567966)) (node (node (lf 101716168319113) (lf 738675560972320788) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854107422429315212) (lf 7231862348601457147924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104933028021) (lf 136352327729216))) (node (node (node (lf 1543626759) (lf 98967321215016) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025317) (lf 2056240) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 891802890870849572) (lf 2056403) (lf 2056403)) (lf 3326211)) (node (node (lf 9530605704) (lf 9298023803242437673012) (lf 9530605704) (lf 9530605704)) (node (lf 1466539) (lf 666607517010395144) (lf 1466539) (lf 1466539)) (node (lf 7986798663) (lf 118753162035248) (lf 7986798663) (lf 7986798663)) (lf 3244369)) (node (node (lf 24741763391493) (lf 85221278613512) (lf 24741763391493) (lf 24741763391493)) (node (lf 12027736550504451858438) (lf 101164465651724) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 139104127393965) (lf 131952670539816)) (node (node (lf 59926672416805) (lf 1130494776001740822) (lf 59926672416805) (lf 59926672416805)) (node (lf 133055269986450) (lf 882806691967041556) (lf 133055269986450) (lf 133055269986450)) (lf 140204444672231) (lf 2064508))) (node (node (node (lf 7305658333200028598407) (lf 9298275998224501112872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437512784544503480342) (lf 1130522266879852612) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338135) (lf 9076680879959936892964) (lf 6510338135) (lf 6510338135)) (lf 3424537)) (node (node (lf 12080816260) (lf 7896107289032050409536) (lf 12080816260) (lf 12080816260)) (node (lf 12685058221) (lf 891787497708060680) (lf 12685058221) (lf 12685058221)) (node (lf 16711999689) (lf 1071965575314260038) (lf 16711999689) (lf 16711999689)) (lf 3539297)) (node (node (lf 1026919682631049348) (lf 85221546786828) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933703852101) (lf 82472901722126) (lf 48933703852101) (lf 48933703852101)) (lf 140203773485231) (lf 98967723868206)) (node (node (lf 1433647) (lf 747687708499165220) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 1107966880113098772) (lf 119311441649815) (lf 119311441649815)) (lf 9150697582724241866934) (lf 7379454321087469649950)))) (node (node (node (node (lf 1204363) (lf 7527091324072197799966) (lf 1204363) (lf 1204363)) (node (lf 62126769446959) (lf 1130512369261789222) (lf 62126769446959) (lf 62126769446959)) (node (lf 991321) (lf 882806692101259286) (lf 991321) (lf 991321)) (lf 2056435)) (node (node (lf 9887797121270128132100) (lf 117659287601196) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106115288719541) (lf 135250333057104) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709958095064) (lf 12349390886) (lf 123709958095064) (lf 123709958095064)) (lf 3244337)) (node (node (lf 963870385950048390) (lf 131955086458956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819226783) (lf 1071931485487497224) (lf 12819226783) (lf 12819226783)) (node (lf 7449976939) (lf 8707836088069808390212) (lf 7449976939) (lf 7449976939)) (lf 3539325)) (node (node (lf 26940786663461) (lf 85221681004558) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 9530114062) (lf 44535388872717) (lf 44535388872717)) (lf 16577880275) (lf 139650057355316))) (node (node (node (lf 10000375941) (lf 9371909846634584522782) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412517) (lf 108862053597232) (lf 64324987412517) (lf 64324987412517)) (node (lf 778323) (lf 118757322850326) (lf 778323) (lf 778323)) (lf 140204310388959)) (node (node (lf 10671480971) (lf 9150485876150976970798) (lf 10671480971) (lf 10671480971)) (node (lf 516147) (lf 1130538762373087342) (lf 516147) (lf 516147)) (node (lf 2007269) (lf 129754720993328) (lf 2007269) (lf 2007269)) (lf 3178821)) (node (node (lf 10551960965571011592206) (lf 738675560167014408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 828752500785184780) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104127639757) (lf 16509747280) (lf 139104127639757) (lf 139104127639757)) (lf 131951999451166)) (node (node (lf 828755251310133384) (lf 137998641790996) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192781) (lf 9076536755975767752724) (lf 62128917192781) (lf 62128917192781)) (lf 1135043461982863540) (lf 1638472))) (node (node (node (lf 4764917767) (lf 100066832859176) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424759972) (lf 12349300816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 11006246948) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (node (lf 2056363) (lf 828744803935240200) (lf 2056363) (lf 2056363)) (node (lf 2023655) (lf 14496235568) (lf 2023655) (lf 2023655)) (lf 3424597)) (node (node (lf 99517413531813) (lf 1071941932593037320) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200129735) (lf 107761535320076) (lf 126458200129735) (lf 126458200129735)) (lf 9298226494919463764140) (lf 95669054717996)) (node (node (lf 90673421238059478307651596) (lf 882790749182656534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308438262711205908) (lf 1062950677062189076) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 136905775440055) (lf 136353804124246))) (node (node (node (lf 9740205152082650513412) (lf 8855220876281263800364) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015777091751) (lf 13154607172) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054815) (lf 9076689887159191650340) (lf 6376054815) (lf 6376054815)) (lf 3440927)) (node (node (lf 3691241495) (lf 131954281152576) (lf 3691241495) (lf 3691241495)) (node (lf 4362592311) (lf 9127198728) (lf 4362592311) (lf 4362592311)) (node (lf 16175112393) (lf 130854232637520) (lf 16175112393) (lf 16175112393)) (lf 3309935)) (node (node (lf 10847144907794660253702) (lf 882790748511567884) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 119310502125765) (lf 7231862345302922264590) (lf 119310502125765) (lf 119310502125765)) (lf 1080995317913796782) (lf 112161863598126)) (node (node (lf 61026049777679) (lf 101166076878884) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 6125057705276382412822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1693419988264583256) (lf 9297915704756752678942)))) (node (node (node (node (lf 1409359877) (lf 109961766567966) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446953) (lf 1130522264866586662) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930391) (lf 1062950677196406806) (lf 136904298930391) (lf 136904298930391)) (lf 14020088513050675347516)) (node (node (lf 11610988677) (lf 139649520484396) (lf 11610988677) (lf 11610988677)) (node (lf 136902151184567) (lf 1071975468972752984) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 108862791794726) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 5972877321) (lf 136353804124246) (lf 5972877321) (lf 5972877321)) (node (lf 1581121) (lf 129751499767816) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 135253084520516) (lf 16040943819) (lf 16040943819)) (lf 3506559)) (node (node (lf 1333091880732508196) (lf 891797947900542990) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 112713566560397) (lf 675621311187435540) (lf 112713566560397) (lf 112713566560397)) (lf 8389599349) (lf 131953610063926))) (node (node (node (lf 13221666949) (lf 7527046293573482151976) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950764670996) (lf 138003205521456) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810635) (lf 747687701318516772) (lf 1810635) (lf 1810635)) (lf 1148555360443547838)) (node (node (lf 11745353871) (lf 131953073193006) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 16846340214) (lf 1548467) (lf 1548467)) (node (lf 15906676933) (lf 107757508788272) (lf 15906676933) (lf 15906676933)) (lf 3342661)) (node (node (lf 14966579351) (lf 85221278351368) (lf 14966579351) (lf 14966579351)) (node (lf 112163609419908) (lf 8781388846397831544844) (lf 112163609419908) (lf 112163609419908)) (node (lf 132507057823949) (lf 135255768875116) (lf 132507057823949) (lf 132507057823949)) (lf 94569274638376)) (node (node (lf 11611234443) (lf 1130512368053829652) (lf 11611234443) (lf 11611234443)) (node (lf 1513271052884082760) (lf 91269397528596) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2023543) (lf 117661435084876))) (node (node (node (lf 11208302727) (lf 8855337967672552390696) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424645268) (lf 130854233006190) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 1062950678135930916) (lf 8389402717) (lf 8389402717)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 109963377180726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 828752500516749320) (lf 4362575917) (lf 4362575917)) (node (lf 16040911047) (lf 891820490707484740) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 99517413499013) (lf 16845438984) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200121478) (lf 1062926485121794060) (lf 126458200121478) (lf 126458200121478)) (lf 13503521126143666995246) (lf 109962706092076)) (node (node (lf 103915460010125) (lf 1062934734277804054) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426915254295) (lf 7305793440084505690132) (lf 65426915254295) (lf 65426915254295)) (lf 135805995245751) (lf 136355548954736))) (node (node (node (lf 13490004101) (lf 9297969755648862617644) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669479) (lf 972886381565771846) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321375) (lf 9002983975657512042532) (lf 15101321375) (lf 15101321375)) (lf 3227941)) (node (node (lf 47830836371475) (lf 9150548936441364922432) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309039) (lf 972878683709308936) (lf 4228309039) (lf 4228309039)) (node (lf 15369576617) (lf 14497022040) (lf 15369576617) (lf 15369576617)) (lf 3408249)) (node (node (lf 96218610196615) (lf 1062934733606715404) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564270277) (lf 9002749776382260445198) (lf 14564270277) (lf 14564270277)) (lf 1974385) (lf 136351119769646)) (node (node (lf 131403384938639) (lf 972867689868099620) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 7305649325995941199894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130777) (lf 9297933719155262193694))))) (node (node (node (node (node (lf 90119) (lf 95668115193886) (lf 90119) (lf 90119)) (node (lf 1071961176664227982) (lf 16845668388) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769431) (lf 7305658333195195957270) (lf 66526963769431) (lf 66526963769431)) (lf 136905641107641)) (node (node (lf 9597722763) (lf 105564659515436) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 1107994370387132486) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944728738600517712) (lf 101166210220070) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863)) (node (node (lf 100615985488007) (lf 117661166649416) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 8707745983091911983112) (lf 8523341855) (lf 8523341855)) (node (lf 1117024664420122824) (lf 8707755023276515573828) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3187075)) (node (node (lf 127005338427527) (lf 16845471756) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 78070694674446) (lf 1663051) (lf 1663051)) (lf 13577312605488510795824) (lf 109963242962996))) (node (node (node (lf 4630618117) (lf 8855355976573503766558) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 1098969578946330662) (lf 12282405043) (lf 12282405043)) (node (lf 136354006221000) (lf 107762206408726) (lf 136354006221000) (lf 136354006221000)) (lf 1139548161054572732)) (node (node (lf 1171471) (lf 7896026214343152943150) (lf 1171471) (lf 1171471)) (node (lf 136902151184553) (lf 1071986464089030764) (lf 136902151184553) (lf 136902151184553)) (node (lf 133056612319460) (lf 118758396592166) (lf 133056612319460) (lf 133056612319460)) (lf 3350935)) (node (node (lf 153937533632520) (lf 139654889193596) (lf 153937533632520) (lf 153937533632520)) (node (lf 175926223028272) (lf 5534689831825006821388) (lf 175926223028272) (lf 175926223028272)) (node (lf 68727060930605) (lf 129755660517446) (lf 68727060930605) (lf 68727060930605)) (lf 98966650126366)) (node (node (lf 101716168335497) (lf 1071941932995690510) (lf 101716168335497) (lf 101716168335497)) (node (lf 990904631520952460) (lf 6125057704176870785044) (lf 990904631520952460) (lf 990904631520952460)) (lf 136905641320629) (lf 1572928))) (node (node (node (lf 1543577607) (lf 95668786282536) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447589) (lf 134150821412912) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056415) (lf 91270471270436) (lf 2056415) (lf 2056415)) (lf 3219847)) (node (node (lf 1171597) (lf 7379517383576880857140) (lf 1171597) (lf 1171597)) (node (lf 1564843) (lf 828743704423596040) (lf 1564843) (lf 1564843)) (node (lf 1892455) (lf 1062958370958917680) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 15033958558) (lf 1130511267736879112) (lf 15033958558) (lf 15033958558)) (node (lf 1468229559387750471) (lf 76971183046668) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 139104127590605) (lf 112161460944936)) (node (node (lf 1053937981860438154) (lf 16845537300) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16309215443) (lf 972858889278455828) (lf 16309215443) (lf 16309215443)) (lf 140204444672243) (lf 1835104))) (node (node (node (lf 11208417415) (lf 117659019165736) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544503578662) (lf 107762542051396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16980386013) (lf 7969876235535350530084) (lf 16980386013) (lf 16980386013)) (lf 3211535)) (node (node (lf 12080816274) (lf 138550679928886) (lf 12080816274) (lf 12080816274)) (node (lf 12953559221) (lf 91268592222216) (lf 12953559221) (lf 12953559221)) (node (lf 16712081639) (lf 1107993272821661764) (lf 16712081639) (lf 16712081639)) (lf 3473761)) (node (node (lf 1026919682631073957) (lf 738675560435449868) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 48933703852103) (lf 81373390077966) (lf 48933703852103) (lf 48933703852103)) (lf 140203907735783) (lf 136350985551916)) (node (node (lf 1062944631225090188) (lf 10066550806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 108861583835156) (lf 122610110881991) (lf 122610110881991)) (lf 9372063017957968363734) (lf 139654889193596)))) (node (node (node (node (lf 1204357) (lf 98966650126366) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 138001058676774) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967257) (lf 82468741185558) (lf 8120967257) (lf 8120967257)) (lf 1040507)) (node (node (lf 13624270987) (lf 8855337969871575646252) (lf 13624270987) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 138003205521488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401323098192) (lf 891813892429758502) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391789)) (node (node (lf 819742003734659206) (lf 9150666034429723279432) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 108860778528776) (lf 12819292335) (lf 12819292335)) (node (lf 1117024664419893416) (lf 1071964470836330564) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3416479)) (node (node (lf 1035927981128999046) (lf 1130493675953225742) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128656552321162) (lf 107761669537806) (lf 128656552321162) (lf 128656552321162)) (lf 16577896691) (lf 131953475846196))) (node (node (node (lf 10000343173) (lf 136350046027806) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 12349300784) (lf 16308953267) (lf 16308953267)) (node (lf 761939) (lf 1098960780235767830) (lf 761939) (lf 761939)) (lf 14093884496544902529118)) (node (node (lf 1215997189164187654) (lf 7527172397661583638574) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1116998273120764072) (lf 15838961772) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 7852564517) (lf 108863999754288) (lf 7852564517) (lf 7852564517)) (lf 3473729)) (node (node (lf 1269899) (lf 698136016694919176) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 82472767504396) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 14496235600) (lf 139104396091627) (lf 139104396091627)) (lf 112160789856286)) (node (node (lf 12416524453) (lf 747682760227078164) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097415308) (lf 7305649324896429572116) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 136905641205941) (lf 138551351017536))) (node (node (node (lf 2617368583) (lf 9150395800859894513704) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025301) (lf 107764488822852) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 972867685371478052) (lf 1728667) (lf 1728667)) (lf 3416479)) (node (node (lf 1204243) (lf 9298059832039456702516) (lf 1204243) (lf 1204243)) (node (lf 1466523) (lf 81372987424776) (lf 1466523) (lf 1466523)) (node (lf 7986798631) (lf 129749620490288) (lf 7986798631) (lf 7986798631)) (lf 3293521)) (node (node (lf 10773132750418941878276) (lf 137997836746760) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1468229559387742214) (lf 1062950676525318156) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 9298240007368016167116) (lf 136350717116456)) (node (node (lf 59926672416781) (lf 85222217875478) (lf 59926672416781) (lf 59926672416781)) (node (lf 7852466245) (lf 891813891221798932) (lf 7852466245) (lf 7852466245)) (lf 140204444672215) (lf 2080894))) (node (node (node (lf 1122313) (lf 7379481350381815316524) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 1062957274601717828) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523620447) (lf 107763145932836) (lf 8523620447) (lf 8523620447)) (lf 3490073)) (node (node (lf 1237015) (lf 9371846814931498893376) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 74772159791112) (lf 16980091061) (lf 16980091061)) (node (lf 16711999657) (lf 13289062470) (lf 16711999657) (lf 16711999657)) (lf 3195245)) (node (node (lf 1368103) (lf 137998104920076) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 6125057700878335901710) (lf 44535120437257) (lf 44535120437257)) (lf 140203773452463) (lf 100067235512366)) (node (node (lf 26941189316623) (lf 1130494776941264932) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 9932767252) (lf 135804250415255) (lf 135804250415255)) (lf 9372063017957162926262) (lf 92369580261406)))) (node (node (node (node (lf 80273610948740) (lf 9150404802561591132190) (lf 80273610948740) (lf 80273610948740)) (node (lf 35737416605737) (lf 91269867634726) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288969) (lf 891813891356016662) (lf 6510288969) (lf 6510288969)) (lf 2056427)) (node (node (lf 1207006484530044932) (lf 123156845821996) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 101717107974313) (lf 1269840) (lf 101717107974313) (lf 101717107974313)) (node (lf 843877) (lf 882796791798988838) (lf 843877) (lf 843877)) (lf 3391797)) (node (node (lf 963870386419851398) (lf 136353133035596) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325167) (lf 1098953083654373384) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 118760409858116) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 22542605918217) (lf 137998239137806) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 118756785979406) (lf 59928820162573) (lf 59928820162573)) (lf 16577880243) (lf 105565330604086))) (node (node (node (lf 11074117765) (lf 9150666011339979096094) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 138001997414448) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 129752439291926) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310388927)) (node (node (lf 11745222795) (lf 9371846805035894243374) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 16846274670) (lf 417835) (lf 417835)) (node (lf 1876165) (lf 130854232637488) (lf 1876165) (lf 1876165)) (lf 3195205)) (node (node (lf 10551960982613777399830) (lf 1130493675550572552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 7231862344203410636812) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127639725) (lf 129756868477016) (lf 139104127639725) (lf 139104127639725)) (lf 136350046027806)) (node (node (lf 1400875) (lf 101165472841748) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 90169885884436) (lf 62128917192777) (lf 62128917192777)) (lf 1117027414004498612) (lf 117661166649416))) (node (node (node (lf 4765048839) (lf 7896026211044618059816) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759956) (lf 118759605100632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 882806693040783396) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 14161191059) (lf 139650057355316) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 7305586267904576503816) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892551) (lf 15838576688) (lf 1892551) (lf 1892551)) (lf 3359063)) (node (node (lf 95119098552453) (lf 1130534357481406472) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661167575174) (lf 8707754992490189996044) (lf 117661167575174) (lf 117661167575174)) (lf 1957999) (lf 98967589650476)) (node (node (lf 95119232770189) (lf 891797948437413910) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1071957876316946452) (lf 1761367) (lf 1761367)) (lf 136905775308983) (lf 138552827412566))) (node (node (node (lf 11342520455) (lf 9371729710346070769708) (lf 11342520455) (lf 11342520455)) (node (lf 105015777091735) (lf 16845930564) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523603999) (lf 108862657576996) (lf 8523603999) (lf 8523603999)) (lf 3490079)) (node (node (lf 5838725143) (lf 136352327729216) (lf 5838725143) (lf 5838725143)) (node (lf 4362592303) (lf 882806691161735176) (lf 4362592303) (lf 4362592303)) (node (lf 16175112361) (lf 134152767570000) (lf 16175112361) (lf 16175112361)) (lf 3457393)) (node (node (lf 10847144912192706764806) (lf 891797947766325260) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13490512069) (lf 7305649321597894688782) (lf 13490512069) (lf 13490512069)) (lf 1144046262788374702) (lf 1425454)) (node (node (lf 96218744414351) (lf 882795697320525860) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 738672805482364950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 206716307161176) (lf 7527046288075924013086)))) (node (node (node (node (lf 2483101701) (lf 7896107270340352737310) (lf 2483101701) (lf 2483101701)) (node (lf 11216124826914795126824) (lf 1062940781927301158) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136903762043081) (lf 1071957876451164182) (lf 136903762043081) (lf 136903762043081)) (lf 14020088513050675216444)) (node (node (lf 13758472325) (lf 9298276000423524368428) (lf 13758472325) (lf 13758472325)) (node (lf 136901614297257) (lf 1130534362850115672) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 972868784883367974) (lf 1990885) (lf 1990885)) (lf 3408183)) (node (node (lf 5972860937) (lf 139652339056726) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047702576) (lf 130851011411976) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040943787) (lf 1062958370958999622) (lf 16040943787) (lf 16040943787)) (lf 3539327)) (node (node (lf 1333088032240467976) (lf 85221681266702) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886871693) (lf 828744804740546580) (lf 130305886871693) (lf 130305886871693)) (lf 68727597867061) (lf 136351656640566))) (node (node (node (lf 13221798021) (lf 94569274638376) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 129752774836272) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 828753601907441700) (lf 2056413) (lf 2056413)) (lf 1148555359906676926)) (node (node (lf 96217938911371) (lf 136351119769646) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 6051162634893771505672) (lf 1548459) (lf 1548459)) (node (lf 15906676901) (lf 1062957271447273520) (lf 15906676901) (lf 15906676901)) (lf 3162439)) (node (node (lf 8191210140077751713934) (lf 137997836484616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026932878649892996) (lf 9002749775282748817420) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132507057823917) (lf 135255903092846) (lf 132507057823917) (lf 132507057823917)) (lf 95668786282536)) (node (node (lf 15772000427) (lf 85222083919892) (lf 15772000427) (lf 15772000427)) (node (lf 1513271053890756684) (lf 101165002260500) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 69827109511255) (lf 131955086458956))) (node (node (node (lf 13355786375) (lf 9150485872852442087464) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 138004682702958) (lf 1499191) (lf 1499191)) (node (lf 761933) (lf 1071957877390688292) (lf 761933) (lf 761933)) (lf 3326217)) (node (node (lf 1220629) (lf 7896107283534492270646) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 90169080578056) (lf 8389140541) (lf 8389140541)) (node (lf 16040911015) (lf 107764488208452) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 125906229502117) (lf 698136016963354636) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9395896332) (lf 1646665) (lf 1646665)) (lf 13503584177088541573166) (lf 112161729380396)) (node (node (lf 130304812884133) (lf 1071941933532561430) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426780905495) (lf 882786896194338836) (lf 65426780905495) (lf 65426780905495)) (lf 140204310323415) (lf 138554572243056))) (node (node (node (lf 110512261111941) (lf 100067101294636) (lf 110512261111941) (lf 110512261111941)) (node (lf 135802102669463) (lf 1130522267014070342) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587351) (lf 9076770951952484466724) (lf 17114587351) (lf 17114587351)) (lf 3309861)) (node (node (lf 47832447049751) (lf 9371909865326282195008) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 1062950676256882696) (lf 4228309023) (lf 4228309023)) (node (lf 16712081609) (lf 1071986466035187820) (lf 16712081609) (lf 16712081609)) (lf 3424633)) (node (node (lf 127005338443943) (lf 1071941932861472780) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502109321) (lf 9076536752677232869390) (lf 119310502109321) (lf 119310502109321)) (lf 62129856946257) (lf 138550143057966)) (node (node (lf 855780147877691534) (lf 1062939682415673380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 7969732112650693017622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130745) (lf 6715398556030482104350))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8855220868584682405918) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8781505959233624260750) (lf 91269867372582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510288983) (lf 747680006884605974) (lf 6510288983) (lf 6510288983)) (lf 16711884985)) (node (node (lf 11476770955) (lf 8855301941074556616748) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 13288824902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348696) (lf 91264834207782) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326247)) (node (node (lf 118208171532423) (lf 131954818023496) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575607) (lf 107761266884616) (lf 12953575607) (lf 12953575607)) (node (lf 1117024664420122792) (lf 108864805060676) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3219847)) (node (node (lf 819750800968704134) (lf 698140415144149006) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15772262603) (lf 9529851918) (lf 15772262603) (lf 15772262603)) (lf 1657386792527724592) (lf 112162266251316))) (node (node (node (lf 4630683653) (lf 9298077834343338311710) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 1107976778201088038) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454570696) (lf 108861718052886) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1139548160517701820)) (node (node (lf 25840603750411) (lf 8855256906177794457646) (lf 25840603750411) (lf 25840603750411)) (node (lf 1116998273120780468) (lf 1130534364192292972) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876069) (lf 129753513033766) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 253979) (lf 9150593984532266614870) (lf 253979) (lf 253979)) (node (lf 175926223011888) (lf 6051198665889813790732) (lf 175926223011888) (lf 175926223011888)) (node (lf 62129722466349) (lf 135253218738246) (lf 62129722466349) (lf 62129722466349)) (lf 100066161770526)) (node (node (lf 12416524455) (lf 1130534357884059662) (lf 12416524455) (lf 12416524455)) (node (lf 1062962225558880396) (lf 738671705970737172) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104664576181) (lf 117660629778496))) (node (node (node (lf 2617319431) (lf 7895990182247599030312) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447573) (lf 135250333057072) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826971) (lf 101166076002340) (lf 1826971) (lf 1826971)) (lf 3227907)) (node (node (lf 1171593) (lf 9297978767246163886132) (lf 1171593) (lf 1171593)) (node (lf 1564827) (lf 7231790284410349322248) (lf 1564827) (lf 1564827)) (node (lf 7449927751) (lf 1071965570347876400) (lf 7449927751) (lf 7449927751)) (lf 3178833)) (node (node (lf 1351717) (lf 891797947497889800) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195910) (lf 9395634188) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 139104127590573) (lf 1376296)) (node (node (lf 1417261) (lf 738675561106538518) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1098959680723877908) (lf 14430134419) (lf 14430134419)) (lf 136905775538391) (lf 1966192))) (node (node (node (lf 13355901063) (lf 136350717116456) (lf 13355901063) (lf 13355901063)) (node (lf 11437512784544503578646) (lf 138001863278660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980353229) (lf 8707745998485074772004) (lf 16980353229) (lf 16980353229)) (lf 3244303)) (node (node (lf 98966046916740) (lf 139650191573046) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559213) (lf 101164196954120) (lf 12953559213) (lf 12953559213)) (node (lf 16175128777) (lf 13154844740) (lf 16175128777) (lf 16175128777)) (lf 3490145)) (node (node (lf 1026915284316102788) (lf 1130493675819008012) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535120453641) (lf 6051207674188580175886) (lf 44535120453641) (lf 44535120453641)) (lf 132507192058031) (lf 138550008840236)) (node (node (lf 1062952877763674252) (lf 10067337238) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122610110881943) (lf 972858889278717972) (lf 122610110881943) (lf 122610110881943)) (lf 9372063017957968363702) (lf 6420223629252828135454)))) (node (node (node (node (lf 1138823) (lf 9297969747952281223198) (lf 1138823) (lf 1138823)) (node (lf 35737416622121) (lf 882796796832153638) (lf 35737416622121) (lf 35737416622121)) (node (lf 794713) (lf 972859988790083606) (lf 794713) (lf 794713)) (lf 2072827)) (node (node (lf 7453250302387237781643) (lf 112161729380396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 129752774836304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321433) (lf 101166210482214) (lf 15101321433) (lf 15101321433)) (lf 3178801)) (node (node (lf 963857191810515078) (lf 9372062992111659581512) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292319) (lf 972852292208951304) (lf 12819292319) (lf 12819292319)) (node (lf 1117024664285675688) (lf 1098986069003206724) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3441021)) (node (node (lf 1035927981531652230) (lf 747682759824424974) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 108861181181966) (lf 1679437) (lf 1679437)) (lf 16443662547) (lf 136351522422836))) (node (node (node (lf 11074084997) (lf 139648580960286) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 16845832240) (lf 1482805) (lf 1482805)) (node (lf 1007709) (lf 1107967979624726550) (lf 1007709) (lf 1007709)) (lf 14093884496544902398014)) (node (node (lf 1215997190170861578) (lf 109962840309806) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 516157) (lf 16846258284) (lf 516157) (lf 516157)) (node (lf 6778560549) (lf 12348686384) (lf 6778560549) (lf 6778560549)) (lf 3506497)) (node (node (lf 1302559) (lf 698139315229851656) (lf 1302559) (lf 1302559)) (node (lf 5167980613) (lf 6125057699778824273932) (lf 5167980613) (lf 5167980613)) (node (lf 132507057873101) (lf 15838576720) (lf 132507057873101) (lf 132507057873101)) (lf 1294366)) (node (node (lf 11342749833) (lf 1130494775867523092) (lf 11342749833) (lf 11342749833)) (node (lf 53331750395977) (lf 7969732111551181389844) (lf 53331750395977) (lf 53331750395977)) (lf 139104664461493) (lf 139650862661696))) (node (node (node (lf 4764852231) (lf 9297969753449839362088) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 108864000450630) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 1098968476816900132) (lf 2056395) (lf 2056395)) (lf 3449251)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 6124994647185017716744) (lf 2056371) (lf 2056371)) (node (lf 6912794663) (lf 130849266335792) (lf 6912794663) (lf 6912794663)) (lf 3342673)) (node (node (lf 10773348923201055662084) (lf 972862740790706184) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 127008023060679) (lf 12349177868) (lf 127008023060679) (lf 127008023060679)) (lf 9298240007368016167084) (lf 138549740404776)) (node (node (lf 59926403915789) (lf 137998776008726) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973254165) (lf 101165002522644) (lf 5973254165) (lf 5973254165)) (lf 140204444672183) (lf 123159664394326))) (node (node (node (lf 2751537159) (lf 7527055302971760164908) (lf 2751537159) (lf 2751537159)) (node (lf 101717107957911) (lf 1071964473856475204) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338079) (lf 7969885242734605287460) (lf 6510338079) (lf 6510338079)) (lf 3359007)) (node (node (lf 2080563219) (lf 112163071557696) (lf 2080563219) (lf 2080563219)) (node (lf 16980091053) (lf 972852292208689160) (lf 16980091053) (lf 16980091053)) (node (lf 15503794345) (lf 118759604551760) (lf 15503794345) (lf 15503794345)) (lf 3244397)) (node (node (lf 30239724216359) (lf 101165472776204) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 738668407435853838) (lf 48933166948361) (lf 48933166948361)) (lf 1144046262788374758) (lf 105564793733166)) (node (node (lf 61026184060967) (lf 90170355744804) (lf 61026184060967) (lf 61026184060967)) (node (lf 118211661586583) (lf 118757188632596) (lf 118211661586583) (lf 118211661586583)) (lf 9372058511608756486326) (lf 7895963155152276619294)))) (node (node (node (node (lf 1089541) (lf 9297978755151535980574) (lf 1089541) (lf 1089541)) (node (lf 62125695672361) (lf 137999850012710) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120967257) (lf 101165136740374) (lf 8120967257) (lf 8120967257)) (lf 2072701)) (node (node (lf 11610988683) (lf 136350985551916) (lf 11610988683) (lf 11610988683)) (node (lf 136901614297269) (lf 2056272) (lf 136901614297269) (lf 136901614297269)) (node (lf 876647) (lf 107763280150566) (lf 876647) (lf 876647)) (lf 3424565)) (node (node (lf 1543675913) (lf 138552156323916) (lf 1543675913) (lf 1543675913)) (node (lf 17114325151) (lf 9127460872) (lf 17114325151) (lf 17114325151)) (node (lf 15906726091) (lf 129755526299716) (lf 15906726091) (lf 15906726091)) (lf 3383707)) (node (node (lf 26940786663433) (lf 101165472792590) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 129751902421006) (lf 59928551661581) (lf 59928551661581)) (lf 9224480056519836713138) (lf 1490998))) (node (node (node (lf 13221601413) (lf 9298239963929923944478) (lf 13221601413) (lf 13221601413)) (node (lf 11363716799950764785700) (lf 10402529328) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1827037) (lf 130851950936086) (lf 1827037) (lf 1827037)) (lf 1148555360443678942)) (node (node (lf 10671480967) (lf 8855355985369596788782) (lf 10671480967) (lf 10671480967)) (node (lf 94905178124558540946620442) (lf 16846323828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876133) (lf 1507376) (lf 1876133) (lf 1876133)) (lf 3227973)) (node (node (lf 10551960982613777399822) (lf 747682759421771784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907571875973) (lf 7305649320498383061004) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307900154029) (lf 135254426697816) (lf 130307900154029) (lf 130307900154029)) (lf 138549069316126)) (node (node (lf 3154485291) (lf 882790749048438804) (lf 3154485291) (lf 3154485291)) (node (lf 12396716473473078755400) (lf 828753600833699860) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1135041812513980596) (lf 139651399532616))) (node (node (node (lf 9597689991) (lf 109962437656616) (lf 9597689991) (lf 9597689991)) (node (lf 9002839869819446395028) (lf 129754721378412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794717) (lf 891813892295540772) (lf 794717) (lf 794717)) (lf 3211529)) (node (node (lf 12013723795) (lf 9150666023434607001652) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 675614716265152520) (lf 1548349) (lf 1548349)) (node (lf 1892519) (lf 15972810800) (lf 1892519) (lf 1892519)) (lf 3424599)) (node (node (lf 125905692598437) (lf 1107970729612066824) (lf 125905692598437) (lf 125905692598437)) (node (lf 126457260597382) (lf 108861046964236) (lf 126457260597382) (lf 126457260597382)) (lf 69826572574767) (lf 100067101294636)) (node (node (lf 130303739125925) (lf 85222218137622) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426915254343) (lf 1098979474081218580) (lf 65426915254343) (lf 65426915254343)) (lf 140204310421719) (lf 139652339056726))) (node (node (node (lf 13490004103) (lf 7084360466799689891884) (lf 13490004103) (lf 13490004103)) (node (lf 135802505339063) (lf 108862053679174) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321431) (lf 11006509092) (lf 15101321431) (lf 15101321431)) (lf 3178789)) (node (node (lf 5838921751) (lf 138551351017536) (lf 5838921751) (lf 5838921751)) (node (lf 4362592287) (lf 891813890416492552) (lf 4362592287) (lf 4362592287)) (node (lf 16711983305) (lf 1507408) (lf 16711983305) (lf 16711983305)) (lf 3482023)) (node (node (lf 10847144912193109417990) (lf 85221547048972) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564270279) (lf 7969732108252646506510) (lf 14564270279) (lf 14564270279)) (lf 1144046262788341934) (lf 117659421818926)) (node (node (lf 131403384971431) (lf 891802896575283236) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 828752501456273430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 206716307144792) (lf 8855211861385427648542)))) (node (node (node (node (lf 4630585349) (lf 9371846796239801221150) (lf 4630585349) (lf 4630585349)) (node (lf 11216124835161333678124) (lf 1130533259983028262) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136904298930377) (lf 12349259798) (lf 136904298930377) (lf 136904298930377)) (lf 14020088513050138345532)) (node (node (lf 13758734477) (lf 9372062976718496792620) (lf 13758734477) (lf 13758734477)) (node (lf 106115288703145) (lf 1108004265991782488) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925351) (lf 1071947978161913894) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 1261056275651919880) (lf 136355548954736) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1441187619047702576) (lf 135249057988616) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9224444023324234301610) (lf 1071965570347958342) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 92369580261406)) (node (node (lf 101716168335525) (lf 137998239399950) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306960629957) (lf 7231799298206673846292) (lf 130306960629957) (lf 130306960629957)) (lf 8121131061) (lf 138550679928886))) (node (node (node (lf 7231862348606289805445) (lf 6715398561528040243240) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702591025331) (lf 138004547862576) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810587) (lf 7231871364596804927524) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054)) (node (node (lf 96217938911367) (lf 139649654702126) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548443) (lf 630578717843881992) (lf 1548443) (lf 1548443)) (node (lf 16443547845) (lf 1071964470836232240) (lf 16443547845) (lf 16443547845)) (lf 3211591)) (node (node (lf 1581215) (lf 101165472743432) (lf 1581215) (lf 1581215)) (node (lf 125357748953220) (lf 9076536751577721241612) (lf 125357748953220) (lf 125357748953220)) (lf 139104396091597) (lf 98967321215016)) (node (node (lf 11745452171) (lf 1062934734143586324) (lf 11745452171) (lf 11745452171)) (node (lf 1513271053890756680) (lf 882786895388868628) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 69827109511223) (lf 138552156323916))) (node (node (node (lf 10134610055) (lf 9298059825442386935848) (lf 10134610055) (lf 10134610055)) (node (lf 65424633258007) (lf 2056376) (lf 65424633258007) (lf 65424633258007)) (node (lf 1024093) (lf 1098979475154960420) (lf 1024093) (lf 1024093)) (lf 3195149)) (node (node (lf 434197) (lf 9371846809433940754486) (lf 434197) (lf 434197)) (node (lf 4094074925) (lf 828753600028393480) (lf 4094074925) (lf 4094074925)) (node (lf 16577781959) (lf 972885284000301124) (lf 16577781959) (lf 16577781959)) (lf 3375457)) (node (node (lf 125905692565637) (lf 698139315498287116) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 8707836057283482812428) (lf 44535120453701) (lf 44535120453701)) (lf 13503584177088541540398) (lf 1409068)) (node (node (lf 130303739076749) (lf 1130534358420930582) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151126) (lf 8707745989688981749780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310323383) (lf 139654083887216))) (node (node (node (lf 13490266249) (lf 9150404810258172526636) (lf 13490266249) (lf 13490266249)) (node (lf 100617327796375) (lf 1062958374113345606) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038111) (lf 118758262374436) (lf 14967038111) (lf 14967038111)) (lf 3162407)) (node (node (lf 100615985488019) (lf 9298239982621621616704) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341879) (lf 1071957875511640072) (lf 8523341879) (lf 8523341879)) (node (lf 16712081577) (lf 15839199340) (lf 16712081577) (lf 16712081577)) (lf 3449251)) (node (node (lf 127005875314855) (lf 1130534357749841932) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490495625) (lf 90169483231246) (lf 13490495625) (lf 13490495625)) (lf 62129856946225) (lf 139649654702126)) (node (node (lf 1071961176664260774) (lf 1071946881670430756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1777753) (lf 8781388851895389683734) (lf 1777753) (lf 1777753)) (lf 136905775325369) (lf 7084333437505344225310))))))
set_option maxRecDepth 524288 in
private def p25379 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc346ab41f981ae044a0fbc1a500b637e426e81f703f23a3a343c6a50d0d3a3e0c6826d84da0b526c7c03106fa0a3a142c2851b1d3a3613d824789c20622075c24701d521de26f88769d171b84368c70d0da13a266ec845301b20f2a743ce1b03e638ba708c065050a3842742c4991d0738ac1ab487b84f221ea740c06306b539162708e449cff00ec6eb465b8dba196c0394e7d80d2361270bc0671c2d39ee03383f106b139e61ae8d9a9b7711b46dd46ed8e0e1bb273bc0311ceb06a404046638e0a198a378c6f90de1395e0e684a9072e395a739c67f043939c601680809cdf04e408746a18e2e1a8415b4e4789aa391a321c0cf0042190a736c1971c6939ae2c685e49cd3398c70d4e67896214542c485509c37131c1a4464b89aa0de41ab46499c3202b2321c4cf00aa020c0f68e1b0c96192432186a50dba1c1c36286850cca0d2c0bb80fd015139961a48e63815a398633386c09cbf126c2b94e5d89a6141a6f6c507094a07042b182028cff37b433f4e4b86fe392a729c0371ca5396e1f6827d0221396613e82aa9caf144c2954e1789aa0ddc70b4e299c521b0a72ac4b1006e0dd4729c3a10679391e25a8e469ca317142524591809238b2141c59105a90a06140828305a9393e2c48e429c9b13541ba8e4b896a142a71bc4b51c6d392600980a29c8f0dd42824e4584f60632721c5150ae539062c484d10ae538fe2c48d949be7070416a46b59be61ad271ec4cd04c205d271dc4d506ee0d5a71bc03b1c6d38e626781749b63135c6d84e3786f60cfa71ac1ed02e538ce0bc85749c6307ac0604e2f8d8638a40b94e2d89960f5c1a54e2b801200440714e298dba1a12713c44307450f9e251857887c70f9c1f1845287f707bc0b943f987f211041fd4d9180d23642712c4bf1bd5388e26583dd0695388636e865a851f0164040428d851a0b0c1474e1f896618042854e1d8966180c2854e1b8096020c0034e198d06199e37c86669c2f0fac1ac4e15801a00240864d778012043a12dc06306ad095e12d82bb04ad21ee0348d7690ef0fa41a945b98b72232c17188768b730b7416c82db10f5045621e8437062218ea088c115002204422d9c5cf1b5d058e01a816284ef16e424e85b284e309dc13882d492230c3414340d181a2043a410c91101ea2082709c023039e053a2f6c5150aa517a62f484a10bd93846270818e9c1f0c246c4471988c60d0237fc2670e321a7e37f869e9c1b09f41fa4e0b837600526f7c0491bdd38260f585729c0f133c1a44e0580aa0d2a701c22505a9380615f82d103c137fe26e84a49bfb20b432a4dfb81b20f8c1e54de986ce37a26fcc1a509ba016c0c54df7829e37d603986798cf237ce38386568d271be434946cd8dba1b326f6c7050d1d37a66f48ded00e537c66f186c69bdf0d2435ec0730d7a37b638286548da71bfc3694deb86fa00c419f4de98cfe1af40ba85c10695379e26885068e170bd418f464d8e16193437084869bcb0bd419046fd8e1e17cc327c64f0df9186e16e861a8c33116c30c4de38e0a1af26f0c43f08a20e9230dc60b0c35377e0fe85729bbb0ff42124dd98c2637626edc6610cf537662c784529baf03440714dd589020c5c31e4dc99b92121a6e9c61108fa178431d4dd18c7209ec1024dcf824e0bf407981349b4f0bd46d34dcd85c614a430f4dcb891237261918dc78dce1ba43574dc58a2a37026e1c611061618f236bc3df0dae19ca313c4670c4d370630786250c4e163425c84a481cb039400680ea835700bc260824b035605a2322c0070c8a190a6dfc51b071936f630885c50c7611042cb4dbb891218c46dcc7150dbd19ae37f866a9b6f0c5431f4db5896a0ce26d9c4b7034614226d8c279034e06326d7c3110c7136b625985069b5708b416a4da9844a0a226d3c2dd064518fe308863e9b4b00f400a4da386ea366a6d0c4bb073e0d024d2c9a7134a114a6cfc4c3007a0cf235cc6dd0d71367638386789b3713541ab40d381a60b52047c12d011d366626d84e303fd362e26b818c8cdf362c3374d978aaa080a30cc60b0c31365628a856e9b2718440c784dd09c218fa6c8c4e306ad363e270818c9b1b03440864d8b8e2e1b7a6c4c1b90405361e6ba84889b0b138c1ad4d83837215040f346618df21982377c6f90ddd36062c685b08d33118c1d246538ca61a626bfc4651afb0bb46bdc60f0c4d35e638386b49aef138c0c64001800212a429583310dde1be435b46d58e2e1b52346c70d0d1935d66a586e08db31ba436c46d78c9e1b5a6b9c6b90dba19f26b8c2e71ac518e630886389adf1674170861c9adb14542a746978d2e1bfc3874d6b837207fa287c4d30a09143628684990a1d35a625084a30add1bd624c849b0add194632886f49acf1c543844d6585220b2c1034d638372079a6b0c60f05de152c3144d5f9aa60c826aec15305d6078234ac70d0d29356e1e183de9ab308f46aa4d57844a35560dc82eb05a9354e6a586a89aa312fc19f4d4f8cee20b6382867e8aef20b419245758aea127c2bb46b18ca61ac26a6c0d10029352e386870a9a931a9c6a3c7170cdd351638d86758dd219d238ac7170e29350e17581e2922b0c8c416c7150e2e1a9a193c46f10590c9619382af064912361c383a28917245448f442b891a10ac2454d4185e60c9248ac3b3122934fe28f82d108a5) (q (ReplayFast.packedGroup 6 0x381c35f804f1d4a2cc4041802501de19125bdce070d7e013c02c80c91d4a2cc4097808301a2043c5d380cd1c311c3638680b096db00841bc8c7491d7120c0a2481d8dea379a386c12f0e1a05da408c4d10962162428347eb8962141a345c4b309a617e4283466d86220b52334cd690bdd19962328620884f016406841a589b60d6a0cec04d1ba102ae23183a280432eb4010805b033a2d9c0d28081006200b45b98b6309ae02ac70f83d116f506960d28b70833b31dc5d686690042016c38381a90102005c018802b09ae062c0f580fb005a215c0ce80ab1c3e1994303850b084e12c40a181e511160854474466598aa2ea41e88c5e8157135c0d480ab0cca38743368baf07a231ea336c119079a2ec2332cba9023231620cecc49174e1fac70f83d1189d03ee5fd8bf91652013c041839301e331bc05640ab97560464632402180422dbc75b8b7516da2eb45b3866918ee381c360865f18ce215c0648b2101563a1c1dd825d01ee086c408813f11d502ae1c7839318822dca010c669175a01b463b881d16fa013c07d8bf31876215c0648b2f01060674345866d187a02ac33286670d820d1c1ec80f10c8a00840924c3d8106013c07780f5068e1afc36086450cce197c01280ad187e084474e8c4081f72df45d68669103a381c35f86c50d0e30f40648ea5189a2414267804f07ba03ec07e817703da029c5988c510c8a3b3401284b5189131365d6866916fa30f40648ea51c0e1b1434384cf009e03cc0bb81ed188d30f670386c10cce013c5fa81ed015a020c5fec0c916512df675b8c74903b06440d8881d187a013c6e88c46903b06c475b8c569023204440e80f311b9204607b80f510211fae6268119174d1c5e42c80f50fd519a663b86690e2e2db402d87071cee3a9a38bcbad0cd22d9c38b8c7700a23adc5ba8ea7099e12d4620838f17fa31843038ecd084e14345be84830af60f741a68df10779319e0d88b708cd31c5c5d68c7718e6016c38381a909ae02040c58031005607ac75e804b1d8a181c213850d0a16120c2bd84b118ea0d7c59a8c6701060e543344c738e2e2eb463b8eb717fa0324600804b18ea0d7c6398607084e050c15682ab04ba3aa459a8c49010630fc324c4cf03da1922754c2251c4a12d471b8ecd04b239d615c829098e730f463b87171d6e2eb40648c011d8a38dc629804b03da2ccc5d48083019e0084003c007015919a633480ac988300c419d4bfd8362318238bcc770e2e2ff45bb8eb706ca2dd238bc7170062016c73a4bfd98ee1c5c5d68ea91d6e2ff425a81b1009603247618eb501063b346208365188631f426781ed07ba02b4730834c988312d4766804b188207b47658c7304c21922766c4d30bfa142a765c4c5099a142c2fe8c728cd30ef433486ce9d5331dc75b8ea89d931a8c07a834c9d8f228407e88b09d8b315c1af8c549d8731341b28c4a9d8322e407e88a29cd7134c2fc8e6a9d7f12541984ebd97f60d7c5fc40078cce001a75dc65f0d6d1c5e75b87169d732ca41ec8b389d6f01741aa4eb5966e0d9459c4eb3890204f2754cc5706ca31625fecbfd06ca2fea751c389011d27e64fb89f908a535961868d649d3f0b2c1484bad98ee016474f800d002e00c40158ea9021e044c097825d1d462eb47578b2116e62dbc1c98e871d6336c45b84e879d322db47438e07099e1b04362865f0d0e0eec10881769d5f013c7528eab050a135c0c581eb016219943338d790d820d2424a84cb18d62cfc756c39306613aae0278b2f187e3a8404180ab18df19943338d790d82318e198849506912eb674f800d00b2043c1aa802d0062318c5d68141079e10846374ea980b20d5474f803118ee31d41af8c6c9d4f2dd41af8b729d4b013c70386c10cce02ac058808303da2cc2751c0791d3d3a865978393187d3a7e02c8355010206440d481b1188e30f45b88c57099e01340f681730d06199c056808301922cca74ec38f07753a6e0a184269d0f381c7148e389cdb12c42824e2f9c5e381a72bc4bb0679386601086449bd313e42fd86010b2e12926e8ce07099e07b47174dcd9ad217926b7c0ad1c3205ca69fc4dd03151c5e38b8c6f06be319238bc36b06ca318a324c64902ed1c3612e81108e0f138c1ac4705899a37a237cc05706ad1bde1888dd08dd3131c74346e78c2a34fa36ec57f1cad1b6e0238e6c8d97182c6e64131824e04c209bc127026d04d609381348267049c099462f8c1a18ba316c60d0c591b0e3058d6e8c3b182c30e461f8c16187a318c60d0c611a9637486e68cdb1ba433646698d4a19a232ec6a50cb91a8e36e86c28d131bdc34444358e1a10d215bc70d056d1a6e38b869a8cbf1be436546478e0e197a320c7050c8110d636d8434856f1a8c15b40078c8e001a320c641000d386e0278e1a9c73015471c459186d21642709c4ab1c25381e02a8e068c4f183c3134db389ae36ca06dc12b01b5165e30985968c6f184431b463b8c2218ea31ec6110c79147e30a851e8c4b183c31246238c1e188a310c60f0c4104f6094813c8c53183c314428580ca0a1273dc4df1cf536c60328db09ba70c446e94dd58c2237526b0c4671ac13a66027805516d93a5e16582c5051107a60fd8574816702cc00a41e583ca0af40f44e9580ba0d5a749c08301593a4602e8e8f89b60d5a729c5150a9937e625d8e529aaf) (ReplayFast.packedGroup 6 0x3d1e34f86aa9e8b185428d84529e87040408380149e8306fc1014f3f8a7214b42524f3d8b4e16bc2524f3b88da3a846dc848691fb11ac23688fc9e73128424c85b49e6f0e0c26a835a9d430bfc7504f35826e3cce33784869e630d7c1b68af69e5f05e410043d38786100c1e94ed5857a0ae40bd8ed49e5b1734102c47d0c75080610282c504013cae0bc828c9e5315a47904f279d2e07fa792c4b702d53c8e23c8f21862a18f278fc4651af53c7622d86c29e370f1c06d4f1985d235ea387c43907ed1b4e369870e9e2f155c78ac30508ea18c2329c6530bed3c4e23e8dc29e230b7c0a4823a9e1f118430f4f0d8b260f2a6cbc0a51b2d3c2e25e81649e13173c31d42b5842e05240e882b5046d3c1e0b284c1097a18a2750c46d1d413c1620683d28d97118436547038b561892329c6530e051b4e36983d29e0714f4780c53109493b4e2388ed29dff0be43174efd8a46187a77dc2e10b42187236cc6d907bd1c0635287009dc30bbc7704ef181363bc277cc1b9062a080a77bc15304a13bd626b85049de7155c3184ef1812e0052777c44307513bb60dc80c09dd712ec19f4ea588ea3a9273bc45f0be639dc30e431f863e3ba66a9861e9dcf11241d44ee585de1194312469785c21a5c30e4ee38d3e19ca770c4651d953b7e26e81889dbb15a418a81ff1db701841014ed98e2a18c276bc1811dab02e40fe4ed38b7a18ba768c15304a53b3e03080149d9715046bd4ec58e221a942424ec38a86027c0f3466989b219a275ec303060a200275ccdd90b691a5e34b82389d6b352c3614eb18596078a757c45f0b361872756c5290fb93aae18482029d53170c3174ea781ee099a752c2ff1d4316fc3174e9d8176080a749c6f509a21422743c4d7031139de327870e8db31b6438d4e6f89820592731c70f0c9e17da730c38d08a538be07685bb051530160bc81fc95c312dc0b24ad580ce0d52567cc0515aa01540298ace95ab3014570805115a93016022804700923012716c4af167d386625b8df5805e059a6e8c3791d6d353602f8d4c9b9b133c0b94dbf9bea2cfa078c06101e134fe02f8e6e831f0b7c111818e98fb11e431d4c7b80c63a3a32dc65b0d0903ae03080ea98f312dc6f343e589860f92639c68506ba196a637c67902a130ee01c8c3a815f02bc0a84c6b806a032a634c00902d1319e0d1816881d300cc0744c6580ca09e40c64c5f897e0d0262cc4c3007a0d02628c0891b7d313e349821c989b128c24d85b498930064621c04300e530fe0cf887a87cb00f419f43e187ca0f842294c3d84920382333c1a30ccd0fee26483fa987706b425b855f849205a22aec55d092e157a5ffc0671b352ff61c78bfb895e0cc25fcc4af1d592fd626380191bdd2fce1c3851e976708941454bb18d7619740394b7f806e2df625a833e96f7018c6cd4b7989aa0dd470e4b7780e62dd66fe817296e7131c6f74b7189aa181c5b7c3770a152db6303850696cf138c0c54b638a1613442c54b3f804607240a74b3d870200bc0d7828e967713040b44b39844a0c341454b35886e0fda598c49906ad2ca60178080964f0bac6b14b21813e04ba4c6c05b0101259e25b8166923706c4040470d80aa133c1fd469d87b20d941a5466789ae12dc0c6818b02d2355c0b3464b898605a21d6c2c503cd0e9e26181668653017432541f780ba366a0c7c1b705f60adc34e8266825f0e9c21d83ac81f7133c02a81ef1c5d03c60fd84dd031d03ae0fd8d3e815f08bc07240ad8b461292010c0ad0e1a00841ae8c7716f62dd40578b6700a603c45bb80fb01d62de40648b2116de16045d6837f16e503ae4c6898b03ee04640758b6281f702b45b840f187020082057c0ad1d621c32056c70d0352016c06484d7031607ac010837f06f20e041ae8c7716da013c057812f123602b459c80830726009407840ad80b606a426b818b03d6032448d80ad165225944b38119164e0f3459e8b330c0609340fb8329055902b60278083004a02b407d866707b21b041a3491b809e2ec45bf8e61068d04be0578b6d009e31dc38681a900b6032426b818b03d600841bf838106ba2fcc5fa804f16fa1b04333865f015a020c1e68eb916762cf45998b310c06160448d8417077d02be5b6804f18ee1c340d4805b0192135c0c581eb00420dfc1c0835d1b620a140578b3918fa020c2658e64815f013c59a8bb301a204bc0578eaf0cce00943608e2d167d2ece599804f010602b433383cf0d8238b45d94b35809e2cd463580831cc638b25f9cc7917e62ce25fac04f18d22cd45f9ce1b0106398a5d8cc6507b22fe2075c02d01d52ebe183832a975b00941c98bab87761b243638d791bc6318a5d4c04f1c3607c47314ba5844a09425bfcbf9166a012c74940b183821292057c0b1000a02ba5bec04f1c360d1c1ec8bfe96f71c3402d8d84810f021c0e2470d8e1a2dfa597c4d91b991c36010870d165e0e046214b2f98ee1c3461d8b6d009e00841ae8b7b17e60f641a386bf0d82191c333865f06fe032461f8b2f1d42020c01283bb012608340564b7b86ba0164064837f165e30fc0128eab025e03441e78ba48e1b2db4027802106ba381c3628687099e2dec0f681770d82199c05880f316da013c010835d1c0e1b1434384cf16f607b43608667015a020c3868bfc96f72db4010835d16f62fd41bf8c490192))) (q (q (ReplayFast.packedGroup 6 0x1cc54c89db0092385c53f4373833238b433e8e2106e629fc024836300e50dce0cc83379c5a19f435c8e7917f22a3a0a6c017007a00c401d8f5113fa25444df8199029a0cdc08e8a99002e045c4ed8e1714fe01240398367151d0cde0cc86571b3a053c2538451087e0ea419c414d8062254401e89fd033200ec4df8017066e0dcc32b86551b3a378c0a7814d095a08bc52b8aa906ea0dec53f8603153216442da858d15550dce1ae8073023a012454c837314fd0016041809280030afc16881e71ea6000400286f108a210fc37783a9129607341ca875c8ddf1bc4228843f00620eac01886ee8e773d643ae46f1925600c401684d10de21cec1c08e1f036225ba39dc95f12e60f3c4bc46f192be25cc1e889808dbb12cc3008504800b00144c1467f809204b409480c103f625a40cb84cf16ed00160008f530cfe06642558b3f0cf619840e680170dba024c0028dbf06ba01b40658c7b152a0d9c54346e78dce29dc1b88a7a8dcf0d9c1b48a8a8dbb06642558017072a3d6436e835d06ea36fc0248a768dbb0e3c6da467f839a0afc16881e708a204ac21f812d0cfe280c6d281ad07561d741cb8a4c8d272ec4198467f8cfe280c0e68f53057e0b440f38451025610fc0968da5007212dc1d586931e9a1b740cb8a0f135a0f4451246dd9eb220ea349c1cd141629340cb8f688cff19fc0d18f768cff0004075851380da032a053c2cd089a39143494001857e0b440f38451088e0b1c21f844d0dce029c0ff80010322144c0cc867f059a11344b2896f096e135c72286dc8cff10fc2288f5305a20b1c05381ff0002144c0cc867f07560afc0f386ef9eb23daa36ec4a50d273d342cb467f807a19fa289c00103220b4416380a703fe10fc2238451089a1b9c15f81e7059a144c49581cd0d2624fc26b84b51b623914252893112ae165c70e8b7906f6251c1fa83dd11251a4e289892b039a0afc16881e708a210fc1d58f671285144e16882c7014e096e063820280030b4405381eb1ea60afc0f38001002e096c2bf8513125600c401789731ea22594254821d029e367434845138afe073410e86910dda367436e8e130a2600f401889328a27250c01789f484b7114421f897d12a6073401883ab0e7629ba000c2d1058e029c0ff81eb1ea6005c0008f510dde12ac0a7867b0d2608742bf85831521000616882c7014e07fc1018f53057e079c228812b087e04b46d283ab007204b40958da503d6005c094800104b615fc28986f1039a087434886ed0dba26dc08b89d3149a09e470a46f192e60d8c7b245138afe04b40958da500e6195c32c8d790d2608740e6897309523d64198425b92fa29bc0e683971076067c52d4001825a04ac6d2825b008a0124096812b1b4a04a43788001021a144c13c8a4e8a2701140008c3f1ee100062bf851312c600044e94f718afe144c4b78a4d000307341cb80008de301140248a8113ba30fc52d425b80920d747b286f104b62a027b2c35d04b625d2378c57f039a087434886ed0dba298412dc4e304b51bbe7a8896513fe15fc10e86910dda1b744fa867f807626ac2adc12b0252045c4f989c704f20432053cf53057e0b440f3855b1ea2029c2bf86f10dde24cc7b28f710cfe27aa7b8c55b0de21bbc7b282bf05a2079c7a980a71ea23dc47bbc1a713e53cd62378f349eeb00ec4d54f71825a04a441c81f10182262a377c6f10ab61bbc7b2c1911eda3d5a377cf65057e0b440f38f530ab6029c2898f510afe12ac709867b0dde14ac1ca86931ee604b409480c113393d9637882bf05a2079c7a9855b014e3d4400b8965125612ac0cc814f0cee20b47b28f7112d2011c1fd4f71834e25ba7b7c95f022e258a7b2c2bf05a2079c09681291eca20e2378c2bf05a2079c7a9855b014e3d4437889651ede06440c98f709edf12ac018857f0a26005c7ba814e8de310fc2288f5300620eac15f82d103ce156c053857f0a263d443788f6f0956384c7bac67b0dde3d642954f7383e208727b7c03113ea1cee1cb807910751bc601886f11ece27d2378c1910062064c3ae83971edd029e7a88451087e25f44ff80a70e76254c01883ab14de0e5c41d81930de11cee05381990e753da61cb883a814f25f400b8451087e0644709867b0cc20ea4548839508a2111c21f844d025a04a443787f50126029c06089a48ab70afc16881e708a204ac21f812d1b4a0eac2ad8a6f1ed225f27b5c1cd0eb91bc67b68a208ab710fc228812d025636941d58f53005e0afc16881e70a2615fc3788f6b1256156c7b8cf6d12d1156e0cb855a9ed707347b381cd12863dac7b7ca0f1edb135c0c54f6b83de065c41c46f18afe00bc096812b1b4a064437881cd1ed2250c7b58a0f0cff07bc2648047043a19fc0b94f6b825a04ac6d2819f14993da60e68f67872e1d72378c1910afe144c017892b0ab6068c4b4455b83de132402381730d061bc42ad4f6583e203044ae4f519ec63d444bd4f63839207344fe4f619ec207c40f68a209ec31144223843f089a263c0f789a49ebf04b409480c09ebb06444b4819312ce25925bbc12d025203040f58b769eb70bdc1904f599eb20e541c889729eb325dc1cb8a649eaf3d5c0c98199126d3d5e4f5819712653d560b98e3113453d4e095812d00293d460e589649e9f03d40994f4d849605927a5c56706ad3d26297853b0949) (ReplayFast.packedGroup 6 0x191c330c1ad149d191e3a28197127e2842002c92b0032001435f80958c8e0252002c451087e04b40958da5074a24ac524816100020124096812b1b4a00644c080050cc21b2470383491d7e283a364cc3b009204b40958da5096236c435b857b175a224c4db46619876012435d865d00e6065c330812b025226b408b811d1392286472d810f144e0f5426586ee8cc301244c08e450cc11ade26b8db30a0e181c1c146618692132c55c4005809204b40958da5003229343a281971416275436486dd0d6e1984002899701d62a6452d46dd825a04ac6d28a4d02520cc424a86ef0dba0f544da810f022e27424eacd7918c526060d181ad1c0e282a495ca49000205842588451025610fc09681c7039224ac32b86550cb2378c32f89d51b4a0e9473389f3032206b44c08a4e93e704b40958da513e62a662c083ba93e729bc4988a5b07a23d3455849d588a2111c21f844d13f227cc02489b9034e36c472289c71c4628024dcce0713d5263e268812b057e10fc0968dff002a0cd459f850493032fd46bc81c700321144095843f025a36941d28e6714de253e19884951bdd24ae0b0892b0092011c0228a1113aa36c4527492b9492072400c816100e6065c4958a1113ee24fe5278db1187624ce4ea8117137124ae5248217042a08240cb81c9000204ac09683bb0d8e378c1a484c5098e24ac6d289eb13fe21ec4f9492b949207240e3800108a210fc1d28e67125624c64ff8a5b18762702495c2d1057e0b1c08b87730f461ef42c4832b03fe36c44ee46bd86da2aa435e487b834e25e20b0c00109620584223844d1b4624ac0d3887b16e239141fb8f3706a924be4978a6906da2a2a497c36f06e22992495cd9b06ee22de15f82c7065610fc22388ad892621b609481449087068c28341619cf224c426a8451025610fc096884302c2369400a83a5128600e45bb892f06ee253a0b0c0011086162428a84b108a20b4415f843f03c2263c0b04843927e24c449b894b12562924168812b057e0b1c09681ff12a607bc2c088431b4a0dd40f08933039221b2421c94b1256114421f83a512860e4c42188ad0a0222da49fc931000212c4524812b025a06447ab893f1b4a30ec5b88943125e253e1e7894e92f312c4166844d0a2a204425286030bfa165a498c001096229244988191032e3d5c5058c3b16e226b408e8a189263292426a800109621144168812b057e10fc0968a9912d2011c5fc8931074a26fc4b980730caa20b41fd897d0a2a16245bb85510a9a0ddc0f08979079a0054252898102aa168c408493197f22a644b48047149204ac0968da506ea24c44b1897d00e637f41fd4bf9953225dc1b6837112e625e471b8e171edd2a6673c8a9896f328541b68a0e96ef000425882d102560afc09685150b12154428481e102aa005254cca4909aa0004258845105a204ac15f843f025a368c1d28a990a2a16242a8854d03c20054252815510222cfe2d1862495330064095812d1532005401c8b3f008e01cc32a882d07f629bc4e083cf1c762a6a59fca99025a04ac00a8039155726b408b811d1392385c50c4a9980322a6450a8a0f13d638b4554cd7317f12a6600c804700e6195c32a8d9d105a0fec4ff8e2d14dd29fe50a8a0f13d60e4c0e48888931f0dd449846f992d2288450886f9131d29165278363149928960ff8f5e93b712c415f843f0a12143424f86010c4a15324dfc019003e25ca4d8c19913e5024e6ed8092866f0afc21f833692c7007400c896492af3c242b746bd833238b22c8c0490d7a16424a8c5c50add24c663d80ca8cfb19f4449c11713a51ec625185528df3020c5d446f1809e3992377c04906951b7609586b98072038a359c5151bfd19f6095812907d6043a1d5c15b03c10dce09580e2866f1b74312419f86fe0cfa0b2c49f0aa505861d28550829b0dec303850a814f135c28540019ea600040538a31029a0dec228843f075236d20a6c031127600ec0b089b0814f00044b58a3d1ea60afc16881e708a210fc19684a9072e0eac0a681cf13de00bc01c893b1362029c0b0c11d1471029e01c89b1005e24ec00b8161014e0cc4359882d033e059426083d11489067e01c89b1005e24ec09581290322045c4e68a2d1c2a043c0cf825d07d6281c71c8a32814f0d741b180a682c300bc49d8039057e0b340ac816106e60d8c51984d516e20cdc12a43738f6200e44d8802f127604ac0948117139a28b470a810f052610640a2433786ba0dbc70f8a38829b10fc228832d075600044b58a3d072e0afc16881e70eb9029e6cd8a3280033d4c15f82d103ce114421f800112f605341d58a6d014e25440178f51066e01ec53f8a8f07260d7c444433780023d4c0538951066e01ec747433780023d4c0538951005e27f40a68a6d12f60dcc00b833686e70b4416381910326287426b818b06f21be410140a780020afc16881e71ea60534536897b002e0dcc4fe803914da0dcc4fe80a70cfa0d741b18d9b14fd029e25b845105a20b1c0c8819702ca287452b84d70316029c0c684a5052e147c0758dec8cfb29b41b989fd096e26fc33e8655105a0f4455486b90dde29fc3788a1d03463d3452b46f1825a04a426786db1ea91bbe25b84d50dde18041bb850b035a295a377c9bf14da0f3c54c46b98092011c0228a7f143a276c26a81a318ca295a33ec11d022e)) (q (ReplayFast.packedGroup 6 0xe94002805d146e25ac518864114652116223843f13b6143415088ac84b7096c50c40af8cae367405740a9815219520b8cdfd02e120ee6a7814e907304ac096806900291b2625780291bed198e0ca80728c830e4c1af8077120503e60f984c91add02a6331882d02e202a407c864080030004228843f10020ea416882bf058e00140f38009019601dc02d805d03fa1b244b58a37147a28cc1ca8c4112060d7c51846c988a210fc1d486c9151e25dc4ce8a15039a07b441c886f03263d641d38c768d931b244ae89691eba1cee0f688448d931b244d18a1d03da1dd2364c395039a20ec441820f10dd000600080b900090cde23a81368003200416882bf0002079c19b400180ae000219bc801066e2a3c4bb8a37039a1cea19bc33701d6200400280090d9225ac39d89671ea11b26002800911161b244b38f628d9328f40e786c89117114421f83a912b20014004873b147a281c1ca88930d93259c4f74337900215ec16882bf11220cdc0f3800900ae259c4ac89051116223c51e8a1d0d922a92445c96b12d2065c7a8888a911f0e544478f51039e27ba447c451057e0b440f3843f0752223a482c2bf05a2079c19b800912ce28dc4bb8a91142a1b267b181ef0d9122c675d83309127073c0ca883a912304b4094806101812006449800500ae256402f806100c60b1c166880106ba2244373480191261624002806100c6015c4ac805f0af6200444488a10962139c27e88b091b728dc54883fb142922c60028041001204ac15f8447058e10fc1668129028a0aac156848309260a440a6841901c639ac4df825900e6259c32c81c70cbe0efc51b8a910dba2852450c447058e18f2444ca49032e28a242bc0fd1209200622382d1058e07fc166844d025212c4766863d05220ff442b888911b6200445088b11d8e24162e189e291b704a4474881b120a236c10780fd139923b65208197144122d66a48320912b01a45b34893800a224c02d80ca9127032c223843f115a001402c82c7059a01dc448c4b10c0e3b3414882aa911322d4476820f140e05bc46f475b88ea3a946a28dce8e770014004873b0eb620f603080ca8e7720f44ac8889035a258c27a8501000a0024228843f07520cf439d897b13fa2a3c35e8a6c8e771404002800909ea114421f83a9067a1cea444c0cb000a01844ac80090eb62222445c005008225a436e897c91130014031800908a210fc1d48a571306222441d839514a5222628084f5067a3d6452288888eb706444b38f568e8b13444bc46dd83de39cc1fd46c992ce3d5c41c46b78962142233dc12b0036258c61e895e84b704644d64005800a0cdc0d48001066e096c26e818d09ba145422382c70b12255c408455b989e19ea12dc005066e0b4416381a909ae096c0c54337866e0b445248001058e07f42ad8f610cff1454720455b94920b1c16881fd0cfe156c002812b025a1b2435b835d002a1144223843f089a1b746cd875a8d6f292435b82c705a207f433f82bf0ab6078400284510256111c21f844d025a0e9400a874511160de43adc75b1421222e2288447087e11346cd8a7f0eb7064c4fc474580f601e442046b7858e0b440fe855b000a29244b4895d12ca064c0f6812b025a1ada36ec079108919fe2ad800514920b4409582c7025a0cdc0fe867f12d225744b2819303da1ade4228079002919fe16382d1066e07f422882bf0ab6078454a80051492000421f867f0d920e9435b83931ea61b740e4807b11111b764f58e991316133c04181ed1cc91b26095812d0062005233fc35f0d6e00c433f46b793ea266450781c903da21c233fc35d1dd5191e16882c71449156e002812b025a00bc00a4337818e00160028a9482c326f408b89d6812b065c2678dee800b2564002812b025a258c6d289be800b25640b0800512ea0d9c5248095098e25f433f80ca812b37bc0cb819912d225944b78c3b1b623dba002c005072629cc4ac8019149200141c7816100020b4409582bf025a36940f08e67012a1f1c2c083b113fe2a040cc80491bde12546df4095871e04b40958da509621144223843f089a02544fc8199039220f42808338812b04b40958da506ce02540e48a02812b04b40958da5088e10fc445850106f613f441e8493112e066444a840d13f500164ac800114920584258845105a204ac15f8447087e1134096800506ba0d9c1b686e712ea29846d281e113f206640e480950ab62a0428a858909a20cdc2a7455b825a04a42c08f73043a38c44cd4095803202543484005949200040b084b1025604b400289750092156c0c88197033225a44b2896f1b4a1adc4df89730af62eaa2adc049025604b42ad89651b4a26fc4b980730cae35e44a7455b809200042588a4905a20afc0a3801d03c201cc32b86550cb235e46f1865f17f625cc54c897d0a2a1624733854f131e381c4b4400594920584000845105a20afc21f8019000a051c0cc86bd03c2156c1d28a611cce2fd4537455b9256001415f82d1028e07843ae812b025a005415f82d1028e078419a875a800b24ac524816100021144168812b057e111c21f844d025a00140f089f90c8e06447ab89b11b6239144e383fd14020f74448855b002a3dd46f04647809200642588bf500e627fc32a85150b12399c6f1854f1bc2263c4dc400594920584228812b087e04b46d283a5000a) (ReplayFast.packedGroup 6 0x6747b080a904b6077c0d680a3071e293400f80730cae19546bc882d066212540b98a28833b135472740a9833a02a453288db003e196a0cec12d13fe29bc00e86c900e6071c32b80a31af22ff2054c12d0b0202a40e380a3071e06741fd86830cbe0eea0cec9eb141e00745d88bfa81531b744f586c9141d025603680050cf600041b98a4900060014054809500822ab4258806d12ea00640398655105a032c0308a1107f62a0428a858909a2033a054c04114ee20e403380630152294a04ac38f000a01b40ce867b000a01040018a4900022ab44ba88b7003201cc32c865f012906766f0800306ea2a1a04aca991501000e04a80190036000c4b1895f187625ba001caad06e6025400e801f00062924258800108a227d41d080c5115a06745d489eb13fe135c28a8589019f15bc067854c88a32ab41b98095003e2924000812d03be224405183a1141e06740628998812b114404a804906e6000455686f91122031403986551bc62224024800100e6195c6bc8aad025a37bc4b584c7038e028c1c783a117f629ba448c1a304b51be64a78dee88a3025455684b10a2a1624228854d013e153a228caad09a216244ab40cf8a2a0afc21f8892812b00145568373012a033c03084d10a2a1624024800100e61954416857303d6373451440cf89a214542c482d1058e377c25884d10a2a12942c482cd089a033c40884510b2e16942d18c671c02153a228c4b109a21454252858912a1033e26885890a2a22440024095809200040398655105a195c0028a4908a2111c21f844d012a1be40328def092a131c4be89a513ba36fc0418645019e24c204ac00500c202524a7c4c7099e288237cc3430df23d846e64095812a259245bc4b10a2a162426884a50a0a15bc22382c70b8a18ea43dc3311ae6053a33ec38f116d0dce5248009002e000416882c706e6253c26b867d10f625a4101818b034e293c5b98a5a92d7195c32a8d9d1bc60d2424a84c7029e27fa4b4c00912bb0314002467d929e135c0048005155a12c428a85890cf9253e4a783730012001455684b1000225740048005006e283c5088363002e25965b98a20929f0dcc0048005155a12c4000887b129e257628a858909a219f633e89578a2a0afc21f88930add253e00b804700e619544168de307f6381c540487b8012001401b86438c860d8c1b68a768c8729841b38a6486e7002400283731c76011c26a8035006600dc00b8009155a0004497864310f626ac03986c90cae19540e38d79105a2fec1fd838f1cce270243dc037125e011c01a801700022ab403986570caa35e441683fb10f60f3c19889fb15360e3c36481c71ccd21ee01a8001155a1254257817313fe07ac25882bf087e14542c48571112619f62a680a10a9d190e33e89b686e7253c4ab887b06e6113400484d5155a111c321487b801200144a78aad0066255c26a8447089a26d4321c1a71b6221ec32183f71b09255e0048e3a929f00240028033155524fe0d38b708cfb047433e8a68925700d400a48ed897600dc4764905808603144cd48ed87420d0245bc1c7014522b6096899913160e840ef80a29127370422382c70c7522460bd85729113262c70d89fe907b13241fd817303e6264a33dc063019502a64ce89d712ee285433d8019010607b4054467b80e6312433d48019b0e187a3a2ca1503da2672000caad0322224412d8005000225643a2883d11591d1644484d311260644258889104b600140048169008200044ac8447058e11343a2888b0bfa3b34321857b10020d7431e82930bd20d441fa814d116e065c4b58a33146e2eb451848b792d228545088bad141d2226444889380020644448825b12b20014032806700be22b43a2807111da001402086f9032e25ac4c981f3010639a451946f98df2281a444c00112b2224c26b8888912722440c8825b000a00244b384b102d200044ac82cd089a224c45b87450496165c25285310a0e0a5c44482d1058e01841018188915b282c0cb8a2c912722440c8825b000a00244b384b102d200044ac82c7059a224c145888909620b4416382cd089a01840c482030a2a20446ff86010b2d224e25882cd089a092c30385971e02141a12dc03504b52246000895914060664524464385a20b1c7468edb1c890dce08e8a5484b712f40ef81668003000402c886e800300040168372800312c4000819104b622441c0808100ae016c02e80c91bd619044da8a53132e282c527896f149a0d7c32189d0912300044e889b502322952447c0c30009087e0f981ab9d822012000c00110de002402d8059139227340c989c7187606ac10f89a913c20f444e9488b8bfa3972000c00104b700240158004800300040768191088e0b1c166844d10de015c02d805d0962222c12d83810c0e3b3414883fd1d360aaa12dc0ed088e11341fa837304b6064c010488b8e8a12c402e805b00ae211403b8ecc90df03240024845888e03b422683fd058e0b440fe89931466281c5208a4703e60f7445c4001832212f40b4816703be000400280771dd51a7626c8572843f0dfc775400183be001412481ab097a064403b8451087e0e94226800500ba016c02b8041038e03b422382cd0e8a3b341fe8597108a15ec00085310636050c2528421098a096c3208f61043e1a3c4168de302ee09845498a850d3a2a7a320c451087e)))) (q (q (ReplayFast.packedGroup 6 0x184c4df49d185e60c82078c481062e03c24e6c2dd0c3927262f0863e938f06e417685410c52092c0f149c18a8219824dfc2251aae0c3430a85d2937b054c0f249658ada15ac4b249b98a8607921d0cdd50ac20e824bec3150ada07fc270894a81e325f4078894a936f14fc31349b582f20a224d8c93b0e3926b66c883f89357351409a49a98c5e38bc09a49a59e2a365c19b49a3872e33724d0c4371ddd26761618250933718540de82d493330bac0ae85ad04a5265e09582271aa925d605f89749327166c2098e76931f166430e498b80ca062a4c3c5b104a9260e2cc85f2916b0bdc45a86e8930314540f1497d9c22364c030839e92f7140c4b349798932397a078c0f11b26019409e497785960af41294975817a00524b9c2290b2d25be12982550072059a4b5c2290b4a36f24b4c227002925966aa82290949250e2ef894292c700d44b3495f84520b524acc49d093217aa4a8c2eb12a1255e00981128b27164c252495383720bac0018d5903c1022e04581c492a3078c4a7c23d05a9252e24083170c7d251e2b684a492871764252493b8d620c8249bc56b17e524ce18782d48cb7054c32d8250926303f42398134925f148c78745d3894a174c0c18288925b089444745d38b92174c252492b85d605740dc81e2920b158c2b384a491b706646df48b786be2eb2324c0550c9122b63068dba8b230da42c848a388ae3c12449c3031de51a0e23586828d7b007435e489188e63d3a0a6c4b50299223e1758ed0809b013471a462f88ea18ba41ec2ff107919861768660911300a45fd487b80aa3732437c45f1df521b625b8c6686e712fc1b943a7807a0e9a42bc2e91e3d21260d78e18908f0dfc620470780d21c1a422c3051a8e1c5423a862f026a16ec07683f6908311641d984888c5f0c14317483f82f2244241ec4711d5120e623c83110c751f9e23184928e8b11b4243473b82fa159c6b547178ad2375236bc6d702691be616282b903c51ba623980f502691b9e237860d091236ec36f85551a8e383c05281368d6f121c342cdb90c5d1a0e2008d5a8cfb0c34602467b89020c5c31d46618b56188a32dc2cb0576054c0f1408583fe080c0428ece8cb30bac75882528c8f0bac15181531d623b42321c2dd1d5d190616282b90a86079a285c54b0c4d114618a85690c7111362e58e5087430c5c2408dd50c761594728439f862e3aca135c399073e114a134c26b056609a2074c0331c9203a21b9c03b068107de1bf81f681f3134c2fd850a818704ac096892a812b145426d856e8007000c4ac809500ae223a04ac2c705a20254437805b03fa01d400080c31472268439d8a1881870dcc437805b00ea016402e8447089a02541fa82c705a207f41ae8001155a0e846fc80f914ee030c4eb83d9108d03e6020835d00022ab41b2899b12ea284404188b701f22a021d0c3a114f629dc1b58a6087430e84534836514c90e861b0835f15150dce04a800110de0b4422382c7089a04a402e807700b6016403a81fd07ea210438b89cd139207b44c34173895e05ca04ac373012a01744374173805221ea061c745146d02560618094819f133c02a882d1c1205ca061c00307022562054c4d7034e2db204acaad0962000c04a80a909ae14240d4895881532ab445b8095155a000c00082d1088e0b1c166844d03fe030c054837300ae01647b080750d6e143426986070c7e0a241fe80ce86e7000c4ac419d805212bc0a740a9955a00146fc8003000202a2061c2d1058e07fc49d8a33140e253c4378a3300aa2904094805700b2264c41e89cd03e61a147648804812b000c0008aad05a2111c16382cd089a162431e809509ae134c27481ff018600144ac805700b20ff414880cf1ec221144e640cf82521f9c424884710ae20fa061c09509ae2ab42c48003000237e40674095955a16240018001012a00146fc80c30153191c0548a33146e29045038a31132601541af86e8815302a400240c392b2001416882c7018606a4101818a812b2ab42c4800300020b4416380951bf2033c02d80611276251c4a58953128624b4101835f03e222ba067c0a9019224ea054c0c9128e252c4a98943126e0d7c07d4095955a162416384470c7a12c4001800112b2015c02d80950c823d84163805b05a2015c0fe805900ea142c42485fb0c0e04a416382d103fa1f9c15f82cd050e0cac436883f0836215c423409580120b342268e251cae3d242cb85fb00ea392a001c003012a1b9c5568003012a0d7403686431bf238dc00280cb00be05841b38932812b01b404a867b000902560628aad06e620e416882c703fa0674001835d17fe0dcc41c8a491ec20b1c16881fd00060d745568df9059a2de4497887705222a541b689d314e209844514003800629241b98001155a02540548a770cb622444fb801d019e2a042c083a108a229821d0c001155a04ac09683a1002a028c0208061038e01cc4cd865903e2313a067c0a900062ab404a865b112227dc26b83730962000428a858908a229841d080ce88a32414228465b800602a404a8aad0cb6198412d465b8152000c508804714920254556800113ee00740398655105a0fec54085150b12134406282d1058e377a228c01d00e6195c6bc812d0d9219f45fd40a986e604b40958015012a2ab472a83731072292400082d1058e04b4020806303fa) (q (ReplayFast.packedGroup 6 0xc5431c4e7789aa0d4a739cdc718812fce2998bf29cdf0b641904e6988d6101424346d390de16843694c6980c23db20c4c3030d6d061e0c48187093231a24fbc29713ed16a617785a8926f070449b42d185a2000c29082bf03cd399600e8c768dcf0c1437342b585be0ad25d5c35f175537a62768de88e0b0154382480188b62002725c46d1c96121a1acc3eb06b1028e73280a28c3b0b8c30e4e658026038a72fc2db1361003e0078009014539765768195190d396e645819715e93956236846f08d620ca728c2f70dd1034603280d086b3019c1ac466f8cde1222487c417082a243a727c2ed0c51357e6af871a8d0b1a142444e4b9db21b7a722c46d1dfd390616182b904a5372e23682f91b9538ee2158dc70649035606a80e29c6b064c0cc8ae29c630be44564933825224ca717c3e5025d0fe607683f896b7072c0e48b5a9c5b12cc25b82529c4b16fc3cc4a2585d62892711c2ed1e7a18a235bc46d0d6d27ee11389fa8f6312743d849fb859e08a44fd4e21860237fa70dc09d002937d625e8df482cb12640b24a8785960af45434e1984ae095417581669347268c6784e1389760ce2708c2c305720962707c02d04b1382618885d91a91380616d82dd0ecd19be33781349bff11bc7998134929f09144a7466d8c22089433645b1897e16c26fec35909420f2a30cc59b0c3137ce25b8ecc850f017c03082869bdf25a416a4d5f8d4a1222607cd5306492f1625084990b61291632182dd1abd04de244866f026d261e12a858d148a261a577cc0f15de045c5e24ded8d4a10aa2fac4170be937ae6588ae7023a2ef247dc407082e23ea4abc00f12ad2e9e0a48217174d058e1d38f0b02c604ba6f0c149042e314a6efc40901ea29243744ddb9ace187a339c2fd0ce535b62588d6c9b9b0a740bc8e970cf9164e2c984528b53151c2d486229b7f39bc785862084cf0bf41334dbb855a32da558c30d156136ce7378f0b0c4536961748c47860e311a6d1c1f3191108e616c823893a708ac6c9469f85ba187a1e9c0df07a519ce339869f13a5365e33882b7836e0b7c15b49d38446274a1f3c4a107cd364e14e883e94730c1451c8ed29b0f352c4974bfd814a2ff2119c68d056e08cc0e8450b85de142a6c2c9d11e8e09a2132c22305e627447a38264967f0bbc59f4d7385de0b526b7c29d0511055e0ab81e49acb078428a84bd0a99356e046838c9ab30c2c1524a81860a2a026a4c22d0511278e0bc830d13c535160bc830d1ad529c617c8a7098cf0f2406d4c63962e2fb408b8c30934b351c38a89a48d2f168422f80df0d2d313e16c8c4098930b844974c4785360caa566cacd0d4d310617c8320987f14fc3104c3d8d4e1c547694c0581ea04825fcc46717f12ff607685bb0aaa35925fdc309054b0a941954bf98a8a16a431049c986222722056c4670c4e1894299854501592fd6183829906552f2626a84a4846f166411b4a31861e28c25d8c1791ac92eb6186817905322eb433a871b0c5e3c542dd85551e4d2eb614c830508ea0cdc09a80a501da2ea633e82cb107d0c7617b831c96f3078455cc4bd15712dde0c081fc84ff09fc0fe4b7184560b525b6c1b91ac6078c5b3c035168312dc0b44acd9a8e0cda55cc02f02d12ac66a3871513520b2c4d24237828e08da556c4b703c9269618289a492630bf44984aab8b961422325c03d0c95099e07e847304ce3b8c09a4aa986120caa552c1e703c600d459d4a9f806a00cc12849478ad6251a54dcdd714d12a561768f3d1527095401c8252952300b40d94a8f88ea0c1409a4337860a0cda545c031025d2a1e534802f04a122261ae8888950b12842834a81864235244df4a7f896e12cc12b4a7b8aaa02941004a778946127c2f5425f84be1c2225cc4b90a9d29ce27085ea94e326c43184a6f88fa18fa536ccb3188e073c5a04a6984a229140b3417d82fa0802508c5550c591a8630a8df284bf1c54508860d05fa049c6a38715066e097c05286a1036a080a532c10501fe0052530c06503f9097e17f84750c5e097c09a495f8c26257a52dc033006a095a52bc20303fa13740c64a5585da1c0a510c4670c4e14cc5104a4f8b823a9a526c3c708a50c8e16d8322949319cc335812081bb166406e83d293af0c3c4eb49a988ea0c146a387151351291e1888f08948b09442608254827704ec7444933844a24ca520c253097a25ba51ec2e31d5d28e638d86750dd128de02f810c946711fc09e49d5844a275208fc06d023d28c623f8109027928b6185832a9453159431c46d788e61b5a513c05700b607f2512c2cb0482078a510c67b1baa13646e049518c1e0bac4a881e3087e092c3144a1d95e632240ca8c52940f0bac11e8a0694330d0462c803703c127d6175815b13e9285626b85069423155478a45c7878a171c2d2897293570c1423a89ab1e29278e18289e2850f08941434a0f95e62f2408b8c10941704645664a0783ae0b52501c2cb03c128060b78c9293ff141c6f384d30c7127f626985e693f70f2c22949f986063b4a4fbc2250b9e0a224fac02b03c1278e0dc81fd1ad602942aa89e3066d27ce76f82470c7127be10181fd09ba27ae02d818c93c7351478a4965862a25924f0c5cf0cf527761898d54925714f449549db8806356a4ebc5d513ab042414549d381e6099a4dfc4751b9d266611289991aae) (ReplayFast.packedGroup 6 0x286c20b848694370b7449d49bb862a26ea50bc3171e59284e75a86e0941b105c75349f785420caa382c2930e0926764ce832a93bf0bbc2a0862293b30bbc7654125882201c409249cf9ca203d452449cb8a823c624ddc569040526ce6a98f5a935f0b6445a498585f226124d3c3151ad5267e1498bae932b0b7445a499182ce095a4c4c2ed04a9261616c8c3d188125fe16e89d092e339cc3a24133814a04ca4b6c3031c95258617c86b692ab29d41af8a96929b0c444fb44859b7212124a4cd7b0c420bb42da4169835e05a24a2c465128311e4249491388ee0fca481c47707e922de6628c4b039e2d0a458c4ab1b1921a623b849290b7072c0ce470585ca28b2337c46f05fa19ba360c22505d63bda32fc2e71ab117461728d028abf084c6d345519cb632aa136c27304d914ae28a85190405125e24c849f0aa1013602684970a55138e02d8e708987012400e8df68777362c1868f6c83570b8c292845b0c3d03e61d9890280af17441f94019952e006407c837f1225006607c84c31dc600640d583a307762f2407c88b1098a015c4dd84d109ae006c51a8a8310d2284a1ddc019179225220d5c941003203e445881ab09c629420d5c019116e3b8c52c825b14a203e445884c500ae136c2af8a2f14ba21a4506401981f222c426b80f9116206ac00c893d0b0213444aa4019835622dc07c88b100ae3b8c525858107762a9c511894509a6096c4a68ab30032164454e837b07c90eee07c84d1116106ae07c88b100ae25840d58a09145e381c61d86c11366197c08e83bb14760e3c38241ab80ae03e4458896109a2012407c88b1098a015c0d58a23069228343608c3b0cbe26bc54c811d071e286c382c37b1b3d06ae45b80f91162130c77183a700ae1854309819701f62a9c12d84d3129a2acc00c87050356367c2a1885a92c30b4c164893d127213440ff895503de22bc27388ba929b25b407d897e8abf03e42618ee30032157c4b049459486065c511491387ca03e245bc0f90a423b8c1d382d30582079c77180f9074e027c62c486983de065c0238b751db503e654b86150c2603e425b84d10949179e30a860f0b121532227c04f116d03e655a8a7501f2113a2afc3a312e1113e30a8613096e129425b86150c1e135c227854d0bce0b4c16481ff0abd179e1c8857d1225157e50f8a8d147d113e26b84b700ae18541698613059215ec273844f07220e4c2af8a1f147e07fc0f788ae8abf3b8c12d8984889f244c22789028357113c0d58868889f139c252443d8c261844270827b0bcd0e8e01c855e843f242c2ab8906835713ac252405786ba015c0d58d9f043e0e8c1b3836314cd0e8e4a6835f1289087e02b835d0356367c5e4894914c60db453c41ab86ba0f9407ccee3089e10f41d2825b0745015e53e8bc9043e29ac02c805b00ae0d7477186150c26111422584b7094a06ac24c80f909ca377210fca7d17920d7477183a71162367c169805700b601641608ec303570b2416981fd0c2215d40d589cb139e27644c489df0b0207b445d41ab888a0b2416981fd0c2215d409e82cf089606ac4ca8a091486134c14883fd043d06ae30885750356285c4c88a230b0207c445d41ab888a18442ba82c9027a06ac4cf89a7151b16040f788ba8357111416482cf089607b4269829107fa06aa53ec35d165129ae5358efb14fa0d7c5464efb86d60d8453c4a6b94c6299c1b28a6a96533b8c5944ef38c26184427085e49ddf184c30885ff09be0fa42f24ee98d8a197476d4ee3835a297a76cc57f0db937e62de8aba92c3006400d89609793185430984b717912b561f58ad49163185430984c309490f061c884a911620f026a7c4cf032601346a7819c9b8f0ba43124d8d8396053a681c2a1155120061d98523100109fe165827e99eb1d146e389d09717155c45649658a86162a46dc61112c91c0e17684650e051b6e1758d55133615ca2fcc5f90db62c32446c88d11b6348c1b38d2c91b70da41b88d20911b2c6458b836516190f361e68d211a0e0dac69146db9a0e0dbc69145f98bf22c641b18d148bf30d841b48b06879b0f3468a835f1a590f361a1836519e907de1c383a880bf017c1e685fd0bf633ec1ae81f716020da46768e7b1db107de0fb8ced06ca33da02fc3cd0bfa3b3402f8b01033f00c40cf405f8bf617f467d8ed9079a17f402f8ced06ea39ea02fc5fd009217e402f8c928bf30f342fe85f91a063b34142850309fe068c65b8c61095a007446d8b4f006e37e467b833d19fe160c0e5809f1119017e2fe85fb19f6017c3628e0680bf133c343805f17161b6c65b4663803a198a02fc05f0d0e04e46c68197196d363608e8e3917b209746c64edb808e065c0394ed98236307a768c11d17b10f362fe85f9079938162678e0499eb34441b08d20846b31dc67a8235179d0f362fd83cc936326c477f4d5f88da357c77f4ecf88de12246dc862e9d9b17ec2fc85fd096a0f3667d8ce7079a340a759c441092534e67598d389d932f4c67c811d15f93b1e57e8cb30332316a760c0c9025d1a1623686849d7f027c0f24eb39a6a0f3468b4eb188c6389c2494ea985d2188a753c0f305fa37fa566cacd06490c8e10c83229d4b0b743a2893b92761baa74dc6fd13993a6616e82190a4a3ba419145858b0a19443724e899d120c82746c2e9136d3a266f686ae9cf3))) (q (q (ReplayFast.packedGroup 6 0x27f6608826119b11a5e4fe82b30d2d2aee22d89cc956f105c79d4a7b866e29ec78a4ab5963230cc08b8bee955f119c61f440d881a154a4e7c46f082e116c24344098812273a0f9c1f303e2321a54fc5bb0be92a5e2078552951311bc53ac2e3100108260a4820918a5297e2aa8b2503e207bc5c14a4b8c6215f42444a2b98b632cc0e48b4c9413064c5db4a0585f227f64f5886e93e327c44fe8be306da2f6a4fec36306ce2f724f8cac9158e0d7c56549eb8e261ac473749e988f23ca221dc52d087618f421b84431af60af428f443b85720b146bd843b0a3d20ee4a18dae8bbb177441d49c58ad218fa4cec4d51d01256e60b8bcf022e2be2359c2030d6607f24aac975040524f618482e50655182e0d089ea886b182c22f8434927307045f9491d8aaa22b2385c20b0e15237620384868bcf179c31d48b988d6154a457c3c702020fda42fc5dd0bae129218fc2dd063d21660dc885890bb06e46c4885983fa358c5af81e0907711f431b470785da1892377c47908ca18ec2f3863c8dbb0b647ad46d3803a0654023883b02e907760eb81dd05a91b26269859509491b162678ee90ddd1afe3128437089a18ea1fdc19707f51a4e00f836d008e1a4a2e9c49f052e089425084990ba51a1e1d38df5025d198e1778b3f0b5235ec2ffc5350949179e26c8dc51af517962e7883886ab018c1aa431d85ba086c18e455388ae121a271c2dd1d5e354c4bf444b8bd619b42f24445806e23b41a084bf0c51022628b8089071910f60d68df287eb0b944ce4169805e05a21edc45f0da5016e02d81a91ce10f5e26b81a913d50d960cc801d0b210d860238662859f00644f842c9856e1aa210fc193033224e20a6c019141227c40ca893c81f7247445c85571231033e10f88ae808b033c0228aa309c6271407d83cf14e9011652f8607019e011400c8a051496064c515843d084903ee067819114be006450282c9029a135c07d42c9819e064425a84e3138a006450286150c262a8c25284d7145606544ad8031051e04644f440fb9456064c52540cf808a2a2452f84450896033c07d85fd0c0e0f5c1f98aa305920da41b0895b14ea06c4018828e81f7033c0228a8914be111422582cf09a627f407d827d07ea0f6c0a68954859f033c0228a89088a112c1b283f307fa0f6c4aa8d8f059d0f6e0228a89019e297c0d882cf92b60d9c54b42c993d22aec16482cf06d22ddc4ad8a2b052206c4130885486cb033c0228a89084a0d9455140fb8c26184426985e4819f01145448a5f0c220f6c1ea83d7019e28ac0d38ef310c237e442e40cf808a2a2430a861301f62ad426885531496033c25243d78bfa181c55d83d71545033e2688019140a185425a84b109ea29d40678aae8aa703ec55a84d107b60f540228a8914be006450286150c26183c308885f10c238742528ab7094e12d453a85e70d0238e412e85c30bde2aea07dc045151203ec52543db808a2a2452f855307b62ad426386bf0d8a1a1c21e8a2b00aa0fec525443d888a112c6d883fd07ea17fc21e46bf9c0a0d2c51580531b6227a21edc553008a2a2452f8019140a185430984450c1e112c26883db10be38742528ab7094e12d453a85e70d7e38145158db107fa3b3421e45e7805236742d0815087b700641ed8a048aa701145448a5f0032281442c83db834e06c4515895b1496381400e8ee8808b011427189c50322297c26a8e1d156e2a7c1e88a74808b297c1ed8aa3008a135470b8e37029a27a44e281b1022e256a022c70712b6237400c8a0514ea12bc01483db1546292c70b89e9008a01cc3648657039635e45578331071e0f6c5518a5f0c0e135430a860f0962141449f85e70aa615ec5158ab5038e1b7246eca750e0e256c1b68a968e0f135453a83db1546297c02e81b11ce2387c4e283d1156d0f6e6b58abb088a0b24167844b07fe35dc53a8bff13d20fdc1ed870714560a4413088dd06de37444ad4d7789aa2a7e30a8613153d35ae26f8d6b1d2a256a6b5ce7b13d2297c777811b154527f6309861113f92dde30a861306c229d426b8a9f896a12921b2c365152d138e5258191003228140cc819312b6138c5154287861a06e41128d57132e04b41688a9f002a0a1c5bb4a6f861629ba319c6330bc9356616582bd04a1344e04c8e1a9a13037c39f4b5f897a1aca061c0c300092d660068d76920f38244a340f9871e0ebc07c890696a32d7c6848b5907222d42684c395072e34225afcd2916be0e4c6894d038b7a3bfa666cd471ca1312e358897e94870be4236845b148530f605d83131b1124ee49d8486979314842c54baf86263a725cfc4790c6d2e2e188863c96eb06b40f24aa7860e2a9a5a1c46d11252ca61818b8a94a30c2c5284b25970e368c66b4ab3861235aa337c0f30cdd12162428ea0954f0a4c5d942a585d20a9254ec30b0c712a660e781c9199907d60fa826c94bb031410142d385a62972546cc771c6a3972541c45f0786037c3694a7d817628c253ccb2507262e7a535cd111a420d8c58b499f85ca267a316c46d0c59299e17f88ac82e7072c0b94a639bb63c5242dc2f70645161610c8584819f033c33b885a8b0b16142154a5d8032078a52cc4171a592946174832a94930b744974a4385ba372251fc2d913a128ee22d8ea6946b0c2c4fbc2e513ed28be6c386a89447101c07a8dfe943f) (ReplayFast.packedGroup 6 0x1e942608f2d1e6622f44388f1b117513063d284c10eea285c799c7c9154a084c3e34f2d8876374c64385391c763c7e1538cf69e3708645524a3f8426082c3b145318eda28fc3b544c19e320c5c21d853113be13046434f19862e026c04b80c508fd38ee17685af0c451c2e16d870a8a6314c40f2448588da12126d1c45b1c75236647a88f911b2368c79d45b99c023ba42dc49f5805e00b46ac89f4992732dc649819716013c3e23e8dd3017d00c6018834092db03b46ed46d38aae25b2266c4cd0da538762b08f0e983f15842524b999c3a307a592cb9916493bce7798cd09167105420b88b2984313d42524bdd97ba045c6104f11899e0d32787c30b190d26060de89809153373c45442058aea1a741024f099e72188a4a7c94f03c12ab62588aac9c4f10dc7134eb99c863ae24e4c47d13913c161c184b51bcd1b0e361877a9e0306ec0474eb99d7215ca361c77d0d861daa6b5c3c51e0115360f38ef70a99040e0818d6a9e03176c5f94057887210dc02b4ed196023b4467d4efb861206e41738d711dee14ac2a640d38256034a52fca5f11592c3e5f38b0f022e30a277bc1e7097a0782779cca3032e2c5a777c9550a913ba617087ac9dc711f47944edf9c2a375a32dc2eb0cb522fe17c82f5117d3b6e2338e229d97251c6594a4d82562932762c383096a0d0275cc1bd03cd2cfe30881b9167d3ad657c8c8f032e32ba09bc46f026d3abe26684af0da5356e28d8d5a8217042c08180149d3b054c6a14c2d81d6219a480c1171859232674e88c90b42240274ec59f0b36232a298c3170a6214f46434e7b841e0c9221ac29708692cd621c8b349ce70a545d94867844a0a422a4c5490a6e1292429c45710ce3cec4294da78626369a738ccfb183e046c58043db81be0f6a730cd2d1862046c58b4597878a165a72ec013078e398272dc5470b6938f61158bb69c770b746e54a6f82de098a123cedf048e29ba37fc38d1d7116fe2df86ff1d41361e6c38c44942316ec50882009c6b250c22840e7802200240734e2593521b7a70ec11717b1249e2078413124d17de2cf85f6847708ec0fe471185de150438889de9c3716a42264e09889a39e2703c5a91baa19ec702c5c5128d048606f81209147167c06f88a28bff151c2ff4a73881e108c669492d853a16ac4964281850216545394df9866a04ba6fbc7d103561d82225c44b05961b6a414c46f105137d622d84891aea1b2a6f9c7d31c4a1f5a01fc335007d3776175844a9b57117c34f49558c2636aa419c2f905ee20ca495c2e7188d0b066e7879881430c4c094854305d606e44958b2712be0b040508905132e25526b3c463083e2502089c9971aae044a2cec4170b39112e4af844a98c30b844004a1388b6284c4e741879926061c63046538ca63c42642ceaf1ace3a8248ac20f190919ce3398dce91270be41098915112508ee06b823a8c9b19343614a4b8426292c2af440d9d5e35d4206423b80ca044a0a3c1470475376e2f08aa69ba30a4c49e4dc9878a25ca21dc561087511fe23f8f43027927ae4f5869e981f149460745dd8aca17724eac3170bc22752059c0b701652b1e22d8ac70d85371610c8324966312042f3486f852e21ba19dc58b0b46241219cc33b0672002459849d78672384c25f86208daf0ac45274435844a275a17ec4350ce103f62e082fd01fa1b5a6dcc2e51c051b4e13086d29b6f07544a74daf89ae12926d3c9750279368e20b88f4954b105c71d498984360c92049cd470e2a024a437c22513111c460dc84ff1549172e0dc89bb08a203142e585c51e06079a1edc40f10de0f6c38884331b3f1a9454b4b5b88ca18a254ccb5b153120fe183883f1e5605e416585bb142207fa21ec43d0c75179e18582e908ce179a6c7c1bf011d323601c8b4097072bdc65681971919292e35786a50d4e1c5417c846d08b6292c5c14d8d813e26824c6c0bb04011e1606f8784834306844c641dd83ba059a028c0511c790a0e14186249b0f06645724add832e2b726bcc11918152b4608c811d15a135de2e6894a8047020c0114d73992631840ca8b009adb116c762886e8cdb0bac33649d380060b5205fcedf048e18da05ec15b12d1012e05f80bd002a29944e940078096020c0034d6b84563c6a2adc8b10396156a37ec05f0c11167622d859d0dfa1b0a681c4b30962188259dc24b16753366006800902252636017898c981f0b8c10c8c0f0c3d2f460958ef105a12dc6325812e90bb0c340dc81fd0302183c177885d1de204ac5b8485d85de183c18681b905a236ac42e4b4597a2045c57d4a9995322d12132c2d904c9077600c81dc93f711b468149dd8252277213fc2c304fd199e00c866687f7011c1fd49c58b1235b2457c47f115d0b4e18a89c480b70e0402d4089873a02220b4c4b702d10b0616082d293db00644f64935803224d2119c2df04650b3616689fa940f00645034999852e26624a7c019129d32ce23e8db71272217a643c47d10be18ea62dc47d187f0ba418585e697e708b42cb45e78bce370a5f1c30b1e592f6e15889d09373027c4dc4b9994be2e640f68ca8976f183c6b94b3f862a0b520a7cb3f1eb5024e19b81f11e29008e0118093029d15de10985771e2d2e0e22d831e8e1f1c3c2494b7784b218141284b5f88f21f9a59fc6a71a8e1c5453d4ac985ba3d6a563cd751cd1)) (q (ReplayFast.packedGroup 6 0x1f2440dc72f08b211bc24386e11a963c743e687891d4e1c143cb46198c321a1620b87c88c33116423684870dc2352c36f87150f923a8478e85c7031216ec71080ed03171e5c55387888127024c0c58685061d024e187861917c6062c049813f08b21ce4594882a8c33103c0c58093010e0c3c09f842b0dc2352c39b87330a46186439a47718e6e14b4497873287f308944d4877e8317062c22c846f09121b7c6a383f908de1b0e6e7876c87f30c3c04380930316267c40d418b881e062a0f9c45904861b2c0f9418b8126062c40f42439d4e23920f9cea710f9062e6e981f281270c3c0438093027e1cbc27e82430316116423784890dbe351c1fc87711ba61b0a3b8c41711810fe6121818b08b211bc24486df1a8e0fe4361c46f082e22a21fcc6df0e2a18bc2dd8d47151e03b455386c28487090c0c583f90efe374c42943f98316214c22c846f09121b7c38a862f0b76351c54780ed03161b8455388708317103c0c58243883a34b20c5c4590316374c2cb418b8316116440f846f09121b844cf8d4b0ee1062e22c818a81270c3c043824301260fe240dc46f0ef21df4630876a87f30fe4342c13f0e450fe65f1845908de122436f86e11a8e352c1fc88c30d96373c43a892b11550fe622c846f09121b7c09b8d47137e1db209bc3070536311c15d89a881270c3c121845901262f8c09b813f082a206a09bc3ff026e10544854093861e171c187824317c6024a09bc46d06061a1424481370b761b7c0528d4714be2a3c6c883f890e3352c06740938f9a10ac36f809319a1214e22c83f48d871b846a586c2903f11642cb47719246235478e89248d8b1b2c3e48f1d10f1171e09f872e87eb3a9c3b641f388b222f20f7c3f503e62e140f78b8080d7032c0358ef08b2f3a9c3cb452d85c21c92102c079019503e629185270ff5033e22c86c2810f103c18780f9019e021c10284590a5a0ebc174813f188e165c40f8ea711bd165e09f82e91d7a1adc72585bb0aaa162c2728f3f0b8e168c07287850b2e2fbc1618607065514b607c830f040a1f341748c47027e10ac36f8d470e5e26fc3cb40f9810e03e420a8417121103e61878087040a03e41d787710f6e04fc22c848308da121c36f842919a6024c40d40f9810e14b2067c40f010e03e418780cf040a0ba422c813f0d8a248462389830efd1b1622c88530ee9033e043820508b21b1443888b3121e0c0c4568415019d21c61d783b3082e24320afcef10bfe079c0f281bd1c16057c25246c5810e1b12429cb290f8d1b1607c852d890610a4696418b860624743624087840a0c3c0c58087083a13f41d98921117611b420785530dbe04fc64f8cd2810f0c3c22c820503163a243e6887105d2103c3ba83030312392c2dd85550b16140427385210a5a3cfc00183c513960e045128853060e255404580870195214e20788531d0e0aa46494a259e7a25ca4e5ccd303e207bc5ca8c69194921c617489cb13be1504207843f0b1615541f384e709e6392c2bc85b505e228944cd46c59a62333c668418b840a21c4207830f19a204fc1ae820508b20f542158d2d0dbe1c543e68e430aaa162c2a0838106ee0dec28084e7162e3484688801f0d8a328c634818b001e032a721ce4b1e2a0c0c3914ccf83de07c46518b930a0231a2438c8710f8d327e049882a97231dd42ab87cc90e31164438877493072ca4473c82f0a3b3a9c47343f5999e327c0f68b90840b08141fa83af0f650fd61878be3040a090e2418429081e34b2102c30f08fa370c4c1847d061618ec2eb8c5b087e370c26c8be305d2183c1028e430936147475485b505aa0904121823f07e9260e2798e1c917317fc4c18ea88b7f0bfc2df41dd897a0772200c401117136e61838db89507100c541463389b218ca774c2d91dd1360e1778d828e2327043884b73837219f22e9c30d0ba50a1e1758286919b0d9c5b948c59cde23344bf88c4943f0bcc3cd430f861e1ee22f1c45b143d0c3e18783af0bc61eca34fc40f08ae1a7a29cc43b0a713d1e2aa8a709e5b2b243e54623881e3a9a2f1c5e311d514e61768de51e7a10e431185391e7e217c4b94f1b882e24ea2f1c7b9061e3c6c2f187a50f961f243ba82f51489178e2f1830f1e370ecc27e87c69d3b103c34fc2d91275178e18787a50d3e22fc22c8e890f9a103c3a286eb0d6239bc3e487450dd61ac479d83250eea1e243cb820f041604243a385e30ebd1a7e18784831d12103c34f4e8987661f1a474c8ef075e23a26f2c2ed1e7a189234fca171ba60c5c21d8c870a7238ec1538cfb09e610a232cc5230d3d178e2a082251d3a054c14a82c5037a196414585e31e79372e37586b11bc933d60778006861f0c3c47546479726328c0f68cd0861f1ee43d2830f0c8d27362078cf48c8f372c32389cd0ee9368e3be86cb0ea527363e587cd0ebe082c6d146479b961dd422c82f50f961f3416e8da308da130410784890f921d1c37086eb1a961ac434f89cd1cde14842cc86470f1139ce74c87c69b971dd450b82f50f961f2416e84c1882e3a22242c97f0f350c3e3dc84c10f4a0c3c24287749abf0b6c620448588b21d7c3e682db0416372a187c45909821e9445f8775117a1f342368d5f091216ec37586b11cde1e244e087c9081e2a94242820f0f2e1d1c18781091ce522f63e3887196521f32260c317142e) (ReplayFast.packedGroup 6 0x17dc3c54189810e062433784591caa18c43e1842b080e369424386df0e2a239c342c489107a1c9a318c7af0f4e1224394442b9caa11643e18407090e1b7c37087151a9610ac260c459107a122439b87270d9624ac3904489860a288a145c28b051213fc272898a831311640438489082e130409f87af03121e9a260c4890982105c72a84870dbe1c543e18a3913f21c8a244c4890ef61f4c1da8734831306243b7460b827e1eba260c7d708571dfc1da8738831316f40c443b58602288a158c3b50855038635786a508da2a5a069c60f061a06e4177825f01a603820afc9cf1aea06aa043c0870f71024e1718c84810f0ac40af8093010e1c5c74443af8a4e23fa158c15f0126285c1d78093010e02ec51882b10c161d7c16d87c9154a130410c8a1e8c17024c0af808701760e7c083813f14620c4c0dc8f190d0916fe30580ca875f0ebc0498a1702bd144e2898122875f057c04983af010d122609f87aa875f04fc05d839f0cf60fb452c87aa8563057c0498717010d098e14c883e82bf024c04380bb146216fc380815f04c60ecc3ef84590ec60b6c4e6879a84c7021c04985bf0e02057c05d8a3105620c4c05d8a3301da28c422c846d05f238c424485550dbe1bac34d86b104c61e6c191875684c7098c0b6898c82bf0c4c05d8a33020e040451884590372362477881fd14ae15546ae83af09ba28cc080810705de35a40af45bf8126021c18980bb1466041c080813f146216fc31887010f9a11643af82db139a024c04380bb14621e5a158c76905b61e8417983210d5e103c6f6426385f2098c1588c408e03024c337c13f0f4918c605d831308b206e43888d891de2295c2aa8d5d0cde0ebe3e6846d05f238c431883af0e3a032c358807f118919be22c87af0cde23a403f80ca8cdf299c3ca45bf8126021c18980bb1466041c08084590e021fdc33785bf0f9a0b6c22c881b0f9116fe18980bb146603b451887f911360ac43ab85bf0ec91fde7788d828e03024c0438313017628cc08381011462116433787010fee38043e487cd103711b417c8f1a8ff3226c23682f91e36225a3fbc3af01760c4c0dc8ef114ae032c03f87b28e0311643808e010fee1fe43f184c105e61e823fcc46d05f237d426087e08fef1fdc44f888105e613023fbc46d05f2122426086eb113a312c43f4701827e02ec18981b91de21a1652b8d5d1e3d19be0498087027e02ec518845911b118be14f8aa88c471fdc29488368c330be4191413382f23cac14480ed026609fa306c30d1c05122e05a80b9002910560bc8e9f0cf9024e04988ea856b0a5c59c42a58eae1b2c3cf425f852e0a1a0c5c2dd0e6d04de293852c824b1fc40a487f88127062c5f18093010e105409b8739026e0c242368737054a27dc072825f0e3e1c9420780df0dc62fbc335841d024a1caa12fc4590c1904de5f1845909160c2412f82cb026e369415a460d881e121a15ac459056904de23787dd10821b7c6a381371b9e1e7a20ac18b0126021c20a85f38ba20c2439b872505d21c44152872101ca1c7c6d9858781be05245da448b8fca3694207851c882b062c04984590f96369415ac6230f2d08ce36f8d471b9e1e6a0c5c72f0316024c043830908b211bc1198415056a0c9c24584171d4e147424387570f3611f452886e50dc6149c1d9863b0ca2193c2dd85f30a5a167c3a0829f0f0114b610b8586882b11bc22c8087056a0c9c24584170a3a121c3808414891711643ed879d076619ba193c79f141a1f8215acdd30f9908ce237818b010e0c2412f83270dbe1b843718d470c9e373c3cb87150c5e16ec6a38a8f01da06e40da83050c1a049c5d68aa7056a105c245875f0f12149c182860d024e1d1c34a868d0465122e2fb878c856b1a5434687db0eca1e3c3a685270467085c11982b4882b0c2423e8dc30c7615b42dd85d711710c9e23784591082121c20b891e83171cbc0438ee30f9a11bc54b86df1a8e2a3c07687150c5e11bc6e786e30c9e062c2078326831716ec0c543278bee1f22049c093064e021c5f184150e721ccc23688010ba214b220acbe308de10542458d471b9e186414d8ab10fbe29d43b446198f3629d43ab448b8dbe1c2442086cb0ec510562378be3061206e42e8825f0fbe31843c9425f88de269436f88410f8d04de14d89a881270c9c0438be309161cbc5f1845908de04dc24384150f9a116418483ff01261d7c3cb86cb05c6097a049cbe30536311c04984fd05761c244d487b6826f1b7c3708d471a96373c3658757026e1da2245c72f061206e4495845908de122c36f8487082a1a12245cd47134a373c3d04327810e207c30c832710361b8c327847d06122a7c31d4327864e1f6c39a8a890ec90c9e308845903720c9c24584890dbe351c3ed87350a4631846e780030f1e36e43ce4853933e1c9a40fc0871dc6186604387c9082e186420b84590f9a11b479d84870dbe1b846a586cb1e3a1c843ab875505262ac230cc4590c321b7c3708d4b1e3a207c39c87251e7624f41498726903f06e418489a50a3a37443c9481b882e10ac4e786c3876620aa30cc459090e11b440d45d58dbe351c361434f8a4e3ab2187c2e30819024e14d8c470baa182416b898e810f1ee4043877480af0d3c02b4087810e3a240494087861e021c30c8093075e1a1627e87b28c331f2c30c813f0d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x12260cc8c7e87eb11641da872e8767021c06981f3050e11ac22c83f514460abc3e388010f950bee06f878a850f0bec1748829050e1f445fa8db30ec21e2c6f0874885f71cc43e8846f10821b846a58df70fa907ce22c87c3080e07cc17d83a082431c9c39280f702410e862cb872e85f7294422c846b080e121c36f8d470e5e0ed44488775014a15a437b41f388b211ac20384870dc2352c17d81f30e5d0bee18582fb08b211ac20384870dc2352c36287ca85f70a6c62385cf0576114414542719a961f743c68f1d0fb509b617d8a6e83f309b40fc82710f490c9e17585ab0cc216a429a86be822706e405d8113073d0c8627883a08583277c21d867b1baa136479e42818c220c544cb81b905d626ec76e80b517a23bc41d58dee84e304fc22c82c1080e11ac24386df1a8e034c18582eb010e120c0888271127a0a0419084890be61b0a190c5d108b2101c19080f71d4e1b0c618432188b2101c23584870dc2352c3938a23055e0c9c77e879a84e3021c08884590582101c23584870dc619ac069830b05d609c439380f718220cac14f812313e61c7c0cb8c08858304fc043840f11c61164753873083f309b40698087058211643d3832108d6101c0dc8315090e1b846a587951d4e1ca40948c3d017615a41cf81fd0d0a01940fc8bb6864311643d3846b080e0c8424386df0daa1e5407b84c10cf50b0613682c10a5a11642358407090e1b7c6a382e701a60c2c0438483050204fc08885cb14a20ecc2f9c0f5112230cc0528ef90ad6108c2d486050d7d172e069813f010e0a0422c846b080e0fd45118ea7055e1e6c400879e8a5b034c0438281027e20a4143c52d0dbe351c143428183720b9c18586110ad2269c45086390b960a0459f42c184da021c16087c287671ccc1d9872701ee30c21fac459080e11ac24386e11a961dc2138c45904e10b0622c813f0e5e09c620383b507e909b613687a482ff0894188829502fd056e0a9861105d624cc0dd8311044a04a44cd815d02b6250c532894b185a0e7a0bfc88f1e7a177c0bf8da884db09b438280d284db0b04069808704da1e9c22c840708d6121c37086df1a8e09c405280bb11221ca2138cd4b037221744dd868484db0b0404387c3027e034c22c840708d6121c36f8d4703720b9c13886110be6217452880a5017225740638bf5112209b43618ef30e3d17ce22c840708d6121c3708d4b0dbe351c0dc82e704e20c443b88891014a07f477d81811de22f441158b3e84e318442b48a2d1cf2228413842c181a6021c16085f305821204523865a8d0b1e0c3d48c490f59196e160813f0f0611642358407090e1b8436887ab0beb167c1e945f3827e1e9a160c2c10f850c8639483b50edd0b063978459076a1dd212fc40712750376112829502a6094406e888e81a7034c3e6413388d6101c6e5848681a704cc12f80d30bea021c22c84070e8a1bac35889610b860b046af87568583116420387450dd61ac46af822508b2101c4b085bb09060c8417682c108b2101c4b085bd0ec90c8622c84070e8a1bac3588e0118810b0614b85ab1526094c304897b0841097e0698133010e03846af876081a717d409980870642034c12f8459080e25842e187450dbe1c5417c8e4b0aaa0b043b681b9175e1a12160c459080e25842de85c30e8a0b0436f871516861e6a160c9c10f39097e22c825f058114b64208918858311b422c87d1076621047188b290dbe15543bb8d47187a0a1e160873084bf120c4e089271be62582069c3210bea04cc04385f3050e11642f984070e8a1bac35886df0e2a25842de82250c1e0bac12f865b16861b2c2d5892d052e14b454980d30e791b2e203860f0906108c5508d570ef5196e22c840712c216f43ed892d0e95097e73d89890ef2097c3ed42878a82270422c84070e8a1bac35889610b7a16ec32d82870e9a39ec3bd45f388b21b2c2f98459081e0be43a28e4b0dbe155438a86d90dce1d246a287768dcf26243e846d996861f42365c4831382150449389610e8a16ec37586b1050e196c3a48e7b0eed0a1e3078d57050e10fc4e3465b82a60a544de865b0df2026c6eb8bb2890b0b7440084848be7116435786a5081e1d12190c133010e0c8420384590be61f2a190c46d064218c66cf86ae86430be419082dd0fa917d6099878908da0be422c8e9c8be70be4752452d8b5621ba28ec5c30db110ae0c18ab285e3101c602418982f228446e64133831210ac3d78459010e04fc72a87d7080e121c36f86e51a8e1b5432887df0e720ecc51180f5076a224428e82f1055e1dfc05288010fca21743b485270a5a1d4414c8133098316ec4ed44898c1e0c240dc85d1127a2544290895308460324730442b8312021c3d2813f08561164244872e885704fc23684590fa21cc41d9884116523b3c36f86e10eee16ec6a387151a960c243738a8f1b9e29ec4d287611bee03b43cc8179057a1f5455387490f1636cc6f0411394c2044a0c4c18908561e94043813f08b239543e18407090e1b7c37087151a96130430b8da50be61a1428e44c189821f32215c459010e10ac47e88fb0f5e1e9c3d585f5090d10ae09f845908561f5c39c87e3080e39a428e86e30c9e267c2fb87928857395422c842b080e122424387350beb1b8c2de864f0be910ae72a84590e621f4c3ad84170f32121c371899f0c9e) (q (ReplayFast.packedGroup 6 0x4242eb80f10a9226f4155879d14021d3202bc7cb00ae116c0ad80b70abe1abc35280d30f8502de3cd825f0fa1015e22d82f50f8e084c2af831f0d5e148435280570f66102c15840b38b560bd422b87cb1ce61d7a02bcd770b9a107445780b3073e041c689812f066a3d0c1c48ea303860ea402b8572816702dc0598d131bf116ae19087c882130c5c51889c913aa17840848867052a03aa070c0e10f92159406740e18f9a038406787cb14961f1c16e846d1e8e2592070c75f01c21f322d1c45b0f2116562de86b68b0b1f242f187ca8acb119c52a40e181c21c2a12fc46b05e60b7422d825e8a83027c2a18b71137114e615d8e748517002c145453180f601dc00a452d95de2b445cd811b1585147626c84a4898303140f3448585da26da08ace8d0289022e08a82ed1baa05fc2b2808a88b3119c29f86210b4626dc15c8bf90876113451484a4887f02d47a0433b88ce14fc5fc833b0c4110b620985f6882b35a45d743f585da2882191c3230a661514765885f0b4e3722191c4671c9e24dc76d85af0ada32ca09ac1351a8e1a9c19140ad862a2fe41fa80ad057610544a38939094910562d18dbc87eb127c2b68e08876714cc2a289428743151476d4355861a1052114c2c3042f0b2c11486b282ff177429c4115887605fc08a85df042d0576291821b063d021617781b903c6358c18a8611132e0574042856d0ad6236c21f8e2286a70bb43774327928620e217fc5a71e7d0a96152835285930bd411182c90e150bc61778547096618a2152c35505490b060dc830d1c790a9626d8d9104010a2e00480c0850f33045a3839319a109c66738b4f072633da136c5cd173d022e33d808b0bd508ce2e7829b0b660c2c2b48c4705760a2a115c4571e35088607b80f5102505fe21d8de5093205fa10bc5d912863cfc71d41f981be1e1a0e2c457076905fe2b2883a82b7173c4a5894d09ba089409483110c221b6a09bc40708da0bfc2e18137085a1ada067c0cf0f7104de41e80f70a3904ce3588c4e8243105c32640a38066028a045cdd50ac21c5c33d8317025218442c6859513be0b540e2808b026d044e111826c81a711ac46e40cf81a6044c067812108b2021c3af82db050e27846ea85550f8611ac20384870dd61ac438589d102661e6c74485270b09044e08980cf0242034c04387c3046611642358407090e1bac358875f1b8a11642358407090e1b8436886eb0d621d7c38582db13a21f1c21d87171baa19ec3bd876d0aca17644a18f3f1c7617d43b541338e2e27843b64113819e048470080d308b2021c14387c308d6101c24386e10dd6352c35889d102260c946d182a50266196410c876682671f1c06ec481017615a416980dd073d044e7008459026503761008f2f0509033e04380d302420c6c067815b08b2120c3e1846b080e121c37586b1022603740a2831713c2381c193853081bb1164203846b090e1b7c6a38e510dd61ac437086d105de0bd473d8e6f02fe084c6a080dd062e2784193878081bb1c9439380dd0e3d05fe6a38e510e660c5c193878c8227116404380d30242033c3e1840708d6121c37586b10dbe1a6c18d815b03f2085c4c4828702520c5c11581130ef61cf40bf82210ed905fe177817e84570a1c094808701a60484067831b02b61f0c0fc82ef04e206e459f822b017609fe18b823b073d08ae09482ef167e06e4240831712aa08ac4be85ff1ac6078c01a8da712ea09fa138c459080e11ac24386e10da21dac2fa877a84430bcc36b89d0842f021c0698121019e0c6c0ad87c303f21164203846b090e1b7c34d8611046604a410b87db0ef227746ab82210f360bcc527421788b2101c23584870dc21b443ed85f50f1907e67448f3282270c5c0948611022505fe112899b02fd056e241843b13b2277c21b815b0b52386c2d186370aca12920adc9df0a8210ec1778145058219ec784858d09661292067c12101a6021c3e181f9019e1f2c22c846b080e121c36f8d471ca21bac35886e11a960b744008abb0b32085c0ad8732842f11ac16e8801080e1e347448d6c82b71214094866d052e056c4bb40cf83f2021c06981210f961f0c22c846b080e121c37586b10dc2352c30882dd12fe20041198129062e375433d84d9042e033c0dc8ddd08b211ac20384870dc20b744008270819f1a7406788a7037a0bac49941f983f2034c1908287846604820fcc08701a604843e1828705e207e422c846b080e121c36f8d471ca21cda178c28701a6021c09087c303f211642358407090e1b7c6a38e510e6a2b1c1408724850f1f2c22c808702421f0c2358407090e1b846a582170c861dea10bc459042d08ce18d88ea842f11ac203848705ea286a0fcc569187904de4ab839e82431e9409f80d3024207e40438137080e0c2c24181f30466085c61980f710a508ce241840701ea0c2c0f98c33042f27dc21141f385ca04445ac822505262fd454d41378242021c20784590e623a9c4cf879882470d7462141218cde120c0a281f901a6021c0f983b3050e0ba422c840708d6121c371866b07ea048c6d28111026e2fec0908459080e11ac24380f51d4e08cc6088757042e1d0209bc5d50e45048e1438459080e0e84143846b08b2101c24382e90dca1944371866b17ea36cc09187210e661b0c09b871e8247101c24180f505e2048c2118a731a12) (ReplayFast.packedGroup 6 0x38407f80870b5a1694482844a82730b2c15e8977050a29041d38104826f101c0c6412990a204dc430410188723b9a07fc0ff0cf608bc0708313010e25ac6ea8ecd128d03fe11780e1010e040411281291b2604e407f4129810e120c11780e10202174c14b84350e8e103c09484210a1216b437e412981760a5c0948999034607041c08cfa838302ec065818d013a02642fd8a650569068e4b18849019505ce0648686827b180412b41018202021c303822f01c20f7c1518565027a1d1c0b983d7081e06361ce8cd282e702ec189898d03fa13440e0856e827b0c4c094823d048a0e9c25b89630d42153c0974107805e383a080c22f01c20f7c11780e1027a021c241850309da040421081070c1217bc0b981a312ee10520b9cd691319041e24180870a06108427c822f01c202ec0c88565071e0c4c2d283ab031a102c1eb81a3020e35442fc840f19a631fc69a81731a29041e04e8204820308bc07080bb062628cc0838101038a344c10241c581760c4c5198107020211fc68981c4831b08040fe84d1016105665cc8b00827b08bc07083df010e159411780e1062602ec0c68207027a28cc21b83f502b20b2c15e8422840f081c66c8dd70911081e05d8313020e040468981c508fe295c16582bd152506360438601060d05661038159031a0024715848992ce095a211ce2d12dd0fd626889c51d2619a42b7860906f61232158cdd713210a165498a9a82b313ac74984d7040d04ee12d80ca820b389c09e4087810e033a07fc1590509021e043846b07aa103c09d8457090e1b8c33586df0e2a120c211822f01c202ec1fa871701fe16ec67d827b0402155431687cc81ff021c207822f01c202ec18982b101da03fc0828d130a250fd609d822f01c21c5c12f42b187aa219c73e82b0873b122458c423b805e31aa09dc22f01c202ec11780e10276021c1ea823b073e102c14285e905630f542418423081e0fd2142c295175109fe27784fb094908ee11780e1010e04ec0ac80ed04be19ec20085bb0dbe1b54341415982f219f4082829501fe06fc0ac8014827708bc07080bb02760e7c33d813f1cb208bc0708dd50ad6021c1ea827f0ada18444ee8313050a07f415e8a9b152a08ec067413b845e038405d80cf045e0384158808707aa102c09d813f07be0e721facc331a460f7469b439d88d60f542418423081e10046198d230dbe0f741fa87151c8a1f32158c0cf027608bc070831307be0ac415e81fd0406019426e8a5718ca03fc68981c5019629945458687005a0eac12b42b1845e038404383d5027e04ec11dc3df062604a42418423081e08ec5518225020a03fc3068d13037e032c5328a8b0d0e00b41d582588277021c1ea822f01c2120c211840f0276033a11dc2ab047504ee176860f07aa0c4c0f584670c4e1894299840b0b4e3cf469184c5073a04ec09e8c3307ba34dc31982b0827704a409d439d9a462e541cc839d079a2d8404186f084ff0b2c112827e82b305645488d588477336454d82cb0475021e09f808688b30b94317425f8f9a115c12f440b81760c4c73e898d03fa35a437a84db01610f7e05d8313025206e41758c3d013e257c42c43ab8a5612e2183c40f19f50b6e0dc82eb0755021e04387c2856313844c64087845e038420783130176021c5198101020e344c0e2847f14620ac410282ab19f50ac618980bb010e28cc08081071a26071423f8483085201ec06541c5837e3a8a070c05703e603840e2872e853f034c36f86d5080e11ac1e1873505621c9a070c0e10f85024e049873884bf1f2455b879681271c8439b873501261c9a084c40f05b503860f983df08160424070840f08ae0c1a070cbe308fa0a7c6e18f0f1c3a13cc180848308ae103c21480e0821304240f9424388ae090a084c25f02110c1e23784870dbe165c1838225052626a43e64109881e11bc22b84870dbe1c5408487cc84bf097c207845b060237fc0768ddb0b2d097e043847d0bce0c0422b840f1bfe3a9c0768ddb11c9038612f80e11e690fe61fc882e87670ecc399444b8b1610762728f488817015c39744059e92123214fc2e5053d0fe62ab882a87eb23d447b830f11090ece39081ab0e6d0c5e20786d285433a3406741f38ed6015c0f983df019e159451a8723081e1df422d846f090e0c5c36f82a1060e0fe218bc7230efa28ec3b641f380ae0f7c3bd872303e6105c18b8307044a0a4c237877f1c4a154a18bc76d0eb61dfa0f9c0cf0e46105c24181f308de105c22b8ea70efa1db418b82af144637fc4b6877683e70b94233850b18b6189c0f98423186603d407988a507662a9a14fc29f14590f7e02b88ea86371d4c10c8778862f10343bd42db8f8e1d7c3e587c90b36398c0d542b181ee17041ef425f890610a42078cd2838710142ca405780ae19ba084cb430f8d02de33d846708b22abc2c68d030b69015e02b87888117027c2a18e2f1371015e3ba8057019e02dc1fa80b7011619ec2dd81091c02264c3e54109813e0bac33d8dd509b23ae2045c2f5016e17c404581090f861f2c23585e2821317c404581090f2e138c3e540b7819e02dc28580b308ae0bd478d815b85b61d7a078c4d10af103860f68ca4816f17c405982f50b0902ce23687cc80af038406783f5019e02cc17585ab062e184409480571baa19ec26c844b0cf6375426c809f0636))) (q (q (ReplayFast.packedGroup 6 0x377c16f820d036e1a3415b823103a1052605b87c6822703843c4811302662f8c3e14133827e1f2c092c7c914261cba089c13f0f96116c06980b70f96116c0998125080e1b846a581ab02261c8c3a98ea712561db2089c6e11a961b7c34d80b7076a0ecc32f892b0e3e1c9c07b811282671de41da8732824b1f2c22d8ac7038102de0928be3005a033c05b8217053e13fc0b188cf0eee1d841048748824b00b4150813f024a3b8c09980b70f1504ce2b48f2908d211442dd8ee3019e02dc2c5853b0a5e38d439886730f31049609280cf016e233c6e98f130386387412382a90a76212c64984b51d81049605b81330e62033c0c4830b1ba611f40e182470c760aa413281250b7616740a487fa8267033c0c480b7061611bc3e18dd308fa070c31d82650b7619cc09941f39e920ea20e2c059021d070e78984f51c390086063802083130b9c1498ec3013e150c4dc8641037a2684195843d0509037616c86e10dd61a543588e6f064a0acc17a81290efa027c06e41078a962c8206ec54b03ca08dc6b040bb813e152c1778d62816f041c05d840708d602dc22d84870dc2352c06e802d101a288c1da82af03e6187c2b48bc8816f037405b8107030b00b43c840dd820e02ec0168725040a1e4a05dc107080e11ac0678057050602ec0168185016e120409f856901ba0e7c16985b9131a03b42dd816d0312116c24386df0d3609a43c04189919636144634185820e00b409f8783080e11ac08380cf00ae0a0c01681c306761e4422d84870dbe1c5405d87930eaa06145218189042a1cfa0e1c13f0386041c01687828387041c016878f019e041c02b8283005a1e4c3aa89fb05f2397a0e0c735076a1dea083ca83020d04ce3b6875704121d02083c3d5026602dc11780cf03821cdc09380f5135e1eb40e1821704660a7c3be81110f3e041c3b3830113ce081a0e1c133016e0a8c3f041c1827e101c09980b7045e11ac06787ad1dd207043be82a305ea1f8449d89e1085e10c414f879f05921d9a0e0c4810ad20374169898d03821e7a05bc0cf1d1a02dc47541338266033c0e281c305421f9409f8737040b0c1422b8a22838b04cc203846b05b207143f2845712e10716067833b117e08aa0e1c22f0f5a142c27f875901ca09942c387428267081409981c503861ebc4d78738838b07143f182a388d60ac20e2c0cf0506071416f846b05461eac158c457152e167c152ce8b07a50a8e203846b05f208ae22b893a826704cc102c2a10fc21f9451c813f0e6d070e0e18a39135e1eaa0e1c729130a1cd2099c46b02661ebc3f182d9117e08aa099c3d5040a0c0c22b840708d6121c0e186eb02661eaa0e2c1c50eb10816102876e853f13fc2a0428381760c4c61e81b9013e26e41418b730ace16fc0fe429d8436218a149c5010a810a1607889648507150c4dc8265013e2c9a042c611062a097c4cb8085091614842a3822900063552135c30d1e4d088e14e8222816f121405b42658a82058a12fc09b05b5096609582c081c308bc07042438256397211fc6130505061e54c8c7682df0fe44024125824a1fc4404816f1029052640b81490fe6061c405416f82de311211ec529075d052640781490fe5088e18a85cf1369085e2b484510b8a112a103c2231b2d08160f98777130a1dea0e2c765130a1da20e0c5bb02da09920dfc2f9105d061e0b781868347137c740418d99e2072c65741858f2620f43c0413988d61f0a094ca3f0635042624b8e6c820b02c428f40998a42000c13540878c220c544cb82eb013e021c1688b3e810f0bac0dc809f01320b6c0f38ef702520052016c0cf090608bc070802d010e051417581b9061224f404f82d1129d021e04380ce8127392c35b8f3517fa37fa043c109081e024c09c8087045e0384237845b090e1b846a586df0ba20414382829315621f8c51e8768820b3a34237845b090e1b846a58ea7020a166c3ce40938272021c746822f01c2174401680930e0a1cd4016873908da0c3c390409388b6021c11780e10ba200b40498ee3053e1cc209cc185010e3a340c68705027106360c280871d1a08bc070818d052611bc54b86df15621f920c6c185010e3a3409c4185810e3a340168736810f00b42418087028905ce17c8e98810f08bc07085d1010d04e62078242821300b44754087819e08bc070802d0906021c6e88144810f120c0168145045e038422c810904be1434016822f01c2044422c8309010e27fc4ac83330c7639e44e28e26810f0c24172832b08ce189461f80ff0b4e08fc126824b0882251c06d80871a2600fa09bccd118ee066458b410984be08bc0708323021100fe04c8531019602e401f8014813306fc05a83890132023a094c0b9042d021e05c8086820f1f54498879e820b115c1218ea70c3a1d5a07fc49909360e82050c48d0add021e7558201030a02c2016c02d019d00be6968c3107b23482016c08701fe13fc07f822f01c202ec050808706260414094802d052e180c4f782cb057a041c0408e2b02e60962016c02d010238ac5438a26805b0274017802d1516095c6ac853b0b4a1aca094c08709fa03fa082c0ff045e038405d80a1010e1c5c24180cb013a071427e8421054a041414b8967111a1ed409b8128820b08bc070808701fe13f405d80cb013a0284189818d02722ebc2788589067e0ac4082418d845e) (ReplayFast.packedGroup 6 0xa0412f8315010e06e40428997091607f404780bd02f60a3c08581430f721e943a387c70f96033c3cb40bd97a202f214dc1b10a19088677a81b28127024c14d886a840b081411088e0854327b4167819712690a7e232810a848f091c50e819315b90a6e30b80930b42213214cc143021502b60568a6c851f0c3476b4285895e0542141ccb11af22ef2134c0df0f05057e0af8a6b160e0d7c586426789d23082131ccdd19d20d8c57c423f8c4a35ec11f8e5a848f361c6444239852a1b0211bc45f181d08ce23b841b01c108c63968e510f7508b63a1873d0e3e15dc3a840bf971602fa0e0c2dd038108ae1b3813e844702ec5558b9e842f0aac33682ac84230dec286420d96b20a3a104cce119e20e4c5a6420787c237f2102c22101e6208a0e8c25116ee0aaa0e1c4bf16b50706517831c811f06ec04b808f071615320d5c7a90fb61f4406ec5f1021603740d5879b0fb61ccc2e08e511a8e099c3538bda835703743ed873308120bdc7288d470cea1a9c38d8ed30fbe0c440d58353036f037c3c641ab95921f7206ec14101b906562de82f91361049662781250d55063e23287068313166c22f8e9a830b306c5e9811715f905e65698c19023a2e720afc06d14d60d9c1b68d0681433654050415d8eba14943df40f981f21fd4292882682af188c41241558ec60d3c3de4149822e2fc205ec2eb05aa37bc05e809b0576280a0a2c369003a06541b084ad0b22130c32b86551b3a20b40a8887b031e38e2016c36d005a0f0209fc02d077104e601683be826700b43e74121805a0ef208fc02d076d042e01687c481bb00b43ec407d8e7239443eb404b8096351409080dd035a04ca025c04b02f2042c0aa807d0365042e18681790242351406e811f05760a24488804b0a062dcc5568907016a042c597404b8242351406e811f05ce0aec0dc8d5d16e605e4186813f09a22ab40818505067a088c0258d6f0bf605145a884110271051e2478452828b1f043d187bf140a1e1a09fcd45024203740aa81338206079206ecd450b122dcc05a812103ca055418682d103723514099890512aa0b9c39d80dd045a158c6ae8b731ab605e40d68501035e35244888c7b14ca35340a2813f0922123c2c9413f911a1e145ec41398e56278c3db41338a7a055a090c0c516e5047e0dc8d651ac50456005800904be0302089c08f0a61040e2588e5281c3119424940dd8c26185425240bb828202ea067c461020502ee06785e50a0613dc05d8d6709fa107c0a1894108aa037439e80e10ffa202c40388030ffe040e179815c81c31df43b782f70ef205743b940dd9ace13f4067841f1282050c06e872f0f721f2c3e3830108aa0844291831f0f4903762818746819f107c4a240bb8176033a069c4650cc5033e18a8c7c8177381479140b7896e210a059c2b9075902b651581cb039a2cca049c59b0b3e213a02bc5c917e500fe2928523110500b60168789081e00fc04985c708ae11b40908486807f024c05687390c16015c05687e505c2116c01f80e10f41015e049803f015a1e8439c80b30c16015c06780bb015a1da416f82f30455024e01f84570b2d00fe01f8093016e04fc1ed8736816f015c04980d308da037401f80b701a5037614d8ab10dbe154a049c03f01a611b422b8133090d00fe02b80cf0176034c08a8da5007e04fc236805708ae1c8439a848701be0b7c2cf86e10ca61a5406e871e807f045402b8da5019e3a34174811301ca119c05d80d3175a3c1c08f845702060c14067805709061adc6ff80930b7603b40c08d13007e10a44d6411f8ec20bec3e88ba70e91045608980d308da015c4758a7d0f4e0be434f87a68227034c0898da5040a04fc15187348227034c090840081bb051c06e40e185e602cc49d40dd8dc619ac36f87150532098c0bc80ed023e06ca02bc11501ba015c070846d022618c4627411382261dba070c11301c102de3e580b70f9104ce37586b1189e04ca089c0dd027e044c06e805708da2a5c090c6eb0d62313c3d24115827e0372089c0dd027e115c05680dd00ae1ebc17a80b31d39037606e877481c302b43bf40dd81ba03841ed878881bb03743e580cf0906045206ec0d308ae0c5c3e340d3815a1f3205bc45b08da0482056c02d0f12044c056832101a502b61ed80b70226033c05687ca816f0f6c3e580d3016e033c0898617142e037409c8a9682670f6c3d641138f9202dc20b80df0b3e044c21988a30da21bec21640b7816e1e92092c64f0859044e22b82d9152e24ec37082b30d2a08e2069c8eb016f044c067813f016e027c043850b01a604cc09285a30e4a1e3c50687808267027c0dc82e703ce14dc0f08ef7010e0c2c32f844d0c76192c21b84430749049609f8125019e02dc28587ca81a70c2c0a4856d085502de0168789016e033c2f3847d0f86115c06784671b8e166415280d2816f00b405b8be30266168c0af8189030a06ac0694185805a233a0afc18502670f6c3e540b7805a04cc09f80b7101a21e446982e30382057c0db41c188de103446b41ab8dc2352c0d58754836f00b44684189816e1e320a4c1b905ce35c41688eee8227044c07087888227044c0a48b31019d0526067811305d2189c2a285330bce11f43e18149089a19fc54e41498226033c17486270a42142c0a4872f0eea049c1da8301085e1ba43e4875f0ce2)) (q (ReplayFast.packedGroup 6 0x221c292823d0f790b8e06f872483bf061c3af41d19a5234741ac8c2a82af055c68a8d2d03b22c620abc1571a220744583415782ae077c58b42d99a5a34540ec81bb16320ca469142a1886e10e470683f2843f2c5c0e18d20829b0a8410f814c85ab160c01642d1898e160413142c981ca0b52049c193012505be17f816e85470c9c2b08b8a850713547414281850207440ab8ae885032bb40ef8cba84c7098c113427f809e09640f1426d8562240a131cdf10271097e0d38a1484b337c409f425580120cfa127c22505d60b440dc825f164e0c340ee81e081570e9c055825b0d31035612a80d512e5092e171875e84871c644a042418b1a1472059c2c516f202ca11fc7c9148a1f2a0f3c2eb03cd08e62458d8e80e70d74039413f86ba04fa09cc35d027108b61ae833084530d741a5422786ba0d2210ec35d0689078e1ae8346823f0d7408f41df86de1eca0ecc36d0f6507461b887b2838f0d9c3d941c386c61eca0ddc35f0f65067e6cc82d8805b007c01640bf9e4202fa081c589020502de26b80b6831f0a7c6f2417d853e388a0bcc4b5033d05be0c7810a82bf0a7c72741418e06042a003c577000e2b32099c13302821cc2033c10b083611f4249810b04da106c23e85cd08722cd41f980671d1e02ee05d810a82af0dac3d941478516004c071411988221eca08ac60705c901360e584ab03da0874348868f0dda20b4026410788c60ea207cc0f902ad02d663b8af9033232ba040c48b0401018e00680110101008608580b50a163b8430782ef053e008403180c9091e35ec29a83810a1a0b8403c807503c2382c1218424816b042c031829f05de142c2498477016a01e403f87b31d6e070c1e640b582163b84010806302822514177829f092611dc6bd8547018e207450a8b2504020ba43bb872314721dfa04ac179168a046408d8ac48113160c2c08cfc80c70a7c151806305e200840858ee10112135428280b51e6e019c715809501732c3c1418119023a2b5a04ac0b500c6022414f82a305e2042c770802109aa141479b8067133a38ac29680cb1cfa0a644a282ef038e35ec312809503be39ac0d58581163a346469e8c83186e3abc65440b580c6025e14f886902150226151806300d70e0c1644063853e042c177860f00c6032c2478d7b0c4a148429a85470112000c2298dd91bf6129426b8097149a01aa04bc10b1dc2018c0a1829f05de35ec06581df013618942908003091e183c044845301aa00842a38dd90b6a14d425280971bf6135c05a81d90172094410b814103560b9c11640b9844e0b34035c3e100d502d613f84d5084a293403540978a8e0bbc42e822903a213440be4063812e03ec03180b917a202d40dc82a3020e008414f82ef0136097c77b8d630a6a1bfc3124097822a018c05c8bd1016a042c0a181b9051e0a8c010801504b2051c1538097022210641f582630f65025e14f82ef018a3bdc312809718ce16d20a3c063017202d400a8259022a03ec5e8810b05de050c14782a3020e008414f860f12d2051c121838d084a044422983c904fe0aac0e88255049605620a9caff183a045c5ea414780c606e4010810b1dc20bbc24d849f0a6a078c0a98506822b03ec03180b917a202d40dc828f0546041c010810b053e0bbc30780e5022a25a400a8d4d01aa114c1c6851716b6093c0f140fb891e042a04bc2ef0586089c11f408d82de03d407d4063853e0bbc312828f011a025c060806300260a7c15180970216041c177860f018a123c1688d7b0a6a0e342298dd907961064096c15f0f65025e010829f05de04b404b81bb03c22edc3128241047d023614780130042042c770829f05de183c16282c7028e025c0468ef7091e18942298dd9079616d420c8d5d0a19051e14780130516042c0a182a3020e0b1c11c8147063108e614f82f102160bbc30784791af614d433f838d0c6e114c42f8f0c828f0a9416381470b4e042c770829f05e20b1c15181070042183c07182390a1a141c20c849f0501051e085829f05460bc408380210c1e16d4626858f071a051a009c01300220302127c449071a036c1278c4c8547042c177850b054a12fc50c82a306060d02182cbd3023a33e2151c29f05de0a8a152c29f05de1892151c09f08890a0e5f38ba102362b2a010c10b0042180c772402182161c0c072850b053e0bbc6bd82331dca16a40698ee109da050c18284d50d16180427584d702821ecc1838ab9019200840f08e9702220a8c14182a506022822183c9f1060237aa182cc5f11da00c450c83038282002c0048eed01950c060db826904363422179c3b10f650ba61008b250ef50b9e1238b3b19250b961c0829a85c306bc28642df872a268a0e1ce5703860cf216dc449078e3c0400a42d99cfa3a040fe42d584ee34240498bd685a72bdc60a811717990b3e45b82cf166e072c5aa42cf83920734638426384c63cc457a836719b50b2e056875e80e301c43d942c9911a1eca160c20916920e445a542b7865e1eca15acd7d01c90ace4fe8c88856310e475942af88ee1c3a152cd09054a0aa615487e901ee1fba154c0f501e62152151c20518162fdc5ce82a318050a9653c8ba08547064c684428f8282042a140c38d0796051a0cac665021505ee2388194819f0be452240bd92f2379a047c0630349021e3c6859f0b4224a2042c2eb0c22) (ReplayFast.packedGroup 6 0x22414d8cf0811305e4021857b003a0a6c1cf831709aa022466281bb1979010e0bc801d0af60a6c1cf831709aa0c1c679857f195d009e212801d8702010c1a38345004e0a6400e81aa815320c406e8834803b00745798583162d007607282990152160c5f68377060234840c88cf7009206b400e8c7681530a641a28dbb19a206441bd8143196e330405484a907221a4c644401d803a22c433c819c804f009c0a48043068a0a640728501055a0dec1bb8171179e3374674801b095201240c2822d0d76197403980b504ca07e20c2c0e5179e08245b380b51a1105c628080e50af600b45e58cdb04d201240b8820916ce34240cc8c5482e3006c2bd811f0d9e1974039821503f20a4c3af40278af6010c1a2829901ca1404156837b158a2be40138af4829303942bd804302922b0c5e1802d06f62efa0a4c57b00860d14280837b029205c40168299055a32ba0b8ccab05320ab20a4caed15d2009e1c884a9004e0b02021ccd501ca0c241a3834505320a3c021831b0a022d6415681848087010c14c8bf119fe0c045ba83ae80870c2402181491635010e67f8347051e044412e80c505320c241a282ad04f22c6c0c88bf1172e329c00d8043024607b40b8431b86360c241a2850116820ab476382c886370c6c010835d031a140466a8bf1075f09a40db837d84321d7a18dc02106ba0a7c1848345055a06346df8bd31d8e3422184c34506fa01fc0648299025e0ab4072831a8507258c1d3812e84b3096414183091a5d0a0e12a83af17fe308c141811717bd0ebe5828255896a09546cd43ad977e06ec5e042d982b629c2079c0f30f31046608c817905b1046616c811916fe032a17fc2ff0555046608c83ac828b30046138c0915b2279c4f2814518710eb658c8b7b1a46071c696439d895e07241ce43ab9b6217f415742d982320b621d4c34b06c10e8667a87ec873f134418b40ad83ca02b4439430b96b20252079c0f701e61cc210fcc25037630c20c6c29f0569055e1858157043e0c2c0c642f3836e0bcc0fc439d8726008a1cac32f074a110c19d438d851e0832082c4a5120a04120bbc6450d0205da1c5cebb11110c0e49089ab1055042e181810a871335fc08542e985d2042a136c26d021502ae055810a85470a8c08542438486042a083c10702150c9e193810a86e32e7c08542b18562042a157c2af021508ce119810a8447088c08540e181c2042a069c0d302150dbe4a0810a86db31f4085436b93d2042a1b4cb5f02150d9e4a2810a86c73ac408543618fce042a1afc83902150d7642b810a86b33b8408543538e32042a1a7c69902150d2e23b810a8693106c08543478832042a1a2c41f02150d0e23c810a867b11ec085433b8926042a198c49102150cbe231810a82bb0574479432b94ee18da191c8890d6a0672190c4c7044d0c7e085846309a219fc24685728143042c23184d101410c76489810a86372f4c18cc20903f1069655a81a514162b620d2c11d02362e8a02ec05d03490c5e28681430a0903c6078858a862727d404d80ca84b32c6c69781c71a4900e60d980391e49089e12c8226806312ec018431198b2079425d8e52861f14340a1850e826b0bdc09a430388c60dfc1c084930192110c34c40a78352029a175c43b1b8107360e68abc8583047c140cebb0459087e181830e808f065c0238c7307f5067600e819900e506362bf81d082af0bac5894143896e050c63b8157096a12c427a84fb093206440ce81b31d2a34bc6888ca319a234840c681cb00aa19dc76c882d063234c20cec143096a13ec0d48d91033907461888cba833b087c688418d831a06720e1c0551e21055e14081a70362050c25b84b5096213d427d819118ee0b040ab830f116219dc41681c282af055c1898143036212d470b81d117ba2c0a0e8c15706860c4c1ff8143096213ec24c83170636074408b8be88637050c0d381571c2e0c5c18984b718ee0a0425984fb09f2129c0e5842507d20c6c1e8890086372ee45d084cd17d50c5e1898143036212cc58a83d11595055e0d884b509f6055a189c317096e050c63b8191050206c425a82c109f612c418788b10cee20b4189430f861e342a189c281034e06c40a184b509ea13ec0c881c3862613ec27a8143096a0a040d38191063632540e18c9886370fec175897903d621ec69042eb85d63432189cb0316122b8c189831990f607ac4bc431789f63a1218ac1cb0ebd0a0625a81b109f60a040a18ccb19762bb41888e17181a045c7428bc2839f073c55f431386262c24571870d16250c4e0e182eb07f63262188caed0386330a0a4c14918690c3e68e81c31621050e27a81430f8d0c260ec8b1a8287042c25884b7061e3afc18481430f4a1d7c10c852519a90c1e2c1857d060d0c3e27d82f30f710c2614c810b09f60bcc25b84b5096212cc1848665122e04bc75f88990192086466081d915e50c2e18185830afa32fc0ec8af0861312c425986650f590c1e65f81bb198d0c0e18181bb038e2c12181cd0503b22c2a17fce1110cd0bc65808ce703b233da177c4610f450bae0e181d91a3d0ba620f8382827b181c09e42e785ce06ec0e38b0685cf2c340ec8d0685cb128424c849712910b7e79c8e1e858331dc7328029160508f613480e511922f5a104c20905be0b020aec2f311dd05560aa875f0a4e057201fc7ad007e)))) (q (q (ReplayFast.packedGroup 6 0x15c08c850319aa34d467f86031a720dfc1ba83a7163634941b28c80807f015c08c80bb09fa0a640408555007e0554047847505b1023e3f2815b034226cc30f403f8aaa00fc3d6824b0f5e0bbc531408180ae046427e80bb0aea015c08c84d101a613f4059808102060a6405d85030aaa0a3c0dc808f0bfa0ac404d8b6d05720b5c0cf834b07ee0eac07681fd014a1cbc4d580bf02620bdc47c40bf9a8e1a9c7ad87ae8137015c04784d101a6046405981b9051e040c05d85551a8630ec0d280ed0e5e26ac3e6408f80ae046426880d309fa02cc0408103011e026c7688dd71ce1023e0dc84d101a6015c08c84fd017613dc28181e5011e2c9c6468d69012a16dc1f8860881671344069810300ae046427e80bb0a0601ec06484d103ca04f40b480f30ae1023e06581e503ce023c32582e8813b032406381128127032403d82390a61020602b82e91d8a026c1884031853e02046bd402d813a0a64016834309fa139c2808589055a0dc431e80bf05720364018854302c6042c6b982c8806313f41a1809d053213cc28082ad09ce00b42c483710c7a0ae406c8277047a02fc072828f06d618ac2bd82c902760cc405983d50bae217c781851100623c2c6b9809306f2031c06a8cb5171233ac6488c5d042a353a06ac0d50de61a8c366813919d2131c10e40d58ab21574264891481670ae41a182a30222035404a80c9016504ee1a18501005a162405f809d09fa0a6415684f305460394147857b03a20cec088838106ee054c4ad82d3159e131c13140d9853e0baa04ec28f0a02027206ac34305461ec40b285ed0bd60dc204ec4f3005a162427e829906860a8c155809d005a0dac1b8863d05860ae4273838102de36044c38253028e04ea04ec02d013a16241b8409d89fa16ec3e4836705321e9420981890f9500c60188da111da0a2c065402d813a0a64016409d8686038402ec389003900b60d1828f068613cc151850109fa0aac2c584e701b20dac743802d00f608ec70a80cb1ae602740198c51012a0b241a38331059a296c12882bf1bb100b61a184f30546140427e82ab09ce0364251857b00ba044476f834703a2217c1e2831d06a60de40de80d5005a0c120deccdf15ea04745e5402d81aa00b45e7811d19dd035657d83cf158901760d1834309e60a8c28084fd0556139c06c84a30af6017464380d502160de41bf81bc81ab13cc27380d9094601741b686c9190e068c1a182a30a0213f4155836b1d0e184406580d50682071460d8c0b182e304c16a8ad2838b0d041558205055235cc2a88eb502ce07540ed839113a503562bd81c480bb068c1a184f30546140427e82ab0b16139c06c836b1d0e18442bd82c305720b1c31a805d068e00741c080d50196163c198845318a207161c7809f02ce35cc1548c1b1806302c5fb804d16d101760d1834309e60a8c28084fd0556162c273857b06d20abc1a0805d1d8a06f606481bd0412081202ec35b00ba38ac04a41a3868613cc151850109fa0aac273836b03460db433d82c305720b140a3828b002628dc0ef81c5055e3a020efc501003a130453441a386d6068c147828a8347139c06c85d70346162c27984a30d920904280836b038a007470c828f028d07161b480c71d8906f66098b2b182e30542278b68835f1e5c3e584e30f49068623087c0820b3d24082413d83ca2c9c5a040f3837a079a06cc58b09e6307a06bc15b02f502366938d33038e2c7a040c2b906d9018e0b7838880b7038402bc60706920d1473b81df00ae0a3c02d820d0259016e02b8349068a39dc0ef812d00b60a3c0ef8349038a032406c80d7069e0e1c6f44057868a04f41a48e770bf6180402d81df051e06841a7812f08920e1c25880c700ae0f5c0d7814112e61074252854f09da1344189806304460204079808d1a0106be07281ae80af0a3402b8dae835f03cc09582fb01ea0b8a0d0c0c9027b0d241a28e7703be04b202dc3450692016a094c2a51cce065202dce7703be0d14094805b03d903ce60b8c150376304a02dc5fb02520d240f0828f035e016c14680f280b70d140ef8349025a068402d813d05f604aa0d7c5fb03be06ba0f0c34903c20d1415b87ba83c303d41478345056e1cb20d7cce507ba336a095cbcf179606ec5e6412983be0d140968349051e04441a280c7071a0714213812b01b2035c09481af027904a606481ef035e077c14c83450bf606a427f8dcd05123a5c17982b903c20eb4094815c83df0cc407d81af0c0217ec0d48de9046a37347a281ef0ed5077e1478e3702f2077c0ac41f989a238fa0f6c21f184d077e1a48b59068a2df206aca9301a907461a58347067506ae1cc8e12830b0df40d5417199a20acc0b88cc88087010c0e8417183762e346608b53192e020c324409398aa32ac67180931915055e14f8d02829300741738089803a135470b83170b1631ec0658299066210941f480891642123404e8d911e4a052415682a706aa374c0784149836635cc16f81950591022600e84d5062e162c63d842507d2032c07283310532385c0ac84d5062e162c15682a7035a069c29c8d7b04ee35ac1338981001e0d5a021c04303760764575404395d2071c65c4037803a15ec0218259006e160c2be839f19ad00de00e80430af60e7c18b850d028613540ab83e51b6a0cfc75f803703bd010e2bd801d0086) (q (ReplayFast.packedGroup 6 0x36c40d24029818601a427e800100d612d419a819116820a6415684e701660e6c0828d7301ca262c04a401d8232000601c80010186091c0c880570a1a0a6400882ad05560d1c1088001018609ec26b8a1504e61fac07f828f1c4e2c8405d801d06be028200ec0570c7e04dc031801d0fa222d4054401d8436335c2be8cd480030154020819100ae01542868347016e084404d8001018602c40eb8299051e004400e8029042e023c03140b18322096c25b805700aa143405b8211013600040b380c301960a64147801d051501560c880c300d201541f2812c813714840c88041096e015c5b1805586f6026a020c0570322084405b8040805312f41d182ab055a00a45034041818606445908283048d00a613a8a0e803b030c0c88011055a0aac186814d044a355400e812f12c6091a00ec19100220ab4155830d018605341128d5500d201ac1a384b111160a440c8828f16b2259c1234011805200740618069071e0644008804100aa060c50a80b70fd60ccc76380bd00de0372020c0c300d20e3c0c880411e0a204405b837b1d8e02c405ec19918ee0b5462a40b198a632bc6568cab071608aa02ac30d1ae609ac0ff84b709a602c2008c0c3002202f40148069071e01545c1804901b901565c1805501b5004606180690322285405b84b11eda004400480d9096a02d40a4806a81bb32b46578321196903660718a7e817b064405e4029818601a41c78af915ee00a457f84c715ce160408f88f3123e1b1c6f180dd043900a657b8af903223c14573804101d62b04027881106f602dc57e8af515b6160c0148baa8083064463c8d72803b030c034801d008232d45738cad01b232ba020c04115ee2e0c0cc80b718ad0076061806903223c144088de7003a12cc25b89791c8229fc4bb8d731c5607ec52b404181b6010402aceb505a201bc02a8ade8083064405b8d8b016a010416840db95fe06640cb8c5d016e324206cc04901a70e3c19040c38322030c06a80d901a502fe05f806281b305e404d40d7891a0c9a06ac11900ae1092069c1910216046402b850c8187030c1d4409b89fa139c279809a818706441c0805700721432043c1b7010e2f1a05fc7d3106629143ea40638f4e1ebc03187aa8177092c70087ac81170c946a98daa80d301a4045837506ee0e52059c32f094a0e1c0f9409b865e1294202850680d3022c1ba84d501360cbc0c880b3094a123428c8515017601a444a83bb14b902ee194824681670ddc1ba84b106c5028e19784a50a9207da04dc19101160cbc26a8375096e12941c3848d04b60d3a047c21b041e1de2045c08b09aa2ffc6cd83291b22064408c829900ae023c70f88771c5612c425b8a8d1ae60bfc0a4408b832239dc1a5808b1c99023e02b8b6e8117015c1b0408980ae0dba02fc4d5062d017624e8a8480872e443e34039853200e43e6804300be121402e802d011217c42128dd3035d017e02e802d011217c42128dd30086022c1b580e5054e1e2406f87a50eea1d7c1058bbc808700e404485f10f4a1f341b5877505ea08fc016805d011217c42128089005a0a7c2f88dd302fe275c07282a70f720adc5e580df0f1100e614c8039011e0a3c02f403981360a3c197862b00ba02242f8834b068e0a640218485136e14fc5578c4d1e72162c0788e1f0aaa340c1338ed5048200e47a583fd01da26ac39740438be2010c3d2409b8136027614c87a48137026c04485f10085026e1ac829f011e074414c8db50f4a022414787b90e5e1d7c15b875b024a330467387970f12085414a8746811f023c044405f8c56017c044408f86b20a643e180d70f49017614c828f023200b404485f1011e025c3d2805d047d023e3e18119005a1f34147808914721cba044c7c90103015c27e811880bf1f0c02f88f900c728e440c405f80be24944ca882e80bf28e40c5817a80bb0bdc0df404385f208fa01cc057078a1092018c4250231009e6978d250376345a007c04300720084733829f001e35ec15e82b905760654268806302ae0a3c01f8949056a163c2c68031004e0464070850108860f9c6df819f00ba2d6402f8ec480bb025406d809c808700e40108e67053e003c2688063007e074404b818d1b6a010c7488088808736d409680c9063204aa01cc0211cce0a7c0078d7b05720aec268806302ae0d7401f82ad054e14040d881ad034e096408c8db5129210940a485db18ee0a4470b83150085003e0108e67007e134418b805d06ce00fc0108e67001e00e46b48143053e252201cc4d106ba36b40af82ac801f008400788490101003e268803f062e00e41a3836706960a7c307881d001e31641c1856f06a2146c0618a4d1e8a0fbc35c8094801f023c268803f062e00e41a3828f06ce00840d9800f03d2032a007c34701d20254719800f1c2a3924086408f853e134401f831700720d1c147836706960084733860f02be05f41768dad0a3606cc52681e90196003c0518ba5021a025201cc0211cce0e24268803f062e0084733801d051e023c0b484b7016e2b840b580390615023e0108e6709a200fc18b801d01020a3c1ae80e51d9202546f58b59075e3b145e78ac506ea0b540de40818042399c02fc0c9059500fe01f805702320a6427e8503028204a4072860317b20c0465b403f810200fc02b811909fa017c14780f880bf0204733805f1a76) (ReplayFast.packedGroup 6 0x69c14c82aa80530f7426582288047378c41684cf0045002e08b8d2117da000402480730cae36740728001045e09341248c7702a212bc256837b1a1d000606a811900160fac0004017801a032a005c00d025a002c1f28b7f02f236d44dc80cb002e162c63d80290ebd005e5bf8b7d0012001408c833100ae10940d5804507c60002005c4b5023238dc02b8e47062e128421283e516fe05e46da8b7d06960a3c14c8331008a002c04c8dfb0001002e00580cb0232015c00480c103d6005c2868221084a0d2c0c8831709420c3c4a481e504b204045e283fd1c2a0a5401b8087075e156c5da402980aa0b3a013c08115c50096044813f092a0a02006c00d023201fc03b828f0192031c014837906fe00ac0138b5d1a42344467b8083009e00946d8802f1946191c0878111099e033412e8176804f003408c837906fe03240238b61004e3452023c00d02320dfc0858379019201fc14c87b904e200bc14384030072014448c402f8562046414c81d105420c742fe82aa8057003408c810b06f20dfc064807f053200fc136802b009a01bc143807507b20144029402b801a04641bc826d007e0dfc01480c9051e01fc14c8cd100e22d74688802f1a6200940f88039074223c410d89188053003406480c716462e4c08c837906fe2e34013c393008d008e02f8174801b0e04000802915aa008c00680268053000456a8027065a008c0dd802b16ae01d4023400d80020cb402c891b0019009e0bc800115aa008c01380c700ae341c6608b8d009e01a409086c71bc601e401483d507da0d342658d1a80f30a6c00640698af616041cf8d18804f00040118ad5071e211c006805700022b541c788471a0e10941ea8b3d18da330402c891b1b62325c147819300d2097470a4023804605e4688402380022b54668805700462cf463b80c916ba01e4690832d03920e5c6a78027194612c4053402399a2000402c8b3d18ee12bc67b891b1b6200ac6518b5d032607240118079818e2e4a023c091065a01e41c08001001a06ec59e8db11992326c63a8193018e011a03cc119053201fc08580c700f2348c66980a1172901e608c80c7021601ec0378dd7079e100c5b2827f17c901d66908b570726341a01ec06b007a04640d683a71b1a3b12029c119007e014c1ec81391be2078a038cb5d00020dfc0858d1100de003c1cb81031a5d01be136828f104200fa026c00106fe3454026826d007e0324147810b16c20e4c410405f81ee08a2028c865043623c2026c3790001003667681bb19cd00060008329001a0352023cd071a4233245c7839d16ad003601c82990002031c064800d02320cc41a580570a1a0454170830f073e01e403a81a907fa0804592844905b60e9467b810902ba1d7c056821902e100360bc8001807e003458b804709aa00046da82e6808f046402b8039062d000625084d709aa134c0008ae5161a023413083dd00d1003608c800d008e38dc6314047823204b443b8d331b22328c6cd8d11003e00fc0388c6300a20bc40738681187608bc6ce828518ed003601f800d025a07646cd81171c562f82006c1c7007e046471b8db5071e12d402b8045173201c408b89c317ca017c726893f01f615ec0d68bbb141e00345da8c7b0b122d940268258807f30c40238c2500de02541bd8c33108e12d41ba8ad9184e012401c8c11034a39c41688373187630dc0a2803f04bd02560378047184a211c19c8ad9038e309a037c047184a01bc04a8c27038e05e456c409580de011c12a8c24801b0cbc2c58eeb073202640068009040d0226027822680df011c612817915b20dd4613804906f60d8419e8343071e0c846088c3703f230d42c180390605011e196806f071e028c608810b15b2007c02381910a06140404b8377184e012404d832300e630dc6008655016e20b4604887b03d60c7a023c0a3182201bc0858ad905aa30d41978047186e204404481f8808f01bc051810b15b2007c60880410136011c04a8c2681470cb40ec81ed06522b6204dc04901a601be037809b02320de4037809b01922cb41c980c716d6046403f82991822309c050c44f053a23ba04dc06f065a0e0419481ec80df2b640ec801f18220b5461a809700ae0ddc04d8c27032201bc1688811186d026e1bb8c27119a30dc0078102812f304456c801f03b206947388c3b18021af42578199165a03145b580af0245025673e8c08811f015c28181188103301c08b8bb880d338e471481c280ab09640c381c700aa072c0e74055839a314a018c08105ba1cd402a873080530204018401d82320a64016801d0052025c39480138026017639c817b026501562de899280530a6439487370052033c00e4029823200b439c401d81021cd2009c15b06b2062a008c19100ba000600e80c3000206440088013008200a46d881a501ca38ac14b8d8a80830cbc0e840298026030c000828f1da20344738401381860004034801d00d6064425a801109d6015404f80a2802300a4000828f003a030c034806b066a12d414c832f0322285400880410556023c1d383a3013e093c065801303a234fc0d2408f81860004034806b096a06440148a15048d01561d38246805300040148118808306441568b411ae500a600084fd018601a4273806b096a02cc1cd8105032200a424285b1013e02ac0208e2b1eda091a020c257048e))) (q (q (ReplayFast.packedGroup 5 0xb429080190046166c015801a8047008c3ea402b9b56166c3848ccd0fa5007e0028001002200b429f828f003e007439c8737004b0d1c018401f800a14840008011005a13f429f854302b60a64147801f0fc21f9451c8019017d007e4d9861a80231f1c000801f00220014290828f004a1cdc017800b005500be3af8001000a148400f8011004a0a3c39b80290d4e351c728802b80821f52014c28f0e6e0c9436e82130f2202143be4025851e1a5c6d5823701161c4c3af82130d622b2439280850e45007e0088001065e0a64147801f03a202fc01182dd116a017439a4023851e1f8439b8a390fc9007e000850300220014290801f00220014290821b01161f2a00fc28f0e9e1c7c6d58d531591006e147873480230cbc00081d100461f0a002c001053200e4147801b00ae00441a383ff065e001439487a70f561d0c1e180fd00c61e541bd814301ad001601c801b00ae0a640008347001a0e3c1bd8377164204bc0028185018a33045798cc9170e007c01240278e6e008e00b80210ebd006e0008041051e1cbc04e80230ebe006c07a87c28047049c010809f020e1f2c3e183851ca20f0c23982fc80370274000836306660cd401c824300362a3c6a386a70c321f1a00dc7df00161f5a00cc0410001005e147872f001711cc07a81348013024c0004005800a003458b4005801600140368d21002e01ac15884b5051e006412e801b1b6209d413e826f063a2d641a9833b0046399454680088047111c0d681dd007900260048c9d0b22328200dc25d00da303461480b9187631dc73281990b220024617827b180d0066036801700d612d400580051a4200646068c2904da02e461d803b18ee39941a981990b220cec61783430bfa17a200cc28f0002044470a80411d89005e147800b000a005c690400980920024000401780020dec1a3804900da00fc6888db10222007c6518ef304ba0022005c00500da348400b806b007e00041a3828f16b204446eb825d003201240008a53179e337400d80730caa20b471c8c8f00ca199c06f800a803301b475a806514a6199c05a4017800a305c000801706f633ba00bce7f023a2f3a002c00519ed002e00f8caf00da000463b80b5033a12bc6374005800a3342004cc731c710016036800b0322066463b80190046015c00b8009047600d4002829905560ab41228ef303ea31a200bc02300ae002c0cc8c77032e06440768299055630ec0368161004e199c436896700c2005c1398db68047002c0cc8c7701da01b4014400b8016399400d8022805330ec05c402398762fb2005c0011a42012403986551bc600a408d8023001634ac64e85fd04f6) (ReplayFast.packedGroup 4 0x243e680431e2900263e3875f0432056c38a800d0022005400487cd0eb61e5a00ac0110aaa3c543e64009861a00041a3834b1a8e004421f87cd151e0cdc422814f01da029422483c70302002400a852d0066032a003c011000a1a9c6a38e510d5a1a24354868d0e2a1f1c0068299051e1f54118807d0fa6008423a875b151e0cdc77f8f151e2e056c3af81850f3203b407780a50b7615543bb852717620c340a782030e9205b40da819b03a6052c003400d8f8e004400c800d00361f5445a8e5102b6351c353802880370064009c7c7000a0a3c00986a70d52351c6a58a4904610066000834706ce005e00882f7047d004e5648010801f3cb4008400d86860014147829f0042016c172800f022200341c4818f0a2a0caa006c00d053203941538158801f0d0c002800f17150046147800505321ca4396845d00221d7c0098733002e04cc00c873500ce08cc39c81730e6d006614780130e6600443af82990e52006410c841319a50066008875f05320a3c39480130e6600041a38731046e009a009c299051e1ca4000802d09fa007439a83470025004614c828f0e520004010873700221ccc016801d004a1ce2008c28f00421cdc14c872903160014396892f0e261ac44c4897f0abe1c7c393804b0e45001604e801f000a004429f800109fa)) (q (ReplayFast.packedGroup 2 0x2a0417b84610a463a644f580030f121dd43cb89990ebd0026000800704661f2a003c0010f8e004400987c3001639443af8d4700421a9c04789890e9d00060008617002d00063e380110002216c3af8021001d000600686a7000e000400487c8800300041a3834b00221f9415888448013008438a800d0022) (ReplayFast.packedGroup 1 0xe404e87c700220014000800700ce002400187c10382023c3a84003800a1ee43e3801108ea002416e88930002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25379 : (runProg 6 (evenMask 217) (s25379,get4 s25379 0) p25379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h78 h80 h88 h103 h104 h106 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have u42 := (R (R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103) u106 106)
  have good : Claims4 f s25379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5225,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1197 u88 88),Z6394,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u42 Z2243 42),(R (R Z7319 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u116 Z3092 116)⟩,⟨⟨(R Z191 u76 76),Z5453,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1401,Z6586,Z1401,Z1401⟩,⟨(R u109 Z2424 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3500⟩,⟨⟨Z551,Z5750,Z551,Z551⟩,⟨(R u29 Z1567 29),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u116 Z2673 116),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3863⟩,⟨⟨Z979,Z6090,Z979,Z979⟩,⟨(R u116 Z1864 116),(R Z7099 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2850,(R (R Z5115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5277 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,Z6434,Z1254,Z1254⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7354 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R Z3205 u128 128)⟩,⟨⟨Z292,Z5522,Z292,Z292⟩,⟨Z1452,(R (R Z6650 u64 64) u128 128),Z1452,Z1452⟩,⟨(R u113 Z2512 113),(R Z7610 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5834 u39 39) u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6887,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2734,(R (R (R Z7775 u64 64) u104 104) u128 128),Z2734,Z2734⟩,(R (R Z5058 u14 14) u78 78)⟩,⟨⟨Z1018,Z6142,Z1018,Z1018⟩,⟨Z1969,(R Z7180 u104 104),Z1969,Z1969⟩,(R u42 Z2965 42),(R (R Z5137 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z5330,Z88,Z88⟩,⟨Z1342,(R Z6478 u88 88),Z1342,Z1342⟩,⟨(R u109 Z2318 109),Z7492,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩,⟨⟨(R Z352 u103 103),Z5585,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1488 93),(R Z6737 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3645⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5988 u28 28),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z6971 u28 28) u88 88),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2775,(R (R Z5076 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),Z6218,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2056 u8 8),(R Z7229 u88 88),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z3009,(R (R Z5164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5381,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,Z6534,Z1380,Z1380⟩,⟨(R u45 Z2337 45),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3375⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5674,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),Z6809,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2616 113),(R Z7692 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩,⟨⟨Z929,Z6036,Z929,Z929⟩,⟨Z1820,(R (R Z7021 u64 64) u128 128),Z1820,Z1820⟩,Z2815,(R (R Z5096 u14 14) u78 78)⟩,⟨⟨(R Z1142 u88 88),Z6282,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2217,(R (R Z7256 u64 64) u128 128),Z2217,Z2217⟩,Z3044,(R (R Z5190 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5232,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1202,(R Z6404 u88 88),Z1202,Z1202⟩,⟨(R u12 Z2252 12),(R (R Z7331 u64 64) u128 128),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z227 65),Z5464,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1408,(R (R Z6600 u64 64) u128 128),Z1408,Z1408⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7577 u64 64) u88 88) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3512⟩,⟨⟨Z557,(R (R Z5765 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1581 93),(R Z6848 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 Z2677 116),(R Z7741 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3873⟩,⟨⟨(R Z984 u81 81),Z6108,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u109 Z1906 109),(R Z7124 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u116 Z2867 116),(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5286 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R (R Z6446 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7370 u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3209⟩,⟨⟨(R Z321 u8 8),Z5529,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1463 u76 76),Z6678,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u49 Z2528 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5869,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1644 80),Z6918,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2754,(R Z7798 u104 104),Z2754,Z2754⟩,(R (R Z5062 u14 14) u78 78)⟩,⟨⟨(R u116 Z1025 116),Z6170,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1974 u104 104),(R Z7204 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2983,(R (R Z5144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5339,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1347,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1347,Z1347⟩,⟨(R u109 Z2322 109),(R Z7502 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5605,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1492 93),Z6755,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7659 u64 64) u88 88) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3690⟩,⟨⟨Z894,Z5996,Z894,Z894⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6982 u28 28),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2779,(R (R Z5082 u14 14) u78 78)⟩,⟨⟨Z1107,Z6242,Z1107,Z1107⟩,⟨(R u109 Z2128 109),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3029,(R (R (R (R Z5169 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5412,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1384 u28 28),Z6542,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2382,Z7527,Z2382,Z2382⟩,Z3390⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5709 u39 39) u103 103),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1530 93),(R Z6819 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u116 Z2661 116),(R (R Z7697 u28 28) u104 104),(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3763⟩,⟨⟨(R Z933 u81 81),Z6050,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1827,(R Z7057 u28 28),Z1827,Z1827⟩,Z2822,(R (R Z5101 u14 14) u78 78)⟩,⟨⟨(R Z1147 u88 88),(R (R Z6292 u64 64) u128 128),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2223,(R Z7267 u104 104),Z2223,Z2223⟩,Z3048,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1208,Z6414,Z1208,Z1208⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R (R Z7342 u64 64) u88 88) u128 128),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z247,Z5475,Z247,Z247⟩,⟨Z1412,(R Z6614 u104 104),Z1412,Z1412⟩,⟨(R u80 Z2474 80),(R Z7584 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3546⟩,⟨⟨(R Z561 u76 76),(R (R Z5790 u39 39) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1592 93),(R Z6858 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2681,(R (R (R Z7747 u64 64) u104 104) u128 128),Z2681,Z2681⟩,Z3878⟩,⟨⟨Z989,Z6120,Z989,Z989⟩,⟨Z1936,(R Z7148 u104 104),Z1936,Z1936⟩,(R u113 Z2928 113),(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5299,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1315,(R Z6454 u88 88),Z1315,Z1315⟩,⟨(R u45 Z2301 45),(R (R (R Z7376 u64 64) u104 104) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5545,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1469 29),Z6690,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7636 u28 28) u88 88),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3619⟩,⟨⟨(R Z745 u16 16),Z5966,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1735 u33 33),(R Z6947 u88 88),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2764,(R (R (R Z7814 u64 64) u104 104) u128 128),Z2764,Z2764⟩,(R (R Z5067 u14 14) u78 78)⟩,⟨⟨(R u116 Z1035 116),(R Z6186 u88 88),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2042,Z7212,Z2042,Z2042⟩,(R Z2993 u106 106),(R (R Z5148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5353,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1354,(R Z6500 u28 28),Z1354,Z1354⟩,⟨(R u109 Z2326 109),(R Z7510 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3335⟩,⟨⟨(R u65 Z434 65),(R (R Z5629 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),(R Z6767 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3708⟩,⟨⟨(R Z907 u17 17),Z6010,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1800,Z6994,Z1800,Z1800⟩,Z2783,(R (R Z5087 u14 14) u78 78)⟩,⟨⟨Z1117,(R Z6250 u28 28),Z1117,Z1117⟩,⟨(R u42 Z2156 42),(R Z7241 u28 28),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3033,(R (R Z5179 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5423 u39 39) u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1390,Z6562,Z1390,Z1390⟩,⟨(R u45 Z2394 45),Z7534,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3462⟩,⟨⟨(R u12 Z516 12),(R (R Z5726 u39 39) u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1553,(R Z6825 u88 88),Z1553,Z1553⟩,⟨(R u116 Z2665 116),(R (R Z7707 u28 28) u104 104),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3821⟩,⟨⟨(R Z957 u17 17),(R Z6060 u28 28),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1836,(R Z7084 u28 28),Z1836,Z1836⟩,Z2835,(R (R Z5105 u14 14) u78 78)⟩,⟨⟨Z1158,(R Z6356 u88 88),Z1158,Z1158⟩,⟨Z2235,(R (R Z7286 u64 64) u128 128),Z2235,Z2235⟩,Z3052,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5260 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1216,Z6422,Z1216,Z1216⟩,⟨Z2273,(R Z7346 u28 28),Z2273,Z2273⟩,(R Z3179 u64 64)⟩,⟨⟨(R u72 Z277 72),(R (R Z5486 u39 39) u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1444,Z6634,Z1444,Z1444⟩,⟨(R u113 Z2506 113),(R Z7597 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3570⟩,⟨⟨(R u12 Z569 12),(R (R Z5824 u39 39) u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1604,(R (R Z6868 u64 64) u128 128),Z1604,Z1604⟩,⟨(R u113 Z2714 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3883⟩,⟨⟨Z1001,Z6130,Z1001,Z1001⟩,⟨Z1956,(R (R Z7169 u64 64) u128 128),Z1956,Z1956⟩,Z2946,(R (R Z5132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5313,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1330 u28 28),(R Z6466 u88 88),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2314 109),(R (R Z7396 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u72 Z332 72),(R (R Z5560 u39 39) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1484 93),(R (R Z6710 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2553 113),(R Z7643 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩,⟨⟨(R u80 Z755 80),Z5980,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6952,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2771,(R (R Z7847 u64 64) u128 128),Z2771,Z2771⟩,(R (R Z5072 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),Z6198,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7219 u104 104),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R Z2998 u106 106),(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5376,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1358,(R Z6516 u28 28),Z1358,Z1358⟩,⟨(R u45 Z2331 45),(R Z7515 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3353⟩,⟨⟨(R u65 Z447 65),(R (R Z5655 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R (R Z6778 u64 64) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2612 113),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3722⟩,⟨⟨Z923,(R (R Z6026 u64 64) u128 128),Z923,Z923⟩,⟨(R Z1815 u97 97),(R Z7009 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2808 u39 39),(R (R Z5091 u14 14) u78 78)⟩,⟨⟨Z1131,(R Z6264 u104 104),Z1131,Z1131⟩,⟨Z2198,(R (R (R Z7247 u28 28) u64 64) u128 128),Z2198,Z2198⟩,Z3038,(R (R Z5183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5435 u39 39) u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1394,(R Z6572 u104 104),Z1394,Z1394⟩,⟨(R u109 Z2411 109),Z7548,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3489⟩,⟨⟨Z524,(R (R Z5731 u39 39) u103 103),Z524,Z524⟩,⟨(R u29 Z1557 29),(R (R Z6831 u28 28) u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u116 Z2669 116),(R Z7713 u28 28),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3854⟩,⟨⟨Z967,Z6074,Z967,Z967⟩,⟨(R u116 Z1854 116),Z7091,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2839 u103 103),(R (R Z5111 u14 14) u78 78)⟩,⟨⟨Z1192,Z6368,Z1192,Z1192⟩,⟨Z2239,Z7310,Z2239,Z2239⟩,(R u116 Z3080 116),Z5219⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5226,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1198 u88 88),(R (R Z6398 u64 64) u128 128),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z7321 u28 28),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u1 Z195 1),Z5455,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1404,Z6588,Z1404,Z1404⟩,⟨Z2435,(R (R Z7563 u64 64) u128 128),Z2435,Z2435⟩,Z3501⟩,⟨⟨Z554,(R (R Z5753 u39 39) u103 103),Z554,Z554⟩,⟨(R u29 Z1568 29),(R Z6840 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u116 Z2674 116),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3864⟩,⟨⟨Z980,(R (R Z6098 u64 64) u128 128),Z980,Z980⟩,⟨(R Z1866 u104 104),(R (R Z7106 u64 64) u128 128),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2856,(R (R Z5116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5279,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),Z6436,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z7357,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z298 u78 78),(R (R Z5524 u39 39) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1454,(R (R Z6652 u64 64) u128 128),Z1454,Z1454⟩,⟨(R u113 Z2515 113),(R (R (R Z7611 u64 64) u104 104) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5836 u39 39) u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2748,(R (R Z7781 u64 64) u128 128),Z2748,Z2748⟩,(R (R Z5059 u14 14) u78 78)⟩,⟨⟨(R u116 Z1019 116),Z6150,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1971 u104 104),(R (R Z7187 u64 64) u128 128),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2973,(R (R Z5139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5331,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1343,(R Z6480 u88 88),Z1343,Z1343⟩,⟨(R u109 Z2319 109),Z7494,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3319⟩,⟨⟨(R u72 Z380 72),Z5586,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1489 93),(R Z6752 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2558 113),(R (R Z7652 u88 88) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5990,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1765,(R Z6973 u88 88),Z1765,Z1765⟩,Z2776,(R (R Z5077 u14 14) u78 78)⟩,⟨⟨(R u93 Z1088 93),(R (R Z6230 u64 64) u128 128),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7230 u88 88) u104 104),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z3018,(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5382 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1381 u28 28),Z6536,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2357 109),Z7522,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3382⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5681 u39 39) u103 103),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1509 29),(R Z6810 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2617 113),(R Z7694 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3760⟩,⟨⟨(R Z930 u81 81),Z6038,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1822,Z7039,Z1822,Z1822⟩,Z2817,(R (R Z5098 u14 14) u78 78)⟩,⟨⟨(R Z1143 u88 88),Z6286,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2219,(R Z7257 u104 104),Z2219,Z2219⟩,Z3045,(R (R Z5191 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5233,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1203,(R Z6406 u28 28),Z1203,Z1203⟩,⟨(R u42 Z2253 42),(R (R Z7332 u28 28) u88 88),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z232 65),(R (R Z5465 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,(R Z6602 u104 104),Z1409,Z1409⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7578 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3514⟩,⟨⟨Z558,(R (R Z5767 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1583 93),Z6851,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u116 Z2678 116),(R Z7743 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3874⟩,⟨⟨(R Z985 u81 81),Z6114,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u109 Z1917 109),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z5121 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5288 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2297 45),(R Z7372 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3211⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5531,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1464 u76 76),Z6682,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u49 Z2529 49),(R (R Z7633 u28 28) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3616⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5954,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6921 u28 28),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2757,(R Z7801 u104 104),Z2757,Z2757⟩,(R (R Z5063 u14 14) u78 78)⟩,⟨⟨Z1029,Z6178,Z1029,Z1029⟩,⟨Z1975,Z7205,Z1975,Z1975⟩,Z2985,(R (R Z5145 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5344 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1348,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1348,Z1348⟩,⟨(R u109 Z2323 109),(R Z7503 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5606,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1493 93),(R Z6756 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2589 49),(R (R Z7660 u88 88) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3691⟩,⟨⟨Z895,(R Z5998 u104 104),Z895,Z895⟩,⟨(R Z1789 u33 33),(R (R Z6984 u28 28) u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2780,(R (R Z5084 u14 14) u78 78)⟩,⟨⟨Z1108,Z6244,Z1108,Z1108⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7238 u28 28),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3030,(R (R (R (R Z5170 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨Z139,Z5415,Z139,Z139⟩,⟨(R Z1385 u28 28),Z6544,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2383 45),Z7529,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3434⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z5711,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1531 93),(R Z6820 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u116 Z2662 116),(R Z7701 u28 28),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3764⟩,⟨⟨(R Z934 u81 81),(R Z6054 u88 88),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1829,(R (R Z7067 u64 64) u128 128),Z1829,Z1829⟩,Z2828,(R (R Z5102 u14 14) u78 78)⟩,⟨⟨Z1148,Z6350,Z1148,Z1148⟩,⟨Z2224,(R Z7270 u104 104),Z2224,Z2224⟩,Z3049,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5249,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1210,Z6416,Z1210,Z1210⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z7343 u28 28),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z270 u8 8),(R (R Z5482 u39 39) u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1440,(R Z6622 u104 104),Z1440,Z1440⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R (R Z7587 u28 28) u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3547⟩,⟨⟨(R Z562 u76 76),(R (R Z5792 u39 39) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1593 93),(R Z6859 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2682 49),Z7749,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3879⟩,⟨⟨Z990,(R Z6122 u88 88),Z990,Z990⟩,⟨Z1937,(R (R (R Z7151 u64 64) u104 104) u128 128),Z1937,Z1937⟩,(R u113 Z2933 113),(R (R Z5126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5302,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1316,(R Z6458 u88 88),Z1316,Z1316⟩,⟨(R u45 Z2302 45),(R (R Z7382 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3254⟩,⟨⟨(R u72 Z328 72),Z5548,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1473 29),Z6696,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7638 u28 28) u88 88),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3632⟩,⟨⟨(R Z746 u16 16),Z5974,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1750,(R Z6948 u28 28),Z1750,Z1750⟩,⟨Z2768,(R (R (R Z7817 u64 64) u104 104) u128 128),Z2768,Z2768⟩,(R (R Z5069 u14 14) u78 78)⟩,⟨⟨(R Z1036 u88 88),(R Z6188 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2044,Z7213,Z2044,Z2044⟩,(R Z2995 u106 106),(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5355 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1355,(R (R Z6502 u28 28) u104 104),Z1355,Z1355⟩,⟨(R u109 Z2328 109),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3339⟩,⟨⟨(R u65 Z440 65),(R (R Z5630 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),(R Z6768 u28 28),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3710⟩,⟨⟨Z920,Z6014,Z920,Z920⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7000 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2785,(R (R Z5088 u14 14) u78 78)⟩,⟨⟨Z1119,Z6254,Z1119,Z1119⟩,⟨(R u42 Z2159 42),(R Z7243 u28 28),(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3034,(R (R Z5180 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5427,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1391,(R (R Z6566 u64 64) u128 128),Z1391,Z1391⟩,⟨(R u45 Z2395 45),Z7537,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463⟩,⟨⟨(R u12 Z518 12),(R (R Z5728 u39 39) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1554 29),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u116 Z2666 116),(R (R Z7708 u28 28) u104 104),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3824⟩,⟨⟨(R Z959 u17 17),Z6062,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1846,Z7085,Z1846,Z1846⟩,(R Z2836 u103 103),(R (R Z5106 u14 14) u78 78)⟩,⟨⟨Z1167,(R Z6358 u28 28),Z1167,Z1167⟩,⟨Z2236,Z7307,Z2236,Z2236⟩,(R (R Z3075 u28 28) u64 64),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5269 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1219,Z6424,Z1219,Z1219⟩,⟨Z2274,(R Z7348 u28 28),Z2274,Z2274⟩,(R Z3180 u64 64)⟩,⟨⟨(R u72 Z285 72),(R (R Z5487 u39 39) u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1446,Z6638,Z1446,Z1446⟩,⟨(R u113 Z2507 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨(R u12 Z574 12),(R (R Z5825 u39 39) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1606,(R (R Z6877 u64 64) u128 128),Z1606,Z1606⟩,⟨(R u113 Z2719 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3885⟩,⟨⟨(R (R Z1011 u28 28) u52 52),Z6134,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1957,(R Z7176 u88 88),Z1957,Z1957⟩,(R u42 Z2958 42),(R (R Z5134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1333 u28 28),(R Z6468 u88 88),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2315 109),(R Z7489 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u72 Z334 72),(R (R Z5562 u39 39) u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1485 93),(R (R Z6712 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2554 113),(R (R Z7644 u88 88) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩,⟨⟨(R u80 Z757 80),(R Z5982 u88 88),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6955,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2772,(R (R Z7848 u64 64) u128 128),Z2772,Z2772⟩,(R (R Z5073 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),Z6200,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z7226 u64 64) u128 128),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2999,(R (R Z5159 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5378,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1359,(R Z6518 u28 28),Z1359,Z1359⟩,⟨(R u45 Z2332 45),(R Z7517 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3357⟩,⟨⟨Z455,(R (R Z5664 u39 39) u103 103),Z455,Z455⟩,⟨(R u29 Z1502 29),(R Z6795 u28 28),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2613 113),(R Z7688 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3735⟩,⟨⟨Z926,(R (R Z6028 u64 64) u128 128),Z926,Z926⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7011 u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2810 u39 39),(R (R Z5092 u14 14) u78 78)⟩,⟨⟨Z1138,Z6274,Z1138,Z1138⟩,⟨Z2199,Z7248,Z2199,Z2199⟩,Z3041,(R (R Z5187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5441,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1395,Z6574,Z1395,Z1395⟩,⟨(R u109 Z2412 109),Z7549,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3491⟩,⟨⟨Z525,Z5740,Z525,Z525⟩,⟨(R u29 Z1564 29),(R Z6832 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u116 Z2670 116),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3859⟩,⟨⟨Z968,Z6082,Z968,Z968⟩,⟨(R u116 Z1858 116),Z7092,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2840,(R (R Z5112 u14 14) u78 78)⟩,⟨⟨Z1193,Z6374,Z1193,Z1193⟩,⟨Z2240,Z7311,Z2240,Z2240⟩,(R u116 Z3086 116),Z5220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5227 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1199 u88 88),(R (R Z6400 u64 64) u128 128),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2248,Z7323,Z2248,Z2248⟩,Z3094⟩,⟨⟨(R u65 Z221 65),(R (R Z5456 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,Z6594,Z1406,Z1406⟩,⟨(R Z2456 u64 64),(R (R Z7567 u28 28) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3505⟩,⟨⟨Z555,(R (R Z5762 u39 39) u103 103),Z555,Z555⟩,⟨(R u29 Z1569 29),Z6843,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u116 Z2675 116),Z7736,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3866⟩,⟨⟨Z981,(R (R Z6100 u64 64) u128 128),Z981,Z981⟩,⟨Z1871,(R (R Z7110 u88 88) u104 104),Z1871,Z1871⟩,(R Z2864 u64 64),(R (R Z5117 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5281,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z6438,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7361 u64 64) u128 128),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R Z3207 u128 128)⟩,⟨⟨Z300,Z5526,Z300,Z300⟩,⟨Z1457,Z6674,Z1457,Z1457⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7617 u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3613⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5837 u39 39) u103 103),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6901,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2749,(R (R Z7790 u64 64) u128 128),Z2749,Z2749⟩,(R (R Z5060 u14 14) u78 78)⟩,⟨⟨Z1023,Z6154,Z1023,Z1023⟩,⟨(R Z1972 u104 104),Z7202,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2976,(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5332 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,(R Z6482 u88 88),Z1344,Z1344⟩,⟨(R u109 Z2320 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3320⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5588,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1490 93),(R Z6753 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2575,(R Z7655 u88 88),Z2575,Z2575⟩,Z3651⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5992,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6974 u88 88) u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2777,(R (R Z5079 u14 14) u78 78)⟩,⟨⟨(R Z1091 u81 81),(R (R Z6232 u64 64) u128 128),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z2121 109),(R Z7231 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3026,(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5391 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1382 u28 28),(R Z6538 u104 104),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2358 109),Z7524,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3384⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5685 u39 39) u103 103),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1527 93),(R (R Z6817 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u116 Z2659 116),(R Z7695 u28 28),(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3761⟩,⟨⟨(R Z931 u81 81),Z6046,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1823,(R (R Z7052 u64 64) u128 128),Z1823,Z1823⟩,Z2818,(R (R Z5099 u14 14) u78 78)⟩,⟨⟨(R Z1144 u88 88),(R (R Z6289 u64 64) u128 128),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2220,(R (R Z7264 u64 64) u128 128),Z2220,Z2220⟩,Z3046,(R (R Z5192 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5239 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,(R Z6408 u28 28),Z1205,Z1205⟩,⟨(R u42 Z2254 42),(R (R Z7335 u88 88) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z233 65),Z5469,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1410,(R Z6604 u104 104),Z1410,Z1410⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7579 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3528⟩,⟨⟨(R Z559 u76 76),Z5783,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z6855 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2679 116),(R Z7744 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3875⟩,⟨⟨(R Z986 u81 81),Z6116,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7136 u64 64) u128 128),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2921 113),(R (R Z5123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5289 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R (R Z6450 u28 28) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2298 45),(R Z7374 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5542,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1465 u76 76),(R (R Z6686 u64 64) u128 128),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u49 Z2531 49),(R (R Z7634 u28 28) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5958,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,(R (R Z6931 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2762,(R (R (R Z7802 u64 64) u104 104) u128 128),Z2762,Z2762⟩,(R (R Z5064 u14 14) u78 78)⟩,⟨⟨(R u116 Z1030 116),Z6182,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1976 u104 104),Z7206,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2987,(R (R Z5146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5349,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1349,(R Z6494 u28 28),Z1349,Z1349⟩,⟨(R u109 Z2324 109),(R Z7505 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3331⟩,⟨⟨Z406,Z5615,Z406,Z406⟩,⟨(R u93 Z1494 93),(R (R Z6763 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2590 49),(R (R Z7662 u88 88) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3694⟩,⟨⟨(R Z904 u17 17),(R Z6000 u104 104),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6987 u28 28),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2781,(R (R Z5085 u14 14) u78 78)⟩,⟨⟨Z1111,(R Z6246 u88 88),Z1111,Z1111⟩,⟨(R u42 Z2150 42),(R Z7239 u28 28),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3031,(R (R (R (R Z5171 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨Z141,Z5421,Z141,Z141⟩,⟨Z1388,Z6550,Z1388,Z1388⟩,⟨(R u45 Z2385 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3437⟩,⟨⟨Z512,Z5716,Z512,Z512⟩,⟨(R u93 Z1533 93),(R (R Z6821 u88 88) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u116 Z2663 116),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3811⟩,⟨⟨Z936,(R Z6056 u88 88),Z936,Z936⟩,⟨Z1831,Z7082,Z1831,Z1831⟩,Z2831,(R (R Z5103 u14 14) u78 78)⟩,⟨⟨Z1154,Z6352,Z1154,Z1154⟩,⟨Z2225,(R (R (R Z7271 u64 64) u104 104) u128 128),Z2225,Z2225⟩,Z3050,(R (R Z5200 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5255,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1212,(R Z6418 u104 104),Z1212,Z1212⟩,⟨(R u12 Z2260 12),(R Z7344 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5483 u39 39) u103 103),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1441,(R (R (R Z6626 u64 64) u104 104) u128 128),Z1441,Z1441⟩,⟨(R u49 Z2490 49),(R Z7589 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3564⟩,⟨⟨(R Z563 u76 76),(R (R Z5793 u39 39) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1594 93),(R Z6860 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2708 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3880⟩,⟨⟨Z992,(R Z6124 u88 88),Z992,Z992⟩,⟨Z1940,(R (R Z7157 u64 64) u128 128),Z1940,Z1940⟩,(R u113 Z2934 113),(R (R Z5127 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5307,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,(R Z6460 u88 88),Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R Z7391 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3255⟩,⟨⟨(R u72 Z329 72),Z5550,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1477 29),(R (R Z6700 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7639 u28 28) u88 88),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3633⟩,⟨⟨(R Z747 u16 16),Z5976,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1751,Z6949,Z1751,Z1751⟩,⟨Z2769,(R (R Z7826 u64 64) u128 128),Z2769,Z2769⟩,(R (R Z5070 u14 14) u78 78)⟩,⟨⟨Z1042,(R Z6190 u28 28),Z1042,Z1042⟩,⟨Z2047,(R (R Z7214 u64 64) u128 128),Z2047,Z2047⟩,(R Z2996 u106 106),(R (R Z5151 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5357,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1356,(R Z6506 u28 28),Z1356,Z1356⟩,⟨Z2329,(R Z7512 u28 28),Z2329,Z2329⟩,Z3351⟩,⟨⟨(R u65 Z441 65),(R (R Z5631 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),Z6770,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3716⟩,⟨⟨Z921,Z6016,Z921,Z921⟩,⟨(R (R Z1813 u97 97) u103 103),Z7004,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2787,(R (R Z5089 u14 14) u78 78)⟩,⟨⟨Z1127,Z6258,Z1127,Z1127⟩,⟨Z2189,(R Z7244 u28 28),Z2189,Z2189⟩,Z3035,(R (R Z5181 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5430,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1392,(R (R Z6568 u64 64) u128 128),Z1392,Z1392⟩,⟨(R u45 Z2398 45),(R (R Z7538 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3465⟩,⟨⟨(R u12 Z519 12),(R (R Z5729 u39 39) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1555 29),(R Z6829 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u116 Z2667 116),(R (R Z7709 u28 28) u104 104),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3829⟩,⟨⟨(R Z960 u17 17),Z6066,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u116 Z1847 116),Z7086,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2837 u103 103),(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103)⟩,⟨⟨Z1186,Z6362,Z1186,Z1186⟩,⟨Z2237,(R Z7308 u88 88),Z2237,Z2237⟩,(R (R (R Z3077 u28 28) u52 52) u64 64),Z5213⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5271,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1224 u8 8),Z6430,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2276,(R Z7349 u28 28),Z2276,Z2276⟩,(R Z3181 u64 64)⟩,⟨⟨(R u72 Z286 72),Z5506,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1448,Z6640,Z1448,Z1448⟩,⟨(R u113 Z2508 113),(R Z7605 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3574⟩,⟨⟨(R u12 Z580 12),(R (R Z5827 u39 39) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z6880 u64 64) u128 128),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2720 113),(R Z7771 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3886⟩,⟨⟨(R (R Z1013 u28 28) u52 52),(R Z6138 u104 104),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨Z1960,(R Z7177 u28 28),Z1960,Z1960⟩,Z2959,(R (R Z5135 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5319 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,(R Z6474 u88 88),Z1335,Z1335⟩,⟨(R u109 Z2316 109),(R Z7490 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z340,(R (R Z5563 u39 39) u103 103),Z340,Z340⟩,⟨(R u93 Z1486 93),Z6717,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2555 113),(R Z7647 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3642⟩,⟨⟨Z776,(R Z5984 u88 88),Z776,Z776⟩,⟨(R Z1761 u97 97),Z6956,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2773,(R (R Z7851 u64 64) u128 128),Z2773,Z2773⟩,(R (R Z5074 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R Z6202 u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z7227 u28 28) u88 88),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3005,(R (R Z5161 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5379,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,(R Z6520 u28 28),Z1360,Z1360⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z7518 u28 28),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3359⟩,⟨⟨Z459,Z5666,Z459,Z459⟩,⟨(R u29 Z1504 29),(R (R Z6805 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2614 113),(R (R Z7689 u28 28) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩,⟨⟨Z927,Z6030,Z927,Z927⟩,⟨Z1818,(R (R (R Z7015 u64 64) u104 104) u128 128),Z1818,Z1818⟩,(R Z2811 u39 39),(R (R Z5093 u14 14) u78 78)⟩,⟨⟨Z1139,Z6278,Z1139,Z1139⟩,⟨Z2209,(R Z7249 u104 104),Z2209,Z2209⟩,Z3042,(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨Z183,(R (R Z5446 u39 39) u103 103),Z183,Z183⟩,⟨Z1396,Z6576,Z1396,Z1396⟩,⟨(R u109 Z2420 109),Z7550,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3495⟩,⟨⟨Z531,Z5742,Z531,Z531⟩,⟨(R u29 Z1565 29),(R Z6834 u28 28),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u116 Z2671 116),(R Z7723 u28 28),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3860⟩,⟨⟨Z969,Z6086,Z969,Z969⟩,⟨Z1859,Z7093,Z1859,Z1859⟩,Z2843,(R (R Z5113 u14 14) u78 78)⟩,⟨⟨(R Z1195 u88 88),Z6382,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2241,Z7313,Z2241,Z2241⟩,(R u116 Z3087 116),Z5223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5231,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1200,(R Z6402 u88 88),Z1200,Z1200⟩,⟨(R u12 Z2249 12),(R Z7324 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u116 Z3098 116)⟩,⟨⟨(R u65 Z226 65),Z5460,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,(R (R Z6598 u64 64) u128 128),Z1407,Z1407⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7570 u88 88) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3506⟩,⟨⟨Z556,(R (R Z5764 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1580 93),(R (R Z6847 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2676 116),(R (R Z7740 u64 64) u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3868⟩,⟨⟨(R Z983 u81 81),Z6106,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u109 Z1905 109),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2866 u52 52) u64 64),(R (R Z5118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5283,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),Z6442,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2293 u76 76),(R (R Z7369 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R Z3208 u128 128)⟩,⟨⟨Z314,Z5528,Z314,Z314⟩,⟨(R Z1462 u76 76),Z6676,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2522,(R (R Z7626 u64 64) u128 128),Z2522,Z2522⟩,Z3614⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5854,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6903,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2750,(R (R Z7796 u64 64) u128 128),Z2750,Z2750⟩,(R (R Z5061 u14 14) u78 78)⟩,⟨⟨(R u116 Z1024 116),Z6156,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1973 u104 104),(R Z7203 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2979,(R (R Z5142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5334,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1345,(R Z6486 u88 88),Z1345,Z1345⟩,⟨(R u109 Z2321 109),(R (R Z7501 u28 28) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3321⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5596,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1491 93),Z6754,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2587 49),(R Z7656 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3689⟩,⟨⟨Z883,Z5994,Z883,Z883⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R (R Z6981 u64 64) u88 88) u128 128),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2778,(R (R (R (R Z5080 u14 14) u39 39) u78 78) u103 103)⟩,⟨⟨Z1095,Z6238,Z1095,Z1095⟩,⟨(R u109 Z2122 109),(R Z7235 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3028,(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5394 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1383 u28 28),(R Z6540 u104 104),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2363 109),Z7526,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3385⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5686 u39 39) u103 103),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1528 93),(R (R Z6818 u28 28) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u116 Z2660 116),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3762⟩,⟨⟨(R Z932 u81 81),Z6048,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1825,Z7054,Z1825,Z1825⟩,Z2820,(R (R Z5100 u14 14) u78 78)⟩,⟨⟨(R Z1145 u88 88),(R (R Z6291 u64 64) u128 128),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2222,(R Z7265 u104 104),Z2222,Z2222⟩,Z3047,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5245,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1206,Z6410,Z1206,Z1206⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z7336 u88 88),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z244,(R (R Z5473 u39 39) u103 103),Z244,Z244⟩,⟨Z1411,(R Z6610 u104 104),Z1411,Z1411⟩,⟨(R u80 Z2468 80),(R (R Z7580 u28 28) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3545⟩,⟨⟨(R Z560 u76 76),Z5787,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1591 93),(R Z6856 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2680 116),(R Z7745 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3876⟩,⟨⟨(R Z988 u81 81),Z6118,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1924,(R (R Z7144 u64 64) u128 128),Z1924,Z1924⟩,(R u113 Z2927 113),(R (R Z5124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5291 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R (R Z6452 u28 28) u88 88),Z1307,Z1307⟩,⟨(R u45 Z2300 45),(R Z7375 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z5543 u39 39) u103 103),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),(R (R Z6688 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩,⟨⟨Z724,Z5962,Z724,Z724⟩,⟨(R u42 Z1723 42),Z6946,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2763,(R (R (R Z7811 u64 64) u104 104) u128 128),Z2763,Z2763⟩,(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103)⟩,⟨⟨(R u116 Z1031 116),Z6184,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2041,Z7208,Z2041,Z2041⟩,Z2990,(R (R Z5147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5350,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,(R Z6498 u28 28),Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R Z7509 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3333⟩,⟨⟨(R u1 Z408 1),(R (R Z5626 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z6766,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2591 49),(R (R Z7663 u88 88) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3696⟩,⟨⟨(R Z906 u17 17),Z6002,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1799,(R (R (R Z6991 u28 28) u64 64) u128 128),Z1799,Z1799⟩,Z2782,(R (R Z5086 u14 14) u78 78)⟩,⟨⟨Z1114,(R Z6248 u88 88),Z1114,Z1114⟩,⟨(R u42 Z2151 42),(R (R Z7240 u28 28) u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3032,(R (R Z5178 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z5422,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1389,Z6554,Z1389,Z1389⟩,⟨(R u45 Z2386 45),Z7532,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3460⟩,⟨⟨(R u12 Z513 12),(R (R Z5717 u39 39) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1535 93),(R Z6822 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u116 Z2664 116),(R (R Z7705 u28 28) u104 104),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3813⟩,⟨⟨Z941,(R Z6058 u28 28),Z941,Z941⟩,⟨Z1833,(R Z7083 u88 88),Z1833,Z1833⟩,(R Z2834 u103 103),(R (R Z5104 u14 14) u78 78)⟩,⟨⟨Z1155,(R Z6354 u88 88),Z1155,Z1155⟩,⟨Z2230,(R (R Z7277 u64 64) u128 128),Z2230,Z2230⟩,Z3051,Z5202⟩⟩⟩,⟨⟨⟨⟨Z35,Z5256,Z35,Z35⟩,⟨Z1214,(R Z6420 u104 104),Z1214,Z1214⟩,⟨(R u12 Z2261 12),(R (R Z7345 u28 28) u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3158⟩,⟨⟨(R u72 Z276 72),(R (R Z5485 u39 39) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1443,(R (R (R Z6628 u64 64) u104 104) u128 128),Z1443,Z1443⟩,⟨(R u49 Z2495 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3566⟩,⟨⟨(R u12 Z567 12),(R (R Z5794 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1595 93),(R (R (R Z6862 u64 64) u104 104) u128 128),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2713 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3881⟩,⟨⟨Z995,(R Z6126 u28 28),Z995,Z995⟩,⟨Z1943,(R (R Z7166 u64 64) u128 128),Z1943,Z1943⟩,Z2942,(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1329 u28 28),(R (R Z6462 u88 88) u104 104),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2313 109),(R (R Z7394 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u72 Z331 72),Z5555,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1483 29),(R (R Z6708 u64 64) u128 128),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3635⟩,⟨⟨(R Z748 u16 16),Z5978,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,Z6950,Z1754,Z1754⟩,⟨Z2770,(R (R Z7832 u64 64) u128 128),Z2770,Z2770⟩,(R (R Z5071 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),Z6194,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2051 u39 39),(R Z7216 u28 28),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R Z2997 u106 106),(R (R Z5156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5374 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1357,(R Z6514 u28 28),Z1357,Z1357⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7513 u28 28),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3352⟩,⟨⟨(R u65 Z446 65),Z5647,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R Z6771 u104 104),Z1500,Z1500⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3719⟩,⟨⟨Z922,Z6022,Z922,Z922⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7008 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2796,(R (R Z5090 u14 14) u78 78)⟩,⟨⟨Z1128,(R Z6262 u104 104),Z1128,Z1128⟩,⟨Z2197,(R Z7245 u28 28),Z2197,Z2197⟩,Z3037,(R (R Z5182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5432,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1393,(R Z6570 u104 104),Z1393,Z1393⟩,⟨(R u109 Z2409 109),(R (R (R Z7545 u64 64) u104 104) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3488⟩,⟨⟨(R u12 Z522 12),(R (R Z5730 u39 39) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1556 29),(R Z6830 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u116 Z2668 116),(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3830⟩,⟨⟨(R Z962 u17 17),(R Z6070 u104 104),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u116 Z1852 116),Z7088,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R Z2838 u103 103),(R (R Z5109 u14 14) u78 78)⟩,⟨⟨Z1187,Z6366,Z1187,Z1187⟩,⟨Z2238,(R Z7309 u28 28),Z2238,Z2238⟩,(R (R (R Z3078 u28 28) u52 52) u64 64),Z5218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5276,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1225 u8 8),Z6432,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2285,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2285,Z2285⟩,(R Z3182 u64 64)⟩,⟨⟨(R u72 Z289 72),Z5507,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1450,Z6646,Z1450,Z1450⟩,⟨(R u113 Z2511 113),(R Z7608 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5832 u39 39) u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2731,(R Z7772 u104 104),Z2731,Z2731⟩,(R (R Z5057 u14 14) u78 78)⟩,⟨⟨Z1017,(R Z6140 u104 104),Z1017,Z1017⟩,⟨Z1967,Z7178,Z1967,Z1967⟩,(R u42 Z2962 42),(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z5328,Z87,Z87⟩,⟨Z1337,(R Z6476 u88 88),Z1337,Z1337⟩,⟨(R u109 Z2317 109),Z7491,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩,⟨⟨Z343,(R (R Z5565 u39 39) u103 103),Z343,Z343⟩,⟨(R u93 Z1487 93),(R Z6719 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2556 113),(R Z7648 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3644⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5986 u28 28),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6957,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2774,(R (R Z5075 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),Z6214,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z7228 u88 88),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3006,(R (R Z5163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5380,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1376,(R (R (R Z6532 u28 28) u64 64) u128 128),Z1376,Z1376⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z7519 u28 28),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3373⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z5671,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u29 Z1505 29),(R Z6807 u28 28),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2615 113),(R Z7690 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3758⟩,⟨⟨Z928,Z6034,Z928,Z928⟩,⟨Z1819,Z7017,Z1819,Z1819⟩,(R Z2812 u39 39),(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103)⟩,⟨⟨Z1140,Z6280,Z1140,Z1140⟩,⟨Z2212,Z7252,Z2212,Z2212⟩,Z3043,(R (R Z5189 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5451,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1400,Z6582,Z1400,Z1400⟩,⟨(R u109 Z2421 109),(R (R Z7551 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3498⟩,⟨⟨Z550,Z5748,Z550,Z550⟩,⟨(R u29 Z1566 29),(R Z6835 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u116 Z2672 116),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3861⟩,⟨⟨Z971,Z6088,Z971,Z971⟩,⟨(R u116 Z1860 116),(R (R Z7094 u64 64) u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2844,(R (R Z5114 u14 14) u78 78)⟩,⟨⟨(R Z1196 u88 88),Z6386,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2242,Z7316,Z2242,Z2242⟩,Z3088,Z5224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25379 ok25379)
