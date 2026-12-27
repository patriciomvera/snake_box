import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s30589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752982736926) (lf 57349) (lf 57349)) (node (lf 101166412497032) (lf 7379481350381815316524) (lf 101166412497032) (lf 101166412497032)) (node (lf 128106595147913) (lf 137998641709076) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986896947) (lf 891789696731316236) (lf 7986896947) (lf 7986896947))) (node (node (lf 9740205152082650513412) (lf 1116992774085738550) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 7896071253637961613364) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269451923604) (lf 1107975678689460260) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1153058410315284712) (lf 81367081992212) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946329107) (lf 9150296715071022415900) (lf 1946329107) (lf 1946329107)) (node (lf 516147) (lf 963880277192065096) (lf 516147) (lf 516147)) (node (lf 17114603743) (lf 891820488761327684) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 1071946878650023972) (lf 3522845) (lf 3522845))) (node (node (lf 10671546511) (lf 8264961087021922041886) (lf 10671546511) (lf 10671546511)) (node (lf 17248559295) (lf 1130533257969762312) (lf 17248559295) (lf 17248559295)) (node (lf 16577781959) (lf 666607517010395144) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 135252279214128) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 900812289283219496) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 7896107278036934131756) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1130538756333289492) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117027414004498612) (lf 1153049057351761932) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 24740957888523) (lf 1144019869408149568) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 138004279394342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388959) (lf 738672804811276310) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5838725143) (lf 7895990175650529263644) (lf 5838725143) (lf 5838725143)) (node (lf 2056363) (lf 13690847308) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 138001997496390) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 8707755005684329529380) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 112160789856286) (lf 417827) (lf 417827)) (node (lf 11953940561512800755778) (lf 137998104838156) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241449) (lf 101164196872200) (lf 15638241449) (lf 15638241449)) (node (lf 3342697) (lf 1108015258624950320) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630814725) (lf 1008900885470511148) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 7084369475098456277038) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 1044920335768289302) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905775440087) (lf 9076536752677232869390) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 112711552835717) (lf 1008918479804039244) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512780695877238806) (lf 963870381587415094) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056413) (lf 138001997414448) (lf 2056413) (lf 2056413)) (node (lf 1157564758855778496) (lf 140747555078166) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 963870385950048390) (lf 112160655638556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864795044384964764) (lf 136353804124246) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047258149) (lf 130852286480464) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 1153055656032239652) (lf 3359035) (lf 3359035))) (node (node (lf 125906229469349) (lf 774711500119310376) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1130534357749841932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429720636300764741676) (lf 140749837500424) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3277175) (lf 140753864425588) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4764803079) (lf 11677491246) (lf 4764803079) (lf 4764803079)) (node (lf 130853629149326) (lf 918829986730311726) (lf 130853629149326) (lf 130853629149326)) (node (lf 12470512451469747699730) (lf 138001058660388) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 1044913185855504398) (lf 2039929) (lf 2039929))) (node (node (lf 96217938911371) (lf 15033172035) (lf 96217938911371) (lf 96217938911371)) (node (lf 136901614297269) (lf 112163071557696) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843421) (lf 138001864130628) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 90163175014436) (lf 3326217) (lf 3326217))) (node (node (lf 33537050976269) (lf 6641602572536254922782) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819292335) (lf 1130493675550572552) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 1130537662861443182) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 1044943972181000230) (lf 3293509) (lf 3293509))) (node (node (lf 88859811120685952352403462) (lf 7896107275837910876200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1130511268139532302) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 666609713886167052) (lf 17114718439) (lf 17114718439)) (node (lf 774708756574732316) (lf 8781695123058330501190) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 548869) (lf 963859941058854942) (lf 548869) (lf 548869)) (node (lf 1044936279962452104) (lf 95669054717996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044945627757707400) (lf 101165002874900) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224480056519836713138) (lf 140746883989516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13490004101) (lf 900825489529700416) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 3221536795) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410180968632) (lf 1062930883168043028) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537312403) (lf 7379454319987958022172) (lf 10537312403) (lf 10537312403)) (node (lf 1548467) (lf 8265105225299742343240) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1044942876092203076) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 882806693040783396) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140077751713934) (lf 864777995108745246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 1130537656016338952) (lf 17248559289) (lf 17248559289)) (node (lf 13282196222757368004648) (lf 675614714117668872) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3318163) (lf 140750642249776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 1116999921246863400) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 963864884029276204) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886871749) (lf 85222217793558) (lf 130305886871749) (lf 130305886871749)) (node (lf 69827109511223) (lf 6051207674188580175886) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9887652997285959254020) (lf 109956397858883) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702859460757) (lf 105565330604086) (lf 134702859460757) (lf 134702859460757)) (node (lf 991319) (lf 138004682096678) (lf 991319) (lf 991319)) (node (lf 9445881521099733975230) (lf 738672807629848598) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47832446984211) (lf 98966515908636) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575925) (lf 9371909871923351961676) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1130533262130511942) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 1153030367264423972) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 10603839518) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 138001058463756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638012073) (lf 140746615472136) (lf 15638012073) (lf 15638012073)) (node (lf 3162479) (lf 891820490707484740) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074084997) (lf 1144008874291871788) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197523471) (lf 1130534358420930582) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204310421687) (lf 101164599607310) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 25840603750411) (lf 123156241842254) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015777091735) (lf 117659958689846) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 138004279394352) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 1107986673470193686) (lf 3293443) (lf 3293443))) (node (node (lf 188437) (lf 10469621788) (lf 188437) (lf 188437)) (node (lf 4362592287) (lf 139653010145376) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 17181139024) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 129749620228134) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 7527055300772736909352) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575462789314) (lf 1130538755796418572) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676941) (lf 891787498379329544) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 1153030369411907652) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 864790088998453300) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 11677581358) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 891802896575283236) (lf 16309215443) (lf 16309215443)) (node (lf 8121131113) (lf 9076861011850404134926) (lf 8121131113) (lf 8121131113))) (node (node (lf 1171597) (lf 16644595832) (lf 1171597) (lf 1171597)) (node (lf 106115288703145) (lf 12885540928) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832738461) (lf 16845832272) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 90165322498084) (lf 3293453) (lf 3293453))) (node (node (lf 10478164998020038606868) (lf 783713201815928862) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325167) (lf 137997836484616) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 1130538762775740532) (lf 7047274567) (lf 7047274567)) (node (lf 3227975) (lf 17180524582) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241189) (lf 9371846801737359360040) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416069) (lf 137998239399950) (lf 5436416069) (lf 5436416069)) (node (lf 140203773452463) (lf 1153003977374351372) (lf 140203773452463) (lf 140203773452463)) (node (lf 864780749122306076) (lf 1153056757825585222) (lf 864780749122306076) (lf 864780749122306076))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10603749406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 1130512368053829652) (lf 5302231115) (lf 5302231115)) (node (lf 1675403390463279156) (lf 1153029266142167052) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1006739467) (lf 963875884313002048) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950764670996) (lf 9371864822732938641460) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804653068487) (lf 16845832230) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 140749837598740) (lf 2056435) (lf 2056435))) (node (node (lf 12147990677) (lf 7084324429206577840156) (lf 12147990677) (lf 12147990677)) (node (lf 1564851) (lf 9150593976835685220424) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 1071964473856475204) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 1062950678135930916) (lf 3227941) (lf 3227941))) (node (node (lf 1843359) (lf 9371810767442782191646) (lf 1843359) (lf 1843359)) (node (lf 614467) (lf 140754333794312) (lf 614467) (lf 614467)) (node (lf 13282196222757233557544) (lf 8781325793804024987656) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3514795) (lf 140750776483888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 878297596391964716) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 9150548925446248644652) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 82471626866710) (lf 130305886822541) (lf 130305886822541)) (node (lf 113039213253971786519593014) (lf 828752500919402510) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 13758472331) (lf 1117002671837872200) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 8265042165009354391606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 138005219033126) (lf 778333) (lf 778333)) (node (lf 141304358969569) (lf 82466593619990) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 118209782145171) (lf 7896071240443822080028) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 139651667968076) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 1107994370387132486) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 1098968476817162276) (lf 3244337) (lf 3244337))) (node (node (lf 55528894275589) (lf 9371909846634584522782) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495621) (lf 1130512367516958732) (lf 13490495621) (lf 13490495621)) (node (lf 7449960491) (lf 1044909887320358920) (lf 7449960491) (lf 7449960491)) (node (lf 3342703) (lf 1071965575314260038) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221601413) (lf 900827139535339566) (lf 13221601413) (lf 13221601413)) (node (lf 34637770711055) (lf 105564793733166) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 140747891458070) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140204310192311) (lf 101164599869454) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9961593097067773902854) (lf 639043) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 855785096552530070) (lf 9372062982216054931510) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1728667) (lf 138004682096688) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 1153029266813255702) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 138005219033115) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 1071984265065775208) (lf 16443580645) (lf 16443580645)) (node (lf 3473729) (lf 107764488110118) (lf 3473729) (lf 3473729))) (node (node (lf 8412490009117514285188) (lf 95668786282536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 1130493675953225742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 1153030365385375752) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 140750642348100) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430824) (lf 9371909855430677545006) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14161584277) (lf 137999715794980) (lf 14161584277) (lf 14161584277)) (node (lf 136905775554745) (lf 828744804740546580) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (node (lf 864792845495992488) (lf 9150593972437638709312) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8523620447) (lf 130854233006190) (lf 8523620447) (lf 8523620447)) (node (lf 3326223) (lf 1107975676205776932) (lf 3326223) (lf 3326223))) (node (node (lf 14832345237) (lf 6715425577628246376478) (lf 14832345237) (lf 14832345237)) (node (lf 1441187619047702576) (lf 1130511267736879112) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798663) (lf 630578717843881992) (lf 7986798663) (lf 7986798663)) (node (lf 3391821) (lf 140753461166118) (lf 3391821) (lf 3391821))) (node (node (lf 26940786647049) (lf 1116985074618318888) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899512329) (lf 1071941932995690510) (lf 4899512329) (lf 4899512329)) (node (lf 17248936169) (lf 7231862344203410636812) (lf 17248936169) (lf 17248936169)) (node (lf 10469531676) (lf 1108015258624950352) (lf 10469531676) (lf 10469531676))))) (node (node (node (node (lf 1335429) (lf 783718705078321192) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 7379562415175108132908) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 1062934734143586324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712114405) (lf 1153030365653811212) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624270987) (lf 1116998268757762112) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 1144013269854961716) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 138001997414438) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884496544365527102) (lf 1153030366190682132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080563219) (lf 94568469331996) (lf 2080563219) (lf 2080563219)) (node (lf 1466539) (lf 9372062992111659581512) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 1107993270875504708) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 882795692287361060) (lf 3162407) (lf 3162407))) (node (node (lf 123158188507292) (lf 9371846796239801221150) (lf 123158188507292) (lf 123158188507292)) (node (lf 1663171) (lf 698140415009931276) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 7305649318299359805448) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178857) (lf 17180524592) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483134469) (lf 900814494413422636) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 139649520484396) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 1130511268676403222) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905775538359) (lf 8560027918612425900046) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11611119757) (lf 1144024267454660680) (lf 11611119757) (lf 11611119757)) (node (lf 1499191) (lf 918834384776822838) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 16845832240) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358772929) (lf 140747554996246) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118209782145159) (lf 8265042150715703230492) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559197) (lf 16643981390) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 127553751547984) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8781695104366632828964) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414894044026257412) (lf 139648580960286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1130531059214909452) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 101164197216264) (lf 16040943787) (lf 16040943787)) (node (lf 3309941) (lf 17181376592) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1105927) (lf 107214061289518) (lf 1105927) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 7896107279136445759534) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395977) (lf 137999715450916) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372063017957968232630) (lf 1153029266276384782) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11745222795) (lf 14362001475) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974287310998) (lf 9371846814931498893376) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1810525) (lf 138005219033136) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 140747555340310) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 6641584558137745408030) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 1130481580922486792) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 1130538761970434152) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 17181376550) (lf 3178821) (lf 3178821))) (node (node (lf 88858040197222780681601030) (lf 8265006128515753967656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 137998239137806) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538450182190) (lf 140746615816200) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3506559) (lf 1044943972181082182) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13355901063) (lf 900819991971561526) (lf 13355901063) (lf 13355901063)) (node (lf 7717953587) (lf 9372062977818008420398) (lf 7717953587) (lf 7717953587)) (node (lf 134155184259268) (lf 1130533259848810532) (lf 134155184259268) (lf 134155184259268)) (node (lf 141303956283625) (lf 738671705970737172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10134659219) (lf 7084261378811794538524) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120764072) (lf 139650862661696) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8523604047) (lf 135252279517302) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 891802890870849572) (lf 3391773) (lf 3391773))) (node (node (lf 10551960965571011592206) (lf 98966650126366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028272) (lf 137997836746760) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577798375) (lf 1152999579059339272) (lf 16577798375) (lf 16577798375)) (node (lf 3178833) (lf 12348686384) (lf 3178833) (lf 3178833))) (node (node (lf 101716168319113) (lf 117659019165736) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 698140415546802196) (lf 57729796874249) (lf 57729796874249)) (node (lf 17181819116) (lf 1153011673955860492) (lf 17181819116) (lf 17181819116)) (node (lf 774708756708950046) (lf 9076870070726705397868) (lf 774708756708950046) (lf 774708756708950046)))))) (node (node (node (node (node (lf 90117) (lf 864780749256523806) (lf 90117) (lf 90117)) (node (lf 127555698237604) (lf 7527055302971760164908) (lf 127555698237604) (lf 127555698237604)) (node (lf 128106595131529) (lf 85222083657748) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896691) (lf 76971183046668) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342520455) (lf 12215148598) (lf 11342520455) (lf 11342520455)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 134155184144532) (lf 1130538757407031332) (lf 134155184144532) (lf 134155184144532)) (node (lf 9445854497302812360888) (lf 101165002178580) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3556941843) (lf 86871887822876) (lf 3556941843) (lf 3556941843)) (node (lf 417835) (lf 1117002666804363336) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 1130512371275055172) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 1098968476816900132) (lf 3359007) (lf 3359007))) (node (node (lf 12819095703) (lf 100066161770526) (lf 12819095703) (lf 12819095703)) (node (lf 12953559225) (lf 1071941932593037320) (lf 12953559225) (lf 12953559225)) (node (lf 1108016365787996358) (lf 8781316786604770230280) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3391835) (lf 17181376560) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 92369916117032) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 109962706092076) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 140754333892628) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023543) (lf 9076861010750892507148) (lf 2023543) (lf 2023543))) (node (node (lf 42333143932939) (lf 918844288233209928) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025317) (lf 139650057355316) (lf 134702591025317) (lf 134702591025317)) (node (lf 794711) (lf 129752774836262) (lf 794711) (lf 794711)) (node (lf 140204310388927) (lf 738672805482364950) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5838921751) (lf 95667980976156) (lf 5838921751) (lf 5838921751)) (node (lf 2056347) (lf 1144026463994495052) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 1044943975603830854) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 8781541981979301953572) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 9371864810638310735902) (lf 1351843) (lf 1351843)) (node (lf 11953832472922519257092) (lf 85221546786828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899561) (lf 891787497707978760) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244397) (lf 140753461166128) (lf 3244397) (lf 3244397)))) (node (node (node (lf 78582687194285503361908741) (lf 1008913530458210348) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 26941189349415) (lf 819750794927980590) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 1130531059885998102) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905775440055) (lf 1153011674090078222) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 112711552966797) (lf 13691543628) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503480342) (lf 1116992771199713334) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810587) (lf 10402529328) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 891813891356016662) (lf 3162371) (lf 3162371))) (node (node (lf 963870386419851398) (lf 9371864809538799108124) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 9372062999808240975958) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 138004682096720) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 12348424230) (lf 3391803) (lf 3391803))) (node (node (lf 125905424130181) (lf 7895981175048344272936) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 1098963530625744908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726093) (lf 7305793433487435923464) (lf 15906726093) (lf 15906726093)) (node (lf 3309943) (lf 891820483728162884) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1543626759) (lf 1144009973803499566) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260750) (lf 7896125293534955274286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761491) (lf 882795697320525860) (lf 1761491) (lf 1761491)) (node (lf 66528440393833) (lf 1071934784022380558) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288719529) (lf 9371864829330008408128) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305037) (lf 108864000450630) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 101166075920420) (lf 3178765) (lf 3178765))) (node (node (lf 51129237020685) (lf 7527046288075924013086) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819292319) (lf 85221278269448) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 1108016360619688046) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 140750776483878) (lf 3342661) (lf 3342661))) (node (node (lf 1384489) (lf 8265042157312772997160) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 891797947900542990) (lf 7047028807) (lf 7047028807)) (node (lf 16040911023) (lf 828743704692031500) (lf 16040911023) (lf 16040911023)) (node (lf 783715955829489692) (lf 1153049061244076102) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 90119) (lf 1008895937332641822) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 6715425585324827770924) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 138001058529300) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007157) (lf 1062950676525318156) (lf 2007157) (lf 2007157))) (node (node (lf 13490266249) (lf 900825483422752832) (lf 13490266249) (lf 13490266249)) (node (lf 64324987297813) (lf 918833285265195060) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667543) (lf 10402267174) (lf 7986667543) (lf 7986667543)) (node (lf 2056315) (lf 140747420860436) (lf 2056315) (lf 2056315))) (node (node (lf 12147925139) (lf 7895963154052764991516) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 9150548940839411433544) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1130531062973005892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490079) (lf 891813892295540772) (lf 3490079) (lf 3490079))) (node (node (lf 1302685) (lf 7896071241543333707806) (lf 1302685) (lf 1302685)) (node (lf 1153027620231151800) (lf 1107970729612066824) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282128667113555558440) (lf 828744803935240200) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375457) (lf 108857020432432) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 11275624488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 1116987273641574444) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 137998775926806) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528440148023) (lf 1153003977508569102) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9887797112474035109892) (lf 963880277192015907) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322458773) (lf 9371810780636921724982) (lf 134702322458773) (lf 134702322458773)) (node (lf 794697) (lf 134150821412902) (lf 794697) (lf 794697)) (node (lf 9445881521099197104318) (lf 8560027923010472411158) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47832447049751) (lf 7527091322972686172188) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 123158993305676) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 1071965573368102982) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 1044925280483409956) (lf 3506479) (lf 3506479))) (node (node (lf 29140078370853) (lf 1144001175227056158) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758963909) (lf 882790748511567884) (lf 13758963909) (lf 13758963909)) (node (lf 136904835670185) (lf 101164196954120) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244399) (lf 107764488208452) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221568645) (lf 810743601377476654) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 9371765740242601426990) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 1107970730551590934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 135805995245751) (lf 78070694674446) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 43432789794827) (lf 136350381572174) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505339063) (lf 9150593966940080570422) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 129752774836272) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 140749837615126) (lf 3326211) (lf 3326211))) (node (node (lf 188425) (lf 9150548916650155622428) (lf 188425) (lf 188425)) (node (lf 8523358271) (lf 139654620758136) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 17181925456) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 134148203610150) (lf 3375425) (lf 3375425))) (node (node (lf 125906229436549) (lf 783718699374067752) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 140754333827084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676909) (lf 8560181037701221892104) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 1044942872669454404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 963869287243235380) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622121) (lf 1144009971320078382) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 891802894427799588) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264583272) (lf 1153052356020912142) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1171593) (lf 1144050655733727352) (lf 1171593) (lf 1171593)) (node (lf 136902151184565) (lf 9150548936441364922432) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 138004280049768) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1044925280483065892) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038606860) (lf 7895990176750040891422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325151) (lf 101165472743432) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 140753864188020) (lf 7047274535) (lf 7047274535)) (node (lf 3260743) (lf 1062977062656868390) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 7896125290236420390952) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 1044920335231418382) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712696983726) (lf 738667307253137420) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 900809546141335580) (lf 1071984262045827152) (lf 900809546141335580) (lf 900809546141335580))))) (node (node (node (node (lf 1106053) (lf 1144003926154002462) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 9371756731943835041836) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 85222083919892) (lf 15772262603) (lf 15772262603)) (node (lf 16712114419) (lf 891789697402585100) (lf 16712114419) (lf 16712114419))) (node (node (lf 2885787659) (lf 963875879145463872) (lf 2885787659) (lf 2885787659)) (node (lf 101716973740197) (lf 963869282075787316) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 107762541953062) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 7305793440084505690132) (lf 2056427) (lf 2056427))) (node (node (lf 12147925125) (lf 7527046286976412385308) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 123158724870216) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 1130534361507938372) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 1107986674409717796) (lf 3260709) (lf 3260709))) (node (node (lf 1581213) (lf 900806792127774750) (lf 1581213) (lf 1581213)) (node (lf 680003) (lf 698136016963354636) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 1153003977105915912) (lf 16712016103) (lf 16712016103)) (node (lf 3539297) (lf 127550328799280) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483101701) (lf 810742501865848876) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464516) (lf 137998776008726) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 113038991888536552793096246) (lf 7231862345302922264590) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 112711552835723) (lf 13423108168) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 9150485880549023481910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 17181138982) (lf 761931) (lf 761931)) (node (lf 141304358969537) (lf 101165136396310) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 100615985488007) (lf 105563585773596) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 1117010363385823310) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1130538759688732742) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 1107975676206120996) (lf 3309875) (lf 3309875))) (node (node (lf 88253503491431971867082756) (lf 123155906297886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369609413) (lf 85221547048972) (lf 15369609413) (lf 15369609413)) (node (lf 16040960235) (lf 140746615554056) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 1107994372333289542) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 918829992434565166) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 9371810776238875213870) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 140747555692566) (lf 44535523156041) (lf 44535523156041)) (node (lf 135805189939383) (lf 1071957875914293262) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961593105863866925062) (lf 1597518) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1107989974287311026) (lf 139650191573046) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 2056395) (lf 134150821412912) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 891795194960723990) (lf 3482023) (lf 3482023))) (node (node (lf 237595) (lf 136349911810076) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 698134917183275016) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1130534363923857512) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 127555697704998) (lf 3506497) (lf 3506497))) (node (node (lf 8412526037914533249156) (lf 7896017203845363302440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 85221680922638) (lf 1646665) (lf 1646665)) (node (lf 69826438324271) (lf 1044909887320621064) (lf 69826438324271) (lf 69826438324271)) (node (lf 3383707) (lf 1153049061109858372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381414440) (lf 9150593962542034059310) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16443482309) (lf 1044925283906158628) (lf 16443482309) (lf 16443482309)) (node (lf 141303956300009) (lf 675621313334919188) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1543675923) (lf 6198817663272125448220) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780468) (lf 123158187999296) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510338079) (lf 138004682702958) (lf 6510338079) (lf 6510338079)) (node (lf 3375385) (lf 140748494520356) (lf 3375385) (lf 3375385))) (node (node (lf 8117414155484147122316) (lf 7527082316872943042590) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702576) (lf 891797947497889800) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798631) (lf 828739306377019400) (lf 7986798631) (lf 7986798631)) (node (lf 3457357) (lf 140753863868454) (lf 3457357) (lf 3457357))) (node (node (lf 57727649128485) (lf 11274928168) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 1130534357884059662) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248919785) (lf 7305649320498383061004) (lf 17248919785) (lf 17248919785)) (node (lf 13087506460) (lf 140753326932048) (lf 13087506460) (lf 13087506460))))) (node (node (node (node (lf 1597573) (lf 878297596123529256) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 7896071249239915102252) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 1130533258775068692) (lf 1679437) (lf 1679437)) (node (lf 136905641205941) (lf 1044912086343876620) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447589) (lf 9150548929844295155764) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 10402529318) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457101795695841518534718) (lf 140747421122580) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3691175955) (lf 9371720694350722990108) (lf 3691175955) (lf 3691175955)) (node (lf 1466523) (lf 139651399532616) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 1130538759554515012) (lf 843811) (lf 843811)) (node (lf 3211559) (lf 8560172045895129923620) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 918821190637289502) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 738675560435449868) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 738665111048454152) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211625) (lf 1062977062656868400) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 6715425586424339398702) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 891797948437413910) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140204444672231) (lf 8707601871202370748430) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 13758603405) (lf 112161125417036) (lf 13758603405) (lf 13758603405)) (node (lf 65424633159703) (lf 7896125297933001785398) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 107762541953072) (lf 1827037) (lf 1827037)) (node (lf 17249018081) (lf 101165136478230) (lf 17249018081) (lf 17249018081))) (node (node (lf 819742003734659206) (lf 109961632350236) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 1144050653250650190) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 138004279394384) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 1153049058962374692) (lf 3359031) (lf 3359031))) (node (node (lf 99517413531813) (lf 6420241649148895789096) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 1062934733606715404) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 1044936277747367944) (lf 15772246187) (lf 15772246187)) (node (lf 3162487) (lf 1062977067757174888) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1006706695) (lf 963865988708352046) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 8265042160611307880494) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513254010252525640) (lf 90170355744804) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9150697582724241866934) (lf 891790796914212878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671480967) (lf 14362894422) (lf 10671480967) (lf 10671480967)) (node (lf 1107989974220161174) (lf 918839882334961728) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321741) (lf 17181138992) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 1153049058022850582) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 7379454321087469649950) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 698140414741495816) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 140754334580840) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 107757508788262) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952419553314) (lf 105564391079976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 40136939708425) (lf 101165472792590) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 9076861008551869251592) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539327) (lf 1062958370958999622) (lf 3539327) (lf 3539327)))) (node (node (node (lf 891795199122014343) (lf 900819985864613942) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 92487031301390908245950482) (lf 139649654702126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120960373522580) (lf 1071946881670430756) (lf 120960373522580) (lf 120960373522580)) (node (lf 141303956283577) (lf 828752501322055700) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013707411) (lf 7526983236581629083676) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 918844280381472840) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 138005219573878) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 90165322580004) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613777399830) (lf 7527091324072197799966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223011888) (lf 1044920334828765192) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638257863) (lf 666607514191822856) (lf 15638257863) (lf 15638257863)) (node (lf 3211601) (lf 127555697705008) (lf 3211601) (lf 3211601))) (node (node (lf 128105521160357) (lf 9150593959243499175976) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028745) (lf 738675560972320788) (lf 7047028745) (lf 7047028745)) (node (lf 17181819112) (lf 76969035481100) (lf 17181819112) (lf 17181819112)) (node (lf 783715955963707422) (lf 9076897092324469669996) (lf 783715955963707422) (lf 783715955963707422)))))) (node (node (node (node (node (lf 155653) (lf 900809546275553310) (lf 155653) (lf 155653)) (node (lf 127554691563656) (lf 783720898397323308) (lf 127554691563656) (lf 127554691563656)) (node (lf 127556839325892) (lf 137998641790996) (lf 127556839325892) (lf 127556839325892)) (node (lf 16443662547) (lf 1044912086343614476) (lf 16443662547) (lf 16443662547))) (node (node (lf 13490004103) (lf 12214362166) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 7527172400960118521908) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 140748495478820) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 101165002260500) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3557007381) (lf 6420223628153316507676) (lf 3557007381) (lf 3557007381)) (node (lf 94905178124558540946620442) (lf 13422411848) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 107762542051396) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 1107975676205858852) (lf 3408159) (lf 3408159))) (node (node (lf 14966579351) (lf 9371765731446508404766) (lf 14966579351) (lf 14966579351)) (node (lf 141300197728441) (lf 1130534357481406472) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 1153002877594271752) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 891820483057057840) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 963862690173468712) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 7896125292435443646508) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 738675561106538518) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827109511283) (lf 6051198666989325418510) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 42333143932933) (lf 109956397858851) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702591025301) (lf 7527136373262611120182) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120885321) (lf 138004547862566) (lf 8120885321) (lf 8120885321)) (node (lf 9445881521099734106334) (lf 828752501456273430) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30238650327059) (lf 9371729701549977747484) (lf 30238650327059) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 9150548943038434689100) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 1130531063107223622) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 9002902910864219226148) (lf 3260715) (lf 3260715))) (node (node (lf 1400995) (lf 963857187447881758) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 137998104920076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016073) (lf 74772159709192) (lf 16712016073) (lf 16712016073)) (node (lf 3309933) (lf 140753863868464) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9463472261) (lf 1116987276527599660) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 7896026214343152943150) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 1062934734277804054) (lf 52232238784527) (lf 52232238784527)) (node (lf 136905775308983) (lf 78070694592526) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7527046286980775231620) (lf 13690830915) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957911) (lf 12214452278) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 16844980272) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 101165136740374) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551422750854) (lf 963856087936253980) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 139652339056726) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 138005084799056) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 5369102374) (lf 3473723) (lf 3473723))) (node (node (lf 99517413499013) (lf 8264916056523206393896) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 1130537656284774412) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726061) (lf 882780299124572168) (lf 15906726061) (lf 15906726061)) (node (lf 3342711) (lf 8560181070686570725444) (lf 3342711) (lf 3342711)))) (node (node (node (lf 2617368583) (lf 819754099167117364) (lf 2617368583) (lf 2617368583)) (node (lf 130854635823246) (lf 112161863598126) (lf 130854635823246) (lf 130854635823246)) (node (lf 1990867) (lf 1130511269615927332) (lf 1990867) (lf 1990867)) (node (lf 8121147509) (lf 140747018469390) (lf 8121147509) (lf 8121147509))) (node (node (lf 783713206178758790) (lf 16644333688) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136902151184567) (lf 963875879145553984) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810637) (lf 138001998348358) (lf 1810637) (lf 1810637)) (node (lf 3195149) (lf 882795691481808932) (lf 3195149) (lf 3195149))) (node (node (lf 10478020865789331144716) (lf 7895981169550786134046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325175) (lf 137997836402696) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 1130538762373087342) (lf 7449944167) (lf 7449944167)) (node (lf 3162439) (lf 127550328799270) (lf 3162439) (lf 3162439))) (node (node (lf 26940786663461) (lf 9150485872852442087464) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528713) (lf 1130512367651176462) (lf 4899528713) (lf 4899528713)) (node (lf 17114718383) (lf 6051207673089068548108) (lf 17114718383) (lf 17114718383)) (node (lf 810737553593761820) (lf 9076861042636729712710) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 548871) (lf 1116982328389730334) (lf 548871) (lf 548871)) (node (lf 7181033515) (lf 7527082324569524437036) (lf 7181033515) (lf 7181033515)) (node (lf 127556839325832) (lf 882790749048438804) (lf 127556839325832) (lf 127556839325832)) (node (lf 1675405039932162148) (lf 140749837533196) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 900812293645844612) (lf 918839882200670272) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363464594523139899412) (lf 7896125296833490157620) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426780905495) (lf 16844718118) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 882806691967041556) (lf 1040507) (lf 1040507))) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 117661166649416) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 1062957274601717828) (lf 17248821471) (lf 17248821471)) (node (lf 3178789) (lf 101166076264484) (lf 3178789) (lf 3178789))) (node (node (lf 12953313437) (lf 9150449838557864919070) (lf 12953313437) (lf 12953313437)) (node (lf 565315) (lf 1130538755527983112) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 7305586267904576503816) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408225) (lf 1044943972181000240) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 1144006675268616232) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 11543363628) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 82466593529878) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826975260727) (lf 738668406764765198) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9887797121270128132100) (lf 963880282359513160) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 900819986267308086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 991329) (lf 138005084799014) (lf 991329) (lf 991329)) (node (lf 9408965512754617893054) (lf 9076536757075279380502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100615985488019) (lf 7896026204447548293148) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 136353133035596) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 1130534361642156102) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 1062939679261327396) (lf 3178801) (lf 3178801))) (node (node (lf 29140078338053) (lf 9150548917749667250206) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 1130511268005314572) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150634525732254580904) (lf 891787497708060680) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3285391) (lf 140750643200068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 864786796906020910) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 7896071250339426730030) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 1130538756467507222) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140204310323415) (lf 140747018207246) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 43433863667727) (lf 639011) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 138004547862576) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 172041) (lf 117658213859356) (lf 172041) (lf 172041)) (node (lf 4228309039) (lf 129752774959212) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 1062977065811017832) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 135247849455654) (lf 3408193) (lf 3408193))) (node (node (lf 6641602578041397330052) (lf 7895990182247599030312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 698140415144149006) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906480301) (lf 8707754990291166740488) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 1062957271447371844) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 1008905283517022260) (lf 4765048839) (lf 4765048839)) (node (lf 35737416605737) (lf 9150548926545760272430) (lf 35737416605737) (lf 35737416605737)) (node (lf 16309182611) (lf 1130512369127571492) (lf 16309182611) (lf 16309182611)) (node (lf 141303956300021) (lf 1153055654555844622) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1155209) (lf 17046986878) (lf 1155209) (lf 1155209)) (node (lf 136901614280873) (lf 117660629778496) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510338135) (lf 129754721378412) (lf 6510338135) (lf 6510338135)) (node (lf 3211535) (lf 1062939679260983332) (lf 3211535) (lf 3211535))) (node (node (lf 10537312397) (lf 95668115193886) (lf 10537312397) (lf 10537312397)) (node (lf 9371810785588483047582) (lf 138001058430984) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449927751) (lf 140753998405750) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 140753058463782) (lf 3293511) (lf 3293511))) (node (node (lf 57727649128487) (lf 9150503887250951602216) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 1130531059349127182) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960233) (lf 738667307924226060) (lf 16040960233) (lf 16040960233)) (node (lf 963859940924637212) (lf 1099005860212703312) (lf 963859940924637212) (lf 963859940924637212))))) (node (node (node (node (lf 1138821) (lf 774711505823563816) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 7896026213243641315372) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1044920335634071572) (lf 13758980235) (lf 13758980235)) (node (lf 136905641320629) (lf 8560181039900245147660) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9597722763) (lf 1008911880586788928) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 1116991671688085556) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 138001863180326) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 882786896194338836) (lf 2089087) (lf 2089087))) (node (node (lf 810733704834072708) (lf 7895981168451274506268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 9371954905720602493000) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 1098986071620747332) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 140749837729828) (lf 3309861) (lf 3309861))) (node (node (lf 1843357) (lf 9150485867354883948574) (lf 1843357) (lf 1843357)) (node (lf 1614019) (lf 698139315498287116) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 738665108900970504) (lf 15638257865) (lf 15638257865)) (node (lf 3195235) (lf 129749620490288) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630585349) (lf 819749701120606252) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 9371909854331165917228) (lf 130303739076749) (lf 130303739076749)) (node (lf 990904631520952460) (lf 101165472858134) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140204444672243) (lf 7305649321597894688782) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11610988677) (lf 13422362691) (lf 11610988677) (lf 11610988677)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007709) (lf 17181925414) (lf 1007709) (lf 1007709)) (node (lf 17249067233) (lf 891795194289373206) (lf 17249067233) (lf 17249067233))) (node (node (lf 118208171532423) (lf 7527172387765978988572) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 14362001486) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 140750777180230) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 140748494864420) (lf 3375413) (lf 3375413))) (node (node (lf 88255274378863047984037892) (lf 136350046027806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931077) (lf 137998105182220) (lf 13758931077) (lf 13758931077)) (node (lf 15906726091) (lf 882806691161735176) (lf 15906726091) (lf 15906726091)) (node (lf 3195253) (lf 140750777417798) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13221666949) (lf 918841538044854318) (lf 13221666949) (lf 13221666949)) (node (lf 91276186993368266130636814) (lf 7527172397661583638574) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750412365) (lf 140754333909014) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372063017957968363734) (lf 140749837549582) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9961593105864873598982) (lf 1117010366271782998) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9076653869361651925142) (lf 8265042170506912530496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 138005084799024) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 8560181045397803286550) (lf 3514795) (lf 3514795))) (node (node (lf 253979) (lf 9372062967922403770396) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 1130480481410842632) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 1099005862830047336) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 129754720993318) (lf 3522881) (lf 3522881))) (node (node (lf 8412526040113556504708) (lf 98967321215016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 137998239055886) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 1062924286098538504) (lf 69826438291503) (lf 69826438291503)) (node (lf 3408255) (lf 9076861041537218084932) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10134610055) (lf 1144013272338382900) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 1130531060825522212) (lf 14832672917) (lf 14832672917)) (node (lf 141303956299961) (lf 1153003977911222292) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3422724115) (lf 6346391615862070296604) (lf 3422724115) (lf 3422724115)) (node (lf 1116994424628740264) (lf 136352327729216) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8523604055) (lf 134152767889524) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 101166076002340) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 810734799580200990) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 1130512367248523272) (lf 175926223028284) (lf 175926223028284)) (node (lf 6912794663) (lf 7305541231908302716936) (lf 6912794663) (lf 6912794663)) (node (lf 3359055) (lf 107764488110128) (lf 3359055) (lf 3359055))) (node (node (lf 57727112224777) (lf 1144006672785195048) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047094345) (lf 1130538755930636302) (lf 7047094345) (lf 7047094345)) (node (lf 140753462198504) (lf 738667310071709708) (lf 140753462198504) (lf 140753462198504)) (node (lf 1144003926019784732) (lf 140753461166160) (lf 1144003926019784732) (lf 1144003926019784732))))) (node (node (node (node (lf 1138823) (lf 864783498371137576) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 105564659515436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 1071941933398343700) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712114357) (lf 1062926485121794060) (lf 16712114357) (lf 16712114357))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 16844980262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358953199) (lf 1153049057888632852) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2080563207) (lf 7379481341585722294300) (lf 2080563207) (lf 2080563207)) (node (lf 2056371) (lf 963882476215320652) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 140754334285892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 891802891542118436) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 7896125284738862252062) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 1153011673687425032) (lf 16712016101) (lf 16712016101)) (node (lf 3228009) (lf 1099005860212703280) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483200005) (lf 918841537910636588) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674252) (lf 810743595673223214) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 1130512368188047382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140204444672215) (lf 8781388847497343172622) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 13758734477) (lf 963882481382768716) (lf 13758734477) (lf 13758734477)) (node (lf 11437260579116744491030) (lf 112162400469046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810643) (lf 138001863180336) (lf 1810643) (lf 1810643)) (node (lf 17249018049) (lf 1044917583901753366) (lf 17249018049) (lf 17249018049))) (node (node (lf 963857191810515078) (lf 918820091125661724) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058205) (lf 17046683726) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 129752774836304) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 9076861023945032040484) (lf 3408183) (lf 3408183))) (node (node (lf 125905692598437) (lf 7379472340983537303592) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 1130533258238197772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234301610) (lf 1062950676256882696) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211639) (lf 140753059119208) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1543577607) (lf 1116988376039227438) (lf 1543577607) (lf 1543577607)) (node (lf 104465350082702) (lf 9150485876150976970798) (lf 104465350082702) (lf 104465350082702)) (node (lf 1513262256791076936) (lf 137999715532836) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372063017957162926262) (lf 8560181040999756775438) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11745222791) (lf 1117015863829921888) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719541) (lf 7896125303430559924288) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 17181925424) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 9076861016248450646038) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 7527028273677414498334) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 1130485978969063432) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 1130534364192292972) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 140750642249766) (lf 3227973) (lf 3227973))) (node (node (lf 88859811084653856798556166) (lf 7527172394363048755240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 138001058480142) (lf 5436416071) (lf 5436416071)) (node (lf 17114718443) (lf 6051171644292049518604) (lf 17114718443) (lf 17114718443)) (node (lf 109962102112323) (lf 1071965570347958342) (lf 109962102112323) (lf 109962102112323)))) (node (node (node (lf 1122313) (lf 963870386754863158) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 7527091336166825705524) (lf 12282405043) (lf 12282405043)) (node (lf 134155184259220) (lf 1130534359360454692) (lf 134155184259220) (lf 134155184259220)) (node (lf 136905641238713) (lf 7305649324896429572116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7748434236364146507923) (lf 711654508266242076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 112163608428616) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 17181376667) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 1044925280483147812) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399822) (lf 819741998834958366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575609) (lf 1130531058946473992) (lf 12953575609) (lf 12953575609)) (node (lf 16577847527) (lf 828743704423596040) (lf 16577847527) (lf 16577847527)) (node (lf 3244369) (lf 129754720993328) (lf 3244369) (lf 3244369))) (node (node (lf 128104447385737) (lf 123156577386536) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 1130493676355878932) (lf 128106595147973) (lf 128106595147973)) (node (lf 17181802728) (lf 140746883907596) (lf 17181802728) (lf 17181802728)) (node (lf 783713201077731358) (lf 1153056760375722092) (lf 783713201077731358) (lf 783713201077731358)))))) (node (node (node (node (node (lf 286725) (lf 918823944785068062) (lf 286725) (lf 286725)) (node (lf 127555698237576) (lf 7895990184446622285868) (lf 127555698237576) (lf 127555698237576)) (node (lf 110514207752328) (lf 101165472841748) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577880275) (lf 1107962482066325516) (lf 16577880275) (lf 16577880275))) (node (node (lf 11342520453) (lf 1144014371850010678) (lf 11342520453) (lf 11342520453)) (node (lf 16308920467) (lf 8265042163909842763828) (lf 16308920467) (lf 16308920467)) (node (lf 7986667591) (lf 140754334023716) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315186360) (lf 1044916484390125588) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99516339626131) (lf 6641584557038233780252) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 1144024264971239496) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 138001863278660) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 140748494602276) (lf 3440927) (lf 3440927))) (node (node (lf 12819095695) (lf 7527136360068471586846) (lf 12819095695) (lf 12819095695)) (node (lf 17248559293) (lf 1098963530357309448) (lf 17248559293) (lf 17248559293)) (node (lf 13282196222757368004680) (lf 675614713446580232) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3539291) (lf 107757508788272) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 1116985077504344104) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 112161729380396) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 1130493676490096662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69827109511255) (lf 828743704826249230) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 42334217805837) (lf 109962102161480) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996881045) (lf 7896071254737473241142) (lf 103915996881045) (lf 103915996881045)) (node (lf 712777) (lf 130852286480422) (lf 712777) (lf 712777)) (node (lf 9445881521099734106302) (lf 7305649325995941199894) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 47830836371475) (lf 7896017197248293535772) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 117661435084876) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1062958374113345606) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 9076689887159191650340) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 1116979577060179998) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 101165472776204) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016041) (lf 1044909887320277000) (lf 16712016041) (lf 16712016041)) (node (lf 3342701) (lf 140753998102576) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10000343173) (lf 11544059948) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 9150404811357684154414) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 1071941933532561430) (lf 61028331806735) (lf 61028331806735)) (node (lf 140204310421719) (lf 140747018125326) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1171471) (lf 1144026466477916236) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 9150548930943806783542) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 127553751547952) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 1044936278686892054) (lf 3219847) (lf 3219847))) (node (node (lf 1543675913) (lf 1116978477548552220) (lf 1543675913) (lf 1543675913)) (node (lf 4362592303) (lf 136354475212896) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 138005219033168) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 127550328537126) (lf 3506491) (lf 3506491))) (node (node (lf 125906229502117) (lf 7379481348182792060968) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 1107970729880502284) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307900154029) (lf 8560172030501967134728) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424633) (lf 8707755023276515573828) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4764852231) (lf 864790095440904244) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365801) (lf 963865983540903982) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728659) (lf 891802890870751259) (lf 1728659) (lf 1728659)) (node (lf 8121147497) (lf 1153049057485979662) (lf 8121147497) (lf 8121147497))) (node (node (lf 9597722761) (lf 16643981379) (lf 9597722761) (lf 9597722761)) (node (lf 136901614297257) (lf 1116998268757852224) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810589) (lf 12349300816) (lf 1810589) (lf 1810589)) (node (lf 3244301) (lf 891802890870767652) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 94568603549726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819226783) (lf 85221278351368) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 140754334629998) (lf 7986815079) (lf 7986815079)) (node (lf 3211591) (lf 130849266335782) (lf 3211591) (lf 3211591))) (node (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 85221681266702) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 828744804203675660) (lf 140203773485231) (lf 140203773485231)) (node (lf 819744752848519196) (lf 1153055658313941062) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 155659) (lf 10940039198) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 7896017206044386557996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127556839309448) (lf 1130511268542185492) (lf 127556839309448) (lf 127556839309448)) (node (lf 13724918087124272316468) (lf 882782498147827724) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1138699) (lf 105558351306816) (lf 1138699) (lf 1138699)) (node (lf 11363716799950764785684) (lf 112162266251316) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 118211661586583) (lf 12349300774) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 891813891221798932) (lf 2089211) (lf 2089211))) (node (node (lf 10537312389) (lf 9371702679952213475356) (lf 10537312389) (lf 10537312389)) (node (lf 2056381) (lf 9371909869724328706120) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 1130533261996294212) (lf 17248821469) (lf 17248821469)) (node (lf 3195173) (lf 1044936279626416164) (lf 3195173) (lf 3195173))) (node (node (lf 1581215) (lf 105563719991326) (lf 1581215) (lf 1581215)) (node (lf 581699) (lf 140747891343368) (lf 581699) (lf 581699)) (node (lf 13282196222757367775272) (lf 675614716265152520) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3490145) (lf 1062958370958917680) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 783720904101576748) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 1144008871808450604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 85222217875478) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826975031351) (lf 738668407435853838) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11610988683) (lf 1117002669690388552) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 7896107283534492270646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 991305) (lf 135250333057062) (lf 991305) (lf 991305)) (node (lf 17249067257) (lf 1153011674626949142) (lf 17249067257) (lf 17249067257))) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 9372062994310682837068) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 1130537660177088582) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 1071946878650286116) (lf 3211569) (lf 3211569))) (node (node (lf 55528894341157) (lf 117658348077086) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 891797947766325260) (lf 15369576645) (lf 15369576645)) (node (lf 7449976939) (lf 74772159791112) (lf 7449976939) (lf 7449976939)) (node (lf 3309935) (lf 108863999836230) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074117765) (lf 900815593925050414) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810447) (lf 9150449847353957941294) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 140747554906134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204310323383) (lf 891813890819145742) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9961448981879698046982) (lf 1335374) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802505322647) (lf 136351656640566) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056403) (lf 130852286480432) (lf 2056403) (lf 2056403)) (node (lf 3424517) (lf 882787995705966614) (lf 3424517) (lf 3424517))) (node (node (lf 153933104447496) (lf 9371909845535072895004) (lf 153933104447496) (lf 153933104447496)) (node (lf 4228309023) (lf 138004682096667) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 1130533264412213352) (lf 15906709733) (lf 15906709733)) (node (lf 3440961) (lf 17180262438) (lf 3440961) (lf 3440961))) (node (node (lf 8412526040113757855906) (lf 8264925063722461151272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 738675560569667598) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1067481769849749676) (lf 8781541966586139164680) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3416479) (lf 1071964470836330564) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 1116991674574110772) (lf 9597689991) (lf 9597689991)) (node (lf 1369121227842879528) (lf 117659421818926) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443400389) (lf 90170356006948) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554793) (lf 1153056754067488782) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9530605704) (lf 17046683715) (lf 9530605704) (lf 9530605704)) (node (lf 136902151184553) (lf 9371909865326282195008) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510338127) (lf 138004548485228) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 1071946878649942052) (lf 3244303) (lf 3244303))) (node (node (lf 12684861589) (lf 9371729702649489375262) (lf 12684861589) (lf 12684861589)) (node (lf 1581121) (lf 882790748243132424) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 140754334695542) (lf 7449927719) (lf 7449927719)) (node (lf 3342663) (lf 1108015258624950310) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 112161460944936) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028805) (lf 1062934733740933134) (lf 7047028805) (lf 7047028805)) (node (lf 17248936173) (lf 828752500785184780) (lf 17248936173) (lf 17248936173)) (node (lf 10940022812) (lf 140753058463824) (lf 10940022812) (lf 10940022812))))) (node (node (node (node (lf 1204357) (lf 878296496611885096) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 9150404810258172526636) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 1130531059751780372) (lf 15772246155) (lf 15772246155)) (node (lf 16443662517) (lf 8707754992490189996044) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476770955) (lf 1116998271643877440) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 12080234548) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 108862053597222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14093884496544902398014) (lf 1153029266679037972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 8264916049926136627228) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 136352864600136) (lf 2056383) (lf 2056383)) (node (lf 942181) (lf 1130537660042870852) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 7305793448880598712356) (lf 3326245) (lf 3326245))) (node (node (lf 1843393) (lf 109961766567966) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 1130484879725854732) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 828752500516749320) (lf 15638257833) (lf 15638257833)) (node (lf 3309923) (lf 130849266335792) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409392645) (lf 864785697394393132) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 123156845821996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 138001058545686) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905775538391) (lf 738668409583337486) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 13758472325) (lf 13423370312) (lf 13758472325) (lf 13758472325)) (node (lf 9002857885867424645268) (lf 9371846809433940754486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007711) (lf 12349300784) (lf 1007711) (lf 1007711)) (node (lf 17249067201) (lf 1107967979624382486) (lf 17249067201) (lf 17249067201))) (node (node (lf 118209782210711) (lf 900805692616146972) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 15033172046) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 140754334302278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 8707908128071660404772) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414891845003001860) (lf 9372062969021915398174) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 1044920335097200652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 891813890416492552) (lf 16040943819) (lf 16040943819)) (node (lf 3277173) (lf 130854232637520) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13221798021) (lf 95668451000366) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 900815588220796974) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412361) (lf 90170355662884) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372063017957968363702) (lf 882783597659455502) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671480971) (lf 14362632278) (lf 10671480971) (lf 10671480971)) (node (lf 1107986675685277846) (lf 109964048269376) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956932425629850) (lf 135250333057072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 1153030366324899862) (lf 3547567) (lf 3547567))) (node (node (lf 1286299) (lf 139648446742556) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 698136016694919176) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 1108013062084804712) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 135252279214118) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 7896071247040891846696) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528773) (lf 85221681004558) (lf 4899528773) (lf 4899528773)) (node (lf 69826438094895) (lf 1071931485487497224) (lf 69826438094895) (lf 69826438094895)) (node (lf 3441023) (lf 1153055658179723332) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13355835527) (lf 864791194952532022) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 136351119769646) (lf 3691421747) (lf 3691421747)) (node (lf 16443285653) (lf 1062939682415673380) (lf 16443285653) (lf 16443285653)) (node (lf 136905775456441) (lf 738671705299648532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570207763) (lf 6420178592157042720796) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120780456) (lf 9372062987713613070400) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6376054815) (lf 138005085356148) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 882795691481890852) (lf 3375389) (lf 3375389))) (node (node (lf 10551816850382935736334) (lf 7896017198347805163550) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702576) (lf 85221278613512) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040927463) (lf 639585916427550728) (lf 16040927463) (lf 16040927463)) (node (lf 3457359) (lf 108863999754288) (lf 3457359) (lf 3457359))) (node (node (lf 57727649128457) (lf 9150548923247225389096) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436416009) (lf 140754333843470) (lf 5436416009) (lf 5436416009)) (node (lf 15973843176) (lf 8560027917512914272268) (lf 15973843176) (lf 15973843176)) (node (lf 756694358199435294) (lf 9076861061328427384936) (lf 756694358199435294) (lf 756694358199435294))))) (node (node (node (node (lf 1204359) (lf 900812295390167080) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 7527172396562072010796) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1130534358286712852) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547829) (lf 140746884251660) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (node (lf 134702859493557) (lf 123157382692916) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553853078) (lf 127553751547942) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358953183) (lf 9076861015148939018260) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3691241495) (lf 783712102304301084) (lf 3691241495) (lf 3691241495)) (node (lf 1400987) (lf 1117004865827618892) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 108862053679174) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 8560181053094384680996) (lf 3260711) (lf 3260711))) (node (node (lf 352291) (lf 9150503881753393463326) (lf 352291) (lf 352291)) (node (lf 55530505150469) (lf 85221546704908) (lf 55530505150469) (lf 55530505150469)) (node (lf 15638241481) (lf 74770012225544) (lf 15638241481) (lf 15638241481)) (node (lf 3309929) (lf 140753058463792) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630683653) (lf 963864889196724268) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 98967723868206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523139599) (lf 85222218137622) (lf 44535523139599) (lf 44535523139599)) (node (lf 140204444672183) (lf 9002749776382260445198) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 95118293049477) (lf 1008918477656555596) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 9371864823832450269238) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810635) (lf 108862053597232) (lf 1810635) (lf 1810635)) (node (lf 17248821441) (lf 1107967979624464406) (lf 17248821441) (lf 17248821441))) (node (node (lf 963870386419851410) (lf 9150503880653881835548) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12684992669) (lf 123159664394326) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 138004547862608) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 9076870031144286797860) (lf 3424567) (lf 3424567))) (node (node (lf 99517145063557) (lf 7527046293573482151976) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217785703672605851654) (lf 1071941932861472780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1071957875511640072) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 1108015263054217324) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 11678277678) (lf 2617319431) (lf 2617319431)) (node (lf 130854635823274) (lf 109962840309806) (lf 130854635823274) (lf 130854635823274)) (node (lf 1513262256791060552) (lf 101166076878884) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9372058511608756486326) (lf 1153030365788028942) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745353871) (lf 15033720928) (lf 11745353871) (lf 11745353871)) (node (lf 101717107974313) (lf 9150503900445091135552) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241755165) (lf 107764488822852) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 1153055655092715542) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 92369580261406) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 738675560167014408) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 108857020432422) (lf 3260741) (lf 3260741))) (node (node (lf 88859811120682653817520134) (lf 900812289685913640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 882790748645785614) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 1152999579327774732) (lf 16040943791) (lf 16040943791)) (node (lf 734173611149213724) (lf 140750776565830) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 4899282953) (lf 1008906383028650038) (lf 4899282953) (lf 4899282953)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 134154513055892) (lf 1098968479434702884) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956185273) (lf 738671708118220820) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 7895918118056491204636) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 9371864833728054919240) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 17181925560) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 1062939679261065252) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572064459407374) (lf 7896026205547059920926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 1062934733338279944) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047)) (node (lf 3195219) (lf 130854232637488) (lf 3195219) (lf 3195219))) (node (node (lf 128105521160329) (lf 139649252048936) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 85222083575828) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986913395) (lf 101164465389580) (lf 7986913395) (lf 7986913395)) (lf 810737553727979550))))))
set_option maxRecDepth 524288 in
private def p30589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44b4238511d8c6a14da2a1c0610ae111c68988f2d0a8a3c641ca84710af6449a238cf1d0a8615e42388ee88a87018479685431e6243e437087490ede15c47998603223943e6040814b029a00b487c8f0d1d5239fc0b682a521ad447637086df0e921e243b78721223a3ba2458d13511611e563e687950a391f0e3c487c2a27315ec1fe91378aa616b23d7c76d0bb61e243d751359dd207ac77d512da25a3c32899c18f05ed44c62f98f3491633cac4588ee900be44c436d87cd0eb61c5c1fe8f19225f0e3489751318af60e5c6388c6f0102052c0a6802d006a43e47548e7f1e320ff42a983b7079e118c23a842b0926135a897c035074d44b633f8f34a2571be4382512984320c92893c3fd0799449601a9102916322c47955121833a15d40ef48b191623ba478e8471222e3bec78682cd2241448e79785f11e6944862ba819d00c20e3c0a684a91cfe0f04826876d03021e2471b8721223f09140ee511d871e06742ba81df07820ae4242865a91633c3488b8f1d1dd211c433b82cd11620bdc0a6818f209a39fa88dc24101c922c677d82cd0cee15d4030807d0b5222bc458814d1cfe03e48268175030238dc07790eb009a023c01544719e3a15d40ce80611e6615c43b687650f121f2c39086d903be020415c82bb029a00d47548e7f1e3203e48268141030a11c424b511981e2050288bc14b1d5115c61c78571090e0f0288ac5ff0c65444e09183c0a22340f43b3510f8e921dba886c7890e41442e2be865f221314c42f55107a1321e62004c4491e5d001e77480791e3a15d403a8e37000600040038009048a43ac0ee81750e461d243b783c1090a121c09f82cd1e65441612381dca2070e342a483a6a20338dc24fc181027d05be0b790d6893b1274262849ea1ff118c24d50fd8c06157429b50fb857643b287cc033005e37d287bc571091a0f0287ac7890dbd43ce038808c85b3160403983ce85af0b5c18882d8a1e3154433e85aca1df018c0488010a1db067486f50eb833a09140ee90e9819e439e38e90e58f7e1bba871c017002604ea870c0130279437e2b5806903bd437630186710cb50f261cb83c8a1b701dc1e642b7837e044c159c2b706120aca0a1ca8306520cac508413f8286007c09f47bb8c7e11ca318c5670a7a17fc2c387990f961eec31850d98346013c0e650d781f20452393c7b30e4d43562b4858ca1a715840ea50d1859a080a867c47109ad43362f585f685970b2c1638324a1970d841684b1d81f204f24cdcb1d0242266a864c7490f410a6614c8114836b066c01c822d0369431e2d985cea18b03e404a802a8cbb1a3c36046598cb214ac32e50c3857e1f5c39fc7c90e7d43062be869d0cad42fe23286088f6b1ed43b350bd8f361ed63e687b4a1770694109802aa153018485450b9804214da85bc575077f0e3c1df4713871e01b41e046118a9606e430887130f6f1eb43db50b584fa0c92859c7550db142761f0909c8e1f020438787cd0db542c63ce87318f7e1cc2857c58b03ba42b63aa8798a14b1f2c396509da13a429404050aba1321de2854c38f077e429e0408765214b1f2c36c50a387f20f7c5ba50a18422097284fc5370d22181c26b509d871e067438c876503be18ac1e0509b868e0dca3e3c32d06e91b4636887c6874b0e341d250998f961d9284bc4c309aa10d284ac19b036918163488604a1270e3429f83eb0749424637387108c0b181426b508f8a7e0fbc2c6508d8a0e0dac355508b89ca0eac21a50898d1e140c32886a8a10f05541a7811f02f542160aa8353019a05f2841c5a50bf94206285837720ff1e3c3c88752801f0d7c3554005801e001421080aaa0fb068c024855f054607e40e946c780221b1c362507780f241da83dc68f0c6a1aa42628608a0f3142c34c87d10f151bd63e486f4a0ef0e5c24a858107a141d61b486aca0e715942c750718a8206d2239c3650d4d11be237847309ad415631985170b190036006800120a941be1428324a0db139421c506b8c3a1a12834c27d05a5419e012813ca0cb03e40a046ad8d1e1ab2831c3950346015c015506188c6135a82fc3fd0e2d1ea63e587a897e32fcc5f884d6a0bb41643cd505b8ac2015c1db47618f121d8282cc7cd0e1d415e14482f28e2f15ec82546cd8d9a1c5a04ec15d0139415629f858d206a0e9a829c3970795412e1cb83cc8e07412c38150518ba2098a226c44d209f1b4c384504d81f204ea825c7d30f15412608781090055411e1088262a08b139423d5043872e0f42820c4e3086940fe3ae86e78f7e1b9a3bac7d30ee91e8e3df87a2a07b1f343ad47778df21e32369c6d30eed40ee3b087890e2940e619b902ca06f1ce43e486fa8d4f1a3c35350358eb61f343cd50338422097a818c57d0cad40be0d281a7064940b6108823ca0571c643e58758a053105426b50278e9a1be63e786f8a04b06ec811c33b046d1cde3e78736a0430e5c2bf901f80f20f3280ec27d2031406e196893aa033084419d8324a02f09dc15f50158e1a1d563e587188daf1b5c3aa47298f661ca2809c0f900554046231847ca01f1d2c806c7d30e05402e3ec870b8f221c2a3e8c7d30fa1402618482d2a00f0cec11c46ff86ee1b563e887d30e950dee36a86fe86f30dec17d8378a00b054c26e832d02d1400e0aa84f3069205ea800c41308653ffe2de831f09ad) (ReplayFast.packedGroup 6 0x1c2c08f330cce18cc28b858885b30e5c1e8848509160b64799510180e6412a860c03f074d42be0f690ae9e6b01cc73fc57f209517660038f1d07c639fc88086611e3a001c78686670cd23ccc7988f35059a180c2ec8ee89cff3aa486081491cfd444e88883bea1833bec78e800707c63aa40038ee922263c7400381ed0ad20e3c8be87490e46448409183c10eda1e243cf90c0859f0b3c0c1813aa203001c78e83e31dd215a477d81ed22021f2c3cc858ea2033ba40038efb03da44c47548f1d07c606742b4838f220144c60038f1d07c63ba40a487651cfe444e29e853f1e6211dc78c50d58ab244c23b2c19d0ad20e3c86a87990f961c643b2911303bd40761b0901c8e8f1e443a350c1800e15a486051838e921c8a8c0c69d0cb143060f6858a9b3707b477d45d9800e43047978efb033a15a41c781ed048e42bc0ee85150e461d243b787b1078217642428d9aa2ff03ac1e850f98afa43e28bec0070ad21e842c550af833a091c857517ba15a162a880c7190eca077c0ee83c1057209142429100a2f30e2417b51778a0641d28bad0ad0b190e9e1c6853f074d45b68138370a19f0e3c8b6447588ea433a1e8c3d11df545ce1c683a6a2cf06740ef50f98d3a19526cdc6950cb10f466cd800703ee0fec1e8848521f23c748b38ee90ad6052c7548079092a3ccc3339173029a39fc82a82b9209a05d40c08e3721d6000c04050558ad606740ef87230e921e843e29054a2e7001c2b581f70dc21d243d0858ea2e3001c33086691e623cd430190c10cae3cbc34a85650bb214542c550f9800e0fec0fb838f0ad201841e0876d0eca1e243e5879f0db245a487c8f30a2d705b408a51698a7a19a486a43d1800e366c1fd81f722e23c348b3814b1d5201e4774856b07a21c8c3a487a1029a39fc83282cd1e66199c847858d1e3214f423b8f3087a3001c2b5839703ee45a48b583d0a2e3001c6cd85851e3a10347868205000e07dc1fd89e1090e3ccc2448ea9059a04fc25484a313ca278c0c2867522df1384288516d89120f028b5c57f1dd23cbc882c19d220945a600380771dd2459471b516780be3ba28b2c56b223d432629f85650b15407e01880809e5b1e7c36fc7890dbe0202795c6e12192162a1e1d0c90dc1001e79583c30af60e5c00383d3203e3cb46cd515f8af61eae1cb87aaa03f3cac1e1857b072e001c1e9814b203e3aa2891c39700f212541e7507989ca11f2796c07307991eae1e983cc8de313c483c43c39e563c748af8059078619848b38d9b00e201bc7548ee91c6e06742ba8f0d0cee19f47998f3109120aec2ff86330f821eb438f81e1048a3bea1e1d15f00b23c741c78f2b22ce366c038806f1d523ba471b819d0aea0f0c2bb85791e5e3ccc1298449091a0aec8b243c39df6459c6cd8f0d1e56001c78e81ff07a616b42a78f2d22be01bc71b8ee900e23aa402c9123048a15d40ce838f089245a43d587b10f7e1d243b4871d0de20f0c0f0812b01a945a622485af0bb5459e78e83e5000d44ce8998df4a2cb078488683c2a2c7062c86b516182ea04f28afcf1d000e0f4c7958f0d07ca0f5c6cd8f1903fe4576025808c8dd71f2c375515b8f7e1eaa8acc22b0a8a109489f5157a14a09ba8aac0e5048209ba8a5c02501c9445e0ce914aa21f011c04647c3830204f23a0c7d30e820c12004c3d30119001e004800700e6366c03c91168b47168c29b4007801201647958f1d1e1a001c0388ea91dd2443c2ba86610cee19f47998f31091215c42ff82bb0f85443e774806f1c6e3bec122805900e23aa42ba819d03fe0e3c24483c10ece1db43e687890eb61c840f082b905760bd47998579226e3c640a48e7f054a3cc4881803b01da37d2003c0091e3a3ba42ba8d9b1e1a443c0038efaa25b17fc3328632800f01d471b805903d6447c38c87cb0db2001c040511f833a07ac88f510fa22e366a877c0810aea0e3c37086df0e921e243b787210782048c89048b18c061952362c56d08920efa238c3970d8900262388d9b1e560024377c3970af61b1620083cc8907191416b40099e5644b4004447f88fe12f424140f3866e08da004cf1d08e2366c7958f0d03fe03cc7548ee90012100c78c80ed1bea00ec887400981e63aa477481ff011a012c78c802d03fe15d4036819d21de03ac15c8efb1c6e09140f0872311621d2429c876f0b5a42dc2bb800881e70e3c03580f308063c6424480ed1bea00ec0758efb1c6e024477485750d8a09141e081190dde1da2079c1ff011a00b402380451cfe37d407980eb1df638dc3628ee8a21f15d4036819d071e03ac77d8e37012209148aa82f7031e04ec09f80f1090a00441e0910f0d9545562ba819d05720b340f08f330e46443c2b846ef8f7e1bbc067513384563cb2877d13321c51b162ba806d033a0e3c048824521de1b2c36486c50e921e243e6876f0e421bb41e081e10256033a8a9c3bf22a3034c8728768a29f13342638496a29b0c6412e514b83ba09c4852d0a50e3144de2019136a2930b340a05131872a014489847c38eda1f0c3195147854a0be28a2c2cd05ed450e17c82f706c6450614e8295064944fe2d785c0a27b121432c513b8a5a14bc01550f7871e0aec87b9121221b44343b65135872e153c02883fd226310c41db5127885e10ac26b48b1871e1c6c3e6875b074d11c679588b1226a)) (q (ReplayFast.packedGroup 6 0x1efc00340058452005c0388b11027a050415c88a502ea011c022804b005a001c0028e391c6a37747198e2d1e3a1d643aa87c503da38ba002c443087e111478f8c6718d637cc78b8e7d1dce02441c68f1d033a01943ac875d00221bac37380f701ea0014067816302c2092c1288746914b001c114804b008a24e401688a51c72377471984211e3a24de3ae88a98e86116a452cee900e208a400b813d02ea2c44003804b008a24e4023802d114a22a44ef818b126e3ffc03390551bd63b9473b8eeb01223c7408080110eb141560338c710ed2439406880d5012209146f64fff9e3e3b9c0f68ef8927301c449c4f0d8e3a0782774c0870451366e6f584211dc92c460389052961340d48984a87a15a44c249cd0531e1a3c7c1f58f168f9f0fd41f48f1a845301c40039053045202340f181ff1dea3b8c7188f0b0aea019412284431dd108a6038808d00e2414c0038fff01da078c08b8d9b0452110c7168e390796080c0f190b70f9e064409f82b9059a3904333848720a91f3e10181e31612121c2548e41162243441769065027e2a1c3e7818b020a24e285bc569095a163c3cc909909460f02114cf1f1c6a3b9c77c8df30ad61114032824520e2024488b871d0c220d24398817b04de4034114874b06e942be898853f007e42763cd903d22e5423678f8e351dce3be42b590710eaa1e642c591310a763c5c86a8f209fff01c482987ad000d3ba60ee871d21ca034c04880ed1bdd366e0f18d9b1dd23b848468f330f9e0ae48324ee99ffe12b484e8ee91c7142761e58efb1dd23baa846c3cb071e38bc7708ded033a1c8c7998091006e1dbc15c91190d95422620d845a9fff422471a8e2d1ffe1c8a844c45d0ef21d5484c90891e3e1c8c7755089a0e23b9c1e590858ad20efa838c065048a15ac0ee505b8cc61622804c569077e3ffe855845c9c770fd471c4a199bba38bc2f6823b1c7608ac50c4f338e463cc688687c49e5f40241c54d9b9c6a37cc0488ee71df209140328d9b01a603e487281410e3a0ae40ec4f1d8842424a78cc6890c061a1a786c3df07aa3c6a77dc575048a1f063e087229dd315a42c787990f3a42643a183bf08b6019c20d8ddd0842108c7198e3d1c753aa620d842108463c5c7908e3d8ab20eda71bc0370d8d37d61b082d29b373be471a8ee71cfa37cc0ce824500ca00dc04880d30dda439438e81d903ba0ae428c814101e21b1a3e9d0bd0c1d1f3e1e58e791c4a39dc3e6cc710aea09143e047cb8886110471e47c981a6439c0ee47c18ede460c0ee47bf87d20f7478b47b3857204fa3d6c3f507ba3c7a1e7c57b079d1e5e2b9909c8c230194875419b833618423c8c36504c91e3e2b590ae8c63198c31847898d263ffa3c3c3e322d11e1602d91648f07017c88f4781872a43f23bfc06d21ed0a6607d82988efb066c838416982a605a20bbc15502ed05f60aa817c8373066c0dc41b3833606ca0dbc19b036d05ae0a9816a82cb054c0b2416782a6059a1d0c38d07410e8e1c683a287530e341d4417f82aa05fa0bdc15502f505e60aa817883c306740f041d9833a07621e0c38f078107760ce81dc83b706740ed469b8d1a1a6a34bc68d0d2d0ef61c783bc8d331a3434c475787de4302380c7570e011c963c887248e931e443c746cb8e921b2a370c7490dc11b263c486c88edb1e243b646e98f121ba23b9c7b30ee5010e3e480428e731f2439c46cf8f9e1b3a361c7cf0d851dc63e787708e671f4c399473b8fa61cea3a2c7ad0f811d0e3df877c88c31f3423046e58f9a1b92008c7cb002114763cb851c89731e1c25c47338f0212e2392c78509711b3e3c184b888c31dfc23043058e8a0c12361c743060909ee399827a841f1c9410740438d9e010a008c6c300211b2636480108d971b2c0084c718aea01b422183be98df15fc1e446c580ce1b123e2c06d2241150e1f285428f630e5c86d47a18346434a3adc691217d06d62a381b48e4701b485b46ab89f64212007c68f001d03f60ad80fc8c131a44304421d834a0872352c68f0d491aa634786a888331a3c3554399873210620b9c15702e507560d181d483a7068c0e941cf8346073a0e8c1a303a116f634985bc879f0e5c1e741cd834607320c4c15903110ede1ca83b68e33160489145d986ca4222247c68f21190f361ca905a8797019c0368e2c85b30c6418982d2800f001c78e85d900ce1e8211fc463092d001e3d8800682df0aa40b740079dd2001c6cd800707a20b641ff8f1907a63ba42b5819d211e1e6c3cc87cd0f961d6c38c823f000200ec0ee8df51df609140738e3685b33ba41cb83d105b201c400383cb079a123c249851f0afe3cbc6cd87230f4345fc71b472387a2001c2b5819d072e31bc638806504a6077439187190e921f2c3d0872d211e3c6402583b709ca135c77d842b085244cc13747b185b2001c33386691e1a3ccc79884950b020b3486e423f874e001a0efc56b033a45d40ef423b84760c2c11f451787fe412a16ccea907a2001c774819d0ad601a42ec80731df607b43d890df0e461d243d087c522e20b6428b5171800e07b42ec856b07a20f4c1ff8f19226314fc2c547b1800e0f4403485d900e63bec0f6856b033a0ae415d8f330b0245fc71b824503ba1c8c3a487a10f62412c2c083d1000e0f4c1ff9171211e3c623a3c4b9060a1d1c3c24517a096) (ReplayFast.packedGroup 6 0x24401d81190d8d37c600283d30b0e001c638876f23061da4872857500ce110c1dc8df1048a03540f087b3023e3aaa6f8c00507a6161c0038efd077222ac75584051be219a4781847721bd37c61e98c7100ce15d42218f0707a642643cc8f1d1dfe1da487280ed1bda024406982530bde3c02455cc710ece06740338443071e01c407690551bda05d40488b1d027a39e40788e368f671ecc06a4587800a0f4c00385871dce100403983ff11563bac0768ee51b3637ac22d87cf087d31ae81e83a08f5b02b481f83a48b0f001c0028ea91be2161c63587ad0be23ca26f8c007000a3aa42c387ad08063c5c77c83d3114a03b46f948a5848a019485b47ad9df2091403283d31e3e3ffc4528f3f20e2445c330875506de1e642c5853d1e4a3c2c33382f905ee38ec15282cd1cfa0524755458787a610041ff80ed00e601942c387ad0ad638a40f68f3920e21efc3aa80910f3244c46f847ad848a01943d68f1b1bee42de0488421216d161e77e8ef71bda15ac21f84210eba1d0c2c38f3908b5161e77e843f207a1e6c29f8586a1ef14240cc47b382ea1ecc0f04f3f9ffe3cfa714c1ed1c513cfe77c8e291e3d3ce603984470f5a410c33385810afe3cfa793c36506493c7629d85869e1b01c458e4f058afe410a1c6c2a508f103461c68091084203443ac83a281a31bac00880d101e24582754c08b00093a9e270847a8f9b01943e64e3f8cea460271dc0651e4e1f347824a87950e41c2714d0710eaa39da712c31921952c2e301866d21f1049e71f81271c8522ae22390430afe3bba3d6c447208615fc79c476ba07a0e9a2b9c10b01f910fe01d8f1c824f180c87c40058f5a00140038e251622049c7148e2d1c6a10fc3e585771e1a03b46ee85731c6243c471f857500d212241e087690ed61d0c3a288ab21ee2c2a455c6610cee390415d9114887f049c7128b111c6a1eb400380ed1bba10fc2b9c41b0842286471941279c4a1eb400280070ae6110c03381271d4203b46f5809111560344872876909120ef2455c09100ce110c1c78119024222ac1de87670ed21b1c3a1803b1dca422450c41278ae6001c22180050f5a38947548c710ece1dbc8c18e3b01da41547538b010aea0674033838f091a049c09581e1048a03246f68f050d8e436c01d85531ded3a9e00380050f5a15cc2218e3b01da4154638876f230615d4033811f03c2091477a4e3b98e21da4872806708863a8c12280d3012237960768de48ae7001c00287ad1c4a3aa45888ea71dce3be4031819d048a38ec635857701da37cc0488f0b21e23c942b98f17071a00ec88187590dd60044875c119019d38ee7128b111dce3be412280051d4e018c00387ad01da37cc0488e3b216f034c375877908b53aa60f181ff1d52110c77180671df63bd2754c1ff16223c2a712cea91c5a001471487ad1c7238bc0f6800718ce38d42b5806901da37742448149078242dc71290991c6611dc3cc87871c7d423609183c09d531eb4002800718ce3aa475580ed211a110c78f8ee71df237cc7ff856b012227840908610a11b3aac03189df1ffe3c3c8468eeb1bd63b842b48091077e1da4872874301a2034c22d812104ce106c6cd84231442012c77685cb076d42361c78063033a229463890550ece1dac3b7811f023204843a2918303c209140648efd1bda1b1c85b80371dee39e423b8f030cd22c2c7838675222a3c12754cc670f5a001400381e321d6110c78f8ee7211a3be46f9856b20e21c743aa87430f3244c42c78f1700963aa487bc4ad08bd43ae755806303c6021c07690eb09120ef43b490990e861e6487b8eeb1bd615a485b8ee521a7116c2c5841b21a543de799811f20a943ae78f8ee71df237cc2b590e781221efa755cea708863aaa86fc1491cf1256e4f0812112b5430612281dc9e1b07fc7184e3b8836108478b8a19809622a62a983b6914b15ac2ba8f1e8f7f09143e447ad800e1eb471d8b1107ba38d23d6c0070f7e00144548c670f5a22940ff80ed2182286404883dd0ae7154c86d80631dce09142b98f271e1a0aec0f0871d0e3e43943a280d3029231ac73e857708ee16b479286612229436e2bc86770b5915ce2b185730b5a19dc79348a9800e22a43df804b00e60f3c101808ca1a714e41db50d1a20e1642755ceab1d4142367ff908c9d5701947538eab1d4607b477d50c187ba3be285fca670256290a787cf0f1dc607b477a50bd8a260e9285bc03b0ad23c7488883c0a15b1394791c47b099a10d2786c48909163c9a3e7c7430eb91efe3df8073079e1f3a774c3b70aba11f273bc7990b231644289858e98d7111c2218f2298cf01cc8294b1180e60f3a50cc3dd1be524e6283818891530f7478548a587ba3a9a3a3c415013908a66348c6d09ad058e18c82da81ef459c07ac6c90e41001600380710452005c016804b008a001407a813d028205d415c8ee901ee063c0b18ddd1c6638bc21083cb1c5a10fc2ba87cb0aee1d1c71890f11c7e15241d287590eaa07841358a188e8f459c38d8445a07a0e8a21fce2d0e4622a43b44163888641540b1425188420e920b1c067088637ac7728d9b0122034437690e5207a1da40b0c3a50a260efa07bc229002e01c409e8175028200141e780451df238d46f9809105723b9c7858065048a0b340678f2721ca15cc78640f580e200141e782290096))) (q (q (ReplayFast.packedGroup 6 0x17c8448fa081a700246ed90d31dde00246ed80d31c4600bc71d80809e7300bc2b28f2b9e560202777cf391fee00247778dda81a73ce47fb80091bb6034c777c3f91fe11ea620d83a48a2b38ec00480811bb5034e87e8e3b0012376c0748e6900b602040748e691ff23ce47fb85651c761b6487a87a90f3e3e842c585152162034a0a3c0091bb6051c777510584a622aa87ec02d0012376c0198f3d00623a7c0a58edd1f7e439e0b680f921cb0a8408a50df88ee1e1c7fd4f398012376c79c8fe51c823fe479c8fe51f4238ec7b787c11fe13ce60048ddb1e72434e02f8f6ea19f152c5844f399e723fc403b80091bb63bc4867803520be3f52867cfa11ff238ec0048ddb01021b643aa90891edd42de2a98e42a11315bc8824f399f423fe40048ddb1cd242243aa8f391edd42c62238ff0a1133efc80480091bb6016c71d86d9010241560048ddb07ee3fc281fc0091bb60fb47f850098012376c016803300623cf474f8fff83f6155479fc2a103a53ce62b787829e6701e438b4f2588363c762a683a484a315341284ea98ada00bc7544f1b882616f278bc27d05a93c068b98ef78ec61b840404ef180120fdc6ed4eef83023b72776cea11d3d3bae2b7805f04a63b9e0408ee5a1660772755c56d1d5311048544ea1801205346ed4e7d8012376c0a38fbf05423a7a721c3fd076d39061f08ff09c7700246ed8f6f03d63e826f5c3df0b15229622188a49bbb01948734b098072089484a4a218abe074a3bcc27d06c20b5201fc26f21621642004cf6f007e1de41ff8deb1fee00246ee8b088ef300fc0398a210ef23cf471cc049011938de19d902c9bd71bbc01f4009807e01cc51087791e7a01240044a218ef23cf40fc8fbe807f3f9471b8ff707c603b401f81e31ede37ac7d087cd1fe100fe51087791e7a0124711803f03a60cec71c403f9fca38dc7fb83e30ad200fc3bc8f3d009215842af8fd51ff600ec8818759213216e48798edc9c7328848168fe51c6e3fdc1f1803f1f423dbc6f581ed048a271a71bcfe51c6e0f747f84e379bd63fc43bc8f3d03fa01242aa81d3144200fc7f281a301da110c033833b1f42388c11e80910632085428d8ff90aee16b40b08fd5072a14dc30e875a944300fc7f287791e7a012407580ed1cd23fc4711806707ba110c5108ff703fa38d62aa81d0944315a41df81610ed23f543a19089079900fe7f88fe51442022c3bc8f3d009210142aa8f6f03a63efc5108fd507a61de479e907d05423fec74f8549007e45cc3ac909918e237ae0758e6894430f4c7d084031fee3fc42b480eb1cd2019c22183bf0eda1e7c51081ed1edd28863bc8f3d0f0e3fec83e8fbe8f5b41643cd858a8ef303ac7f88fa114423b7471b8e690f5a1de471d80711f420ffc25584ad1ede38a471a47798ef201947b7477980e238e43bc8443088e37ac7f247799c7201c47d087791fee1c5c71dcfe507ba1f347b747799f420fd422e87790eaa41c47b74a2181da288271cc3d307fe100c7f28ff71c5b110c8044a219cd21eb40d48fa11c4608ec1128e391c5a3fc4510807300963e847df84771ff602340ff8ff71ede0fd43348e289443045c7f2849d09120f745104e399f42388c11281a90476045c3d683ff0806022c7f2849d1fee12240f989c28f5b3f54020854d1f4203ac0768e691fe2388c1f48225084202443d64e3783ca3dba71ac7171fed37761e98fa107fe10047ea8ff71fe207b46ee4e3389120f741e04e2f8ac2074a716c1491d3d37de189823c9be315840e846ef80e61bba6f5ce7f1ff1379603987169bbb15ac07386c51c452c267ea8b091cd22a1c7d04d9b808245ca543c56b150d2c260f68fa0915715ac0f781dc887b082c1a686c30e7a0afa21bc437097e10f23e0c57500da091c22087c08f9700fc1d1477b8b9a17da3afc56907be0efc3b490990e861e6486946c5961210fa2dcc06b219d163e2ff91030c661d143af458786b20e2a0b0c03b0842116c3bd8779207a42640b0451b80ce1b141249150870b09f4156429f850a1d6a093c2190a6d035681a859081a709242ed40d1853e0e1417c40978b72025c10e400581a238b400380051d52035471a83cb1c5e0f4c0938e39080638cc06987cb0be2390a069c7230ed21d0c22d842101a5049e1e981ed0a361f2c09381ed0aea163c3cc8e430aea1d5484c916703ba15c415c82411c821a74885451b8e463ccc84c82b90f32390c2c88e310cc245e2093c6610cce19a40938e4081ab38bc1e9840107fe38e4719856b03da44c43cd903d087e034e0768ddc81a3001c06a8ee10b0e019c2218ea9000a0f4c0688ea109120ef43b4874301a6100c076851a8f67187423c451b9b36116a069c00507a6161c003844300ce03547548ee101a23a8424483bd0ed21d0c22e84ad1dc23bac069809101da37aa068c3d300e203b46f5809101a2100c77580d30cc23b8c3338ef11de60e248a240d19bd6019c2218ee51b3600ec06883a30a36444a069c067088615a41df8769213243943cc80d31e3a09247768eef0bde3bca06ac58700ce00141e9800718e21dbc8c18575115609140f084430ed2439406a811f0b0e019c00283d3000e31c43b791830aea22ac12284430ed2439406980910f663792455c587000e00141e988ab1d4637c42018ef701da31c43b3819d00ce110c1c790551bda) (ReplayFast.packedGroup 6 0x37ac69e51c7884234f28e2c06101011eb60f987ad0ef920c60ad815d106220bc01551c3844e2e6a0e7c2a3039d4706053816a838716a410281a30056070c29b51bf8b86172429b51bd8ab2155c23c51bb8a0a191409b849aa3731cfc3a751b78d2616dc26b51b589ba3a7a8d9c1132363187423f51af825e04d401546cf89e21a340a984dd0d9d46b6231847aa3570aac8cf51a9842e098a213c4db084d469e20784070af6410a3bbc7770a1546962ca83c50809468e26684c70935468627884f3132116d62da8398a33f157c0ea42658c7a140c354426184ca0c4c130519d8d6a46662f29198a3370b6412f519986d2106212bc0cd0bae095a8cbc46b01f9465625e849aa31b13f41ab862f2319464e1ab84fd0d314646281800e85230cbc0d58290a31f0a94310518d825605fe34d900b02fd414606390508e571cac12b518b8ab6073a8c4c63f0d511cae385872a884f104421351878ba21a628c2c5010d594606324864f22ff172c2e28536a02713d4809517d86961a5a8bcc0b5015e00aa8bac4c7087145a6311811705ad459627e8e40a1bf133421c50dd8e7e1c1a82bc5e506d2097a7a3c1e71e8d415606e825ca027189c34b5009846e156c0e94ff78afa43727f8c4630931113e208844e9fcb173405e823c9f7f413c2274fa186ae1a5c7b7d00b02f93cf62c083c89d6b175c34c4e9f820a05a2734c62f0d2d39061a886290d2d38ee2c091009c47157c0e74ddb8732135a6c3c0551c792c4602981cc8f57045c31182d48a2b15540e7405d80ba1454036806b1b0d145602e8da300d2363202ec05d00be018475a42738a9a2c220d9c555028f01240e840d388022c42004cfa11d3e034c71d80091bb6415428a8f3d01021b743988273044a388a069c0d31cd21eac73e8fe51c82051c7df8f6f0aea3e8482a8e9f1e7a145471d80091bb60dbc2d380810db61b6482c87550f8a077415c826920ae06ca74fc1471d3e39027eac07520251eae1e985151c7600246ed87ab01023cf60a390091f7d3b7607c90628f57051c3d583fd1fca1b643aa8f3d21323fc41e985151c7639a47b785750f8a38cc76e4f3d8a2a38ec1208f6f1de315d40ee4edd87823fdc76e47ab9f4200246ed8e3b0a2a0f4c7ea80350f563cf42a690d31c473bc471150d38e1e2c223d5c1470f5639027fdc2411fef0ae4776c48522d13a7e79e87ab83f63efa28ac00921a6376a0a3c0091bb6434c77680091bb6051c7f285151d3e388c0178ff701a615fc73480770f5638ec0408ea1a1ea1e7c2c84e9f9d423cf40298e6900ee0e5c0d180091bb6025401580f922c914563308fbf1d423cf40298ff7028e3f94069857f1cd201dc3d58e3b0012376c1508f6f1f4215ac7fd87990f3a1e7c3aa873121ea459c15c82f306de145401a8e9e9ff73fdc7b7856b028e3f947fb80d30afe39a403b87ab1c7644c42c58fd50a7a11dc7fd4e9f9faa1e8410f8272828f00246ed9175006a00c47ea8e9f21be3fdc2b480091bb60f9c8ba80351faa00c474f917907821e643aa8146a1bf437c7fb51799fee1db43cf90df9c76437a8bac0091bb63fdc1f385690a2a1b643aa9099028e0f028b8c6610b2145a60c0914b80ea452c0a247c380ea1f0a0a3c48522d245c476e8e3b1cd23dbc3e282b9027e41940a351719c76048c3e28f6ea2d338ec73480751ede3b7409187c4a22b150401986db0db241643aa877d036e22ac197820b0609051e0a38e9ea1cf00cc38791169d4300240d482051c810c162b5805f11560c148b34e419c823e82182c277069a095c39483049c8341540048ddb01a639a47b7805f1c76390479e803301021b6c82c8ea11cfa3bc47118b09222e15347fb83fd1fa940fe2b58fff8a82162a750cea11fc910f6197827708793bc60748e689d43034c88a8e411e7a3dbc0048ddb00be38ec8864e7d80ee39fa720c0d30012376c73e8ea107a639fc7208fe49d433a8474f91191ff600246ed8f6f1de23fdc29e856b00a638ec334858d0f3640f48928fd50ac2074c1508fbe9ffb06040a24ef180a63ffc7df46df8dbe1c8273ec0091bb639a47b7805f1c76004c03b80751fca3b747788ff707ce3efc73e81d30a721d9433082f907123ff27fcc035074d3bc673480751dba004c2aa8e7d03a539a60048ddb1ede3bb473481e71ff2014c79e4e69a07e00246ed8e6900b63bc47ea803501021b643aa8f6f21ce40fc0048ddb1cd2016c7788fd5006a020436d903d0a2645ca873d0c11f4140fe778903f1fa93bc677680551de23fe67768f6f0012376c0f381ef1e7a3efc7ff8ff69de33fc477891691ff2388c77680550012376c734805b0102052c0198edd1f7e439c79e51699ede00246ed8e690db21d548b48ff70f0a3e828b4c6d921323dbc73480091bb63fc47788c711fca0ff48b44ff99dda3dbc73480091bb645c47fb81ef0ad611dc7fd853d07f619a47fc83c30b1945c673480091bb600bc7b791711fca15d41f28ff1088638ec854517187fa00246ed91698e2e01e48b2c14b1db9458601883f122e544ce82b81b6a2474444391512180a63ffa88fc54d1b354466029855f0556074a249c4932085445e2a08b08a22b3fdc2f88ffca2271cc4137510d8ad20f9c01990fd8a823caa858c5410aca1eb45844ff9805e3bbe02d808081a7034c36c87551ff238ec0048ddb1ede)) (q (ReplayFast.packedGroup 6 0x328a8eec2730e2a1d848ee4c19839e070c7958d0d005a2eec8f18c7700a630628f1c1f104e61c5487a91e51a9a478c693806107b602028f2c1f104e61c5487a83f30102017c65151e383e2478613987150ec2457c8eec2511a793cae025805516fe30660a68c18839f070c60981ce8b83012c023847a839f070c2e081cf23ba3caa8efc09101594776115830d063e08f426a84c308722ddc21180ef23ba477c1ce91c7081d477e1d88b6ea3bb287c73e83dd16e5471e2f88b8e9e572d4c609c04b008e176e26184d108f5073e2e081cf0bb62ebc2bf81c302b6130c0ae8c1320c6014c8d690429827073c03e81c3005a470c5cd854703e2304c79545db839e070c8e385db07c22eca2edc02d00c2020436d903d20b2176c5cd85471e55176e016815b02ba418c2ed51c783d62e7a795d1c3212a2e6a4dfc0610a7607dc1f385691e55073e0e7822b00fa070c4df8423238e34e402b81f7000e445c609c7110e6209bc120911b01dd26fe4df84d5098610e40e7807d0b82070c016830d063e08f40778c131a72347c0fb8e7d07a6326c02f856b1dcd304e115807d23b2287c609840ea3b30f4c1fc8e7d1a45304e1d88a1e937f13542618439039e08ac03e81c3061a0c7c11e83b9137e304c1f08a1f07621022609c061077201f40ad815d1a7207dc88683e7000e287c8318408937f018421191c71a72015c0fb910d000d073e2e081c3039e07c42a38b090e221b9c115802d137e02b400590d307a601f40778e7d0be235241f08d3494070f941fb8d1e937f471c02a8423029a304a0e7c5c10456070c186831f047a13540ad84c302ba073c4df906300a606fc0fd843b140647628edc157020a244a8ecc157122628348adc105180d444e26184d10901280e2128cde839f17040e789bf8be232120e7c1c3061a0c7c11e84d502b6130c268815d20c6014c2aa843b137e073c24049bf8456323c66f81eb23b1258e03e80ee8b830c7c18a825f0b811e963d2876107491e9e88987108bb72eac2a291c7074917060e1830d063e08f42ed91c312c61e9c2e08b5f239e429462b45c18f4e176c8e789bf061a0c7c11e81c30bb6258c2d791c30a8e06d438887a30b82108c3988a0302ba05640728be6937f1e9c186831f047a070c2ed8963238600b45cd8b530a8e07c484a870d0eaa2e7c02f90888f4f0c3418f823d0386176c4b191c30f4e2e6c4df81e5173d26fe2a3804b0b5e00b48ad90948f4f130c26a81c3009610ec186831f047a176c4b185af23861e9c4df8547036a456e38887a3238e1702501c24904dd26fe0258c63084a021c4df47a780961e9c63184251406091c62b47a7809607943d3842519251e9e0f28547008e16bc0168157122617043d386cd037204145ff4963a38613542618bbf18f6456c4b18b83009610ec6888425137e07946534963977e00b40f881b50e221b9c4b151d9884a26fa4b1cbbf09aa130c4b1515b977e00b426a84c303c606d438886e712c710e46a0842309aa132c26184d102ba05645018963015a03240728bf08bb7070c186831f047a13540ad815709860574831804900a610ec2ed8d11177e2e0c60e84250456244c8ad81bf020a28328adc9bf03d6329a2edc4c309aa05740ad90630876070c024830d063e08f42d7915b23b22d4c5cf81eb0bb547660ae8159045647642128a0301ca47528ecc22b16de324c12381eb1375456e024815d02b6418c01681e322b608ac8ec8b6f19264296123856f00be09bc85281dca3b310942a291590f4a475e3b083a8a2b7078c2d7804916a62e7c2edc15d02b2091c2b7805f03ba1c748ad85db01ca2e4c2238bb2a387475c8e18bbaa3af08941158c76a3ab47541248245194d475626a84cb098613445e991c5848e2fc288dc15d02b203920e1c30d063e08f426a84c30386332c5d1911b0872316c116883b0846330a88dcba319960c3418f823d09aa056c261815d0346418c88d802b087632ec0f18397084a151401d8cbf23aa228c1d2808b0ec62d9c37091c4a3ab0f641ed8cc703fa2d9a8e9cc93048a2f7a88dc15b02ba474a0e1d11b061a0c7c11e84d502b6130c0ae81c3044e08ac5cd81a320c600ac21d8bab072e14945d781d1238e2ecc1ea88a3011616a42044ee782ba056407282411dcd474e0e881a30a4a00aa0e1c30d063e08f488d81c30986135421d91c7107520f61a483749077056c0ae883b107a00aa8e3d1c70846107c5d551c79766109468241c3861a0c7c11e815b02ba0e54831802b238e474440a808b102a14cc297853502b605740e151d1a39a100c8e7d1cf03ca07c45b151cf98ae07ac5af51cda39a07cc0f68c56a39b31cc0f28c9ea38f05740ad83950056149c26a84c3239d446e186831f047a13540ad84c302ba2eec651911b0056068c2938c77044a079440a91c71a1a47348e7c439076d4736299852f0a6a056c0ae808b0385472e82583ff07fa08128e3c30d063e08f40d18c771776089426a84c3073a10ec8e3883aa393022c102511b861a0c7c11e8ca3177605740ac8395072e3434693803b0aea01b48e48c77044a15340f2909522361c328e4cca3072e349c0368575072a343401d852502ba05640e881e3239235340fe8b7f07b6020436c911b8eaa43040ee911b17dd47260f18ca3072e349c1ca8d0d00760f6429f91c90ec245ca8e4c5750f3e) (ReplayFast.packedGroup 6 0x2f8c12288548f7f073c0ad815d0f7e347c1cb87cb0346012401547cb99362ecc0e78069063e0c3418a8237000e08940f280eb04ba2f9c12289bb010e20c23dfcc9b039e01a40ad84c309a205743e587bf03da079469c800719ce418c890907d09011efe5d980690f7e06d240bc15b02ba205440b802a8f7f15d4036815d02b203945f380910f7e11246a085ef1a911f2e18f8315088b03ac12e40ad8dca02b20e7c31f062a05740ac81cf183203ba0e7c069036a073c3e585ed088930562f68d2a950b07ec671493580c2017c64b48a38bda31ea222c15b02ba2edc5bd8d391a4600bc1f080611ac6228c1128c7320c6342422286db010207ac64f48a3976e2dec69c8d231ac60f8426a815b02ae130c0ae905f18e6068c8318435081224d450f88a30056014c0e28c15020a2a1282fcd6300c20f8401781f10102434c36d85130dca477c5f58ee7193d358e03083e1005e056c0ae8159084234248318c7303e2089404090d30dba144c39890a9088645545f5425187da09446b14c8187e20fdc6824a558be62e3a3e5cc8122be06d464085ed20be1f2c5b18b53190201a418f815b061a0c540ae825f1706091c52a906307fa08dc5af8225140129565bb8b5309aa130c21a8b6f084227242d48a54a0bf1f2c640806902b6130c268815d239e2dac831912108f51f2e64080690f9607ac8e78c8f2242429a3e5c069190206d43e58b9f00be417c8598bab01021b643aa90890bda2efa859d05f0f962e7c02f80691902056c0ae906307fa300c6b68bbf213b02048599088a0bf1f2c1fb8bb28f9732048af8069190206d482f85ed005e0e5c0ad815d213a068c0158053221a017c04086db0db240f43aa90891a82344460e84210f95443684e815d02b60e5c0d1802b00a6429e0a68bfea13b00bc84e8c9b1926315c1398251a076094284ec02f00be020436d86d920b21d548448c7b04e63442848cc9b1926315c2108225143d417e82f8c818772073c034815b02ba2edc5bd8d39193e00bc0f5805f212235446408d0920c631cc07791d921a6144c7734c8180be07ac017842107da020436d86d9207a1d541d285130f0607746408beaa123017c0f5802f02b6057412390890e3a1c8439890f504de020411283ed18e6418c6844bab805e00d45d54ff9a12202b2750c2e1056135b6019802f1735358e0f882729a33014c8d54d158eaa1e0c5f54cf180c2429c2a14cd399a60fcc1fc8d0499a72ddc1f58b6e839f073c1fd83f516ed3206120911a980739f40774bf99a021f7463145318a62173a3f5cb9b175e1f76030910c8f1f01b43c7476583e6445a0e7c069036a056c0ae81cf0eca2d4c5b7906316be07cc8588b830bde2e3a3b2c06903ee1d943ee8bab0b2200bc0fb879f21ea020402f8c928fbb01a40fb815b02ae057483187dd1736150401985910f3641640db8289029605345cc8b9500aa435a3eec7dd02ba056c83181f71d4200bc040805f18ad1f760fb911720b21f723b2c06903ee06d40ad815d0cc219a4333876520c62fe43f58bc318fe439c02f8caa97f307dc5e38c8121ce017c65747eb88ee180c0ae815b20c61564186831b0c420ab40ad8159029605345fc82cd02751d9626184d119be34543f58d18839f01a40da839d039e19843348667180607dc3b24c03898613445b58b8717161fae2ab8603231e11ea3b2cff9207a1e6c8988069036a073c7fc903d0f3643243338661073a161426184d10ad215ac23c91bd08f6325c3b28d6319e2180c8c747658bde103c6b687190ec9073e0e781f701aa3fe23eec79b0b211d960a58c50839f2d4c0e781ed16c5073e0e7856b16c5073e01d853f213a1632034c069196d03de0f48c5a80d3073c663815b02b201a409e813b05720b346458cd701ee47948f191c30cce077c8ee805f0f362d9c81e91d681ef13442658497072e335c333815b02ba479c01581a318b615040f481df00be01945b380eb17ad01a661791db01ee01a464540f7a3c202860ad8157098613441c6811480d330bc03481cf198e15ac8ed91e717460c7c0ad830d02ba0e54831802b046e316c01c854103d202840a5814916ce300c1ff8477197e334c3348764814301a40ce815702b21f743f58839100a028408c811f01ed479e1fa8cc2a3cb0fec1f78b67009632ea8f1c1e903de316c0248b66a3b730bc8ed804723c3052460151dba3b630ba8eec5670cce16328edc14b16cd475e025804719761d5c60151c38a7e150465d805718b544ee0e282369e57056c0ae913a9833097c0724a0d8a52173a489c081088a1b6a0e7c1b5038717cc66d41b58386073c0da8cbb00962d9c02a8912836b073c5d18ccb038606d41168c5b0092014c5b38913829a300a0dcc55f090106d626184d5073a10ec0e78ba3199610940e1830d063e08f40da8053196e06e460182a323b628320dcc39d222506d626184d5073a10ec0e78ba3199610942a281c3005a0c3418f823d18b606e45b384250a8a0ea43b186cd036a079c64541b998b6055c489802d008e300c08281b923ae1c520e7c1c3061a0c7c11e84d50986073c5dd8f2b0876343460c8b7f0092470c8ee80891a4e34f421083d5143d47760e781c318322dfc0248c771e5634345dd802d23c647748f08d4d07d634f28f0c1cf038630645bf804918ee3cac6868bbb23c600b48f051e383ca)))) (q (q (q (ReplayFast.packedGroup 6 0x16c5028f0094c30c7c186815702ba011411c80c4940b1f2463b81e7194523ce2a680410e1f1c3c84a47c982522eec0ad815d0346013c65187c911e6418c0158d0d072e349c0368575199628140738b7f006a07ac7734a0582522eec0ae804f02b623cc66581a300560e5c6938ca3063e0c545f7825d176523ce4798c45140a332a479c8f31a4e1f246518117036a2fbc4ae8cca940b23cc69387c9194601d40388bef16fe07ac3e6495d863e0c540638443048a01ec12e808514ad23ce03c8c4500e6052c5bf47c98f920fdc5bf47c98f920f4c0948bbb009e01cc69383df07aa353468681fd1c6a02f450c47c982522eec02781a302b60574831802b072e34341ea8d26836b04a40748bba825332cc6518a6116fe04a40f58cca82531f245308b7f140a2fbc04f8d491a9a06d4017805f01021b6484c87550db6067426a84c3013e10e40ab815900ee01d46938c4519da0e3c2ba87c5078207ec095812912ba23cc05186c69a9329845bf802f00be020436c90990eaa1b6c81e87c9140a2fbc0ad815d0ad610fc8b38d0d20c601dc03a8d27211a31123e4ca6116fe00bc5028b4d02a231dc3e48d4d07f207d42a08ca300be3ce404090e722291f266518c771a9234346598a6116fe079c3e44cb394c22dfc04f8cb28f9329845bf805f0aa600bc5028bef09aa130c04f843901021b643aa90991ac61f241db4d6382b20ff469385750f8a38cc1e081dd057231142428241229535265308b7f005e09446654bf183ce0202530ca0517de027c5f84a05813e35245bf8a050886349c03981b4940b328c06384d50986027c21c831f061a055c18a823d19960974122891f14c2029c5024d49818e350604f896299671354261843907c20fe41f68d271a9a34342a98e430f93004c0da451984a615bc22387c8824b0674375875503ba07640678519024a004260cc1e707f215ac87e4bff89fa05f25f8c06f03692e6e03b911a972714ec0f7858a971f330c6a0908919352e2e0a58c46970717cc5c14b879986110465f4b8399b607ac6594b6b8d562d4e8078374939322ec3a8c447088634aa393c7270ea122ee26a84cb098613445f38bf108822f8a42cc2a108f9215e1ef8e2c90a7214c64581f7193d214e0f581ef198d20ee27e91652016421a3f5c7eb176d20c612289ba902f0f84754442380d2004c5b38423061a0c7c418823d00b22dfc5a9822b238e2d8c5b3831f062a2e0c12f8247102e078c362483194aa108a3e5c5ed17051b1612391572111108e03487cb16ae01dc5b98b630aea01d45ad8b5316ce01640108b7b03da20c41238b8316ee0f7c3bf86c517162dbc2be84230b661e045c3853d1bd61e643aa90990f8a0f045b582b9090a38fc5c7442380d21f2c5ab807716e62dec5bb83df16ce2d4c26a831f061a130c11e8b7f087208ac211840d143d20c65ab8b6316ce2dec0f6807716e615d403a80590042077438d871d0eaa40f439887990fc62dfc06e883110762ddc0f685751bd61f0421f853d17062dbc5c385b30afa1e0241dcb7307be2dda418cb5b16c62dcc2658315063613445c582db09421234411c2bb1489205e71a91cf13751f8e115826e8f97031c07747bf82b6055c0188d6d21ca2e52229c14917fd0f2e020854d04e640ec1d2422987d2287a0e7c7a70ec901a641883cb061a0c7c6a482370f7e073c03481b5104608a48ea85ed239a114c01c82250f961d9438887150dce1d843f1843f23a51f8e2ac804b102e022c1db841b23be2f8c0258f2b0a2d1f2e5f58245193d114e62b8245179d08a60348823062a0c7c12e83cb061a352411b81cf02ae08a4297882f0fc608940538c6910a6145c84b42298f7e01a44118315063e09741e5830d1a9208dc0e784d502b6130c0ae8855086a20ec3e583d3005608a48e68453044a318c1f58c7288a7021c4dd422989aa132c26184d108a61c5c114485582b605741ca804b005520ee3df806910460c5418f825d07960c346a48237039e13540ad84cb098613440ae84350f9600ac41d91cd10aa1004114c229192d21568e684d50996130c2688717212208a60f282289077022404389c690470c5418f825d079635243df81cf00d22ebc5cf8b9317360794122839702b605742298f2b0056412c045881888a71354261804b086a022404389cb138e114c4e443cb9a921efc0e78069063e056c18a815d10aa20c412e83cb173e2e4c5cd81e5088609144e58857010e00aa1e5c315063e20c412e84d510aa0c346a482370f7e073c03481b509860f74411843510b2108441d83cb044a022450f43cb98ae0f2c5e785750886024412291529077056c0ae802b1076358c45d4823862a0c7c12e83dd02b60574025802b183247542f691cd1046022c41c8d63114d208e40a88231ac708942218bce9833213c04591d1103121666318bdf19260894221824514092156418831f1a9206d426a84c3072a10d43df8069062a097460c885523aa17b48e68859193e324c2b483df0d8935263df81cf00d206d426a831f02b60c54261815d0346418c024843500561f2c418825d183221548ea85ed10b2327c5e98c9307be110c033816090b315d41228bdf07aa2fac0f686c490ab215442c842108862f7a60ccb9f17262ece221824510b120c607581ce8f970e5c0e78069175e340421080eb072e325c18f831504ba) (ReplayFast.packedGroup 6 0x1efc1d383d321aa334c1d387bf02520f4c86a8d0907da34e21d3c7bf01ee0e9c66383d11a1200d464f87851a461dac2ba805f01021fac68a86d88ed70e9c64f805f0f7e331c1e88d09006a01f407b81290ed6020463986db0ab6088411a81d5207a081c15191031aa91e161d38c9f00be1efc66383d11a1200d407b812902ae05743c2801300ee1dac5f5808118e61b6c36c8235207a1d5406290c1083642f23c2c397074e1efc0ad815d0f0a31cc3d4c1a3009e00aa3c2c7bf074e327c66380f700be0f44684803501021b6c81e854d22e51dae1e88d090a9a00d407b815702ba020447986db043e40f43d480c487a303dc094815702ba014421890d5018a087c11a8c73193e00cc03e805f01021b6c36c90590eaa4254289878303ba2fac1208b9b08190e9e3df807d0252055c0ae876b074e00b401a8033123a0f421d3c76b074e03dc3e4805900ee330c3c28c9a8f931dac64d805f198603dc2b58ee70f0b2f9c36f87848ed71efc484804d0ed603dc3e4808100be429a3e4c7bf1212013c02880190ed60e9c07b90f50f3e258c3e4805f18311f2687a879f0db640f41cb80f70252324c3e485b30afe440c8988cab0ace155c65786030a6d258e6318c5712bb14fc49ac56b0b1524263b583a7072e1efc07b812902b60574484841b086224d44b180810db61b6481e875512ba424c6318c9303461e14015807710a5258e0ad815d00b2017c01581a318ad24d63df876b121203dc49a81290862106c07b86db21ea40f43cf9093207e324a484c3a70ed61efc07b815702ba031410f89090efa1c5487a89358102017c02d80e917a52426094815d02ae031411a80f718b6315c02f856b01021b6487a87550f3e1e14455913112691dae1d387bf00fa03dc094815702ba00b401a8033006224243b58431018a087c11a8bfb18ae11dc63f86691c5200fc49ac85304822e6a3b5cc63181a156c110823503aa0a8410343a78f7e01f407b8129074e00b401a803300621dac2188bf9181a156c11a81d50542337a3b5c15702ba031411a896318c50f46062823507a10e9e1d3876b01ee04a468f806101021b6c81e89350836281448e493581ee018404086db20b204a40ab815d018a087c11a877d000d0e9e3b580f7074e1b6c040806100b603a45f143a7a07a27741d3893493bb01f40948963881a435249ac0f702522fe468081a90ad242a4074844310a51dae027805101ee1dac36d893501011dae07b876b17f1257620d84311986424c65d490982ae0574484491d88623412429c15702ba2f7c4298bce921300b401a80331976316c429c431046a03123f5c05f002600b477347bf81ee214c3df891d0fd62e7c64b8ca71d52326a3f5c0f712c61efc429891d0fd624245d5802f00622e8c5d78bbf172a1e3c29e8477178524262b5806900b203dc04086d90eaa22ac4848247197e2e1c854490980d201d45c547eb80d201646638bb7193e3544017909c8f7f04a42d9806912c601d4429805912ba1fac06e87be8fd701a44298021004601f407b812902ae46fc29b85590ab6172c204891d040a1fac48489bd014e27724aec0f70afa25746918baf192e30ec68f8d31005e0fe436f90fa92bb03dc52a802f16be257464f8c410efe355a5afc3e701021b6487a90990f3e16445af8c29187e1e5c6254b5f8ac616e252acbb717322e7c5e383e70efd1efe034801314aa00bc3df8ba694ab03dc034805910a6258c03a81290bde34d452a895d193e43bc6204b4d8eaa4264530d08d0f89295629581290bde16cc034805901ee132c18a83e70ad2020487a879f0bd6162c354853d0c0635aa502c53f0749247648e83e712bb0f8469c491d9a460fe468f485380d201f43a847c9993e329c8648c928ea301dc07746dd993609145f340f782521b7442986dd01ee078c2118b6716f608840f98b5e8dbb1b740f1822101ee2e0c2114221809e088236ec0f714aa1b742f98c848dbb07c40e14453a39e322c62d81e716cd08862ad823503a103de07b807104e103de110804701ee078c229808d00de01cc6738cb717b6323c67183dd12b9114e0428270844303dc61a8149180d07660738068836b42fc4b440f783c6130c26880f704e201c46148c2f03da07946208c250366448483e81d9090103de60981b503c60884138806f00e603dc36e81170996134424c80a108a6079400246dd8bda153c039806f0dba021486d427181da01a2110c1b503c609c4110808c84e3156408b81e3063e132c18a84d100de01cc12e822101ee17b486d84a1000a1b740f291d519362f4c64b8caf0ea209c236ec4cb022e13442508315063e09746618bd7197e322c6678cd70ea2094c138c48d14cd03de8e680f68443100c8e880f7998e03dc64541b583c6156c0e981d1046a06d403480850b9a38f20ecc4030b9a28620dac2a120fa444a094c1291a7905461e991728253054409480ed177505465bf83f702ba04a45dd8a0500a2055c18f87c9061a08e4062841b18ee332c0f881b517de016c0198b4d02a20c5404086db0db21b7482c87550e621d0c5308d2708be328c12e9071218209146a6851303b209c413783fd036e09dc1958345044224743a084dd0dee05aa530c7c918ee332c0f881b517de016c2218efb194528163e48c771a1a153402084c309aa10cc0da8bef02522eec5308b7f07da)) (q (ReplayFast.packedGroup 6 0x5ea3d5c7a90f5605ea60cc1a7177d30561089056982717942474c0da32641445ff4bfb897645d25fcc693042a0c925ddc585040d030e0618bba8f771abc3dd4bef8b4e06ec1014beb82b609fc80c4bd381c62f4a5ccc4e517312f9e1a48b5309952f8e1d5843697bf403c0be4bdb86320c2c18f812697af0c6418582ae97a703840154bcf850218225e6c2af0562014c0e848439082210c29b4bc78502185483d4bc38c7a45da5dfc27f00552d7e27283ab16be11e2395c6ab06a61caa5ddc4e902e52e1e3278b86843b104c20a821c824f40bc093832493030d241a28980976f409c1bc4bb385ee06ec1024baf85020c925d5c325205e085429b4ba7838e08ea5d1cb53210d2e7e80783709737103c202807320852e661d58432972b071411d4b9385260c925c7c50706d61ab25c5c11102e517a62f48536970f192429b4b83842a3c6a5bfc6d706e92dce1a4817c96df0cfc061823c96cf0d8c1924b63825613dc0bd4b5f899a10ca5adc3ab08fd2d5e16986438c72190c29b4a878676071c1088238950b177c2f1853682c30f540b046f18d1a1bc228cc0650a3129862b58b9294ab0f946784a1983e640fa502c5691bd5280e1f58a868f7f18743df41298a7a04a207bc54b01ed09460198250884f115421349dd89fa3e824e4c3311d3d25a60f990b092c701ac71947dd83ea1f724adc05f2209034633d80d09273019486044618726118213dc1a104f5083e0cf820e90370ccc40d47a989fa1ea23b5c3510ed524760208f1c922701b4778490987e24492249c57f092522ee0f69070809f156c02748ab80ae37c20d9c1fd0365228e2018a188f43015c3d0485386ae40343e884fd0f5205ec31181170935206e26f91c08fd7137c1ba902723811f2e08781728f7f09f40888ea08f530d5c34b476b89ea39a23a8c50106ca1aa236ec4e30a2118ee30e847c801f1adc00745db8676055c05c901d098205ca083c5a7020d15b608f900289a31794357848e899713dc090817a89870d8412e444d8a0e0dac354442d86260c1c2e6823c88530da42f286a6860318ec88e420986d6141c24786a90bc24472083c0b9067e06ec176902504120c640418087055a041c85d423586d624e2027c04f046a0752161c429085a135a160c2c306020b020bcc4fb089a05e2211c05f11550f4681e911e8637100c6f241d980e241920dac15b02ba1ea2094c5670cc6163207bc28b036d03161d5840e814345ec0ee402d80ea0392001c129063e0c5400181d908462d9c1e88b5716ee03142658b73226a2dbc1f48b6304ba0914050802d14ad028622387ca805b000c0ec8b6707a22d5c5b18245062a0c7c12e84cb16e60e5c06284230252056c18d815d02b2130c01681a3044207ec0158079078e2d6c16881b4805b000c0ec84cb16e603142118129226a0c541e8831f04ba2d9c5ab8b63048a130c2ed80f702b200b403c83c716b625a40908a66805b0c5418f825d005a028410044c3884644d426184d1009a11ea265c1d900062ddc1e88b5716ce03dc1ee87cd16c5031600181d916ee2dec1fa8b6707a22d5c21180f70252055c0ae84cb16c60914543907116de1c742188731018a146e10f826e89972ddc5bd83f516ce108c0288b6f150e2d8a1e8c00307a20766265806f03b1132e2b68271010601c403984cb09a2126418a831f04ba0f4c07b81290dba43543a88d1f0a3630fc24489cc8ea3016407b812907ba0fd45f18baf192e348c04885ed0a3234aa36ec6dd1a3e0fa468046dd87ae0f74682456d81ee09c418f84cb062a13440ac8073010a01c4041825d0932271c4ad8c2f185209145e6451b8dba330a1e8c0e908450e9e0768200838701042a69094805b056c0ae8819103600aa001c003140601f4016875100d100b600183d3025243546404003800600b428d8129074e070c5428220838700b40018c9700be070c09483a701ee31a401980810db21d541e8402d8a3603a4016805f00b62f4a016c397005a070c0ae815b0ed600ac0d1851b074e04a489a80f70bda15b23b5c51b074e04a489a802d038603dc0ab815d00b201dc2f6856d044208d40fd80c50836337c01a89128adb1dac2b68d05171e00d436f476b82ae057463d8d11006623cc040821f0db6031481e8f248adb055c0ae856d043e031420d876b21121c74390874321ea116c0408447006a2f7a3b5cc57192600cc77b8f1c8adb1b1462b88f31925146e03e80690ea203dc0e1800300d2016409483a7175e00bc04086d90eaa325c1e8d0891829000e1d383d1005e00c40018d6d172a44845d3400382520e9c01683d1006600d400181c30ada001c07488530886146c451456d825200b41e88035038603dc0ab815d046a0314218891d19261f340748bde87a31dac3df81c301ee03a42b683b9215222ec4e483d119351f2601190b88adb15b42ba8ca68f7f018407b80810db21d5403483a700fa04a42f680ef00ea2e3c75590990eaa01846538c470aea2982016c02d038704a40e183a68f0b03a4034476b874e17b409443d180be020436c8755213242245c78c711a5500b60098069074e0f4402f804d00a200b409480f719021dac3c280810db21d5484485ed18391e160288c8100be00b407b80810db61b6481e87552112458402781290a9a228a3b5c14d18190f460098069009a429a1d3c07d0252) (ReplayFast.packedGroup 6 0xccc50e51e3998e05aa7a8cdaf03ce3d126dacf5103d636d24d8c4f109e613b44d851e18692132a8edc3490f8d47668c385aca3af1e3428547038e06142a8eac4ad09562c6210dc21b0b79474e26684bf08f94746278917ca39f0c4418382aea39b07940f88da4a357068c8d551c783ea0a6c6648b69238707bc64651c186961bc2894d12919712e2e19e8b8a92d30fe44b4427f88ce09fa0a2c46702894586140916096cf05645b347eb86661faa894cb6d03ee33aa661ccc3225146e6196816aa357069411c518f8b7e000a70ec227044a3872807c5510aaa0aba6ddd00f06ed330e6618dbb03da36826ddccc31b7514c62918530a31313a42195187834608022b9c0b7005509fe13f8572a2f7156c0a34a0d8a3e28328afc3cd22bd45de30f82aea2eb00a429b516589ba136c4a051618c2e1d6a8afc47b055611e25d5c33b1755455e40c82691029455618386aca2a71be440d4bdf865a0cac48c47038e0605ea5c9c34917bd0a6e14d8b929e4f1a3c13e8f26a29712b425589e4a26b0c6418582b4a2533d0c6d581ef1ef544962aa90daa23b136c4d0511b8656211a88bc4db15c12efe8178bbf064944562558a5ea22713cc1a4910d8a161c0c0be510983da244a882cb5302f943f625184ad15d530363e8900d04220d84606417786a605540bb4ea18c263a82813c81b204e0dda39dc277020a35b439d81e721c935b613b8331020a31cc773828c8e770d5c08f8d6d18e505de806873b0e8205dc12582bca1df118c4294c77869e31da3e5c55f0c4107562ad81d482570d3c09540c3867e030a05fc4e7067e02fc3e54d5786a2355a873c0ed03e93c0628290fe9c470d84780443b9c46462c86c87a1162210ea872c35109fa047c68acd1502f54376322813ca0e30d6483850d384a63d3a861c329051d43063058640a1670a0c85946418c461a0231bc6370c8245fa84fc581213d42fe639862918ef1c1c39f8c768d87082c19786c296df17345b74c7784ee31da85ec55b040542e62959108a1670b9c8654d1186ae34448094c2586c20d5c27e90cb184a0b4a5dbcbb7139132ce2d08cb2a16302641cc50a98c7a43fa81bd03713913bc619881051de2272271fc3571c7d325e1b08c96a14f0d848194db1869636c2236c46d0c11425e1a88d570c5e048c8615093a01a1f4460640c58b560312848c32920c1355e27a8d56a11b331c4e4507b8346080a838c2e5071540fe35e903e9e73048c79c4f1b9e361d2a830c34b06e903d61c780f4a0bf16a42fe50518c06195a81fc2ef0715316e1b28c5aa07715ec29b42d586120b52671c36319c503d603680f5122540761b082e3203a1c2c3ec87a92326188c2e8919aa03b0b8c1ab84fd17fe05ec06381171c4b38942614fa18c1640427b7c3591e8f1acc31f8f2e99031abc6404f3986a218bc861876a9e570d241b84f25850a3c76309875a9e3740345ff4f01a01a1f443d5831918193bf60e584cd2115186630c86130bd13bee8dc8370981b0d5c6064b63869e2d8a77bc51f0c4138be02b8e2e9de31bec39c828c825704ac27b82bf21ba05ea773c7390e0d3ad60d58f149d5715443104ea986b60e2a750c6190a6d3436686874a845f0cac11745e98bce17a274fc2b100a60aba73bc4fd06ae05ea5ffc35717fd39a61da8113208910ee272843b099a1202721c75507a639da720c04b086d38fe1ba900f18e538ce5c782cd046938b626281889c530f142064df188863e426f5c34b09f20dd436a8e409bcb17446d9c0c704c10ace23181cb87564112099c1332195043608681cb056536c661486989b3f069412f4d95a19601d41304d859efa3bd41168dfe9adb437415e4d6ba3260d5c27e8f6e9ac70ab469181d09917322c6394d578c5e1a6a6aac27d0c362d5a6a8c693225135362318d4989ca0eac23c4d3d826604b40154d3589ca4042698c37b23252ebe3488bae9a5713948304c7b88d6135a1bbc32b06ed23061b18c7a917f22fc460802a9a3f18742738d1e8f5713f41ab900d0fa21eaa693c3652311348e156855f05612d9e13e8b669a3f04448084d158e0e1bd40a74c458fb21a6a341cc450d0534463ec870b099534363e887a89a1314140c44d058c7e0b52678c5a50d1133b620f891c99cf13942194ce38a0a04dc0c44cdf8b02195a1bdc37b0fb1335e1af86b70715334e2d385fc989717746254ccf899e130423d4caf8aee32ba663d02706e907d60fa8efd1e8e36c20faccc703de07d47704ccb9b663d3c0f38f06998f36540f48d9e984b188c08b8c24998707dc0f58f528da303fc0a7466b8fae1b44335461588d218dc30a8bce983b0d5c27e8c1d2325325e1ab8c96997f09f41684cbb8292361234fc65b0d3e3fc265bc071027532ce2cb8536995f15e43564cab863208da653c5790cad328e27b83570ed604ac60e4297852e0c9264fc73b0ded326e0388140992f084412e9033018e17446458bfe99270f4c2c64c8ba016464a640c63f08992a1e2e58a8698ff461c1304c7b8c8a04dc16a4c77823e0afa5c5c4e7171531ce27e908698d30d141ba4c63824618bc1604c5781fe315a61dcc3b1599316e32886ac98af027c0b24c4b8b863c6a623c57d0cbd311631185d10d3531060dd823a987f173411d4209891e17741044c3b93fa075c53a4c2f89f23ad2614cb7f0fb530963d48c1da016))) (q (q (ReplayFast.packedGroup 6 0x1a4c15181bb1abe2f1421885ce8f9b10240f188510ad6017c8b388bb22ba15f442c82b90f3242643e64bc980be152415c8bf5179202040188c210542013c0048a610f324264389848502463ff46264be58ad61a4436c90f521321e7c38985910b161984315853d177635a242cd15d0afa15fc45d869117ca34cc87d8c3d10b243d43cf81290b2234bc3308bbb85461f2a42cc07500be15240408bb10062025476e8c108f9b1c4c242856b0b7205342a18c4d18423ff45fa46e18ede1b848ac477f806a4562204c85910a207ec4ae8b7d1942017c66481e30812354c84487210d8a43d410f8081006a00c46858c1705421e82204c85103f6257469d8859202a32840f187cd081215fc73e915d081d10260fd8cc912ba078c692877f22ba40ec2048d588eff07ec6928575199225745be805f03c6068c296857d1ab21dfc621840900ae43148ac8bbb0db1431603a802f00622ee48628c16881334942ba8b7d1a76017c3478d0b081200d48ac87970db22c643aa909922ce18bc38947cd994233243498321062e1a3c12e8bed0bd61f342bf8d2490b321440fd895d16fa216484e8d0a90b321440fd895d16fa485c42881fb194225745be81e30982133c90a87a10546216280ac85103f640548858c42a42f34941f08d3aa21707ec4ae814b16f9405642882e705da07ec650895d16fa33240f192171a1600d480a909d22b20e5c4ae8b7d00be078c349869103461b6c36c903d0eaa42246a9857f0a6e14e4897509d87da34ea80acb7d1a1600d46508cc91a4a405484e8575006a017c34791590db21d5484c81dd0e260904242910b0a86356284ecca100be332484e8d52a42f1e8490b86751ab5485e65092151a4a017c6648d59242e2ee469d83e10a921f3436c8bed093f42643898485093d485e90a8d2500ae0e540d18cc91a760f843e68bed00ea025401580f9182e00c452a5215a2ba15fc6a9821f00be1b146644d199a321a127fec07501f23ff281dc6910d1e195432b848505723cc27fdc6271add3cc6798871299c31a4c348839720752e5e0178031172d2eee3aa90990f8a07747fd83c090a32144670915d1776165c675485192ba081c4ae8b6d242a33941ed81a30aaa165c65c8c910d260c8434883170a6e485c12f8cf3048e16a442852178be233fa90ac6930d22068c1cb8bbb19d6155481d4bbb92ba2eea909c661211d48361f783f51a0d25764ae81f9241a48461fa8ce8a41f199c67d520d83f207f467552078d261a3c903495d83f207f467580eb03f2257465c8755192222ec5ee52078afe17aa4aec1f919721e640fc81fd03c6257467552038afa17aa8aec6930d22068c1ca85610a6d257634984d30646132426081a322ba0e5c4ae8561213e480a4aecc9112ba33828aed15d240e482c8988ce0a41715a42b58c98a40f1a4c34881a3072a158429b857d240733ec3338590a2bb33946798c910f8233a280acd251a160f6c5be4fc18a7e14f468b41c38aea079449c901503853cf611390949e2b01940f68245014131c62ae91f6988b1af41758ea8961315ac2c640a18ad602823c1c4fd06aa1aac2eb870b188919be83f8c68892317342fc447188fe118c22d847909763fc222dc071221d0e862488f3c86370c6c7ef83e91f910c6e1dc83dd240d01be33b8673074201bc22d8dc106363ed41ee8fb888b70f4c1f28fb50e3211c2037c3a10cee19bc3398fc10f063704451831b1f6a01bc765807108b6078c0fe8f151f063d642a58c7101f245747068b090e1a1d5484c87c50e260ae42428c9aa2bb0c6c7da80e71f721f3472a4c7189ca3f047489079202203dc23381410e1a1da615c87550f89116e038840322b901be339867707421e0c6e0831b1f6a19bc7e084031146106c025848918e202340378e551eb21c4c3b487431f72110c22d4c718912078c0fe8f151f063d642a585750e261d9c3b7905923062c2449c8e0d01ce39523c1c6730cee11c41d086770ce61e0c7da83fd0e311e0e33986771eb219dc33987830ede31c47dc4549805e1522638c713090a31c472a80750302053458e8e908f0715d48c192031caa1e0c7c14bf180662fc2901c0752306060490181eb1f05480e0a687c51d220ae482643a18ce619dc7c18fad0cde3f041d08dc112121d8c370803524063d648acc05f0a9307ac040447182963b2a1d0d2030cee19bc3398fc11f5a15242bc8fb901da383421083a10eb242648ac920b1f6a01cc238520b9eb21c4e2ba8712a2b312140698fb51eb231c40758e548f4b109401d87a522b1480e33b86731f5a15e41e99202a4133ebc1eb8faaa40f3f441eb8fdea40b45b48024c29985245f2901c3d707e237048808fb4a403133425f8478a3ff13fc7f851fd89c211e48fdc4c50a213d566de8f1103ce3d528fcc4e508f1473e19a91cf071547de2709010a3eb272489584ca9e7309dc79c4f1b9e360de28f9c34b23e3142c5bfcb7f0f2547be2bd83c88b33166420251ed86520dd25f7c2ed17dd215e0338856940707b450151e5865a4792617c355185d1efe19e87be81ef00f407b51b5866246d2236c28708d9124e03c8492a3d70c7c00185bf061a08f2182c1ef0609049603181248b1f19942c7479780da1e5a520c3511481478e19691e29ecb07cc0f28f6494970d2c1a38345149547a615784770559479e5c58198a3cb) (ReplayFast.packedGroup 6 0x2df429d8b690ac61a3c1dc8b650e4607b42be858b171a1dfc3cc45898002146c45585bf06420c3c2c447af8002146c45585bf06420c3c11e8bbb22ba158c047800d0aee1c8c05e88a28e472dd45b48b8516ca16bc22082470f5e1c8a5ddc5bf0a3645745dd800d178b15fc2fb4bbb8002146c4558321061e08f48ae8bc50b2a2eea5e2c0010a3622ac190830f047a01f42068bbb817a0f321bdc37b185d2ea602f81eb0d892d762a4907894c3152423e432380fa0c841918317225207dc8e341ef83de15ac5e449df848e1f2a4aecc6b0f3524260fb91c290a3091c5b2482993be17442eb825f138d1f2e0f5805f1dca45620b0c067088605823cec54917511dfe84c87550f8a1c4c31789fe8dcb16942ca88290a6d1626076823c8aab1f046ae454980a63cfa28dc51b0a87133c26084788a37000488c8cce8813091c4e343e787ca0f745bc4241a1462de41f38d20811f023c05483d303b7000445583cd06420c3c7f240f5833a03d2054c0a907d20f5c69040a99a060f74683408f87a602a40ed8001011d02a6054800d07f6342c0eec00d194200044558cc903d648520edc00d0b122df206ac1ed00ca1b12054c3ef0002003484e8b7d07a6023e0398e38801b068c2aa8ce0800325740f1840900022d940068c9507e6023c90591310f3640f4000840912ba2d940068c391929023e1cb83f30d26134c19184c90982068c0478cb1213e157c65689090cd20352047c3f30a7e47743cd903d187100364ae800116ca214420481e3001a326464e804f87f245742bf8ca909920e540d1856109821a4c2698323213e32c402b866720e61e6c372814b029a30ac60080f900f20a8408a90630f42057c0b6808f043e2e8401780a8801b457402b895d00022d94428840903f6078c1dc806107ce103464e875f088232a42be8cb10cce43442a140018812257402780011776013c4ae840903c615243cc875516d200045ba806d21122e144898241001a15f45c690fb16ba15ac45d8b5903b60ae484c8eed0e250036349868f0bd500063e5804f12ba10242a487990eaa15ac0f1877f000215fc903915d04822dc400681dc8003013c4ae8b8517222574428804f16d2078c2a487990eaa4224000824714c20bb43bf879d0e621e6c81e867b1712440c5b8851b0f4129860f1895d081215ac027885116d215243cc875503b60ae43e5909914c22fcc5ba85890982133c5e2915d08f12f1615c8bf5171a2da419083170afe097c5c28bc5048e0f1452e4bf58d221a3c66f4bf38d1e01b41f185710e2644f45c64bc596d20c8418b868f04be2e141238a790c5e29b20edc1db0f8a09041238b75240e2e123e5c95d10a2013c204866114c219a45c4454992ba214402784090ad6078c34984d30646132426081a30a922dc41ca85610f9619845308b890a7a198c2c58b8d213e2eee8518b7894c31a445dd47cb8812078c2c8877f809e2574204858987ea2de22a4c95d009e10242b585491712078c334908e8a9310242b5885103c61a4415192130f95013e20488510efe1c6c81e804f187a10243bf87550f3216241f381e3009e15ac7e0858a809f10242c483e70efe1d543cc856b10a2078c60f804f17e63352027c85108121dfc39090f50eaa1e642c483e7183e1db4389848500be1524530840903c630840278661081221440f1868f05be2fd432c853d0cc628146a3404f9886281429e8bc5009e357a621cd3f009e2ed2610c40903c6164260fc691183d16263bf87550f321c6c81e84090ad621440f186910b121f3460fc2a30f9611dc33d814d18451f362b083950d26134c19184c90982068c610853d0f9a34bc1fc909f0b22199c6b44589987a3f042c48c1f0cd2345a2c4c56b0b1130f634882a30f9619ec68e8c398a7e307a610cc2107f2162a610c69309a60c8c26484c11a42351484f905b1a8d307e1f9912e8eff10240f1877f07a60fe41f38c0f80be331445d908912b7350c6908e7d17d11f3629e8d448eff102442881e30d221f343bf82a30f9619ec68e803512b51dfe0f1885108121f3460f8c210f3e43d43bf805f03c6214420487cd183e1e7c87a87992132422445d856b22ce0ae421182411a262f8461e90fb187201d49038d030e26121483280810062303a61ecd130d261a3c9018d1a98433f040f18934983f15ac02f8cbd006a256c66a8bf3006a3cb24adc53f0d220a8c3e5866122e640d458447cd8812078c3e6849f893e15ac5f9895b19a92fce29e858a92b711dc42cc14d1809127e8ae856b00be459c15c879921322164668857f0afa330466c908521f630cc24f8bd90886331242cc95b17b21e7c87a805f010200bc0748ba48f9b017c204856b10a207ec0f190890f9a216415182a11ac2307c29e80311793162c1e1915890b3017c84488bb17e615841ca856b22ce0ae434984d306461324260868f03462f246b2909f1a5a305c2a48bc1009e3574530879921321c4c0918c4900ea216260bc6d921ea42643cf87130b22121433086589793017c84488bb17e64574348862321f6160c624807710b22f042a490f50f3e04a42c88d610cc21f2a42cc05f009e02546ae906314c203e43cf8c1f21ea407a3e6c409117645740f1856b00be459c42886910afa21645f2854917921f34530812917ea30840278c17178930863488d5f182f45c43e54bf58ac2)) (q (ReplayFast.packedGroup 6 0x435c8268681031a0bca5e5c001190e32d466e88bb0eca2fdc0738bca9a43345c6ad8d1b87ea352a68bc6930d22154c3e4904a9a0b160468291011721341638c814b18a933ce23b8c22994f1a443478ca699df0f746a54ce98afa1a4434790310cbe12141e083e300de356a66fccdd0002321c656c1e5196931ae23184788d431a8432a4c4d86320c2c15641cf83e608940e74573803602c42b941b5803606d40344c49802e4382622cc2f20161aaa621c32d18d130f683f8c2a9873037c1b390468f5f40343e890030f5e45f2615c32d20c1308616e9068983f39348698fa2983702e411b46e5823e1b9260bc0ff02d130461ab84ca87373c3c1cd81f303ca3d4a600c6bd0b4a1a1a353c35f0d4d2fce2d285fa97cb08b41128f948f4b15143d24bc98002001c1138cc4916f0c8445b4bc5800e47347a84bbb83e207940f98da691c73b8c77a81eb1b2d0e6e7a181e91ef5006e00d839b11c52e7e5cf91e0972f38140f48dfa8b0f0cd42c34b8d844e37e25c5cf0717133cec0f68ef294c30d4437848e983e6001a46dc0c71ad505ce05c8172916f000411c47778eee206a2b1c77713910e5e19a88da872b1acc838401b91d20e5c1ca801b0ac622da1bbc26d06ed295e22a850a91d312b447449ed86d609924efc62108fd23c67a08fa503ca3dca46dc2eb0715234e0d582771de11c3e16e870e913f082c395c0cd0e55216605d8b8a89d313a405d817290a30ca45f3458785ba161a40ec0b917151f0619a87c08fe709f41b28d048fa709dc315812a8f9b18a40eb8f568f8309f416e82b08f5f045c311849c873706541cd8197113d0e6e1cd879d8d6a14b6280916e873723c43f9852d06961e742d2839707360cb446988e909f20dd43a587d122fa404c31186df11b51e761cb8395080a14b236fc4ff092d14b600d88b68a4b13fc24c451b9f1e3be41168e0080470d6c850401b8a360f4c1cb83950f5e006c29283dd0f3a008c904452580361ebc28d83d3072e0e543ce8fa9004714b429287c08037146c1e9802300360f5c1f486df01191f060ff867f0b591ed62a38f3c8f5f0e5c1ca831a8f3b0e5c1ca879d1f8a0fd47e1479d87c60f747e5479789fe14423bfc0ed04751da61f283fb07e23f12391c3d707c6371a387c33519ad1c0e1f78dca8dcb13cc1a787028dbf146c1cb83951f860fbc7ec81ff1f5d164611386c48a37146c1cb83950b21198e15c86568b2316446e183dd1b8916461f483d71b91146e1f8851a8b130cd4622458389ca10d22b1c5a5080915566da8f748a370e5c1ca83f707ca3f0a004c4410011127e2668ce687ab19f431043cb80b60fe404041db80c200cc387408fa30e2072027c421079500fe774847a80130f548918cec8003002467480010a3638bc2b084c1099e127a004c03f009e003428d915d001215f42c0804f011e32e46488ce50f8233ca004c04f007e161428d915d000238bc04784c9099e41ac00481db241e27dc4f283c5092d076e027803f001b076c65c4009809e00fc28d915d001200342aa8009009e00fc0ed8cd0801b15fc0ed81dc801300fc027920f0002146c717858520d600342c4808f099213044f2855507fe0eac110800913da17bc28889f108aa27ea027c00d0a36158400084c1099e013a2aac4850aaa003428d83ff18cd15562e8803f0b0a146c2c1915c801334a4243800886470b8483542219a5a121c6b241dd9982121c66c41db83da3242094c06d0bfe15c43da860e807f003428d80010ac21304267803f009f41f4530403f801a146c01f840319d500fe0ed851a801b146c2b08001025208842a4800d007e077428d915d0ac6023c6928c110aee00c46608d2d13be326201fc00d0002146c2b082210a9238bc1518129011e00fc6978c110a7a00c466081ef193100fe28d8585001a08840008e2f0646013c28d915d000238bc00685850646088415181290b12158c047805f0e46020487a879f0f990036000851b1c5e088415181291156087c8ae808f16ea2e24006857f16d22df45b28b850cd207b4428803e844308845b6415f82be0662110c1290b120004677822119ca146c8ae8563011e15fc3318cb919e6277c648449f85462982094c51b22ba023c094849f0aaa332465c912110b11556047851b22ba04a424f83b90b12000445585550aee353c2e6840d079915562aa8ca1192244840a68c008aab162428d915d0ac20004455808f0d261a440d181eb0f8235746a982210af216446b2802f0f2e1b942e683cc893f0c8418b8b6916ca2df42bb825f170a1104123859514ad04a60478129093e2da45b28b8503da1f0224fc5850772146c8ae85830b120004717808f0d1e0184191849f0dbe020401785910442155466646df8db21da460b4591974a1f045e0449f8b1200046528ca90442205c5d041298b0a162428d915d000238bc2be81290646127c6528cb10442198c52a449f8002146c7178585064601842c4808f0e46164436f849e8b23023c2c891588e47146c2b080010062198c1108c1b0a9233ba2c8c51b22ba15f404786d921ea1d5484c879f0f8a1c4c2c8862b17ca33ea331c51b0ac20004017879d172d04a628d915d0afa00047178289011e2da45b28b8d03da2db41518b890bfe198c094853d0fa5162628d915d0b7e2eec3d78589178a2dd4000851b011e45745dd87af0b12) (ReplayFast.packedGroup 6 0x7b41ec453f80022d9462c8ca912d22e821ecc0010ad614fc1ec8b6118fa2e741fc8247005e1f2a1ecc541044a0f645aa453f937a26ec1fc824717090fce0008c7516fa2ee46a98ca11776089485240d580020c84187823721aa22da027c1df0002013c63a8d3b1a16035410f83f316fa0fb40f888f300be32821f9c321061e0004076823681ab077c0278d0b1a760fa40ef804f01aa0004114cc7501cf079465040d583be013c685800118ea15340208229031a1a4c34884c1099e03542e7841b123a1d8c36681b7051211e433d862081ab130426791bc809f08a40c68001009e001c683854d03e617bc6a1920d07e5013e114818d01aa039c2f783eb000214fc63e81f301da013a29fc0010a7e15142b3c1ed18b115162b283eb0982133c23c80010d2219ec2ab8621054a42bc5fe453f8aca0fac0f9856e809f000463e804f1781039e0c6822901aa06340ef80e687e7159c86440e787d6000419083170d1e08140738c5903e627a42f788291951039e1f5853f00020c8418b81ed0bde097c4e3824718fa2e1402081ee81ab0004632854101aa08945d68c9501ce2dc41ecc3f9006607ba073cc95000231942a0920d1e2a039c5f040d5800231942a080d516e20fe401981ef19290356190830f00020f6411b85ef1a26325407380d517c10f669068321062e17bc6898c9504be091c500422983be0004190830f047208a46328d0f044e288c9068d0a8453077c2c784c109a610cc0008321061e08e411483d90ad6483464e841f143e089c62c422980020c84187823903be31d469d8227083e08a21ecc5450982134c219800106420c3c11c85af07b20fac1f9800717922de402081f30efa1c3438887550f461c7c2128bb501ce1c6c5f4471f979244fc4ad871b927232722d7c545000216bc003841f143e08ac5ce871b03ee03b45b0471b92ba162a2d7c5450082089c3d6458f800234fc63c8d4f03e60fac6a7858f0ad632922c7c00118f215be2a691310acf159c3cd453984562e721e7c0410b1d077e0c681df0be215ec33f84c1099e0f3c89c90f108f10f3e33f800106420c3c18b81ff0be6097c11c83cf0ade2e146a189c107ee20e429c456f8ade00040038c9d0b5e34fa2b7c0010ade2d945b08b810b5f091c113882f0a7115be0f1800107ee16bc6528c79048e15bc02f8ee517e116be29c80011072213c113824718b10f3e0ff81e300021a3c6468cc518ba33445b48ccd0ade017c1fb80330b5e151c7758bd900ee0f3c242878f0e32336438f871b0e8a19943148cd5117215446704745915e14e238dc19d22ce21ec55b8ab30e3618943ca471f83fe2da402f81e30d220ae416f91671d561c7c66a874522591e3e0a58c328a73168467043e7844e2ea2004cc8d198a33346688009197908860008c8d18ba079c5b441df831a17c40c681df0a721b840ff8321062e097c00d84cf0992125c34986910d1e165c2d083e70a6e22b445c88a7109e175c11046e1899e132424b800106420c3c18b85f10be6097c11c878f0dc232746588ca907ba11042438b008f1f133c264849703ba331466883dd08822c02370c6e10f1e270412389c713960eec4e649c1800231f41138d5c8f1f00040f28267000e320c24383dd14b11b8600086e103ca31f46418487048e281a370c9c1137a0eec4e1453980020c84187831718da326429c85f10be6097c69682391a523304123822703ca26ea29cc00118da078c0ff8b75198200cc02f85f31a52151c11390950e1a1d5484485f11a59077e33f84c9099e077a24ccc87195a33720c6ccdf0319077e6538409059a12620c6c1df031a33bc69b44098d221a3c2bc865483bf32d400d8cff031a34dc0ef8d5b0dc22e4434986910d1e10246b385770a72168429b878f11712e4633b84871add1e3e24286910d1e19547fd88ae8a73006c0ef8d5b0812359c2bb86e1090a063469b8001190e1a4c348868f103e27a429b85390aa634742b3871b0f8a0ae4317865f1add10263c785d106420c5c66e825f08111e3e00d85d103be356c34983210d220c5c66e825f048e213c65946e1831a34dc3708d670f1e1dbc8c18cb500da422466e46e18036077c6ad818d1a6e33fc0008c870d261a442bb86e1103e14dc29c85531a3a159c3b3878f8e2632d2370c001190e07fc65a8b9119ba1c4c01986e083bf32d40c68d3703be359c1f18001190e15043c741df831a34dc65a83e30002321c2a081e900da077c6b791dd220e15c20efc06d0002321c0f483e30ad215042be903b0cc22c240ef879905724264674478f8f1e33720c6ccdf0319159e81e8d9a87a3091c0e7418d9a0a35bc2648317063a133c0c68d1d07a2315424d848b196a0b6c15d8aaf07de0fc46ad80d317210f460c68d051ade0f447998d5a87a300046438d1d0ace199c1f7908f07a21e6a0c6cbf70af6356c68d8d0517ee15ec61180790002321c6ad8541196a35bc8ee818d0f361e645c890590eaa2f2a611cd6f1ab6199c65a84c9062e0c742678c5509360b6c24582bb158e0524679868097ef34146b78001190e345c6ad85411a4247743cc875517ee315487d8cb497ef34146b78d171ab6000464385411a4247743cc87550f36416403c8bcb172232d40c6c001190e35bc6ad854123ba1e6c82c8033036e0a243cc87550ace33fc02f814d22ce308c15c847700aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c2f4442380361862204c01b17a5049e00d812687e7006c5ed4209803608221ecc01b170d0f2e00d91808603006c18041078036041a197c01b22fd0c5e00d8b56860b006c54242bf8036190a120c01b235d08e600d91be841b006c82441ef803645e20efc01b2175077600d85368057006c015418d83f64492073d04b0a520e62050c5030c7a1a92047c0730a2d01861709068801b03e48b5400b801600040308585040600344f3800b2422018603080a1011d035600d91871965023e348818d001607bc0ee81df041a1a4434980d500020c8418783170be20afc6cf85f30d7a08e465c808f01ce09045b0408fa2ae023a15fc01b0d221a4c2c98536848300040f88c6081ab006c8c380d483bf0634005869103de07740ef820d8aa6150a0efc01b0d261a440ef41ef803600043498691061e0c74157900f0cf2077e0ef8ce10a6e15e42cb86e119c9077e29791d883bb19e475540ad8002318467b828b181502a600083f318ba2e941168ccc814301840c685f1031a02b400580a1063a0c5c1698673081204c409b87190af201c419080ed09a61304347825f01d607742f98439114602a440288b9109e311445341dd80360c84269809d0d261a440158537009615442a1400980123302050c4c9099e02840ee81df0cba3ccc24b818f027d077e349869103be006c038808d032204ec2cb85a122e9077e0c890e283bb028403884c9099e077400b80190282125c2ce8ce083bb01c42d3808c81ef00a409d40ad8016063418b831d015a0b4405040ad81d602b2073c1e5192102b626484cf0936002c05640d58b36168a056c317063a0b4461b8321062e097467d8bdd197232442458245104502863398ca680c3002c675405b80be2fc2027c00103e6159a018c00118b9002e000800b00b600c42a08c5c806302b40c6800b009e016c48480d5191a0ae4000868b006224d43cd879920b21d5484c8423069a0e240308c8316a200cc0db877d04ee1b0c39e814b057d0186000868f0cea028432c84850e2631b401991328063016c00581df009e02b448480d5191a0184000868f00621e6c584862901ed00c60ee80e700b6002c646856b033a4164018879483bb077c027805b015a24240308001040a2082073c04f00b602b448480d50d1e18b458d4031831a002c0ef8031009e016c056890901aa323403080010d1e039c07bc20513d1039e2b580010d1618a42c687990f3e1d5487a84230ba608346a18c7d169e00cc0db877d07960cbc18240d5831a077c005803119a202b402d804f0016000406a800b1919035602f8c5d0aca459c3aa87991ffd02b6030800b16d1028633a8bf480c3016c027818d03be002c01880eb0002323462e8cd117b215040f4825300ca028202dc00b03be3322027c1df0016332400583f5198900c66648cc507ea33240008c5d191a07a43488031009e016c66080611e62121487c81dc80c33324018804f0d221a3c15c90310cce336202dc00118ba32340f4856b0d221a3c73e857f17b201947ff87990cce1d5466c866322cd013e0188cc9000231742a08c8d03d215ac34789e51632163410287990eaa42640278f351981013e348806d07821f14242862f21f23362018ccc9000231742a08c8d03d215ac330867b0cea163466a8cd90f361e6482c875501ee43ec6028c3301f200c4023845b00e20bb41739163027500c6664800118ba32340f4820513cd002e0ef818d009e0354018804b03de435471e841b0bde016c0058bb907ea2ed2005c321062e097c00082410016001c1fa8c748017039c01c822500c2328412386c504de002c056872e80c301841128247141109066a983f51a85016e0ef804f03de43540c685ef00620904190831704be03ac52f824900b62f521e8d04d05be435a120c0011aa631f45e08ca90eca417450c40e783e6039a0f7c1df009e00c402586930642134c18b84c10d1e03b4075843904ba0edc28f90cc812b1fdc3fd82670ff101861fa8c9c80b7134c26484c1099e09148e24031809e03540ef818d0002016c0188061012a001c63a853916c1025600080951a76353c5be8d250a8e07c41f081da80c300c406a90d50bde01840f78d3b16fa2ee46928d5303e2205a0f7c0610002025612081f307b1018600080948063000401890d50bde018404ac00718ea2d846368b9d18fa07dc40b4061844a2ee45aa87dd176100c6000853f0a8a00c463c8d4f0fba34a2018c01b0a8a0fcc0288001044e31d463683f903ee14ec502856900c226fc3cc875f0062110c5fe8bd1012a081462c881f169a3f54613405b809e077c0c6800107a2016c2a281ef18ea089c6a7454580022d841138b8083df06340ef804f07a2016c29f800107f2151463c8541006607bc65245458a7e0fe4000853b044e316478a85f71cfa2f4229fcbc91a7d016e1dc800100b614fc0038b7903e600cc3be870d0eaa303c64e453f87a214fc73e85f68a7f016c00080d50a7e2d840f98b5900020c8418b820504ba20c45b2453f800214e61fc81f707b308144de405b87b20f440008c751a76353c5be854703e200cc84a871521ea016c0748bec80b7000463a803303e2016c1fb808087b30f441ec43f380020fcc29c8c7887e7089c1128bbc87b3300c2fb43d181aa000486a85ef040a0fcc1ec8007176a350c1e88c9c87b30c8418b825f0a7e) (ReplayFast.packedGroup 6 0x9741b3880c8387461c07580ed034a069c31181c309860b44397865106c612bc475880d10ba08863c188ca838714bc29a8657046a068c257880d1102047c0bfcebb1d4a08946f340f79b7639da04acd0d1855024e0e18221012a0c1c175860d0326024a04ac60d0442070c1ad835906be0d742978021005214d432b80951092204c43188eb01ee04ec33582e90e3e20b207bc267105a0ba48c3808b095e22e204ac53503860d7c1ac852f0cae1834110835b06ba0d0c010802901ee0ba409d8229012a13f438c8819104e18a408f8eb7048a091c0bf471983461c64314811f1d5a079475b4719908a099c42e422984521c64314880d10ba1c7e0eb811f1d611c667a68ebf03ae047c3fd42298fee209c314811f1d7d03de29a81c306be0d6429786570c1a0d7411480f70cd73e0475d82bb1e8503de01080f68453070c29a835f06b214bc32b860d06b608a438c866b108a1f3440a47198346217440c86291eae0794789466b84ce20aa114c1a303860c1c11081a7055e182c306835d068608a42c2880f09fa2394314866b0d2d18360e18359110512662eb80cd2319114e0d582671e0d08860e1835b06b20d7c1ae8343108e23b4438880f1106088442f43878ba2307c12482471c8d088613b81550d1a1b0c3828c728387065c0e188df095a23920e1c1c3070e0884177882b034612621c3c3890443070c18786bd0715002629785270b5a068c62e822119ba44dc20085f10be60022114c2e920f5013e0d1804f199231740f48c8c809f068c027822884e3068c47841c3908e114c0e181a50042069c138832483870e1c22981c301da068c3068b8d1c1218360d1822d04563c1a229c1c308a61c641c1918710560cd41c18847034a1d1438f80e90c1a097442582671f051d160d1822d11c51c7e0d1871f044e238a38fc1a31bf635c40f38dec8e33114c0e181a5034e0c940d18cdb190a089c4234453834a069c1c383250712068c22991871055070e00181c3205d19b606f825c8b63068c5c5456f83463cdc7b581e51f350ce67888f7d044a382a0e1c339066a006401081a30ade078c1c18387073616c433680eb01da02341e98403080200a400c81150e3206ac38f8e8d1c4e3a1474181c31d1d1c660d180071c623bd47858ee31bde2294784466d866a15bc1c183870b6218361c18339066a068c306865d91c618b66d581e71e8518360d188e30052006408a81ab03ca07c438f8d7a8b63068c419819710da16c466581a30736078c00c8021011a1694256886e8b63068c1cd81a504ce212c12e825f01d617b47aa456f8ade20ac0cb88df011612ac459456f834620ac1c18200870306940d383372356463c192424d834e37d20b6c1cb02da422a121c3490696204a111c1a706c604dc32282da830f088c0ca8191032e1aec121810510ce1ffc107832d10d64784806874b030e219c2b78c6910c9090e3f287e90fbe083c194824a844706540cb819104461f943f487df0652090c107824b97ce1fb2121c3290d62143441e8be70fea1d2c87787ec844706540cb802900320454438889b0322203c19882230d62143441e8be70e9623b487788d684470d24198820f11ae47848fa870509be1be425388c302ca22cc04f865c841f13843cb4187985621d2049c74510e2024c3f740ad8b4e41ea049c105005200643a281151d2209dc01480190e8a045438c8661034a069c0d180ad064a0d0c12587ef02a604141988c091cf63a0c4768187099e30ac258874b0e9a1f443a086f90e6e1a5c34c8165218618b412685b10446024c2a5860d0f6e083a0c3c8ed1e7204147418c090662054c13b83811122061c37b873513920a3c26c8fa0830f0e041a1900d0e8231cc4018367030e090c42644cf86624232125c35f0ef902b6267868f0992302c056800b020a19b43fa8ccf1e7205343f68b6d07fe125a121c24b048639223bec36b0d6206623afc50321511c6600c8021005205640ab8745022a1c6409d875f0efa1ffc08f8c348efb00a401081590e3204ec0d18c8f18be30d460382bb051633e467a866d19f91d7e01487190032055c3a281150fce456c4324719862a05640108029034e1c623a2c1a703461874157472f8a5e14d40d382d105ae0d9432a471f906604143f0471b97260de238cc2d121ba0b4a389c3d908e51ab62f286ac8dc31944281875b098241d2054c35b042202a438691ea81531b84054835b2032084419a8237038a1c4c29f80d904b91c4e1ad80dd21411b861ad82110e191b563918dc28d9b098c6cf840881530cd41ad838b00161a4c19086910d9a1b8436a870d01521c4c6cf85f70b2a0772389c0010d220c142f8820307362052386c0e904b91b5619086d48dc30c8445b86d58bde097a366c31d000245da345cb5302f5198e13e90ca8cbb13841d59041099a11ea32dc34704d2409a321c5d10de118de83088530e9518be08b85d118391866134909a8bd311ac097849a8b5f193432381dc8b470d2c80986d5185508ce28186a4846308c411983248b37209441f81ab10d5163e1f1866721a215c218bc52905c209f428f83168b1b22ac8bd84368adf18fc3a8456780ee414a2b2c5a50d01151e27f823e8a8b196c79386548037006c7ea454380362eaa29fc01b183114ee00d8bbe8a73006c7504537803634f228bc01b0c6d134e00d8d548983)) (q (ReplayFast.packedGroup 6 0x204e11d8e2f086d203e1b090a0901b0cb43a5874d201a1be4801814902d1202e5f28e0289a70b8426948098d762fca2b2c6bb0ac908c600082308e470f9439145e98a0a17a2403c3371d511ab61b486ac900b0d64610404d89c231aa006c04d00191fce17087f287e70c4c1f9430f861e22da400c5c717051fe60008c588f5b00045b0469f8d3e195a269c36109a51e8e1a790be8ee7153c85e429b80020a6a3b8c2e51edd0fce19083f284131abc10446098a0616bc3544285850a1822132c35f0d66099237ec21116dd109e05e8c3e82cf1fe440081670f5905ae1c38e6b048a3dc20b3c337034a068c11b80b90ee6217c0d281a3066e08dc04f87ef017a230c26f86fd02d6059c17d82fd01fe1e8c17482dd1056201439e8771084d201644181d7057a047c0c7880e8ee71fbc4388331034a068c19b8237013e02f446184df02d61bf637e8773084f06940d18337046e02f4461809f235616fc213819711bd109e21388ce8f5b20043fc81a30f5a46ac11d833f1136027c3f7871f10be0d1c05e87fe8f5b20043fc889b0b9a230c42f81a3034a1fec3f7832d068e09ac3d6882b0fda0dd404f874d204a1be48da8870900320143fc81a50346226c19b80239002008a402c7f9034a068c3fd87ef034606943fd832d100a20f43a5874d201a1be43d6900302924012402c6c3101d200607482368fff00640108029004e478c3f684dd117d1fee19f8c1a8ff3024c41b80f7102a09ac41786c30e890f561ea883c8fef06943fd4745812620dc38c824310921fe40d287f7108a1d141b087fb84be09742e888da8fef1fdc41f84fd034e446c71f868b106a045c32287b68fef446c5f3424997fe09248c947f580723fe484a47ed89be478a2d8c5b10fd23d3c0f48f9e8fd307940f98f6c8fcf068c3f2c8e303ca07c46d043818702024a3f0c27721851f7e19692048fbb068c0768cca8f9b0d2c1a388628f97140420c47b786c20b6a3d7c32d09be05a23d6c71f11bd1e8e0d381a306760ab238fc79d0322090c47687ef0e3e0cb41ba874b032213fc2318853101d1e6e27c917c8f1f4654288452d8d6214b238fc7ef11ae0cb45f38191101d19ae0c8813c84971404125460d8ca2126a258c50123390f563a582bba01a1f443be424b8d6a1b720c1c6790cf641ea07bc1a301ee092c0c1818b032a0f5417682e70cfa081404584b10c1a0aec441460d812612ac44444b18126183444a43d58496149c29a86210306065404983d50e3e225a1eac0f703060b7c0ca818b2236237c25883750e964034407888306bb13cc8434341a1de1d2a0c1c0f70f1e060c17688e48307024c07b824b1136149c29a81a30c420f541a08671030e08140cc808b02b21b0c46f800b205e060c780866b06ba1f82335c4dd094619aa3c7c24b01ee024c29385350cc2188416f878f11362f7c1a483750e964034441908709f6233a3c7c80f032212b446f422182b208823becbff1bca464a3a2c8350ff220ec424472f900e464c46345198dee206a125c24b0a32064446f466b8fda21ac41f885b04d22eda28cc4ad0a322392258c349068a2002126ce8b1f4a0a2c783424b901e1464472851901ee024c125824d05e60654397866b0692069441e874b201a237c279817d018e130c42f86ab119d09361258111867a0442125c0f70126066412582df0e5e2f7c5f3883d0e961d3480686f911061fbc46b908723ee12c460b424b8e5e19ac0148019022a024c0cc851923ee08a412591f7069212a4126847f07561fac45e472f8126226a088c1a70346044415a425384a609247a2471f895a225228cc0930a32226a361c1a506ce19b228cc0f705da19ac17381870a32183404981990052008409d852f03460aec4008be709e620f443e874b09ce118c3af8479110e472c3d742bb81ee0bb433582e7030e1834014802102760d14634874b0e9a40343e8856d0ffe1fe413b872f0ff61c7c091880905761d7c40942bb84d209dc1a2868d23a21b0c15d8c888e5f1c64409872f09e231fa397c1a301d6169c102471f84d2082c6188c2d0e811c660d290568cd70ca419588328c1b21b443f898110160ca408f868b09f6232228cc0f705da061c173818b06ba20d441987e110820d1426e84ce86bb05640c5809301ee0bb41a0818711be06940d381a30b4e0814045800b064a0d0c19583750e9a1be443891b50fdd0b461d592012115093646a84af115908a642284a9107d0886347836b205d05fe73c8de1045a3a2207bd187012603dc0bf808b111105fe11080ad01ee05fc8c3907b03c6069404580ed01d622bc1148269109e0984126825d0bca21e41b388b910762012114c1a31e863de46ff8d851c9202442f685191efd088605680f702fe461c83d81a3011603b40758221109e09a47a18d851c92094c2f68f7e8443069429a826109861794818417fa30e022c41c40f7815a024c07b84af108903de0bf822901ee064425784ab11b903de1958117230e008407580ed20f6069401481a7027a04ec26180f705a6188c328824306ba0b44257822111d50d76257880c81ef068c1b280f70ff609a46c285f31f0503de1a1832b01ee09a4168c86309fa1a2a07bc0f7095e23aa07bc34301ed070e5c785f1089905fe8c380eb01da070c0bf8229895e225a0bfc4af05ae06940d188810cd609a40bf885d023e) (ReplayFast.packedGroup 6 0x1fec4388115033203cc111828b0009034e049802703c6088417c81a300de07d407680d30a66149c29a852f108612b442240d3834a068c81140d1804e078c0d1806f03ea024c11080d305f203ac07691e7004e068c03781f50042024c0f1804f04420be40768019011a0f4c08882b9007a06945b38ce301a2001412686c1104e1a5434e85ef068608b470286311c0d034e01381a300de07d4010809303c603b401e86af0cf6087c0698019011a14cc293882104e217da069c027034601bc0fa8111034a0d84222406f8222024c11080d300de0d8438c86c311421fdc4014111804e078c049822105ee00f435d867b05e2059c03786c30221059e0498221004e078c17b803d0d5e19fc17885330a5e06940d181f501d603b40b88307053a097486680930442009c0f182f7007a19fc0d181f50042006404681670a66149c77e85ce82e3009c0d1803d0126078c11082f70d5e090c33d82f1034e0ad407f8171030509c616885ce8307059c0498221004e078c17b803d0fde479435d88df240a226a0b8c021004e068c01e809303c6088417b867f03ea03b4034804f205e069c33d82f1056a03ac0c18019011a059c35786750052062c0b8813b04e20db41bc82610e8a1d2c2e885ef0fa20d0c1bf84391046453c002822d172d0dfe01381e30126088417b803d0d5e1aec39788df08aa233a0b3c02703c6024c11082f7007a19fc17881a50346087c19d816721ce08da088c11103310d0e01381a30ade3bfc0f48f4884e3024c1108877007a009c0f182f70cfe008401481a30276200c08f8ea31d6207a475e4093807a009c0d1839b0be20d0c049802703460e6c13881e3003200843168ef51e863e04046840308020f4c7ba8f77223e01b488885708687009c13080eb0c5909c601381a3073600f429785350ce617c413887191b3e0d8432b427184e2024e0b3806f043e024a138c02703c618b40d1839b0a5e149c2d6840108060f4c01e85f10be63bd47be8f791efe3dd47bb8441083d01be069806e844300f40138093066e08848d585f3009d093601381a31e063d2c0f48f9c844300f41bf838083372e6426681ca8307009c0d18f93000e07a47a2412983e236a207bc1eb1b3903ce01381a31cf23a040f48e86807b00f4049821f01e6009c0b387dc807b226c01e80d3804e09b40b3406f804e21341338166807b009c0f1852f0a4e06940d1803d00de3e0c06982f905ee0a7466d8cdd0b62332c16591410b5a1004164849c80df01bc01e802703c614bc29381a5004200a429a81a320863e0c06982f905ee04f4152829d0572336c7838f4f0b62332c7c882711d8215142ba85ad226e3e9c1e98f89091a0f3a069c0270b6200f401381e30042068c2d2910f199501be7c18159007a009c0f181a500de33748a1406f807a034c0378027034e0d8c16d86770b61034e01e802703c6006401481a301ee0b8416482cd026e045466e8f070b62332c7d3882501a6166c2438f9081ef00f4037c02703c60bc415282890cc2009c0f1802103463c1c7a785b1199601bc138854b221e10047d383d302523e42056c149029a362201ec02703c6006401081a31d163c1c2d88f83199600f405686610cfa19dc1388fa70516152c2ff860f0f721d8404683d30806440c7c440ad804e068c6658f830b623d3c78381e30a5e149c01080290b5a44dc1e984011f123e4488f806d0aea1d6484c85b9078215c4760848522923e9a013c82b01ee068c0138337235602b41c485f3040502b6013882b01e620cc0d18cdd07020df41d340279066060c056882919ba20dc3f7819902b220ac07b81a3084e066c745802703463c1c29385350c4220e44384027905220ac07b8019034a0084013833b204a14ec04f83430ffe226a0cdc1831066068c05688291e0e00644158837105e149c07b8427076e3e240208199043e14bc0148535022a0a2419d883505be0a9411086571f4a3e9c2ff819a830720a441b8199015a006401486c1049a060c110829d022909364148837033202b441580f70a4e006429a81a30d8220bc2138221076e0cec4ef4183905603dc0d18203040217cc3bf40ad905602b441581a501ee16ac8128837034621c400c8029022a08ec4198527049a081404580eb0b9a0edc0c18e091f321fd42108f88830720ac0d280f70b56409441b8019005204540c1847e8feb20cc41580f7043e068c7cf8e091e0e39342a087f4849b20cc0d1867f0cfa093241cc28b1f4916ae41b882b01ee149c00c8029034603b405e8201040a0bb42d5867d022a0edc23f4837905603dc0d281a30ff520a60cb8829113520d641581a501ee40940d183a6906720ac07b821f02cd20c631e8b8e905f068c3e6c5a92391090e41782430d861f32417c8a106ae0d5440186c3109920b65f1808c81e706940d180f3012520a60ca871e8feb02443fa48278d8238cc17b482582ae0cfc81748238a5e008482183ff23464622410c5330a5e17aa3f3c7d1201a13f43f3817a8f970da43e547e7a2d21ea2316c1a311c61f9c316481f8a72139c10690108f2f17ec2d985fc8a7f1aec3cb40e3838a14fa070c0e301c200ac29b90b29033169c3dac2070092080a20fc41f126e33b22a4c5610a911e9e3da82270f4d205e26384c52116315c0e542a3854628820a0c017002605020fcd07d03f22d7240ac4f11b61))) (q (q (ReplayFast.packedGroup 6 0xfec1f78dc4846707741194821895a2bda40fc503233120462fd85f90b26034a30dc61b0b3a1a22405c2151895072e08581ca8fef1a743fb46ff8c3e1bfa03cc463092e01e487f4803895a2cba119c63d0d5e1a042d2823290030d2c1a289848fff0d2c1a38a6a8ffb0d141a38a428fef200410445278a06149a119c4630a0618f43af86af0466408424b47f59252310c53f47f1865a255a370c04b1c79056e0ad8c7a81671b8405980268fdf13cc88645b78b6e42c23eec1390262009a0b1c16304791f261b585c50b96082411187c18bde2e3a3dcc26b06f10cbe170832e8f2b0b7c78b478184fa0b6a370c6e1004d1dfe329864b0f911d1620a804e852f000414b473386960d54520472f826a01bc0ef809c8e3f3b2c0a58dc08e3338bc51084788e273b640a58dd88e03039c26b43db9f5a37041ed8fb48dff0ecc8fc46e183be1d1a367c02508d6376a366d1ed152d1b2e0eb82bc8d9317945e146c7878e101a094c1291de51b0e8da8a9a8cff19fc068825e81e703cc2f082388a3b0b7c32c41af865a0ca449341ad835a06bc28e42838506009a1c8c46707211ae680686ab15c91ace35b91988d6313cc358451d8cae1472358c4ef134909ee13d87408d3313e46d8467f8d2241ba0a9c1530d9500460a980108a3b054c28e467b82a61e5232bc1530d9118de0a986c68c630d241a3896a8c5b130c0758206861f0cdc1c040c186ce05642e6833b04222a1c71b8baf061e03040688beb0d991606202858117350b261d582c88c1f17345f1460d869a405a304c4ad166517fe35e83968b7313744a645b1a25646d22d7c1d704d63d0a2d5c4f108aa104435580cd0bae3efa2cdcc77210d15ce2eb8db08ae30d2c1958c2f04d21bfa2b7c4550bae4702299c34904d236ec35545178d7a30042d285fd1e3217ec2be80d2897309f416f8c24872304240e543818d7a41c21b6c4e503de0ed479143178412134a186c6af13d90bee299802882a70c5c17d851711b20e040a942fb89460c5a0a9c15311dd05b62818307061a10648db822282a70c5c25688e7062e05b426e81530e0227241c8816d062e13740a9870105f605a407f836d0ade12e4439456f86a222121c9c61d1a990e4618b84ab116a0db435e839307220c5c0b686cf0faa13c42a2c6990a6f17445f9436d862e13c40b684dd07260e44367878d0a16054c380836d094612b44e484ab11262264434888b0c3a353429b888c86db0c5c0b6839307221b3c1b645398b3e17f229bc455111d12e630e87c082a705b418b84dd02a60e4c1c8868d09e212e229ac217034d02a616e80a88a6711a45e7452f88c6141c24d45278ca21ab20b9c33f02e505b60b68317862e2382222c50500de06221c7c2150426376a0b6c7f10a2e05b447784a311b20e061c0838e82db145c222816d094623620b6cd1f10e612ac45a846306ae0554278868d07260e440c9889d23da1d2c399885309b6131c0b688c48a2f12b447344d380de3c021c7c8d904ca22721c0c63d0a060c5c470838f07221abc8cc80a1089a234443083810ba2204427780cd08a2413c0be44c18bc20282246c0db01ae009a222c18b10210b060eb82c08847464c2238bfe8813104c0144317862e22d42578408883f13fc87f440991ce138429f831711b2129c45a43d98792414c28f8013076d0f3e1db804c87970ca431b43a789be133a1c0c34706921ff21bfc32d22da272218bc191062e20421b6c74d18550d8e09b86511e010cbe13e88c0862f0c5c197820f11b10d0e27e869a865f0cbc4778501062e45ba197c4a911ce048460e85d110110c5e18b88d909521aec4734317862e065c44e4317862e23bc27f832f06830d0461543178d62239c25488d9062e0cbe0ca87f0862f118c35c889d0a020cb418b84fb11a10c5e41e874b201a0d243459087022e183444240c581160312182c5051fe1023e2c0808e860312b45734249a01a1f4412442d19392327c80b42cb998e0592164c5a5081d0afe70e880a853b0d84171919a8517175c37842718b9a40e2126c18d0d51090e24584871d85090606f826084731acc353422d83222662114cec3090e3b22004c009103d038600480e084470024304422180121b82106c0090e25082600485ae83eb002418b41ef801215ca00dc009003507760048538834f002429b41a58012145a0d1c00909a5061e00484c083070024211417f801210220b8c0090411059e00483d8822300241e540f380120c02069c009065d03460048304815b002415f409380122152037c0090481015e0048238809f0024106403d801207ba015c0090f0100a600481dc804f002401540218462074200cc0570545002601381a3007a078c04980190cfe01bc2f981a504420be48038009022220a401081990be2209c07580e903021b042838c5b02b20d8c8a08229015a05fa010c093004e078c110803d003219fc17c833d003200f4049867f004e078c0d2822105f2044441481571e4e1b0200cc0930442009c0f1801900520be4010833d0e3e226a010c019007a1ad4049802703c6088401482f9034601bc0fa804f022206940108b6701a21c7c4508897100603b42868d1100d2224481782cb059243fa068c195003100a6088809305c2061a00cc093044200f406880d300de19ec126811105c2009c0d181f50032069401480eb108e) (ReplayFast.packedGroup 6 0x19ec26d855b109a0d4c18b87ee870f0d543f780c7070d1c962e58ba68d43063c4dc455b89b6010c35b855b109a47541aa86f10bae1a8433dc18f0cf51a860ba84ab107d1a2e0c7896c8ab7010c35b84db031e21348ea84f10a161e2c2ad867b895a12ac4ca455b86aa094e1c487e6848f156c1298e4b048e39122ddc5bb0731190e2ca85fa8c030d5432186008c6712b44d346019fea3e641238f688b7716ec192456d89de0e7a2adcf971ece091473144858656289a230c0af10c100862ad8020883b1374406439f89b6295a153c6b7108d0a3e198828e852f0a9c14b40f38a5203ca11fc6bb19e107d62be86a083630d2440041a586c207d20bcc3490d1502861a3834b069225ba021c0a102f2010c2558afa82f30284021817908ae2bf2050c17908b2010c22a8b048087010c590823f034a010c4d08a6506921aac806874b23da186441e8777151e207451340438ada08fc0d28179104a1694050845514d22cf40218329065a2a5c68f894880871a3422a88cd069213cc0aa866109b6121471f8ac50c8a0c8c54b91ed1b621a2c3a5874f0ea617542e9811d0232052c0a4900d0fa205f48e880c9049e1d0430086330f7a19ec31b8461073e06c4392841d0085209622a89a88fff12b4515465b895a251a0d2c1a5047e196c590830d031613bc3bb8a650ae62cc23bbc32d1281196e0d288408adf0cb46d841a582f208fc2b6818b08aa252422a84db061a1ffc267832d0b4a29a454b8b3d0cb618542788a2d067636c42e881a50bee0f14069456d82f2104622a885a834b118c18685051fe2125c0978135034a00f441c423f82f22b84119c45515d105e611f817904661ddc412841112da13cc1a4850b0f261b5c8f6856d1a3e28fa2b6c23307711046412856d104a25bc20888f68adb13cc28587930dae476c4914379895a29e2119c179047e08cc26d911d1662311459042338ade0d1c119823f0ada13c48e0850b0bae1e2c3c986d706f213c428587930dae47b44ba8d1f09e2142c3c986d7185623f22b6c56f068e08cc0bc823f137213cc889850b019a1e4c36b86190f7247b48ed8957153228bc08389f4846705e411f82330ada136c4188c4510bd20c626d87fd895a267a2b6c4db100508ce119856d2382175c42d437984920de22b6c179047e15b23f9c0cd167915b62b68795895a2cea2b6c4ef0a161e2c80686ab098312b44db423382f208fc11984db130e2b8c6228ada846708cc11f81792342142c3c5900d0d560c02119c23f02f24684285878b0fa22644617898882f31ddc11984f3069205e4412850b0f161e4c80686d702f6045c2b691ed077229243f98a3e877312b453b417984661ddc2818795098218f43fe84b308c61d7c08b849716420ee406681788ffb13cc889850b019a1e2c806856d0d5e176455c44c190ba13023cac4db09831ddc119834909e6142c3c5900d02f6045c3c986d7222603343dc84c10ca20d94366879513e51306279850b0f1640342b69113019a2b12119c23f0f8e028635780a10982177411947f5811610323e3c4ad13691dde2b78a508eeb1e2c8069087155115be88b823f0ade142c3c5900d131e1aac574456f89de13cc4c4444fa22e2b8457c8933143a13c43bb444b9cca0c5e7b482451f3108fe227823f14ca2c8427783170a161e2c3e88c2f16610c5e0c59164847f113c532844f047e0c5c225830d10bd112e27783470a0a289c19582690c322104840874b0c7a20c4259877508950c5e227823f031602bc1a391650ade13bc49e84cf062e2a2a2b7d165068e142c3c986d70f7247b40578a8f10d227ba227c23f0316113c26d856f10ca248c26d84ef14ae1e4c36b8c2b14f515be2b78949068e136c1968b3d09e247c22b7c34709b613bc2b78a570f261b5c3e38956889f113c3fa8a6909b613bc52b878d0df2248c40d8a088feb2f7c3fa84ad061a2ce23fac34709b613bc5bf8a56889f136c057844f0fea247c1b187fd099e0c5c51e47f5861a136c4a48347015e133c25683171529113e26d84ef14ae1e2c3ba844f0f261b5c3c686f90fea248c4e480af18860c5c51d47f589b613bc52b878b0eea113c3c986d7068e47b405787b906ea0cb43fa890d10d31f24620486786564182432c91f14d610462788c3d0a150a2e2568954847f2ba45288863222e08fc23191bb154a0c3457185d714c108fe88b823f05162be211fc41109de141431e88310ba2295c3c58775047d112e2e8823f88960ee411f4863895a2bd2057c36b016a02bc0748444862f0cec3e48861047a07140e38213042a0c5a227c50518b6338c2e8844e85170d54145461986561862430c7c90475113e063844e90bf12b458f485d89b6210242dc4ad1671105e1a283471491086e20b821a89ab135467348559f063d640f58dc083d307a400348478bba211a0b5c16b183d213e2e6905e909b12ac2568a5c889f13bc227484b83be08da424c5a1005107a67b281e8908f0d7c11148458afe20aa0f4cf4503d23e4a421d087148d21062568b2c907f2ab4581899310762c1a234c469058516d604c85b4907308f42fb8215240520de03880731fe10a16234864b050920d600084d690673d3c7cf81e91e0d20be7998496905717ec3cb85ea905319dc2fe4387870e1bc2413c23d0ab608da241c1390905209626d8a64851f09dc082828e9047)) (q (ReplayFast.packedGroup 6 0x1a3c0ab84e706ed043e31e8bc30a06118c273875f030611f424b807908f2043c73f90b7075e1a14162822082fb068c0be824905aa062c2b184850981068e02182d509de0aec086c64506c2055c19e82e1034a09f430a868b0906354401481310346348c0868027055e085c14b42bb82fa092402182d51662062c54790910e960aec4d0456380860b540c584ef0d92010c16a84ef049205f405f84c10652347c54744c1957a268471f8b30870f0d245d1424982fa092457042d5808613bc364817d04920b54598916515c21ddc4a0834b09e20d9c06f84cf151e36c48f185d1013e46a40778445009646ca16ad0f70493064c0c78043098205f416a894309de45942c48a9113921bdc8068387134613cc8438abf04922bfc22b8b2285ab063c02184ef0b1205f416a44ef82fa210216ac94113420b5454785b11ced0e1e0c984ef008605f48b286bd0b1213040c783871346250c54884f30ac50e1e278850b0f161e3480686f90b6e0e1c8438a7d236a24aa2dbc8fb139225ca277c17d032613bc26e84ad127d13be0be80430982063c40184f10a161e2c3e8900d0efa1ff2119c5d10bbe1a6c0ee864082fb08cc0be8043089f179412043018b6e0c041cc4233889e1154119804302fa180459e84f102fa010c0c58bdf1b621744120444f8466010c0be80df19c6062c3008bdf089e2cf4277839f0cde2b4a227cbdf0c8508ce0be818f0466010c0be818f0316180422746a18f1a15b233fc34523c5190e26d84f123e5180606f83672141178e1748ea8862f178c130425386c242d2118c5e30c8505f6021817d0462094c26d86c9104a142c25684ef134d094e26d83168463094c118817d0d42010c3e386c90f261b5c0d891ed1a3e25e21bbc75f00f21b3c09d423182fa010c11884db0a4e0c5e41283168463094c3c986d702fa1a8402182310656149c83089b88463259c05fc36102ae0cfc10880b90ff640b440780bf0461094e0be8253131d0c0610c825e8213043c084828381b2037401340bf817e036406e828282fb1a84129804306020ddc0be84f30c020e7c1a48d1f152e1bc456246018f1640341a487930dae47b427990871a3e29fa0bec4f30c8a05f41cf86010d922cf2300c3491a3e0aec3a586cc82fb0d24279878b0f26403436b900302fa47b408b80c70d16203c0a1883c86ef13cc1bb839f15d10dde364867f15f10c0618084f300860ddc30085e5069213cc3c5900d1b6605f21bbc043060213cc1bb86008de30ca45d1437786ee1e2c80684f3210e12b4567437786ee12b45a54377869213cc15d874b0f1647b41cf84ad192e0d2455084b913e20ddc515430189e6094c02186f10a4e1dd418046f184a61bc441045db8bb60a5c3fd46f18086094c33f830189e60e7c18046b381a20982350c25321ed1a2e17087788cf70cb4481441d865a107441e42538326094a32dc78b0f1a403437c90871392206c50545459392206c508428b8df219ea129c28b04ca010c2a2890304a616244bc91b50df21e341cf89a88a8b0a2c13280430a8a255c2c484f304ca2a8c8da86f7201a421c56984ab04922c6a2a2c28b0086151435e865b125e047c2558c1d0a6e24ea32dc4f30d7a0e1c3c5839f1291151627986bd0b1209941ad84db0c660c2c108903f070215141cf8ac5152e1cec4f945458f1a454c2a2463389e60d6c26d90930dee1e2c4e4839f152d0a2e319828b095a2402145c6330086130414584f30c661a2c1cf865a8d17010c33fc2bb0f1518ce31987c68cf7272440d89608c67010c26084f30c6619ec345878d0df219fa345c39f0f2919fe40d8a388cf7010c26086330cf613cc37b878b10360e7c3ff467b8576010a319c4f306b6136c10886010f16424c3c686f913921e2c806908715a602a45514601873e216a2a2c78b0f1a403437c90871392284c1c38a0a86a3094c1cf84ab135625f44c983510a89130628186b2882308448f588270cfd0b5608b811f157a0d6432282e505aa0e02124c6450821010e1248a6500860924260860104922102260c04304921302300c265166113060c78b21188a2682208c2e51801092620880430c02087c124845508b2216c13286bd09822c1a208c6950086180410f824908aa116420886bd09822c12300c24908aa010c2088265167a010c124845908aa10440c786bd160a28b44d48bf3061e17446458ac4898316948418a0d1055127635b85d886f312ac58d43178a16094e27784f11355092618b804304a60924345425380860c5c12484db04a6099435e86010d41094e02183170492136c129818f0982140c35b800f054e167c1d7844b01d6103a129c3550de2175c0c786328493136c279850b0f161f44124825304ca1af45f985d1232629ea129c24909b613cc285878b201a094c1bc86b70bb219ea129c24909b613cc285878b0fa2403473b87a9022e188c24e82530cf713cc256884284a71e2c3e8900d1cee045c8c985d104a617ec200871284a70d5c129424989b613cc285878b201a0d4c35587ef018e092433d86bd089519ee3ca86b70895092627984db0a161e2c124860107123de22add00d0d562cf218bc31722290e1e1ac82e520e20c243d5431780860c5c26d82650d7a0e1c2ad818f095626622adc2650d7a0e1c1aa86f10bae063c2558992870f0d4c3f780cd070e12ac58343178086) (ReplayFast.packedGroup 6 0x59c255861d1a9a297a246c2e919ad0cbe030816710b243da110c52b1ded01860c7822100c22a0a0eac2030f6a075210ec4e51a56118c30f83b3043a4504240422180c2059c110818f094612ac56b839315d901861978061147d0cbe2568061065e0db62518a9c865f0cbc030830d15410cbe1978061031624a2197c061152e2a8c19685de80c312b40b38061065e062c491432f80c208d4030832f061a29da197c06106da0cbc53b436d80c20db453b80ff0b550db6525832d198e4012030c4ad00c1043e19d85cd09223f942fe82150aee17aa030c10f00c105c62468170821f059c250836d021d04b6096827e86db141c34781591a56105420984630dfe082426980790bd2044c1b644a182e21abc246c59d00df17242fe406182ce15b405e833b06de14242e68fe517f6136c39283190626085410985e70bd615f42bf85770bfa1b040378061094212340778c9b0311128630e846b88ce042c83c406f888a01bc250846b0919179e248877b0d82164c33986790eb600a22efc5d7102916de25584a316360e4c5a2456d831615b448c89570ae225222b6cbdf02ce15b451c88150bae28b22b6c56d1696128c1a382690fbe03fc2d5861d16b612ac587456d8c32128c3a587d1185e2cd459c84ab0ad916c631c8f248b57187469a456d87262c122b1c0bd0b9a204a2a2c349173d102602b84088a870fcc12f4535a31614542fa4409886e41b41d9840886bb14d4411835c8a6b0fa41fa83f71b8d145e03a90670059142e6e983e31b9113be02a83b689cf0224042802689b702d45ca44c38626085411144838afa00a222cc01302290966066825888ab03648d4415b82b607ba21ccc731dce1f8220cc26d04d2273a1aac1ef073d095e1aa8256873f10dc21c83b5082a009a181c66505210b6e066871a845f082c30c8727045d06868a682da833f067c0d0874084b30c0c12c437389c211f20c1c18316c50d961a3826b06e504461b2875108320444324864f0bba21242fe435186a20f221c0c6f906ed0ad613e82b486ef137c8dc435d9f960fc46e943518ace0d421acc7690da90d462bf8260867b103c2bd8406861f3eb470684211f710b161358efb05810a2e091812112f5083628f85e1041907162f2879082cf059c02184a3164d069619483708347077434041838e161f646ab41678086060c0b381a3034a0a2c25181c50bca28cc3dd832b18d22b220e2ca330c3229ba0d2c1a3034a059c0c18043038a0a2e3a987490ada128c59a41c5982a071411ac4a314dd0716251834723da1ee433083811539069602181a5034607140b381830086128c11a850705161e343c986f90dae206c2608454852f0d1c8f641c58086060c0b384a305761abc0e28235935e10744a641c7824618320b3c1c7031e128c11a81670306010c0c9870f0d622cd41cf878b0f1a403437c82c511fe206c4b2425387a63bba11ac4a3046a064c0218aec846b010c11a818f06ed08d6284819902ce060c02184a30d6208d4129828b8ada2cd2129c4db0f160a2c80688ff06ba24b211ac35f046a0b947a3423589b608d43c686f90a8a253211ac56d0c11069e1a686ca82cf059c0d381c780860b520e2c1710b3a172c2fe41a78946060c021835f0bfe0aea0b3c1670086069c25183770316136c14b8358834f069c60a8182834f059c02184a30326136c0c786b108b21e2c3c6900d0df20d4424186ab061d059e129881d067a094c0c190f7038a1a3c19d8b6704260d9413e815917f2069c15a86170c3e150c0b385e1171d069e089810b034e123411a41c58d1e0cec5b3821306ca09f40ac8bf9038e07140b381a70f010cf6129870f0305094e19e80bf04a50dde25184db06ee1be43508ae4872b08540b3433d8306010c12981930946293419e84f3072a1ae43c542538306010c1298507031e43f4260c6af1a4d094e25182530d620e561cf860915ca0cdc1ca425389b61e3437c8377066e0e542568252890725144e48a9286ef24c44e48a8084a71b0c4a54249842e094a050c0a123d9060e021818309460ddc124804309e2120c4338a3288ab2854621891486ef0ddc124804309461152242c18b13691156278845509071d4c3a48459873e2cd222ac81d185625321c0c9f9020e2d021bbc2490086128c1bb845516690dde27884db0a161e4c36b909115390386173881901c2130c29a8e2486b3262c3728aa686a32914843896a861f23fc4e489768493010c12484a3061d0cf60c5898a861f064c576429788aa2b92124c0430492068c14b804303490a5e14b82d589462bb214bc18f067a128c5a289b10d7a162426d830f0516142c22c829705aa1f541a8428b8f1a196c145430f8b120e04185830e867b162410884a3061f2d1431989ae85a72ebc06842bb895a2d02124c04304920aec0c784a312610aee25188ff129e24842d589448493010c0d182490946063c57642499362060c25182bb15da12ac4d786bd05aa1be4169824885ab1f543829193210e17445f98aae85a7136c37c89c9153a2c341758516858b421c56442bb89b614240cc83590d7a0e04172830f072e0c2414b87d505a6188c3d4869706aa25aa14bc6f90a89092640d8a32844312b40c78af4834b128c4a641a3808605f20c1c4a3168905f6256810f89462d02021c4ef05aa010c0c5817d1786179c087863d0a06)))) (q (q (q (ReplayFast.packedGroup 6 0x28403c804f120626a41bd91b48143003c027897900f213c402780a10326263a050c3291b62175c4d44079809e00244dc404f80f2013c11a84f3014213748da826314d102860278923009e059c2518a6f0086445203cc04f001229ea027c00f009e01e4622841d15d22a5c8da84ad0dee2ce43e884ab0d7a464c29b8b0480f3013c0078009154646d42ad86f6809f013c03c8c45129101e6027800912ad013e1a984f302aa003c0b38009032602ec027868d188a128c5748b35152e23342318329014238fc3a581791b6244145628117023a04642ea85d30192093c3a0827900f228b40d6822f0b7e2fec42940798fa21ea431181670176173419f84d302c5013e0c9835309e6003c0048af915460ca43f99104808702ec0b9400980f60024021844f00c1010e00489790946013c0b3810b09e6002402180f3153a1bf42938143070e29fa027c009046a25e408584a302ce00240798a9d0a062a5c2998a11084e158c11180c316de06f43fb821300f2013a085c00900862a0a079c979083a24a2004c10b02ce1abc0b880f30216059c251818b0176075c1948009041a05044d783871591075e085816703ae002631e850302ae1a3c2318d2b092e104c20a80790012013c2bf915509d105ce845841502e5042e08584ad090a010c2568af5065213cc4288387107a2d04567874b0a4e07620b9c2b307560e4427386c7009d04260b98109101d075e02182d48217075c256810b12a6128c2678b41068e0d1453b8527159d075e021886281e743dc021c193031e093413280f300f61adc0b384a30ee20a0421885b9059210cc21d8635047217440eb82350086283c549850913a5075e0eb8921122a114c48541d793f2075c50388d31489093603d82ba80871adc0b3824d094625844bb85d900860a5215dc16709461adc15d85d92322010c15382f506a217242fe8553086e03b442a914a8417184c28381dc80df01c409e4043a322010c15385a100dd075e4fc8a33041606ac1338ee103ae25fc3958ac08447202c2698563084e06f4111424d866e0ee47f280bd0b9a109c216821517f617f41c5824d073d10ce17785a703aa334a164c057094217e214fc5a501760b241d5908b093e01cc3a290ac841b1abc3dd84c10c7e08342ee8bfb03ba0a7c02b44318b9a334c2b1434d8e66294c1a68aaa8847136c57343b9909e158a1cfc5cd077212421b2c32906c908be134822e872f13941cf435589ca0d521c9c361233501160228e4086a3172429c432f8ac610ea18bc0b509850836294820c81e7147c079400f8512003a15fc12f0e5d0ade15f8006852b25644b8823503ae099c7a742818d5e179421486350ad9098e37b86f923ae092680687d1084507668068a770d562ce20e5c7c1089906164c189b90ed626ba0bfc6af233105f60ae8248821713744a940dd86c208440ab85da80f7059c42c807b0512003c2c4817d0512003c2c4809d02fe03741d5810b09ce1b1a0bfc4ad09562c5a03dc07b21ed037623381ca816303743c2409d842e036420a80b10139050627686b0826731246b1412d9a9a0a9415940c1906605fc5c44087898e12ec05b839680f7059c144800f0182059c144800f09ca021c30e836702b201ec17082ed01be0cbc0a08481025a062426284c9062e11f407086ff052a45041d583f31e3a19d433b85f5086203bc002846b026605fe3f48832825b05641b3861d05da0b8406f832f0282120412e8321226a076418b80ef030a0384215847481c313948fc92010b2610ca03dc289001e021c30e812d056e05fc06f85e706a2038413f8281010601ea070c0df0b4e03841b3914d04ba187418582b103b2081a099c457026504b6144800f010e0d9c30e80df072604b4268832f229a097418585b717ae0ac41318d1888af115c4f9459388ca015a1acc3590ed21c8c381449f87561012240c4e505260a8401088ab093e12020a0c4e5076a044c0a08e2d090111ae0f484ab0267128c4f0412d81be09f4096813305030a0401343938bbe0972197c32f06bd05fe30e836702b214141c9846b001605fc2c98d2a8beb19d441445e99db212247ef45e785da169c04582068bc712f486f435f81be0d9c6848135025e1114140c1ef06bd098e10e8bcd06320a0462382628b6f0c6418585b68bbf0c641858e9e8b6f403c5e642d386ce05641088a8706760b4c61c45ab9f3237c472640878946021a2ced1610051021e0c7808682170acc197810a8b271054222410b8216009a2bbc3350bc5021e0b38289001e0aec06f83671a12338c09a812f03de0d7c0778445010e012402382f7189a097226ad0e903c1130e108833b22750e5e077804b08690d7e10b8746865f118c734421d8a46147c32f400f8946003a087c0bd0c1d003e197800f05761af417584ab0c3a33c4586400f846a0cbc1cb8043001e043c2568577188a2ce2087c4e508c60bac35e861d0f66043c8e786890b4e22aa007c043066a1a3c1af86b70a06003c66b84c3054e17242fe855309aa08722bbc4ad0b6e2d2a284c267113d0e5e19785090d7a010c1758335072e0c44269861b0c3a2f342d386888adb17e42fd852b8b26015a284c0610f8d141e02b9000891b0cd424644c386763f9405e87250985136e6228af689a70c4c1838fe489431774014859d0bf90ee62f585770bf908d651f83b9046a) (ReplayFast.packedGroup 6 0x293a0accec5029636e20a7cdd9088635e20a1c14307ee0fd41ee8dca8287142c1fd83e51fb1050617c833b056904d61218fb2825f3124879410b824224c2071c28b023e267206dc31f071d02ee1968be6816f189c05ac34b185102ce05988f50322058a059c0b312220d240b18bdf17ce0dd448a874b09fe118c429879d123502ce0cb8162815f362c0a68e70812f0c7400082ac80c309dc082828c80a70334131400f8b52081a004c36b0a0a062c0c78159061a01840c48135025e003c5c781cb0d5a070c2f085dd00a6025c004820501da0e5c0a0400985ee036c1cd80ed02d205c40048d84812f025c17b80db01da16340a04097815e03bc103809705360bca057c0ed009202bc05987a1086e038a059c1c105f502be8cf855f0b39014e282800f03960dac0308189025e04d40c58461015e03bc02481df01660afc11e84cd097e0cec86b805303a6022c1e6847a80a715840dc400f86d614140308189025e04d40c580bb091e042c23087c9015e050c00787250392157c05b400f82161f2423080bb091e0dac28280610312191c09a830d0d1e0564104800f042a111405a85bd00a618848e94143a0c61584007410b86d614140308189026a04bc085864d0c8e08e40f78057072d042e0c7818b0215050611c810b846a05cc26f80a703b219fc10640e3847208d40b980a703b2105c3f640bb86d61414030818920ee045c0c7830d0bca1a742ee820901c60bcc17b85a103821184102807d0116035c2fe855708fe03fc0a786f50e9e0c6c0b981d70c3202ea071c5dd04121a741b5850500c2062483b80e301ae042c20285fd0aae1dcc238410b8b4215442cf847081c7177410485e50d3a0dac2828061031241dc0c7830d01ae101c06a85a101c612bc10d40d78aa615642fe40d586b2081c661814280c3063c186836b0a0a037c0758141195e070c32380d700c2123c2ee820901aa167c2a9821b0f620f6a030c30d0282070c06b864706d61414657818101d203ac34e85f30216059c030869f0f6244e41e98555029636ac6b98dbf0f4a36f20a0c1810a5e03ac18680d7040e036e661816681af06040c780eb01ae036c17982f70282081414982a1037e465c0134141831e0bdc326810b830216a43d8830481c706f4109810b0b5e050205ac33b064a14ec07180b503cd086e0eb80bb028616bc10d41e7861232aa0edd00d0d5604da0dbc7af0471016e299813680670f9401981e700b6152c52a81db0db61b6482c8755036e244c21e87c48013002420c4279801230ea132c00910ad098e0048a74849b00245a3423980122caa11ac00912a108ce004845e8447002422e421b80122ac2109c009159508360048acc8417002459f41d980122bca0ebc00915a906f60048af0835b002454f4173801228da0b8c009138905a600489d882cf00244fe41638012245a0a1c00913c5050600489fa826f002459b410b801229ca079c009136503660048b12819300245a440c580122c5205dc00914b502de86b847e8143028456b84a715da002457980a115ae1384257853f15e902860048af3014202dc57680c9018a2be205bc00901762bcc29f80b6819300241ab8ae909f62bcc05b85a5032a132c49987050e121c2c37c86d30fb2032452880cd0bae1e0c24c862315520c8c54189c90966121c22840c98d7616944048231046502de0048af3018a2be405d8ae915ea02dc49980c915da13fc107846310a6311441d86f30dee1cd45288aa9021604dc06380e901d603644ee862321fe1f741d8840f08f211ec2d485f30c1603fc029811301e504de359800915e613fc32590ff22c2045c5418331020a05946a0814e821702ec2cf83af237a103c23c847b0112022c076860b0c3e288407f80f393b62a0c11d82911439032657a80c51a222be2062c0090f3a2bca05dc00909c22bca05bc009032a2bca050c191131d01ee3488693005101867598ebb03d6362a027c3071bed010e19c8227045637ba007c69d04360822004c07b009e063c0078167009e0284251804309ba0184004897915462a7450884f306662a5c131816901fe0acc05d404f801e059c02780df00c20db41af80b701de022405dc4ab1511010e03080431251028605e827080c3018426e8009095a12ac8da81050df21d3405080bb16362c14278909104c62b5c0c789968177059c27286f90e9a1bec39c80090756043c6a691a50c1602ec848820b09e22bd459c818f04c626d205dcb4b1472031414889fe8143128c0b38009168a2d045869091018a1694576832f13f21af4060406182ce010c25184ad095625344a9893b09ca35341d58061041501e62e1900080c30f142cc404fa1ee010e0b3807b009e128c2558a9d00862a22027c18b02ce128c02789af008612ac4cb404f809e0ca400783d50012059c030804306f10186004804f10a22d12027c19302ce218c14f84ab15ad003e0508079001e018402780bb019242443a686f9236a248a064c07914a102ee0278079001e018400484a314a629c449284dd099e292c256813714f219147804079801e063c03c84f1001e018402780bb065242446d8874d0bae1be48da894881871c5c2fb40bb95d230bc3ea86f9236a24ca050c18f001d01e6007818f0012003c030804f00f20a5c3a686f9236a255a03cc00915f1013e0c5800f809e25b4027800f12f2)) (q (ReplayFast.packedGroup 6 0x17445f984a701b102c61068123068a425c6ab82750fae1f6c37a873f0dae318c1b880a901be0b4c12e8173061609b40b385a705da081c158807d0da102a613182790c322fbc0b9407f865a08341058123068a0dac247844d182617843118263058a059c05481c7035a02c403f8172816308341a2820b04d2409c11c80b1017312a412640b1978e0b22054c32d068a048c16281670e7a1cfc37c874f0c3205cc03f81ad020a12a40db8431049901fe5f781bb049a1f3425280d88013014c079818b00a603cc0308235001201fc0ec832d0372090203fc137019213e40ec832d0ae6098a018c06100a603cc03f80c90012018402980f300fe0324357803080ff062c09b84f903b208d41968db10ba2175c120826280c3014c0c780f280b740dc14740538162016c106807f035a014c06487a3049a01840b3873b0251018617785a70406064c0d48d6d0469014e0d68277023e0d3c0aa8193046a04dc082833109f63454843859b0e0a1c2438386230df21cdc369873f08521a9c4e4828f00c20af402985d1096612d4019845080ff083408f834f0172059c03f80a9019204dc27d90870e121c1c394873f0bf617442f2826304f209640d340a9869e13f4639870b0fb202a43118629049a0bac34340a98d3617442fd407f80fe0bac126820d0172059c1be80d5019212bc06c85950b3e02a4311862b0d4e0a9c10540a9823e04dc27d90870e0e12bc06c873f0582098c2f28c15233202a413085f9098e14c4074908a81ab0934106811f069e1a5427e8c730c521c1c385873f0fb212bc160869b01b2098c2e882310b3e40cc12f85f904320fcc2e79161025a196203fc20d0172059c19a811f069e05d41c58ea919ae0c44189826304f203248078eb31e8631cc87182670e0e05cc39f8fe5058218a412685a500fd02e6106834f05d215dc2468263019213f4639870b0fb202e412686290f0604da05cc5a70c3a1a0c2fd405b816205d4050820d023e0354093816501720bb40718263020e016a071c5e50d9205fc214813717e6082c09f83a101b20eec76140b9868a059c05c820b09961c1c806873f0e960424135826d01c6098a084c11f068a04241b8826305fa069a05cc167103e098c05c813682cb049c10680a102ca0322083c107033101fe27e80d9076e01fc68a80ff23610596639900d0e96047c1a2837519463074195820b0ba205cc30a8810824f0834126812710760322093c24d024e207c09941278142098c0ed874b0c32049c0b9832d103a08d205cc26b0171049e0508263041a0d140ab40d5814206b4194820d04ee047c1a2812723da05e406a874b096e05dc1314127814206b4194820d1c7e0322058c0b101420834093824d0d5e032471f8ca3065a0ca410582351a3e06b2093c20d0162028433086c101aa098c093805b80b605ca093c0a1041a198436080d504c60d14093815796d604da093c32d065208d440e81ac81ab035419580e3982a05ca06ac38709f604da058c6b70d7a0324106883b049902a61b481870a85025e6d185671aed010e071828b1575008e0cb802302ce02a40c780f3203a03243b88651006304cc1264023832608d404b81ad020a008c05881730062010a058c337024d010e0f1821f2316145458890d9039a03546f1822b1d09008e0218173066e08440114043812e06b40d580310736238c77a80eb01da010c2f682608063025c0d681ab032608d4082818f01e60cc405482e5049a00c413081c50ba215f40648d3102ca206c254809f0472082c325840880630b941268383071202a4163835b01d602c4018832504b617e42fd854f0af20fcc32581338952082a018c7f9006207ac3d64129832608d2054c19701520b8c04b818f03260e240798235025205cc0b38429019204cc06380eb17fe1c1437c881b04720cbc07b4133825618bc13041298706049e1ad82110e1a1042022c0ed008a20b207bc1291996079407b40a9832e064c11a81270d6e065c064818f032e049c35e80a9053a04cc0798331012e388c37b81051392059426f809f047209c41978e230e6a05cc0b3824d035604141818f128267065c04b81ac824f065c054829d012e201c29a81ad02e63ad40b340a986c202a4797411386c2415206acf7d1f7607cc0fb8f11009236f2054c19706c20b6412e80eb015217c410340a982ce17c46614097900a025c0cb818f0b0e0b7413e833501520d8465f8127022603545858f0d18920abc34e86bd0be21954103852303a103561b08cbf04fa192c24a80d10be20354075804704ba085c3ee40d581aa15848f4411384fa0b740c780970226049e2be86531b2a2c7204bc18f05ba0cd40548361100a025c2be826101d615e40994097866a09f440282dd0562180c691809706c2049c1f980b104b904ce13e8653197e081c099411384fa0b746ca833506c2055c13e82dd1b2a063c1b08455163a044c3ee40d5881603520abc097070a0ac469181b50c2e049a095c361034104268cc881f085212ec10586230a8a0bf4196832b025608d40b98109041902e61a48263019a1aac2998709201a05cc394874b034a3cac0d682ff064e0cb412b872b04aa08d406485d104f2055c05c84731e4e1c941ca41b98ba217940648699026d0626210843f0f9e08ca0b8c3cf009a01548fb41699d86052c6db412982523d3a0b1c98d0846) (ReplayFast.packedGroup 6 0x3f12157cfcb037e3f620e9c1c703a63f0a01fc20d007e06f400a870082bb059c0ae90288317155c0c542ad88c60a6a047c29f011e0a5a0afc2ad0382057a156cfab037e3eba153c2a7038206847c242a79f1606fc7c3418f831e06dc0e38fdc831f3f840e08fea8013063c00442238446002210bc21700110a7e8ff8008845308a4004422d845a002214ec525001100fe01f800885373a9c0044241848200220a2c1450011049e093800881bf037c00440a9815200220b8c1710011035606a8008847f08fc0044297883e002214ad16f00110a4e29f800885231f2c004428f90120022125c24b0011083e1078008851b1594004428b8a8e0022026c04d00110a068fb800884c747f4004424d8dba002211ac4ff00110836270800884171ad400441ad8a0200220ccc6bb0011065e35f8008832b144400441918a1e00220b9c50d0011059e271800882bf06847d4409b813600220abc00909fe083c3398192829b065c00441378012138438c41338dbe0022079c191001103760ca80088193032465d8d92819305340a58e74818b311c2f78f18817f3b2c2448fb481731f9432e40239d8a06dc76340098012031405c80dd0046032205cc0dd017e127405c40c981e603241318c45026d037605080bf86de037406280f30692002405f8173065606640ab852704c502fe1b78009026603140798349017e207413181ad0502055a086c0131151037600480a1019204dc0af82350516083410580c501e6311413180dd097204340b981670d820cac1368f990d32111c78d420d818a03cc6888ca3049a1efc106428b826e032406280f3051606b414080c9018a03cc1ea80a082bf03140af428b988a098a062c0c500110a160e681c10342370a0dec2851a7206f45bb4285839a06dc5bd4233838238520ecced709163fa20c7c4e30806144407684c72081062e3cb8232818b063c062818b026503160c7818b018a03240ec8235065a04dc34c85d704c502e6105800903b21dc405c41878062061a140c32903b108ae377822b034207047e3427d917607b4721415b885e056a05dc0bb1b8a07247e140bb817606fc6e442799316047c553427589de097623a801d8a3e097400e904a84e304a42f9843684d30ca42a240318062135a12ec52107660e6212dcb9323b506660798be7041504ce0cc8c81049a0d8c09942598882110c72942579d8212247c8404f809e40ca12ac2551cc2070472e4255836e071c72d4145a3ee05141b94243848636bc0e48f8a848707040e68dac848313fc695422981be149209ac229091204d211ec0ff0c75008613e833b23d6084418b8e3706c2008411b4239865a0b2a02ac12900aa02ba119c6890d0e089c2fd422d8d7a202411f90830b66089c600400f85be003a115cfdb037e3f32111cea704460dca113c6030905088e2be802a84373e4c0e08f8c842f012c054403f89c200fa088c2b70382044210ac33b04790186189830700c1084e7c68f6103ca3c7a040c3d3010108261e9858a840f0f4c11941f387a6088a0f7c3d3074507ae1e983a483cf0f4c1e041db87a60efa0ebc3d3077902ee1f880ba83a70fbc05d41d187da02ea0e6c3f70175072e25380ba83930f9405d41c787c602ea0e2c3e10175070e1ef80ba83830f7405d41bf87ae02ea0dec3fb017506e61fc80ba836f0fd405d40db8642036a0c4c3eb0311003e045800e836b292c1a641ab81320c020d3cc6723de04a20d2c55309dd007e00f845883430fa405d4193a1fe118c41741878b76135a0bfcbb305e505de098827e82eb0a143258605234610543ee4165802e007c046412d807a212a057c0af0292052c6be40e5825a05240a68d8e804b009400f80e48287360c0a48d90825b39cc0a58d8082530d7420780ba824f004c00b866a818739fc06141118a3604446f982271c2d0446112822b1e4104266cc82251ae9041e234805680b7016c86082d081b312bc05d409d881a0362043c09d010e009a06cc143017503160c8818b031e0d9c120866d042207645ef81b8817702ec56b819701b102ee05d80d9032a406c0c881070d6a083c4cb8545161902ee05d810914be036408386b50a021a3c58b826904d6288c4f380c5156a049c08885fb01c617f42f08afd0b7e172c0698b05000604a410486a30c0e2c340c889970fa62a24270833b01b62eba094c0d9032a24ec35a8501089a1aa44cb83130d561c1437c87af06ee027c81281051511044606c86b5024e065449d85010222113435486a5160a265c18383130bda1aac7f2823d0e0a2bf404f8380824f17142ee85f88223168458b820909522c32062c6b50a02044205dc0c501b21aec05d852d01b1042606c84b1020f031458d40bb841e02ea071c5cd0bf9031607180c501b2065406c84ff068224ea062c0c501c703640c88996818b2c3406c80e317cd02ee58781071276042456c80c5017608b2084c1970189041e0ca80c481c7065480d40df897a47ea06ac4ff0f1d02de09f8c4900e20b9c04640b189ea02da054cc71076d026e1b4918480ff1574015846f08260eda030d009009d014e03b8f048063026c1924009841a01840ec805301e600c4004820b031608d403f80c90b46093405481ad04ee035484b40a9841a08d419685a3049a187406f8d5701621f5c3ed83670e7e1b5c0548c6281bf08d42d1824d01ab))) (q (q (ReplayFast.packedGroup 6 0x228c2f680ed17f5009601380171146006e12680710033005c0138235004a228c079883708c6024c00582410036064c8e984130031009611a8027002e009410b800b02ce20dc231809309ae0b0c20985f70186088c0994025846a037401380170096118c41b80f3011a002c00d83cd04060f4414e8017004e012c11a8463106e03cc005801b076e024c12e401b846a20dc025815d011e1f7482640178036009c00b80ef21aa009404e8c6f0bed009600d91ef004a011a015c287027e196407e847708d9009600d8070803b072c537401b804e005c077820d21aa014404f80dd01e6053411a8463041e002c00d85531152064c0ab85f1224e10ac05e857904960c5418f878902b600ac12f877f050203fc0da80d902c62f7c012801d04722402012ca47142e2b0c2b88ad0803b38fc11c89548037002c04e81bd224e007200bc02701d2005c73e807700d2007438b8567046a002c02440198af200aa00bc02701e6006c00b80190b9a00642df800301e6013c012814d01ba03a404e801b004e005c026802d01760ed401f869108ca4584161811502e6032201fc02701e6006c00b809d0486006401f804f004e154c01481cb01b2165c29589f71462099c536403f803203cc00d80270b86005a00cc0f3009e00940a680dd01d2027400d8027002e013401680bb076a031c1aa805900320174121803f178a07340e0809703ca366202ec09d1c6a07ec03f401981e6013c013801b002e03a401283550bc6053406e809d009a00b405d83b5047601746208019224201fa00cc20d08fa0064057405d813a007c09b81fb015d013e0a680f301ba03a404e801b004e005c026802d01760ed4063828304fe033c07d805d0f6e0184039804f0f4101ce01f81e305e202e2030c02d029a03cc06e80e9013a006c0138017009a02ec1da8283019e03ec23b875b013601cc0a680dd01d2027401380f30036005c1da8283009a00b405d827f042240cc183806100fe07ec11b4073804e03cc00b809d01ba0534295807280673abc76b8eb91b26314c62780331dbd033e23380fd06220c6412f40bb841a01d409f8b1d027a145c233847d01360e4c853867d00e7072c06c8b431462252c4d68aeb06660f52016c20d01d2027401380f30036005c0268579005a01d409f8b1d027a145c1b0846704be11f410c802a805b03cc01680250c4603a404e802701e6006c00b804d018e072c06c8071052201fc33b8b4313ba26b2016c02d004e03cc00d8017076a02742a980dd022a01c412681ad00e601fe0ac81c102d101ce86d86770a3901c606c81cb01f1011e02381cd03923f7a023cdd103823762016c0e9013a009c079801b002e01342a98243018e039405781cd0382063486d81430212078c04b805d0d89005e04e8553076e069400b8c49008e07340e08d7f0292363200dc027013a154c07480f3046a0834145829f08c615e403a807b00d2135c04c802d0036005c1da82cf0355006e11a820d08c6135c04c80750fba01fc00d8144809b17c42f68bfb049901262fb8463058500fe121803f000e01240e48dd71b4a16446ea40499fb637247ee83e71ebd00fe0e681c1012e373c6cc85911b9900c6018811902361352018c19d0cae18dc39086ed03c2047c06740118dd643ac0084027809a009c05d80ed030e072c01f81e301ba03cc0a6804900e206640184071846a02ec0b280df0452125c038813b059a057a024c1cb01b2078c05d80f901be012410685c104c6187414d801f0119012606f81e304c60a6c8a3815e807f009c06e80f3007e06840e08049030e013406c81cb02de01cc06f80f983322d02039c0bb00e63b340a4815f1d2607fc887801f041a0e32039cf0d053500fe01f804981da0124013403f809a0a9c01f8e13037e383a026c04d004d00fe01f802701d6012602680ba807f009c077803f1eb6395c024803700723a5400391210dde057a024c245012201940248007044a1e9c3628fcd0bda3f3a024c245036607f4024821f21e609bc76781250e5900fe01381bf007600fc00381b303fa0124377821f21e63d7c72d8ed301220914092872d04dd00fe01d8027044a09cc2a687110e2a1cc43b0826f0752091c21285ed0455009e09481d300e6009c0618e7f007e17ea013c1d3025201cc0768583034e38ec26684c7082a126c0b390450b8203e4013404d8af6083406e91ef046a083c149804d055a082c2a885ad0dde1c5c0c9810d003e414416f8200824722ec12281ed0e3a1cc43f1410d855a0134155801e80ab048c08f88fe807f01542f9803e80ab049c2f9810d00aa17cc0b981910dc2440471d81990442118c15690ff22be0a94101845a824f17cc633810c80ab17cc02a851f0ab2440409440558be6065c0cc817100aa28341e4405598ce04a41e68d871c7a08140938055028205fa086c01d0251011e3e180e4807f074c370809c8063228c06e80ed02e60644005803f04160434156804d106e0a2c14f8463008e435c07c82990552414416787dd00d200c2086c579051500fe06c8b40803b00740868716803b0f640058463046a08340de84d7003a0edc2778013007d061e0b38437086a17cc2638194825f03cc097416f841e064405d82351a02340c156828b009a0a7c2318837008e03e40b78299059e061a05dc2850175074e15781b703a50abe15781c10342) (ReplayFast.packedGroup 6 0xd476883ff1b26032423b806900c23b7c6f4853d0cd200bc0278eb8802701cc02d80351da2314462a88a30026364c0e28ed680b700d4768807100ea01dc76b81c500b6364a03bc07500e2083c8f7407580e201ce76d81b90386364c76b8f350bf501c601a83ab1da1010606f9044806b00d400b80ed1bd2010420081891db5010601a80ed1bd203ac71581611dad00d67608d93006a07441ce812901921c7c8908eaf04a215340f88de901d238ac12986db207a0102034c5850252364c76c80611d7215ac6c981b901d211dc7158edf0cd214f464987990eaa24e4760406183ee3b0202fc2350499017608588f880a3053405080dd00a2017c1a580170cf602c41ba89af0e961f4402e804d0d3230bc2e8826112d9017e01389b880a301444da405d81ba03cc11a801b136a240c615874b08c61f4402e849b0c461e6c026405d8302037433d834b06ea1d3437c80eb01d208d403a878512060834107805d021e26841d387af12f203fc19d91ad0762017c4c181310fba04b404c883480bf37ac026405d92ce206c4d083ab04e100a62ca802880b7100c00b402982ce016c03c802880b715442a78b5e801701ec1d6800a80b307fc17c405580a2015402c84a915b90166013832900b202c4593405989522ca202acadf10a22c92029c1491d3501060a88041006a3672027c56b00be324c1e18080809b01341078027009e2ce4028c01b002d01360cc8b3904160134027c0f3166a2cf468889a8809b01340cb8ae8809b009c59e817308c603744a48c2b0e96214c07989a8803b169400e404b888e393a024c4410892394201fca33166a26bc2998a6e804f082c013401b8332006c013c1ad0529006e00d803f05ce009a01fc199210616940c5823e804f0664107801b007e0284027804b009219c40cc90830aae006c170828f01e60cb402680f3168a26e427b8349004d013e025801b051e1744079803f0142013c4d784fd0add013e00d80f3051e0b840cc90830092155c01f804b01420cb4026834b0ce213d4013895f009e25b4135836506fe1d3426f86f9052a205c4d0404f8b4a06643cb823103b9009e082828f003616940cc812123ea345426c807d032a02740138053092604aa026ca9d12f227542a285b104d6034451f404b8332420c024855700360b8414780dd01e600fc2d880d10142240c494890d129a248c13582688093006c0cc85a50f2e0a3432280ad01ae160201fc19905ca420c11f85570459006e0cc820f003500ae4dc84fb1679006e0cc80df0b4a00fc10e80f301ba0a3c3cb82271a92006c015403f807e011e0a680a0807f0a342d2819906de0a3c3cb86870c3a068c178857f0fe9006e0cc80df0b4a053414780e30ba2006c02380a1036201245a28b311372255c09091e109be016c382803f1545012602680490096060c26f8b26809b25340c189028097012408f8c730306016c3828b27153a00fe37c803f0f5d01264d089af1aae425c3ea8277041a1be44bc823d0f5d006e0cc85a501c60a3c2e8814d00362af201fc0ff007d011e0cc820e8037037c0508983125e2b4c0d884df00361bdc3d789c901fe29fc01fc20d0c75006e27e900d0fa230440bd834300362b22015c19921060a3c5068531218e197c2ab828c804f16940cc8845051d008e19689528037045c31180d4803308d40ca40159c3e112c0e7401387b208d413a80a9002a004c82580e70a3e11bc0b840178032005c00d81cb004e1b841e68c6701da044411d8a32803700ac01f8017004e03ac00c80ed00362fec2ac84c5004607e40028173003a319c12a80f3083602dc3388047009208cc70d4049803a005c00c8c670436024401c822523be1b8c3748715009207047b082131daa0914092404983d2433c7f64047838e06dc7ef403f8396009c00b80ed00362fec015801d02e61a0430e860b00321564262802303f206b406e814d01e603044fc82e701422a745648b45129a26bc08284388057072c00e801b02e617ec2e8801701da2fec2e681ad09d603740a680190056013c050402b81b22d0a011c01d003605cc01f8687005603cc26281ad002e03b45fd80230b7e006463380eb04aa053410182d9035218b42e681cb0092036402380cd135901265148a67045e2b9201fc02b01e6006c26281ad02e6005c0768bfb0046009c2ac8019003a00fc02488b10afa0132024c01d003605cc00b80ed17f6009c2ac80f3098a06b4011802b007e03ac00c90791e1a389402690b903e900fe34480ad0c3a171c0ea402b803605cc00e85fb0032005c079801b098a06b40b980ed17f6008c04180270ab2007407580590d0e00fc043802b01a100fe00e801b02e6006400b85d101e604fc633803f1dae3b640e18eda807f072c00d81ad029a06d400c80dd01e609e401f80488047009c00b804b01ba0064633801d00fa0234097805500a201643438023026a03640a489ad168643945634059818a1962028c05105ad015600e85fa80a316cc2be82230bd6198c00f404f97be36c2026c01701d6072c13080170032319c00e818f04aa013c223804d048e25aa027c0d916650136066804680930154496403f865a0dd43a587d1030a464c5a2402d9452286c34c8a34804b0cb40bc401d802e03ac012802d007e006400e817302d5011e0e580d914d900fe00b80eb04c100b60128027002e)) (q (ReplayFast.packedGroup 6 0x45c14b800b074e2c9a006c0110012011c00280dd129a24a411a84630795002600280470692009c00180dd12ae2a8c1d38b30800f001c0088a32800f03740238bdf004e001411a8463107a1d2c4298a388003011c0018017041a00141a48027001a08d42318009065a476c3a5874d10a61be459887ed0f5e027c07f91ad05020ec40038ad302ee00041e381391fe1001e0238027000a03cc01583868003185c8f58463041e08d419d8003041a005c09681df000206ec151821509ae17bc06985b5078a001a004c00d08c608d40018009041a005c013800501ba255c41d892f009a036c0bb8c451246003c01081130079003606e800d129a00460048047004e001406e8be71a221fc2006c047000a0cb45f382890016009c5a2400b808e0cb40018009000a0d240aa868d09fa30ac688883b0ade025412d80250e96189408e8119033e2c9c56487ed181a02940518a6f0cae093c13d4009802e006c06e8953008e0cb40048005002e006c5f38b408013005c00280470692006c01380dd046a118c01183750e96214c5a5400581e60142001c04701e6014406e80090b9a2f7c013800301ba2f9c41e874b129a255c11a90ee8007000c0048017075604a419e80290be6038430b800c8007000c196800901e6001407585cd00a217bc5f38261007d000e001805f046a00242f9800a8007005c1d580f3002e01441a4808b001217342e4814701d6013402f85f30bde006c0448235065a16fc0018167029a469402b817505ee0e6c1308b6b13a1002e00485bf0006005c0948e290016041a006c0170756059c06e80050032010400f91a68013037400b8be300122d7c1d5819b025200a430b8603001a007c14b91a68013005c042808b0089001e02680071f5e01247db400784b2012c7d84005802e001420180df01e600cc00b8005001203ac200840301da022c003802f003a00c2003c017000a10042f480150099001601a80ed002e022c0028f991fde387c016801300223ee403184051fbe17a42b481e70ece41643b280070a92014a016c0051fde3e6401a80f3002e00b474d803707fe3f447b48757205622ea01bc0051fde3f7c2b48017080a03b470f80dd01e600b474d8037022e00d40488f991a9603ac04580df1ed2112c0f681231bba03d43088ff3089203c40808103183a1564273806f196e2414483890f041a05b40be4005806a03b400b80391f3e388404880051fc6019c221803b1eda076c1229150800b005c07980eb000a00b401c8e9d01da388401b803501220ffc7e9842103de1d743b18f6d0dce067403280ab0202054a01cc01701e603ac002802d006a022c06f803907fe0a6a01cc03904ca3e4201cc017029a09947da8f6304fa198433391451fd100d60758e65006a001401c8e66806b03b40758ddf1cca005c20084031cb2108401a403981d6393473280ed01e6005c2c2803907fe397c72a8043041e04fa021c2cd1c8e39bc0f6806d0b1d00ee2ba8f6c8073399c6ef81891cb100d604f801701d60024079808b01be0e740178033805a0a6a018cfdf1c3210847e4402d841e3c3200ec017002601ac244801503e642ac0eb401581e6005400e8050802b004c0a58031029208a400b814d0066275c00a8dd91f723e6474d8fdf01d639942248ff5005a10147f7854911d100b60758e1f002e100c0048fd1005e10942f68ff2802b005c0a682290026052c01989d701e609e415c898b01ba0174018803501d600542018009005e0c3c013801b15de0be41248519005900d604e80c90e3e448407b4033802e022c2d4809c803b004c0a5803109f6052408c811f0452037400b801d011637640778dd1018e11041068d6b04b606540d6894e803b00c400b814d003a37647dc8f991c3e3a6c7ef80eb1cca032c06680330542001c01c8f6903ca03d2019c01b05f100c607680e9029e374200ec34909f608a406e80f3029a00c401681af06ea1d2c8068b73018e110c0778fb5002a007402c4031869213ec19583750e9640345b980c7088616ac0778fb51c323a64112801522423ca2016c033006200b2019c033149a31140138aee806713ec0198921121609ac16d40338c62476c196874b16d609240138a7080630084564402d89f6286c059802704b62f7c223802c805f08a4079814d0026010c4cd85ab005e26744f58add00aa09ac1368a8d14c60084512402f8026122409084a9017e076433b899e802b03ac002c011045200bc00980051cbe3934723806b0ad207b44b1858f0ede1db473791830f3e442487687871caa05ac15c8ff71cd900160088229002e00bc00a825704ca3d8c2b581ed117609f43aa86690f323f9c7da820920fa15040024015802208a400b802f01ba00547c88f63048a07b445d871d011603b439887431216386413780a7040d00be0088e671fc60056221804c8023005c20083ff01da03ac0088e1f1c2238847048ddf140637f2008c01708020ffc00980eb002a3fbc7e98f9f1cce00ec21080911eda018c0ce82450062144c0f580110eb1005600b840107fe03b4009802f029203ac0a6808b00360be400a81891f12396474b91471fae19a413e8f5c802b3e6474d82a1002a001a017cfbd1c1a3ee40c48fac80273b6401a8ed1002600bc1fe805b1146032438f8477224200ca017c02f013a3b5c76d80eb04ca38aa017cedb0026) (ReplayFast.packedGroup 2 0x8007008e037400180050692009c00489570fd62cc2004c005008e03740008bdf107a1d2c80684fd016a39dc3118117052e00440008007008e000c002834901ba25343f58b268003011c001800506920004008800909fa003404a80250c46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30589 : (runProg 6 (evenMask 217) (s30589,get4 s30589 0) p30589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h62 h64 h72 h76 h80 h83 h88 h103 h104 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4206,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1036 u83 83) u88 88),Z5421,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1854,(R Z6184 u83 83),Z1854,Z1854⟩,⟨(R u49 Z2908 49),(R Z6973 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z164 u8 8),Z4502,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1287 93),Z5602,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2187 106),Z6394,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3099 u108 108),(R (R Z7215 u83 83) u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u12 Z460 12),Z5070,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1473 29),(R Z5762 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2411 109),Z6534,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,(R Z7508 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z755 80),Z5253,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1642 80),Z6012,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2615 113),(R Z6756 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3733,(R (R Z7641 u28 28) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4275,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,Z5467,Z1096,Z1096⟩,⟨Z1937,Z6228,Z1937,Z1937⟩,⟨(R Z2994 u126 126),(R Z7026 u64 64),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z255,Z4550,Z255,Z255⟩,⟨Z1347,(R (R Z5650 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2241,(R Z6428 u83 83),Z2241,Z2241⟩,⟨Z3254,(R Z7307 u83 83),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z519 12),Z5109,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1497 93),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R Z6572 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,Z7534,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5283 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1733 u42 42),(R Z6052 u83 83),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u120 Z2667 120),(R (R Z6807 u28 28) u83 83),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3800,(R Z7680 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,Z5521,Z1148,Z1148⟩,⟨Z1983,Z6270,Z1983,Z1983⟩,⟨Z3033,Z7093,Z3033,Z3033⟩⟩,⟨⟨Z292,Z4604,Z292,Z292⟩,⟨(R Z1384 u28 28),(R Z5681 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2316 109),(R Z6460 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3313 u126 126),(R (R Z7342 u64 64) u88 88),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5163 u62 62) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1552 u126 126),(R (R Z5860 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2526 49),(R Z6614 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,(R Z7565 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z924,(R Z5319 u103 103),Z924,Z924⟩,⟨Z1789,Z6088,Z1789,Z1789⟩,⟨(R Z2757 u56 56),(R (R Z6838 u28 28) u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3855,(R (R Z7731 u28 28) u64 64),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4415 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z5551 u103 103),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R Z2107 u42 42),(R Z6360 u28 28),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3052,(R Z7146 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z340,(R (R Z4703 u62 62) u126 126),Z340,Z340⟩,⟨Z1443,(R (R Z5723 u62 62) u126 126),Z1443,Z1443⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6496 u28 28),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3359,(R (R Z7489 u83 83) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z688,Z5209,Z688,Z688⟩,⟨(R u93 Z1590 93),Z5976,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z6692,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R Z7599 u83 83),Z3639,Z3639⟩⟩,⟨⟨Z962,Z5376,Z962,Z962⟩,⟨Z1825,Z6132,Z1825,Z1825⟩,⟨(R u120 Z2818 120),(R Z6905 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z4130,Z7783,Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4230,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1041 u88 88),(R (R Z5429 u62 62) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1867 u104 104),(R Z6191 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2942,(R (R Z6981 u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z180 72),Z4514,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1307,(R (R Z5615 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u44 Z2198 44),(R (R Z6401 u83 83) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3104 u108 108),(R Z7233 u88 88),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u106 Z492 106),Z5078,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1485 93),Z5774,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z6546,Z2435,Z2435⟩,⟨Z3464,(R Z7512 u28 28),Z3464,Z3464⟩⟩,⟨⟨Z776,(R Z5260 u103 103),Z776,Z776⟩,⟨(R u80 Z1651 80),Z6020,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2650 u56 56),(R Z6767 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3756,(R (R Z7651 u64 64) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R Z5482 u103 103),Z1109,Z1109⟩,⟨Z1956,(R Z6242 u83 83),Z1956,Z1956⟩,⟨Z3006,Z7054,Z3006,Z3006⟩⟩,⟨⟨(R Z268 u8 8),(R Z4559 u103 103),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1352,(R (R Z5661 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6436 u83 83),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3260,(R Z7312 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z528,(R (R Z5125 u62 62) u126 126),Z528,Z528⟩,⟨(R u29 Z1501 29),Z5806,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),Z6584,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,(R Z7538 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z883,(R (R (R Z5290 u62 62) u103 103) u126 126),Z883,Z883⟩,⟨(R Z1737 u42 42),(R Z6060 u28 28),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u120 Z2673 120),(R (R Z6817 u64 64) u83 83),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3818,(R Z7688 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4366,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,(R (R Z5530 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1996,Z6280,Z1996,Z1996⟩,⟨Z3038,(R (R Z7107 u28 28) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z314,(R Z4630 u103 103),Z314,Z314⟩,⟨Z1392,(R (R Z5696 u62 62) u126 126),Z1392,Z1392⟩,⟨(R u109 Z2320 109),(R Z6472 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R Z7351 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R (R Z5170 u62 62) u103 103) u126 126),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1556 29),(R (R Z5868 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3613,(R (R Z7573 u83 83) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z928,Z5331,Z928,Z928⟩,⟨(R Z1812 u103 103),Z6096,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2772 120),(R Z6848 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3861,(R Z7740 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4427,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1203,Z1203⟩,⟨(R u109 Z2121 109),Z6366,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u44 Z3066 44),Z7165,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4724 u62 62) u126 126),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1450,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1450,Z1450⟩,⟨(R u109 Z2364 109),(R (R Z6504 u28 28) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3378,(R (R Z7493 u83 83) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z694 u16 16),(R Z5227 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5984 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),Z6704,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3645,(R (R (R Z7611 u64 64) u83 83) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z993,Z5381,Z993,Z993⟩,⟨(R u44 Z1829 44),(R Z6140 u104 104),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2831,(R Z6931 u64 64),Z2831,Z2831⟩,⟨Z4146,(R Z7796 u64 64),Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4247 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1873 45),Z6200,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2971 u42 42) u62 62),(R Z7000 u64 64),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4530,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1333 u28 28),Z5624,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2232,(R (R Z6408 u28 28) u83 83),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7247 u28 28) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u106 Z504 106),Z5091,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1489 93),Z5780,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6554,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3491,(R Z7517 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5267,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2654 u56 56),Z6775,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3763,(R (R Z7659 u64 64) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4316,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z5496,Z1128,Z1128⟩,⟨Z1969,(R Z6247 u88 88),Z1969,Z1969⟩,⟨Z3021,(R Z7084 u28 28),Z3021,Z3021⟩⟩,⟨⟨(R u72 Z277 72),Z4580,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1356,Z5667,Z1356,Z1356⟩,⟨(R u45 Z2297 45),(R Z6444 u83 83),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3296,(R (R Z7320 u83 83) u88 88),Z3296,Z3296⟩⟩,⟨⟨Z554,Z5142,Z554,Z554⟩,⟨(R u29 Z1506 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),Z6594,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,(R Z7543 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z903,Z5302,Z903,Z903⟩,⟨(R u106 Z1753 106),Z6068,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2694 49),(R Z6823 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3825,(R Z7701 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1165,(R (R Z5540 u62 62) u126 126),Z1165,Z1165⟩,⟨Z2003,(R Z6290 u64 64),Z2003,Z2003⟩,⟨Z3044,(R (R Z7120 u28 28) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4643 u62 62) u103 103) u126 126),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1407 u83 83),Z5706,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2324 109),(R Z6480 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,(R Z7361 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z618,(R (R Z5185 u62 62) u126 126),Z618,Z618⟩,⟨(R u29 Z1566 29),Z5946,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),Z6658,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3617,(R (R Z7578 u28 28) u83 83),Z3617,Z3617⟩⟩,⟨⟨Z932,(R (R Z5338 u62 62) u126 126),Z932,Z932⟩,⟨(R Z1817 u103 103),Z6116,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,(R Z6855 u64 64),Z2787,Z2787⟩,⟨Z3880,(R (R Z7747 u64 64) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4462 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5576,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u106 Z2171 106),(R Z6372 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3082,(R Z7177 u28 28),Z3082,Z3082⟩⟩,⟨⟨Z406,(R (R Z4732 u62 62) u126 126),Z406,Z406⟩,⟨(R Z1460 u76 76),Z5744,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2385 45),(R Z6518 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3390,(R Z7499 u83 83),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z710 80),Z5235,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5992,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2589 49),(R Z6719 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3672,(R (R Z7629 u64 64) u83 83),Z3672,Z3672⟩⟩,⟨⟨Z1001,(R Z5394 u103 103),Z1001,Z1001⟩,⟨(R u44 Z1833 44),Z6154,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2871 120),Z6949,(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨(R (R Z4183 u62 62) u126 126),(R Z7810 u104 104),(R (R Z4183 u62 62) u126 126),(R (R Z4183 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z5454,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z6214,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u106 Z2986 106),(R Z7008 u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4543,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z5631 u103 103),Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R Z6416 u83 83),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3235 u64 64),(R Z7264 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5100 u62 62) u126 126),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1493 93),Z5787,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),Z6562,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,(R Z7523 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5276,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6038,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2662,Z6797,Z2662,Z2662⟩,⟨Z3793,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4330,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R (R Z5508 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),Z6256,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3029,Z7089,Z3029,Z3029⟩⟩,⟨⟨(R u72 Z287 72),Z4586,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1360,(R Z5672 u103 103),Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R (R Z6452 u28 28) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3300,(R (R Z7331 u64 64) u83 83),Z3300,Z3300⟩⟩,⟨⟨Z558,Z5152,Z558,Z558⟩,⟨(R u93 Z1529 93),(R (R (R Z5835 u62 62) u103 103) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,(R Z6606 u104 104),Z2522,Z2522⟩,⟨Z3566,Z7553,Z3566,Z3566⟩⟩,⟨⟨Z908,(R (R Z5312 u62 62) u126 126),Z908,Z908⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u113 Z2720 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3848,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z88,(R Z4392 u103 103),Z88,Z88⟩,⟨Z1174,Z5545,Z1174,Z1174⟩,⟨Z2041,(R Z6352 u83 83),Z2041,Z2041⟩,⟨Z3048,(R Z7136 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4687 u62 62) u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1411 u83 83),Z5716,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2329,(R Z6488 u88 88),Z2329,Z2329⟩,⟨Z3351,(R (R Z7376 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5195,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z5960,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),Z6668,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,(R (R (R Z7587 u28 28) u64 64) u83 83),Z3632,Z3632⟩⟩,⟨⟨Z957,Z5368,Z957,Z957⟩,⟨Z1821,(R Z6124 u88 88),Z1821,Z1821⟩,⟨(R Z2809 u56 56),(R (R Z6862 u64 64) u104 104),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3885,(R Z7770 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4474,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1261 29),Z5585,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6384,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3089,(R Z7203 u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z434 65),Z5062,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1465 u76 76),(R (R Z5752 u62 62) u126 126),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2396 45),(R Z6526 u28 28),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3452,(R Z7503 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5245 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6000 u104 104),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6747 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3689,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z1029,(R (R Z5406 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1837,Z6170,Z1837,Z1837⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6958 u64 64),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨Z4194,Z7844,Z4194,Z4194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4210,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1037 u83 83) u88 88),Z5422,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1860,(R Z6186 u88 88),Z1860,Z1860⟩,⟨(R u113 Z2921 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4506 u62 62) u126 126),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1292 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6396,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3100,(R (R Z7216 u28 28) u83 83),Z3100,Z3100⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z5071 u62 62) u126 126),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1477 29),(R Z5765 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),Z6536,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,(R Z7509 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5256 u62 62) u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1644 80),Z6014,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2626 u83 83),Z6760,(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3735,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4282 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,(R (R Z5471 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1940,(R Z6232 u64 64),Z1940,Z1940⟩,⟨Z2999,Z7029,Z2999,Z2999⟩⟩,⟨⟨Z256,Z4556,Z256,Z256⟩,⟨Z1348,(R (R Z5652 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6430 u83 83),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3255,(R Z7308 u88 88),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5113 u62 62) u126 126),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1498 93),(R Z5795 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6578,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7535,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5284,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1734 u42 42),(R Z6054 u88 88),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2669,(R Z6809 u83 83),Z2669,Z2669⟩,⟨Z3813,(R (R Z7684 u64 64) u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z61,Z4352,Z61,Z61⟩,⟨Z1149,(R Z5524 u103 103),Z1149,Z1149⟩,⟨Z1984,Z6272,Z1984,Z1984⟩,⟨Z3034,(R Z7094 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z293,(R (R Z4614 u62 62) u126 126),Z293,Z293⟩,⟨(R Z1385 u28 28),(R Z5684 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2317 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,(R Z7344 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z563 u76 76),Z5164,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,Z5861,Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R Z6616 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,(R (R (R Z7567 u28 28) u83 83) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z925,Z5321,Z925,Z925⟩,⟨Z1791,Z6090,Z1791,Z1791⟩,⟨(R u120 Z2763 120),Z6839,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3856,(R Z7733 u104 104),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4418,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),Z5553,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6362,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3054,(R Z7148 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z343,(R (R Z4704 u62 62) u126 126),Z343,Z343⟩,⟨Z1444,Z5724,Z1444,Z1444⟩,⟨(R u109 Z2357 109),(R Z6498 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3372,(R (R Z7490 u28 28) u83 83),Z3372,Z3372⟩⟩,⟨⟨Z689,Z5213,Z689,Z689⟩,⟨(R u93 Z1591 93),(R Z5978 u83 83),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,Z6694,Z2575,Z2575⟩,⟨Z3641,(R (R Z7604 u64 64) u83 83),Z3641,Z3641⟩⟩,⟨⟨Z989,Z5377,Z989,Z989⟩,⟨(R u44 Z1826 44),Z6134,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2820 120),(R Z6906 u28 28),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z4134,(R Z7786 u64 64),Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4234,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),Z5431,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1868 u108 108),(R Z6192 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2946,(R Z6987 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z186 72),Z4515,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1327,(R Z5617 u103 103),Z1327,Z1327⟩,⟨(R u44 Z2199 44),(R (R Z6402 u83 83) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3105,(R (R Z7237 u64 64) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u106 Z495 106),Z5082,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1486 93),Z5776,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6548,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3465,(R Z7513 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5262,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1654 u88 88),Z6022,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2651 u56 56),(R Z6768 u28 28),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3758,(R (R Z7652 u88 88) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4306 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,(R Z5485 u103 103),Z1111,Z1111⟩,⟨Z1957,(R Z6244 u83 83),Z1957,Z1957⟩,⟨Z3009,(R Z7067 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R Z269 u8 8),Z4565,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1353,Z5662,Z1353,Z1353⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6438 u83 83),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3261,Z7314,Z3261,Z3261⟩⟩,⟨⟨Z531,Z5129,Z531,Z531⟩,⟨(R u29 Z1502 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),Z6586,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3542,(R Z7540 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z894,(R Z5291 u103 103),Z894,Z894⟩,⟨(R u106 Z1749 106),Z6062,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2674,(R (R Z6818 u28 28) u88 88),Z2674,Z2674⟩,⟨Z3821,(R (R Z7689 u28 28) u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4370,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,Z5531,Z1160,Z1160⟩,⟨Z1998,Z6286,Z1998,Z1998⟩,⟨Z3041,(R (R Z7110 u88 88) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z315,(R Z4638 u103 103),Z315,Z315⟩,⟨Z1393,Z5699,Z1393,Z1393⟩,⟨(R u109 Z2321 109),(R Z6474 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,(R (R Z7352 u28 28) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5180,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1557 29),(R (R Z5872 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3614,(R (R Z7575 u83 83) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z929,(R Z5332 u103 103),Z929,Z929⟩,⟨(R Z1813 u103 103),(R Z6100 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2773 120),Z6850,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3866,(R Z7742 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4446,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1206,(R Z5565 u103 103),Z1206,Z1206⟩,⟨(R u109 Z2122 109),Z6367,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7169 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4726,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1452,Z5740,Z1452,Z1452⟩,⟨Z2382,(R Z6512 u28 28),Z2382,Z2382⟩,⟨Z3382,(R Z7495 u83 83),Z3382,Z3382⟩⟩,⟨⟨(R Z695 u16 16),Z5229,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5986 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2579 49),(R Z6706 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3647,(R Z7618 u83 83),Z3647,Z3647⟩⟩,⟨⟨Z995,Z5384,Z995,Z995⟩,⟨Z1830,Z6146,Z1830,Z1830⟩,⟨(R Z2839 u103 103),(R Z6946 u83 83),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4150,(R Z7804 u104 104),Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4250,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z5442,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z6202 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u106 Z2975 106),(R Z7001 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u1 Z200 1),Z4531,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1335,(R Z5626 u103 103),Z1335,Z1335⟩,⟨Z2233,(R Z6410 u83 83),Z2233,Z2233⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7248,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u106 Z505 106),Z5093,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1490 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),Z6556,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3493,(R Z7520 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5269 u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6030,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2659 120),(R Z6778 u64 64),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3764,(R (R Z7661 u88 88) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,(R (R Z5497 u62 62) u126 126),Z1139,Z1139⟩,⟨(R Z1971 u104 104),(R Z6248 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3023,Z7085,Z3023,Z3023⟩⟩,⟨⟨Z283,(R (R Z4582 u62 62) u126 126),Z283,Z283⟩,⟨Z1357,Z5669,Z1357,Z1357⟩,⟨(R u45 Z2299 45),(R (R Z6446 u64 64) u83 83),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3297,(R (R Z7321 u28 28) u83 83),Z3297,Z3297⟩⟩,⟨⟨Z555,(R (R Z5146 u62 62) u126 126),Z555,Z555⟩,⟨(R u29 Z1508 29),(R Z5825 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),Z6596,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3560,(R Z7544 u104 104),Z3560,Z3560⟩⟩,⟨⟨Z904,(R (R Z5305 u62 62) u126 126),Z904,Z904⟩,⟨(R u106 Z1755 106),(R Z6070 u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2708 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3830,(R Z7703 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4386,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,Z5541,Z1167,Z1167⟩,⟨Z2031,(R Z6291 u64 64),Z2031,Z2031⟩,⟨Z3045,(R Z7124 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4644 u62 62) u103 103) u126 126),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1408 u83 83),(R (R Z5707 u62 62) u126 126),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2325 109),(R Z6482 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,(R Z7362 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5190 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z5954,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z6660,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3618,(R (R Z7582 u28 28) u83 83),Z3618,Z3618⟩⟩,⟨⟨Z933,Z5346,Z933,Z933⟩,⟨Z1818,(R Z6118 u83 83),Z1818,Z1818⟩,⟨Z2802,(R Z6857 u104 104),Z2802,Z2802⟩,⟨Z3881,(R Z7758 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4463 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5578,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u106 Z2179 106),Z6378,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3083,(R Z7180 u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z408 1),Z5057,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1462 u76 76),(R (R Z5745 u62 62) u126 126),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2386 45),(R Z6520 u28 28),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3432,(R (R Z7500 u64 64) u83 83),Z3432,Z3432⟩⟩,⟨⟨Z722,Z5238,Z722,Z722⟩,⟨(R (R Z1628 u28 28) u64 64),Z5994,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6720 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3675,(R (R Z7631 u64 64) u83 83),Z3675,Z3675⟩⟩,⟨⟨Z1002,(R (R (R Z5395 u62 62) u103 103) u126 126),Z1002,Z1002⟩,⟨Z1834,Z6156,Z1834,Z1834⟩,⟨(R u120 Z2877 120),Z6950,(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨(R (R Z4184 u62 62) u126 126),(R (R Z7811 u64 64) u104 104),(R (R Z4184 u62 62) u126 126),(R (R Z4184 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4260,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),Z5458,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z6216,Z1924,Z1924⟩,⟨Z2987,(R Z7010 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4546 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1344,Z5640,Z1344,Z1344⟩,⟨(R Z2238 u108 108),(R (R Z6418 u83 83) u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3237,(R (R Z7271 u64 64) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z515 12),Z5101,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1494 93),(R (R Z5788 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z6564,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3500,Z7525,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6046,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2663,(R Z6798 u104 104),Z2663,Z2663⟩,⟨Z3794,(R Z7673 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4334,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),Z5509,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,Z6258,Z1975,Z1975⟩,⟨Z3030,Z7090,Z3030,Z3030⟩⟩,⟨⟨(R u72 Z288 72),(R Z4590 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1380,Z5674,Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R Z6454 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3307 120),(R (R Z7332 u28 28) u88 88),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5155 u62 62) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5836 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R Z6608 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R Z7556 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z920,Z5313,Z920,Z920⟩,⟨Z1770,Z6082,Z1770,Z1770⟩,⟨(R u113 Z2726 113),(R Z6833 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3850,(R Z7718 u28 28),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4398,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,Z5546,Z1190,Z1190⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6354 u88 88),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3049,(R Z7137 u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4688 u62 62) u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1412 u83 83),(R Z5717 u103 103),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2331 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,(R Z7387 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5198,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z5966,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R Z6672 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,(R (R Z7589 u83 83) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z958,(R (R Z5371 u62 62) u126 126),Z958,Z958⟩,⟨Z1822,(R Z6126 u28 28),Z1822,Z1822⟩,⟨(R Z2810 u56 56),Z6876,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3886,(R Z7771 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4475,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1278,(R (R Z5586 u62 62) u126 126),Z1278,Z1278⟩,⟨(R (R u106 Z2184 106) u108 108),Z6386,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3091,(R Z7204 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),Z5064,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R Z5753 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),(R Z6528 u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3454,(R (R Z7504 u88 88) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z747 u16 16),Z5249,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6006,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2604 113),(R Z6751 u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3690,(R (R Z7637 u28 28) u88 88),Z3690,Z3690⟩⟩,⟨⟨Z1030,Z5409,Z1030,Z1030⟩,⟨(R u44 Z1838 44),Z6178,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z6959 u83 83) u88 88),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,⟨Z4198,Z7846,Z4198,Z4198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4214,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1038 u83 83) u88 88),(R Z5423 u103 103),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6188 u88 88),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2927 113),(R Z6976 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4507 u62 62) u126 126),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1293 93),Z5608,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R Z6398 u64 64),Z2189,Z2189⟩,⟨(R Z3102 u108 108),(R (R Z7227 u28 28) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u12 Z471 12),Z5074,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1483 29),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),(R Z6538 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,(R Z7510 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z757 80),Z5257,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1645,Z6016,Z1645,Z1645⟩,⟨Z2628,(R Z6763 u64 64),Z2628,Z2628⟩,⟨Z3739,(R Z7643 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4290,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z5475,Z1107,Z1107⟩,⟨Z1943,Z6238,Z1943,Z1943⟩,⟨Z3000,Z7039,Z3000,Z3000⟩⟩,⟨⟨Z265,(R Z4557 u103 103),Z265,Z265⟩,⟨Z1349,Z5654,Z1349,Z1349⟩,⟨(R u44 Z2250 44),(R Z6432 u83 83),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3258,(R Z7309 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z524,Z5114,Z524,Z524⟩,⟨(R u93 Z1499 93),Z5804,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z6580,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3522,Z7536,Z3522,Z3522⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z6056 u88 88),Z1735,Z1735⟩,⟨(R u120 Z2671 120),(R (R Z6810 u83 83) u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3816,(R (R Z7686 u64 64) u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4358,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,Z5526,Z1154,Z1154⟩,⟨Z1986,Z6274,Z1986,Z1986⟩,⟨Z3035,(R (R Z7099 u83 83) u104 104),Z3035,Z3035⟩⟩,⟨⟨Z298,(R (R Z4615 u62 62) u126 126),Z298,Z298⟩,⟨Z1389,(R (R (R Z5685 u62 62) u103 103) u126 126),Z1389,Z1389⟩,⟨(R u109 Z2318 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R (R Z7345 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z564,(R Z5166 u103 103),Z564,Z564⟩,⟨(R u29 Z1554 29),(R (R Z5862 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R Z6620 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3594,(R (R (R Z7570 u83 83) u88 88) u104 104),Z3594,Z3594⟩⟩,⟨⟨Z926,Z5322,Z926,Z926⟩,⟨Z1799,Z6092,Z1799,Z1799⟩,⟨(R u120 Z2764 120),(R Z6840 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3857,Z7735,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4422,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R Z5557 u62 62) u126 126),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6364,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u44 Z3055 44),(R (R Z7151 u64 64) u104 104),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4722 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1446,(R Z5726 u103 103),Z1446,Z1446⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6500 u28 28),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3373,(R Z7491 u83 83),Z3373,Z3373⟩⟩,⟨⟨(R Z692 u16 16),Z5216,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5980 u83 83),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),Z6696,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3642,(R (R Z7606 u83 83) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z990,Z5379,Z990,Z990⟩,⟨(R u44 Z1827 44),Z6136,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2822 120),Z6918,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z4138,Z7789,Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4242,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1057 29),Z5434,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6194,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2967 u42 42) u62 62),(R (R Z6991 u28 28) u64 64),(R (R Z2967 u42 42) u62 62),(R (R Z2967 u42 42) u62 62)⟩⟩,⟨⟨(R Z191 u76 76),Z4519,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1328 u28 28),Z5619,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2209,(R (R Z6404 u83 83) u88 88),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7238 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z502,(R (R Z5086 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1487 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2471 80),Z6550,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3488,(R (R Z7514 u28 28) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u80 Z806 80),Z5265,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6024,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z6770,Z2652,Z2652⟩,⟨Z3759,(R Z7654 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,Z4310,Z35,Z35⟩,⟨Z1114,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1114,Z1114⟩,⟨Z1967,(R Z6245 u88 88),Z1967,Z1967⟩,⟨Z3012,(R Z7082 u83 83),Z3012,Z3012⟩⟩,⟨⟨(R Z270 u8 8),Z4566,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1354,(R Z5664 u103 103),Z1354,Z1354⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6440 u83 83),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3263,Z7318,Z3263,Z3263⟩⟩,⟨⟨Z550,Z5132,Z550,Z550⟩,⟨(R u29 Z1503 29),(R (R Z5814 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2513 113),Z6588,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,(R Z7541 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z900,Z5300,Z900,Z900⟩,⟨Z1750,Z6064,Z1750,Z1750⟩,⟨Z2678,(R Z6820 u88 88),Z2678,Z2678⟩,⟨Z3823,(R (R Z7696 u28 28) u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4378,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1161,Z5536,Z1161,Z1161⟩,⟨Z1999,Z6288,Z1999,Z1999⟩,⟨Z3042,(R (R Z7117 u64 64) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z320,(R (R (R Z4641 u62 62) u103 103) u126 126),Z320,Z320⟩,⟨Z1396,(R (R Z5700 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R Z6476 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z7353,Z3328,Z3328⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5181 u62 62) u126 126),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1564 29),Z5935,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3615,(R (R Z7576 u83 83) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z930,Z5334,Z930,Z930⟩,⟨(R Z1814 u103 103),Z6106,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2776 120),Z6851,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3868,(R Z7743 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4450,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1212,Z5574,Z1212,Z1212⟩,⟨(R u109 Z2128 109),Z6368,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3079,(R Z7171 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4730 u62 62) u126 126),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1454,(R (R Z5741 u62 62) u126 126),Z1454,Z1454⟩,⟨(R u45 Z2383 45),(R Z6514 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3384,(R Z7496 u83 83),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5233 u62 62) u126 126),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1604,(R Z5988 u28 28),Z1604,Z1604⟩,⟨(R u49 Z2587 49),(R Z6710 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3649,(R (R Z7622 u64 64) u83 83),Z3649,Z3649⟩⟩,⟨⟨Z996,Z5387,Z996,Z996⟩,⟨Z1831,Z6148,Z1831,Z1831⟩,⟨(R u120 Z2867 120),(R Z6947 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z4166,(R Z7805 u104 104),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4254,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z5448,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6210,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2976,Z7003,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z221 65),Z4534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,(R Z5629 u103 103),Z1336,Z1336⟩,⟨Z2235,(R Z6412 u83 83),Z2235,Z2235⟩,⟨Z3211,(R Z7249 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z506 u76 76),Z5096,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1491 93),Z5782,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),Z6558,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3495,(R (R Z7521 u28 28) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5274,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6034,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2660 120),(R Z6794 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3767,(R (R Z7662 u88 88) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z5498,Z1140,Z1140⟩,⟨(R Z1972 u104 104),(R Z6250 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3026,Z7086,Z3026,Z3026⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4583 u62 62) u126 126),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1358,(R (R Z5670 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u45 Z2300 45),(R (R Z6448 u64 64) u83 83),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u120 Z3298 120),(R Z7323 u83 83),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z556,Z5148,Z556,Z556⟩,⟨(R u93 Z1527 93),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),(R Z6598 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,(R (R Z7545 u64 64) u104 104),Z3563,Z3563⟩⟩,⟨⟨Z906,(R (R Z5310 u62 62) u126 126),Z906,Z906⟩,⟨(R u106 Z1756 106),(R Z6072 u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2713 113),(R Z6829 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3843,(R (R Z7704 u28 28) u64 64),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4388,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1169,Z5542,Z1169,Z1169⟩,⟨Z2032,(R Z6292 u64 64),Z2032,Z2032⟩,⟨Z3046,(R (R Z7127 u28 28) u64 64),Z3046,Z3046⟩⟩,⟨⟨(R Z325 u8 8),Z4682,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1409,Z5712,Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z6484 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,Z7364,Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5191,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),Z5956,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z6662,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,(R (R Z7583 u28 28) u83 83),Z3619,Z3619⟩⟩,⟨⟨Z934,(R (R Z5350 u62 62) u126 126),Z934,Z934⟩,⟨Z1819,(R Z6120 u83 83),Z1819,Z1819⟩,⟨Z2805,(R Z6858 u104 104),Z2805,Z2805⟩,⟨Z3882,Z7761,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4466,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R Z5579 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u106 Z2180 106),Z6380,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3085,(R Z7187 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z414 1),Z5058,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1463 u76 76),(R (R Z5750 u62 62) u126 126),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2394 45),(R Z6522 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3434,(R (R Z7501 u28 28) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z724,(R Z5239 u103 103),Z724,Z724⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5996,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2591 49),Z6722,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3680,(R (R Z7633 u28 28) u88 88),Z3680,Z3680⟩⟩,⟨⟨Z1005,(R Z5396 u103 103),Z1005,Z1005⟩,⟨(R u44 Z1835 44),Z6164,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6951 u104 104),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,⟨Z4186,(R (R Z7814 u64 64) u104 104),Z4186,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4270,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R (R Z5462 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1928,Z6218,Z1928,Z1928⟩,⟨(R u106 Z2988 106),(R Z7011 u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z244,(R (R Z4547 u62 62) u126 126),Z244,Z244⟩,⟨Z1345,(R (R Z5641 u62 62) u126 126),Z1345,Z1345⟩,⟨(R Z2239 u108 108),(R (R Z6420 u83 83) u104 104),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3242,(R Z7282 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z517 12),Z5105,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1495 93),(R Z5790 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R Z6568 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R Z7531 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5279,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨(R u120 Z2665 120),(R Z6805 u64 64),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3795,(R Z7675 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4336,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),(R Z5513 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),Z6260,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3031,Z7091,Z3031,Z3031⟩⟩,⟨⟨(R u72 Z289 72),Z4598,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1381 u28 28),(R (R Z5678 u62 62) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2314 109),(R Z6456 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3308 120),(R Z7337 u88 88),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R Z560 u76 76),(R Z5157 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1532 93),(R (R (R Z5837 u62 62) u103 103) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R Z6610 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,Z7559,Z3574,Z3574⟩⟩,⟨⟨Z922,Z5317,Z922,Z922⟩,⟨Z1787,Z6084,Z1787,Z1787⟩,⟨Z2731,(R Z6834 u28 28),Z2731,Z2731⟩,⟨Z3852,(R (R Z7722 u28 28) u64 64),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4410,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1195 u83 83) u88 88),Z5548,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6356 u88 88),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3050,Z7139,Z3050,Z3050⟩⟩,⟨⟨(R u72 Z332 72),Z4698,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1440,Z5719,Z1440,Z1440⟩,⟨(R u45 Z2333 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3353,Z7390,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5199,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5968,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z6676,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,(R (R Z7596 u64 64) u83 83),Z3635,Z3635⟩⟩,⟨⟨Z959,Z5373,Z959,Z959⟩,⟨(R u44 Z1823 44),(R Z6128 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2815 120),Z6887,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3935,(R Z7772 u104 104),Z3935,Z3935⟩⟩⟩,⟨⟨⟨Z141,Z4490,Z141,Z141⟩,⟨(R u93 Z1281 93),Z5589,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6388,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3093,Z7206,Z3093,Z3093⟩⟩,⟨⟨Z455,(R Z5065 u103 103),Z455,Z455⟩,⟨(R u29 Z1469 29),(R (R Z5759 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),(R (R Z6530 u28 28) u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,(R Z7506 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z748 u16 16),(R Z5250 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1638 80),Z6008,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2612 113),(R Z6753 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3691,(R (R Z7638 u28 28) u88 88),Z3691,Z3691⟩⟩,⟨⟨Z1031,(R (R Z5410 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1847,Z6180,Z1847,Z1847⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z6970 u64 64) u83 83),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨Z4199,(R Z7848 u64 64),Z4199,Z4199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4218,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1040 u83 83) u88 88),Z5425,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6190 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2933 113),(R Z6980 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4510,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1299 93),Z5612,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2197 44),(R Z6400 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3103 u108 108),(R Z7232 u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z491,Z5075,Z491,Z491⟩,⟨(R u93 Z1484 93),(R Z5767 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2424 109),(R Z6540 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3463,(R (R Z7511 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z758 80),Z5259,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1648 80),Z6018,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2649 u56 56),(R Z6766 u83 83),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3741,(R (R Z7644 u88 88) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4302,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z5479 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1948,Z6240,Z1948,Z1948⟩,⟨Z3005,(R Z7042 u28 28),Z3005,Z3005⟩⟩,⟨⟨Z267,(R Z4558 u103 103),Z267,Z267⟩,⟨Z1350,Z5657,Z1350,Z1350⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6434 u83 83),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3259,Z7311,Z3259,Z3259⟩⟩,⟨⟨Z525,Z5121,Z525,Z525⟩,⟨Z1500,(R (R Z5805 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z6582,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3531,Z7537,Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5289 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u42 42),(R Z6058 u28 28),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2672 120),(R Z6812 u83 83),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3817,(R (R Z7687 u64 64) u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4362 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,Z5529,Z1155,Z1155⟩,⟨Z1987,Z6278,Z1987,Z1987⟩,⟨Z3037,(R (R Z7106 u64 64) u83 83),Z3037,Z3037⟩⟩,⟨⟨Z300,Z4618,Z300,Z300⟩,⟨Z1390,Z5695,Z1390,Z1390⟩,⟨(R u109 Z2319 109),(R Z6470 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R Z7347 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z567 12),(R Z5169 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),(R (R Z5866 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R Z6624 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,(R (R Z7572 u83 83) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z927,Z5330,Z927,Z927⟩,⟨Z1800,Z6094,Z1800,Z1800⟩,⟨Z2770,Z6842,Z2770,Z2770⟩,⟨Z3860,Z7736,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4426,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1202,(R Z5560 u103 103),Z1202,Z1202⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6365,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u44 Z3060 44),(R Z7162 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4723 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1448,(R Z5729 u103 103),Z1448,Z1448⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6502 u28 28) u104 104),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3375,(R Z7492 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5220 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5982 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),(R Z6700 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3644,(R (R Z7608 u83 83) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z992,(R (R Z5380 u62 62) u126 126),Z992,Z992⟩,⟨Z1828,(R Z6138 u104 104),Z1828,Z1828⟩,⟨Z2828,(R Z6921 u28 28),Z2828,Z2828⟩,⟨Z4142,(R Z7795 u64 64),Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4246 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1065,Z5437,Z1065,Z1065⟩,⟨(R (R Z1870 u104 104) u108 108),Z6196,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2970 u42 42),(R Z6993 u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z194,(R Z4523 u103 103),Z194,Z194⟩,⟨(R Z1330 u28 28),(R (R Z5623 u62 62) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2230,(R (R Z6406 u28 28) u83 83),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7239 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u106 Z503 106),Z5087,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1488 93),Z5778,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2477 80),Z6552,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3489,(R Z7516 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5266 u62 62) u126 126),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6026 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2653 u56 56),(R Z6771 u104 104),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3762,(R Z7655 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4314,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1117,(R Z5487 u103 103),Z1117,Z1117⟩,⟨Z1968,(R Z6246 u88 88),Z1968,Z1968⟩,⟨Z3018,(R Z7083 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z276 72),Z4578,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1355,Z5666,Z1355,Z1355⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6442 u83 83),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u120 Z3295 120),(R Z7319 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z551,(R (R Z5136 u62 62) u126 126),Z551,Z551⟩,⟨(R u29 Z1505 29),Z5815,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),Z6592,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,(R Z7542 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z901,(R (R Z5301 u62 62) u126 126),Z901,Z901⟩,⟨(R u106 Z1752 106),Z6066,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2682 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3824,(R (R Z7697 u28 28) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,Z5539,Z1164,Z1164⟩,⟨Z2001,(R Z6289 u64 64),Z2001,Z2001⟩,⟨Z3043,(R Z7119 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4642 u62 62) u103 103) u126 126),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1405,(R (R Z5705 u62 62) u126 126),Z1405,Z1405⟩,⟨(R u109 Z2323 109),(R Z6478 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3332,(R Z7354 u104 104),Z3332,Z3332⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5182,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1565 29),Z5938,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z6656,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3616,(R (R (R Z7577 u64 64) u83 83) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z931,Z5335,Z931,Z931⟩,⟨Z1815,Z6114,Z1815,Z1815⟩,⟨(R Z2785 u126 126),Z6852,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3875,(R Z7744 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5575 u62 62) u126 126),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u106 Z2170 106),(R Z6370 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3080,(R Z7172 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4731 u62 62) u126 126),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1457,Z5742,Z1457,Z1457⟩,⟨(R u45 Z2384 45),(R Z6516 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3385,(R Z7497 u83 83),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z709 80),Z5234,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1606,Z5990,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z6712 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3651,(R Z7625 u83 83),Z3651,Z3651⟩⟩,⟨⟨Z999,(R (R Z5388 u62 62) u126 126),Z999,Z999⟩,⟨(R u44 Z1832 44),Z6150,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2868 120),(R Z6948 u28 28),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨(R (R Z4182 u62 62) u126 126),(R (R Z7807 u64 64) u104 104),(R (R Z4182 u62 62) u126 126),(R (R Z4182 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5451,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z6212,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u106 Z2982 106),Z7004,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u65 Z226 65),Z4542,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z6414 u83 83),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3234 u64 64),(R Z7256 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z512,Z5097,Z512,Z512⟩,⟨(R u93 Z1492 93),(R (R Z5786 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2492 49),Z6560,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3496,Z7522,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5275 u62 62) u126 126),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6036,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2661 120),(R Z6795 u28 28),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3773,(R (R Z7663 u88 88) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),(R (R Z5501 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6252 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3028,(R Z7087 u104 104),Z3028,Z3028⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4584 u62 62) u126 126),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1359,Z5671,Z1359,Z1359⟩,⟨(R u45 Z2304 45),(R (R Z6450 u28 28) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u120 Z3299 120),(R Z7330 u83 83),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z557,(R Z5149 u103 103),Z557,Z557⟩,⟨(R u93 Z1528 93),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),(R Z6600 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,Z7552,Z3564,Z3564⟩⟩,⟨⟨Z907,Z5311,Z907,Z907⟩,⟨Z1761,Z6078,Z1761,Z1761⟩,⟨(R u113 Z2719 113),(R Z6830 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3847,(R (R Z7708 u28 28) u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4390 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1172,(R Z5543 u103 103),Z1172,Z1172⟩,⟨Z2035,(R Z6350 u83 83),Z2035,Z2035⟩,⟨Z3047,(R Z7129 u104 104),Z3047,Z3047⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4686 u62 62) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1410 u83 83),(R (R Z5715 u62 62) u126 126),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2328 109),(R Z6486 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R Z7369 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5192 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),Z5958,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),Z6666,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,(R (R Z7586 u28 28) u83 83),Z3620,Z3620⟩⟩,⟨⟨Z941,Z5367,Z941,Z941⟩,⟨(R u44 Z1820 44),(R Z6122 u88 88),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2807,(R Z6859 u104 104),Z2807,Z2807⟩,⟨Z3883,(R Z7767 u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4470,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R (R Z5584 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2182 106),Z6382,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3087,(R Z7202 u83 83),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z415 1),Z5059,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1464 u76 76),Z5751,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2395 45),(R Z6524 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,(R Z7502 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z745 u16 16),Z5241,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5998 u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R Z6735 u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3684,(R (R Z7634 u28 28) u88 88),Z3684,Z3684⟩⟩,⟨⟨Z1008,Z5405,Z1008,Z1008⟩,⟨(R u44 Z1836 44),(R Z6168 u64 64),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6953,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨Z4190,Z7835,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5464,Z1095,Z1095⟩,⟨Z1936,Z6220,Z1936,Z1936⟩,⟨(R u106 Z2992 106),(R (R Z7015 u64 64) u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z247,(R (R Z4548 u62 62) u126 126),Z247,Z247⟩,⟨Z1346,(R (R Z5645 u62 62) u126 126),Z1346,Z1346⟩,⟨(R Z2240 u108 108),(R Z6426 u83 83),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3243,Z7285,Z3243,Z3243⟩⟩,⟨⟨(R u12 Z518 12),(R Z5107 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1496 93),(R Z5793 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R Z6570 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,Z7533,Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5282,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R Z6050 u83 83),Z1731,Z1731⟩,⟨(R u120 Z2666 120),(R (R Z6806 u83 83) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3799,(R (R Z7677 u64 64) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4346,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),(R (R Z5519 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1981,(R Z6262 u104 104),Z1981,Z1981⟩,⟨Z3032,Z7092,Z3032,Z3032⟩⟩,⟨⟨Z290,Z4602,Z290,Z290⟩,⟨(R Z1383 u28 28),Z5679,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2315 109),(R Z6458 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3310 120),(R Z7341 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z561 u76 76),Z5162,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R Z6612 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,Z7562,Z3575,Z3575⟩⟩,⟨⟨Z923,Z5318,Z923,Z923⟩,⟨Z1788,Z6086,Z1788,Z1788⟩,⟨Z2734,(R Z6835 u28 28),Z2734,Z2734⟩,⟨Z3854,(R Z7725 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4414 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z5549 u62 62) u126 126),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6358 u28 28),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3051,(R Z7144 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4702 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1441,Z5722,Z1441,Z1441⟩,⟨(R u45 Z2338 45),(R Z6494 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,(R Z7396 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z671,(R (R Z5206 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1583 93),Z5974,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,(R (R Z7597 u83 83) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z960,(R Z5374 u103 103),Z960,Z960⟩,⟨Z1824,Z6130,Z1824,Z1824⟩,⟨(R u120 Z2817 120),(R Z6900 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z4122,(R (R Z7775 u64 64) u104 104),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4494,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6390,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3096,(R Z7207 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z459,Z5067,Z459,Z459⟩,⟨(R u29 Z1470 29),Z5760,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),(R (R Z6532 u28 28) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R Z7507 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z750,Z5252,Z750,Z750⟩,⟨Z1639,Z6010,Z1639,Z1639⟩,⟨(R u113 Z2613 113),Z6755,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3699,(R (R Z7639 u28 28) u88 88),Z3699,Z3699⟩⟩,⟨⟨Z1035,(R (R Z5417 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1848,(R Z6182 u83 83),Z1848,Z1848⟩,⟨(R u49 Z2895 49),(R (R Z6971 u28 28) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30589 ok30589)
