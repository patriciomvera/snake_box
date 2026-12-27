import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 1144046257351671838) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 138001058430984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 101164196954120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 900812293645844612) (lf 112163272949836) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 864792845495992488) (lf 7896107278036934131756) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810635) (lf 85221681266702) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 9076536752677232869390) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546408279781031942) (lf 16107552814) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047702576) (lf 9150548929844295155764) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 137999715794980) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 8781623039076013375510) (lf 3227913) (lf 3227913))) (node (node (lf 15503646889) (lf 16643981396) (lf 15503646889) (lf 15503646889)) (node (lf 57729796874249) (lf 9150548940839411433544) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091627) (lf 1130537660042870852) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424599) (lf 130849266532400) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (node (lf 101716973740181) (lf 9371765736944066543656) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1071941932593037320) (lf 122610110881991) (lf 122610110881991)) (node (lf 113038991888536552793096246) (lf 9076770936559321677832) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13758472325) (lf 100066161770526) (lf 13758472325) (lf 13758472325)) (node (lf 1548459) (lf 9371954890327439704108) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 738675560972320788) (lf 8389402717) (lf 8389402717)) (node (lf 69826975227967) (lf 7305586274501646270484) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5972877321) (lf 105565330604086) (lf 5972877321) (lf 5972877321)) (node (lf 1728707) (lf 1080976072969388086) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 138001863180336) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 1062950678135930916) (lf 3490079) (lf 3490079))) (node (node (lf 101716168319113) (lf 139654620758136) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1080981572004003916) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 1130538759688732742) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162467) (lf 135252279214160) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074117765) (lf 900827139132686376) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 9371864816135868874792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 101165472776204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 101164465389580) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745353871) (lf 105564391079976) (lf 11745353871) (lf 11745353871)) (node (lf 8389140541) (lf 131953072914478) (lf 8389140541) (lf 8389140541)) (node (lf 8523604047) (lf 1071941933398343700) (lf 8523604047) (lf 8523604047)) (node (lf 17114734785) (lf 882786896194338836) (lf 17114734785) (lf 17114734785))) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 131954280874048) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 107764488822852) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 1098968476817162276) (lf 3391803) (lf 3391803))) (node (node (lf 59926672416781) (lf 6715425577628246376478) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062962225558880396) (lf 138554572243022) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735727) (lf 1130533263338471512) (lf 140203907735727) (lf 140203907735727)) (node (lf 3309935) (lf 9076861041537218084932) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13355786375) (lf 1144021519413788718) (lf 13355786375) (lf 13355786375)) (node (lf 16577405111) (lf 6641611587432091074604) (lf 16577405111) (lf 16577405111)) (node (lf 123709622509769) (lf 1098963530625744908) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775554745) (lf 6051198666989325418510) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 11543363628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309023) (lf 9150449850652492824628) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 972859991139221526) (lf 1843423) (lf 1843423)) (node (lf 1135043461647171776) (lf 82468741185558) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 125905692598437) (lf 117661435084876) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 1144046259633373248) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 138005219573878) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 135252279214128) (lf 3227975) (lf 3227975))) (node (node (lf 61026049810447) (lf 7896125284738862252062) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395977) (lf 9372081014206750490710) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 1130537662727225452) (lf 16577880243) (lf 16577880243)) (node (lf 3416479) (lf 1108015258624950352) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286727) (lf 13087719478) (lf 286727) (lf 286727)) (node (lf 16308936883) (lf 774711500119310376) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 891787497707888648) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117027414004498612) (lf 101164197412872) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11476770955) (lf 13086916686) (lf 11476770955) (lf 11476770955)) (node (lf 1116998273120764072) (lf 9371846803936382615596) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827019) (lf 1130522263255973902) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 972855590743572494) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100615985488007) (lf 100067638165556) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926223011888) (lf 7527136373262611120182) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990887) (lf 137999715991588) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 101166076002340) (lf 3195149) (lf 3195149))) (node (node (lf 126456052433064) (lf 16107880534) (lf 126456052433064) (lf 126456052433064)) (node (lf 119310502125705) (lf 1117024662405972040) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639725) (lf 138001997496390) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391835) (lf 107764488405060) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 16644595832) (lf 4630585349) (lf 4630585349)) (node (lf 103916265447589) (lf 900812289685913640) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 1107970729612066824) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672231) (lf 666609716033650700) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1171471) (lf 10603839518) (lf 1171471) (lf 1171471)) (node (lf 1564827) (lf 7527091332868290822190) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 138001058529300) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 7231862348601457147924) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 153937533632520) (lf 12214501430) (lf 153937533632520) (lf 153937533632520)) (node (lf 46734412128261) (lf 8265105215404137693238) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 16844980272) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 7969876235535350530084) (lf 3309861) (lf 3309861))) (node (node (lf 11745468587) (lf 7084306415907579953182) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 1144046260438679628) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 16845176912) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178857) (lf 134152767570024) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221798021) (lf 131952669949987) (lf 13221798021) (lf 13221798021)) (node (lf 1396149973036711958) (lf 963862685006069800) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 5973401685) (lf 891797947766325260) (lf 5973401685) (lf 5973401685)) (node (lf 9150697582724241866934) (lf 101164465651724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9597722761) (lf 11274977320) (lf 9597722761) (lf 9597722761)) (node (lf 12953559221) (lf 1117024660661141550) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 1107970730417373204) (lf 17114603743) (lf 17114603743)) (node (lf 16980582593) (lf 1098959680724140052) (lf 16980582593) (lf 16980582593))) (node (node (lf 1843359) (lf 139650862661696) (lf 1843359) (lf 1843359)) (node (lf 98531217785703672605851654) (lf 1008911876090396736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958119) (lf 12349300816) (lf 1958119) (lf 1958119)) (node (lf 3408193) (lf 8781623046772594769956) (lf 3408193) (lf 3408193))) (node (node (lf 130303739125925) (lf 7896017198347805163550) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523139655) (lf 1008923970718318676) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080995317913796782) (lf 1130537661385048152) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3309941) (lf 1098987168514834502) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1237127) (lf 918841539252813888) (lf 1237127) (lf 1237127)) (node (lf 12819292311) (lf 7379508371979579588652) (lf 12819292311) (lf 12819292311)) (node (lf 1117015867454570696) (lf 698139315632504846) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712114393) (lf 828744804337893390) (lf 16712114393) (lf 16712114393))) (node (node (lf 10000416900) (lf 16107536428) (lf 10000416900) (lf 10000416900)) (node (lf 8523341855) (lf 9150485879449511854132) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1071941933532561430) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 101165136740374) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 138552156323916) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 918844280784126024) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 107762542051396) (lf 16040943787) (lf 16040943787)) (node (lf 3457357) (lf 1062958370958917680) (lf 3457357) (lf 3457357))) (node (node (lf 131403384971407) (lf 9371864810638310735902) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791060552) (lf 16844980251) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329415253) (lf 1130537662861443182) (lf 68727329415253) (lf 68727329415253)) (node (lf 3359103) (lf 9076870070726705397868) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 13691805772) (lf 1204357) (lf 1204357)) (node (lf 1089971177462849682) (lf 7379481348182792060968) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254295) (lf 137997836746760) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827109511283) (lf 7969876220142187741192) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7453250302387237781643) (lf 139646433083459) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1007677) (lf 9150503889449974857772) (lf 1007677) (lf 1007677)) (node (lf 2056403) (lf 1130533258372415502) (lf 2056403) (lf 2056403)) (node (lf 16980549869) (lf 972878684111962126) (lf 16980549869) (lf 16980549869))) (node (node (lf 819742003734659206) (lf 12080234548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581241) (lf 900819986267308086) (lf 1581241) (lf 1581241)) (node (lf 1089999768121016514) (lf 1130534359360454692) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244303) (lf 972867685371478052) (lf 3244303) (lf 3244303))) (node (node (lf 1384489) (lf 16107962464) (lf 1384489) (lf 1384489)) (node (lf 110514207752328) (lf 112155823816780) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057823917) (lf 138001997692998) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539291) (lf 108864000032838) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 17047249022) (lf 2483200005) (lf 2483200005)) (node (lf 134702591025317) (lf 9298059825442386935848) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 698139315498287116) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440055) (lf 828752500785184780) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9961448981879698046982) (lf 16107421726) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056371) (lf 900815588623450158) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 17114833145) (lf 101165002260500) (lf 17114833145) (lf 17114833145))) (node (node (lf 1269907) (lf 136351656640566) (lf 1269907) (lf 1269907)) (node (lf 125907840344261) (lf 9371954895824997842998) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 16845176880) (lf 16443547813) (lf 16443547813)) (node (lf 3211569) (lf 7969885242734605287460) (lf 3211569) (lf 3211569))) (node (node (lf 15772016811) (lf 1080956280149180446) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 16106815566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291535) (lf 138004682096720) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309929) (lf 1108019661100728436) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1543577607) (lf 900827139401121836) (lf 1543577607) (lf 1543577607)) (node (lf 1396180759832092694) (lf 1144006672785244200) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 8120901719) (lf 972862741059141644) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 8707754992490189996044) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9530605704) (lf 136350717116456) (lf 9530605704) (lf 9530605704)) (node (lf 16980091061) (lf 7896026217641687826484) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621446814) (lf 137998776008726) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16712081633) (lf 7305649325995941199894) (lf 16712081633) (lf 16712081633))) (node (node (lf 352291) (lf 117661166649416) (lf 352291) (lf 352291)) (node (lf 1035945575462789314) (lf 1144019866924777536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500509225) (lf 16845832296) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 9076861023945032040484) (lf 3547567) (lf 3547567))) (node (node (lf 846771849111306380) (lf 8264961087021922041886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556239) (lf 1117015860944044116) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194349) (lf 130852286480488) (lf 16175194349) (lf 16175194349)) (node (lf 3309943) (lf 1107994367903989830) (lf 3309943) (lf 3309943)))) (node (node (node (lf 4899282953) (lf 109964249645128) (lf 4899282953) (lf 4899282953)) (node (lf 106115288719541) (lf 9297969755648862617644) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007709) (lf 1130493675953225742) (lf 1007709) (lf 1007709)) (node (lf 1121531563521802424) (lf 7231862345302922264590) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12080816260) (lf 98967723868206) (lf 12080816260) (lf 12080816260)) (node (lf 12819292335) (lf 918833285667848244) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 137999715532836) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 891795194960723990) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631073957) (lf 15033172046) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 48933703852101) (lf 131954817744968) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792478797) (lf 1130522266879852612) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211601) (lf 6979977264) (lf 3211601) (lf 3211601))) (node (node (lf 1071961176664260750) (lf 1144001175227056158) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 698136016694919176) (lf 16309215443) (lf 16309215443)) (node (lf 66528305913909) (lf 1130538762775740532) (lf 66528305913909) (lf 66528305913909)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 1597524) (lf 1597575) (lf 1597575)) (node (lf 11363464594523139899412) (lf 819747496393097256) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103366625961301253300994070) (lf 85221278810120) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440148023) (lf 891787499989942280) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11610988683) (lf 138554572824700) (lf 11610988683) (lf 11610988683)) (node (lf 417835) (lf 1144008871808450604) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 1130537656418992142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980484285) (lf 972855590743834638) (lf 16980484285) (lf 16980484285))) (node (node (lf 963870386419851398) (lf 16107601972) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 680003) (lf 9150485880549023481910) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1130538757407031332) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 891813892295540772) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128457) (lf 16644964472) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 1144026463994495052) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 1130534361642156102) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440993) (lf 12348883024) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 1135014319085289502) (lf 10000343173) (lf 10000343173)) (node (lf 134702322458773) (lf 8265060171711282511912) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 738675560435449868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 7969732107153134878732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671480971) (lf 94569274638376) (lf 10671480971) (lf 10671480971)) (node (lf 9224227824150015983770) (lf 9150503890549486485550) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 85222084116500) (lf 6510338079) (lf 6510338079)) (node (lf 17114800369) (lf 101165002522644) (lf 17114800369) (lf 17114800369))) (node (node (lf 10551960982613777399830) (lf 112163071557696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 918844288368394372) (lf 1080973874617188416) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449944167) (lf 134150821412912) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 9076689887159191650340) (lf 3424565) (lf 3424565))) (node (node (lf 26941055131685) (lf 7084324430306089467934) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 131955757334606) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735787) (lf 138005219033168) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309933) (lf 972885277557784644) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764917767) (lf 131954482970668) (lf 4764917767) (lf 4764917767)) (node (lf 12819308727) (lf 1117024660258488360) (lf 12819308727) (lf 12819308727)) (node (lf 8120901717) (lf 1062934733606715404) (lf 8120901717) (lf 8120901717)) (node (lf 1693419988264583256) (lf 1098955282677628940) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 864790089736650804) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 891797948437413910) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1144052860462170304) (lf 8781388851895389683734) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 88255274378863047984037892) (lf 138551887888456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 9298122889031309770816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 138004682702958) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 12348686384) (lf 3293509) (lf 3293509))) (node (node (lf 8707709974640019669132) (lf 8265042151815214858270) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 1135043453861691476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 135250333057128) (lf 16577896691) (lf 16577896691)) (node (lf 3187075) (lf 1108004263508508752) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11342520453) (lf 131954818703432) (lf 11342520453) (lf 11342520453)) (node (lf 136901614297257) (lf 1080969475228434476) (lf 136901614297257) (lf 136901614297257)) (node (lf 778267) (lf 882790748645785614) (lf 778267) (lf 778267)) (node (lf 1007731) (lf 738668411193950222) (lf 1007731) (lf 1007731))) (node (node (lf 3691241495) (lf 11677581358) (lf 3691241495) (lf 3691241495)) (node (lf 17114325167) (lf 1135006070466002996) (lf 17114325167) (lf 17114325167)) (node (lf 876579) (lf 1130511269615927332) (lf 876579) (lf 876579)) (node (lf 3547567) (lf 82470352060438) (lf 3547567) (lf 3547567))) (node (node (lf 12282355881) (lf 17046683726) (lf 12282355881) (lf 12282355881)) (node (lf 48933166948361) (lf 131954817794120) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 1130533261996294212) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391829) (lf 135247849717808) (lf 3391829) (lf 3391829))) (node (node (lf 35737416605737) (lf 1080981568916996126) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327403610181) (lf 1130493675550572552) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320629) (lf 666607517010395144) (lf 136905641320629) (lf 136905641320629)) (lf 13087522846))))) (node (node (node (node (node (lf 90117) (lf 12080021539) (lf 90117) (lf 90117)) (node (lf 3691421747) (lf 6420241649148895789096) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 882780298318929928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135043461982863588) (lf 891813890416492552) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1138699) (lf 131955087138892) (lf 1138699) (lf 1138699)) (node (lf 1116998273120780468) (lf 1080973873275011116) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056413) (lf 137998239399950) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 101164599607310) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488019) (lf 136351119769646) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223028284) (lf 9298276004821570879540) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 972867689868099620) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 9002983967960930648086) (lf 3293449) (lf 3293449))) (node (node (lf 12282355847) (lf 16912449620) (lf 12282355847) (lf 12282355847)) (node (lf 57730333745161) (lf 1080987069293789256) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873101) (lf 1107993270875504708) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490135) (lf 1108015258624950320) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 1966147) (lf 872488965) (lf 872488965)) (node (lf 134702591025331) (lf 864783492666884136) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804653084887) (lf 1130534357481406472) (lf 135804653084887) (lf 135804653084887)) (node (lf 140204444672243) (lf 9076861008551869251592) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 13758734477) (lf 105563719991326) (lf 13758734477) (lf 13758734477)) (node (lf 1548443) (lf 1117024660526923820) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1130493676355878932) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 675621313334919188) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972860937) (lf 109963377180726) (lf 5972860937) (lf 5972860937)) (node (lf 1613893) (lf 100061195911222) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 108862053597232) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 1071957877390688292) (lf 3522847) (lf 3522847))) (node (node (lf 101166412497032) (lf 139654889193596) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551710789) (lf 9150548943038434689100) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167084) (lf 118757658394704) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195235) (lf 118759604682840) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221601413) (lf 918841537642201128) (lf 13221601413) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 963862685006020648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 138001058463756) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363734) (lf 891789696731316236) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 96217938911371) (lf 109962437656616) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094074925) (lf 1144009971320078382) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 1130534358286712852) (lf 6375989279) (lf 6375989279)) (node (lf 17114603713) (lf 891794095449096212) (lf 17114603713) (lf 17114603713))) (node (node (lf 14966579343) (lf 16107700288) (lf 14966579343) (lf 14966579343)) (node (lf 47834057990151) (lf 1116998268757852224) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798663) (lf 138001864130628) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 1107975676206120996) (lf 3506491) (lf 3506491))) (node (node (lf 59926403915789) (lf 7084360459103108497438) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 139654083887182) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773485231) (lf 1071975468972752984) (lf 140203773485231) (lf 140203773485231)) (node (lf 3482023) (lf 972886377069412422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 878307492667850806) (lf 10134610055) (lf 10134610055)) (node (lf 135802102669463) (lf 7379481350381815316524) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 1130537656284774412) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130777) (lf 828743704826249230) (lf 16712130777) (lf 16712130777))) (node (node (lf 1220629) (lf 11543412780) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 9298023803242437673012) (lf 8523341879) (lf 8523341879)) (node (lf 15101305049) (lf 85222218334230) (lf 15101305049) (lf 15101305049)) (node (lf 3162371) (lf 972859988790083606) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063557) (lf 123158993305676) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 9298276011418640646208) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 891820483057057819) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 107757508788272) (lf 3260743) (lf 3260743))) (node (node (lf 91277957943850287122169870) (lf 1080976071358775326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632502292552) (lf 1117024664016584800) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9224480056519836713138) (lf 1108015261108060268) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3441021) (lf 1108004263508639832) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548871) (lf 12885450816) (lf 548871) (lf 548871)) (node (lf 12282388627) (lf 774711500521963560) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 891797947497889800) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 1071957875511640072) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624254603) (lf 117660831105102) (lf 13624254603) (lf 13624254603)) (node (lf 516157) (lf 918828887218683948) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 85221681463310) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347516) (lf 1071934784022118414) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118208171532423) (lf 105565196386356) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575609) (lf 864791189248278582) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 1062939682415673380) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 882795691481890852) (lf 3244301) (lf 3244301))) (node (node (lf 126455515512966) (lf 136353804124246) (lf 126455515512966) (lf 126455515512966)) (node (lf 119310502109321) (lf 1135039060915486792) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307900154029) (lf 972886377069330459) (lf 130307900154029) (lf 130307900154029)) (node (lf 3440987) (lf 1098986073566904388) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 16912449603) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447573) (lf 900812290088566824) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 1130538755527983112) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672215) (lf 6051207673089068548108) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 25840603750411) (lf 10603888670) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056383) (lf 9150404811357684154414) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 882790749048438804) (lf 16980386013) (lf 16980386013)) (node (lf 17114783983) (lf 7305649324896429572116) (lf 17114783983) (lf 17114783983))) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (node (lf 97926681115943860034904130) (lf 1080981570527608886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 118757658394672) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 882795693897973796) (lf 3326245) (lf 3326245))) (node (node (lf 11611234443) (lf 7379454321087469649950) (lf 11611234443) (lf 11611234443)) (node (lf 59929625468997) (lf 9372062994310682837068) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007367613317292) (lf 129752774836304) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211625) (lf 135252279214184) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7231862348606289805445) (lf 1116999921246863400) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1396180759832092722) (lf 1008898681950863400) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 66526963769431) (lf 1130512367516958732) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372063017957162926262) (lf 1062950676525318156) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1171597) (lf 117659019165736) (lf 1171597) (lf 1171597)) (node (lf 12953559213) (lf 9372062977818008420398) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 738675561106538518) (lf 17114587351) (lf 17114587351)) (node (lf 16980517089) (lf 9076861015148939018260) (lf 16980517089) (lf 16980517089))) (node (node (lf 1843393) (lf 112163608428616) (lf 1843393) (lf 1843393)) (node (lf 98531217821732469624815622) (lf 131954280923200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 16845832272) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 9076770951952484466724) (lf 3440961) (lf 3440961))) (node (node (lf 103915460010125) (lf 9150395795362336374814) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806791) (lf 131955757334612) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788374702) (lf 1130538760896692312) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3162487) (lf 1107994367903793222) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13355901063) (lf 107215269249088) (lf 13355901063) (lf 13355901063)) (node (lf 16577454263) (lf 810742496161595436) (lf 16577454263) (lf 16577454263)) (node (lf 136354476007624) (lf 698140415144149006) (lf 136354476007624) (lf 136354476007624)) (node (lf 16712114361) (lf 675618014800035854) (lf 16712114361) (lf 16712114361))) (node (node (lf 12080816274) (lf 136350985551916) (lf 12080816274) (lf 12080816274)) (node (lf 12953575607) (lf 9298059832039456702516) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1130534358420930582) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 972878684648833046) (lf 3293443) (lf 3293443))) (node (node (lf 125905692565637) (lf 139651667968076) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 1080976074177347656) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 138001863278660) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 1071965570347876400) (lf 3359055) (lf 3359055))) (node (node (lf 12819226767) (lf 963857187447881758) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 16845176859) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 1108016360619688046) (lf 68727329415221) (lf 68727329415221)) (node (lf 3383707) (lf 9076897092324469669996) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 639043) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 7379508369780556333096) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 972852292208517128) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511271) (lf 882780300735184904) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1155085) (lf 139651063988302) (lf 1155085) (lf 1155085)) (node (lf 516147) (lf 9371864818334892130348) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1071941932995690510) (lf 1728667) (lf 1728667)) (node (lf 16980549853) (lf 1071957875914293262) (lf 16980549853) (lf 16980549853))) (node (node (lf 963857191810515078) (lf 12080283700) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 565315) (lf 900819986669961270) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1098968479434702884) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 90166933192740) (lf 3260687) (lf 3260687))) (node (node (lf 26940786647049) (lf 136354475212896) (lf 26940786647049) (lf 26940786647049)) (node (lf 118760746303624) (lf 131955086180428) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104396091597) (lf 1062958374113345606) (lf 139104396091597) (lf 139104396091597)) (node (lf 3318163) (lf 1071965575314260038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 878307491057238046) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025301) (lf 9371846801737359360040) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1130484879725854732) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775308983) (lf 7231862344203410636812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9961593097067773902854) (lf 136350046027806) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1400987) (lf 918829986730311726) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 85222083919892) (lf 6510338135) (lf 6510338135)) (node (lf 17114833137) (lf 81369229557780) (lf 17114833137) (lf 17114833137))) (node (node (lf 1269899) (lf 138550679928886) (lf 1269899) (lf 1269899)) (node (lf 112713432342661) (lf 7527172407557188288576) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 129752774836272) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 891802893152731172) (lf 3244337) (lf 3244337))) (node (node (lf 15771984011) (lf 9371702681051725103134) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 136347495596110) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 134150821412944) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342697) (lf 891820483728162884) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4764803079) (lf 918841537910636588) (lf 4764803079) (lf 4764803079)) (node (lf 11437512784544503578646) (lf 8265105207707556298792) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 1130522263121756172) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393817) (lf 972854491232206860) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 9150404814656219037748) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 138001058545686) (lf 1843297) (lf 1843297)) (node (lf 16712081601) (lf 738672807629848598) (lf 16712081601) (lf 16712081601))) (node (node (lf 417827) (lf 123158724870216) (lf 417827) (lf 417827)) (node (lf 963880284776317062) (lf 8265105220901695832128) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282196222757368004680) (lf 129754721378412) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178821) (lf 9076870031144286797860) (lf 3178821) (lf 3178821))) (node (node (lf 1062952877763674276) (lf 1080963976730689566) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 136355548954708) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175186156) (lf 138004682096744) (lf 16175186156) (lf 16175186156)) (node (lf 3375481) (lf 9076861042636729712710) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205152082650513412) (lf 109964249694280) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107974313) (lf 8264961094718503436332) (lf 101717107974313) (lf 101717107974313)) (node (lf 761883) (lf 85221681004558) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 7305649321597894688782) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 100067235512366) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1080976072835170356) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 101166076878884) (lf 942183) (lf 942183)) (node (lf 3416479) (lf 7969885235038023893014) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284316102788) (lf 1966158) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729796874309) (lf 1144024264971239496) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 107762542248004) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244369) (lf 129749620490288) (lf 3244369) (lf 3244369))) (node (node (lf 26941189365801) (lf 1116979577060229150) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 1130481580922486792) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 7305550239107557474312) (lf 68727329169461) (lf 68727329169461)) (lf 107213658325027)))) (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (node (lf 11363716799950764785684) (lf 819747496795750440) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038939215151126) (lf 137997836943368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975260759) (lf 972852292208951304) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13758472331) (lf 94568603549726) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558540946620442) (lf 1008900880974118956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1107970730014720014) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 78072305549326) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7896026205551422750854) (lf 136351522422836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1614019) (lf 9371846809433940754486) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 12349300784) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 101166076264484) (lf 3408159) (lf 3408159))) (node (node (lf 12416524453) (lf 16913399932) (lf 12416524453) (lf 12416524453)) (node (lf 15772262603) (lf 131955086229580) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 1098987171132375110) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490145) (lf 129754720993360) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 1144021518340046878) (lf 11074084997) (lf 11074084997)) (node (lf 6936804533563976614036) (lf 1080976072029863976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 1130493675819008012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 738667311682322444) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745222795) (lf 95668786282536) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 9298077843139431333934) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 137998642249748) (lf 6376054863) (lf 6376054863)) (node (lf 17114800353) (lf 972878684514615316) (lf 17114800353) (lf 17114800353))) (node (node (lf 10551960982613777399822) (lf 12885540928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 918839882334961728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 138005084799024) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 972867685371740196) (lf 3359031) (lf 3359031))) (node (node (lf 33538393350181) (lf 7527046288075924013086) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 1117010363385823310) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 118757658525784) (lf 132507192090799) (lf 132507192090799)) (node (lf 3162479) (lf 107759119499332) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9597689991) (lf 1144021519279570988) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091735) (lf 1135039058768003112) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 1130533258238197772) (lf 6510288969) (lf 6510288969)) (node (lf 1693419988264484952) (lf 8707836057283482812428) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (node (lf 4362592303) (lf 864790090139303988) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 1130512368188047382) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1144052860462039232) (lf 9076536757075279380502) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 88255274414891845003001860) (lf 139651399532616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 9371909865326282195008) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 134152767889524) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342661) (lf 118759604551728) (lf 3342661) (lf 3342661))) (node (node (lf 1062952877763625100) (lf 1080973872335487006) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 1144050653250650196) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662547) (lf 138005219033192) (lf 16443662547) (lf 16443662547)) (node (lf 3219847) (lf 129749620686928) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490004101) (lf 1135017070347386952) (lf 13490004101) (lf 13490004101)) (node (lf 106115288703145) (lf 7527172396562072010796) (lf 106115288703145) (lf 106115288703145)) (node (lf 104576584825608356753915930) (lf 1130511268139532302) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007723) (lf 8707601871202370748430) (lf 1007723) (lf 1007723))) (node (node (lf 5838725143) (lf 11677630510) (lf 5838725143) (lf 5838725143)) (node (lf 17114325151) (lf 1144013269854961716) (lf 17114325151) (lf 17114325151)) (node (lf 942115) (lf 891802896575283236) (lf 942115) (lf 942115)) (node (lf 3383707) (lf 1098960780235767830) (lf 3383707) (lf 3383707))) (node (node (lf 11745435783) (lf 14362001492) (lf 11745435783) (lf 11745435783)) (node (lf 57729259970569) (lf 1117002666804412488) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590604) (lf 1071964473856475204) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424597) (lf 118754235842608) (lf 3424597) (lf 3424597))) (node (node (lf 1369121227842879528) (lf 9371909846634584522782) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 48933972254741) (lf 85221278351368) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 7969669054559328321544) (lf 139104664576181) (lf 139104664576181)) (lf 13087604776))))) (node (node (node (node (node (lf 286725) (lf 13087703092) (lf 286725) (lf 286725)) (node (lf 12282405043) (lf 7379472340983537303592) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 882790748243132424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513076) (lf 101164197216264) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1006739467) (lf 1135019269370642508) (lf 1006739467) (lf 1006739467)) (node (lf 1116994424628740264) (lf 9150485875051465343020) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810587) (lf 972862741193359374) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 891790796242944014) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 138550143057966) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702576) (lf 9372062981116543303732) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 1130522264732368932) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1107967979624923158) (lf 3326217) (lf 3326217))) (node (node (lf 15503646895) (lf 17046683732) (lf 15503646895) (lf 15503646895)) (node (lf 119310502125765) (lf 9150593976835685220424) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 1130538759554515012) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539287) (lf 107764488208452) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 1966275) (lf 1409359877) (lf 1409359877)) (node (lf 99517816152213) (lf 9371810772940340330536) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1098963530357309448) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775538391) (lf 6051171644292049518604) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 112711552835717) (lf 109961766567966) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056381) (lf 1144046258291195948) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 85222083657748) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902398014) (lf 675621314945531924) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 153937533648916) (lf 112162400469046) (lf 153937533648916) (lf 153937533648916)) (node (lf 46734412161093) (lf 131953609785398) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 138001997414448) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 7305793448880598712356) (lf 3195173) (lf 3195173))) (node (node (lf 1400875) (lf 6346436652957855711262) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1117024662674407500) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 138003205521488) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3309923) (lf 1098997068683182168) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074183301) (lf 92364211552291) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 1008898681950814248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 882790748511567884) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372063017957968363702) (lf 76971183046668) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96217938911367) (lf 112161460944936) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389107765) (lf 131953072963630) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1098963531162615828) (lf 8523603999) (lf 8523603999)) (node (lf 16980582641) (lf 81370840432660) (lf 16980582641) (lf 16980582641))) (node (node (lf 8191210140077751713934) (lf 136352327729216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821735768226848834) (lf 1144019866924728384) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577847527) (lf 108864000450630) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 972867686445547556) (lf 3350935) (lf 3350935))) (node (node (lf 90673421238059478307651620) (lf 810734799580200990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 1144050653250650190) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 1071975466825269336) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195253) (lf 108858631127110) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1171591) (lf 1135014320695902262) (lf 1171591) (lf 1171591)) (node (lf 12282388631) (lf 7527055302971760164908) (lf 12282388631) (lf 12282388631)) (node (lf 123159866687688) (lf 1107970729880502284) (lf 123159866687688) (lf 123159866687688)) (node (lf 16712130745) (lf 666610815545278478) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704687637) (lf 117659287601196) (lf 5704687637) (lf 5704687637)) (node (lf 4228243487) (lf 8265042163909842763828) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 137998776467478) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 1107967979624464406) (lf 3187075) (lf 3187075))) (node (node (lf 125906229469349) (lf 16107798604) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852103) (lf 9372062987713613070400) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 891820488761327684) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 108857020432432) (lf 3293511) (lf 3293511))) (node (node (lf 11745452175) (lf 9150503881753393463326) (lf 11745452175) (lf 11745452175)) (node (lf 1513254010252525640) (lf 1135039062526099552) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007157) (lf 1130538762238869612) (lf 2007157) (lf 2007157)) (node (lf 3506557) (lf 9076861052532334362712) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087801408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 7895981175048344272936) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 1130512367248523272) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135043461982748852) (lf 7305793433487435923464) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11476787339) (lf 16107724878) (lf 11476787339) (lf 11476787339)) (node (lf 499763) (lf 918828887621337132) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 137998239596558) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 891813890819145742) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559225) (lf 864791189650931766) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 1130533259848810532) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 891802890870849572) (lf 3162383) (lf 3162383))) (node (node (lf 126456052383878) (lf 138552827412566) (lf 126456052383878) (lf 126456052383878)) (node (lf 118760746303684) (lf 9298276015816687157320) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091621) (lf 1130522267014070342) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473755) (lf 108863999836230) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 16913031292) (lf 2483134469) (lf 2483134469)) (node (lf 134702859493557) (lf 1080973873006575656) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 698136016963354636) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672183) (lf 675616915288408076) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 43432789794827) (lf 117658348077086) (lf 43432789794827) (lf 43432789794827)) (node (lf 1466539) (lf 9150449847353957941294) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1130511268542185492) (lf 16980353229) (lf 16980353229)) (node (lf 17114718431) (lf 738671708118220820) (lf 17114718431) (lf 17114718431))) (node (node (lf 253979) (lf 123157516910646) (lf 253979) (lf 253979)) (node (lf 97926681079912863791333380) (lf 9298122883533751631926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 138003205521456) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 8781532974780047196196) (lf 3391789) (lf 3391789))) (node (node (lf 15772000427) (lf 756691604051656734) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 9372081008709192351820) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 138004547862608) (lf 1957999) (lf 1957999)) (node (lf 3228009) (lf 1099008063799459948) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1105927) (lf 1135014319756378152) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578646) (lf 131952670310440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288983) (lf 85221547048972) (lf 6510288983) (lf 6510288983)) (node (lf 9372058511608756486326) (lf 1098979473544347660) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1171593) (lf 123156577386536) (lf 1171593) (lf 1171593)) (node (lf 16980123837) (lf 7084369478396991160372) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 1130493676490096662) (lf 14967038111) (lf 14967038111)) (node (lf 16980517057) (lf 828752501456273430) (lf 16980517057) (lf 16980517057))) (node (node (lf 15033958558) (lf 13422411848) (lf 15033958558) (lf 15033958558)) (node (lf 127008023060679) (lf 1116998268757901376) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023655) (lf 138003206307928) (lf 2023655) (lf 2023655)) (node (lf 3506497) (lf 1071946878650482724) (lf 3506497) (lf 3506497))) (node (node (lf 130304812884133) (lf 9297969747952281223198) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 1117010363385823316) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788341934) (lf 129752774836328) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3252619) (lf 972886378143219782) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 963877535526600768) (lf 1630343) (lf 1630343)) (node (lf 16577388695) (lf 8264952087519248678956) (lf 16577388695) (lf 16577388695)) (node (lf 778333) (lf 1130485979371716622) (lf 778333) (lf 778333)) (node (lf 136905641107641) (lf 7969669057857863204878) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 98966046916740) (lf 138550008840236) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575599) (lf 9371846808334429126708) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1098963531296833558) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 101165136936982) (lf 3318163) (lf 3318163))) (node (node (lf 125906229436549) (lf 688206) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 9150503904843137646664) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 972885277557686299) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457359) (lf 1107994367903711280) (lf 3457359) (lf 3457359))) (node (node (lf 16040583343) (lf 131951999172638) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 698134917183275016) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 1130538762373087342) (lf 68727597867093) (lf 68727597867093)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 1597518) (lf 1138823) (lf 1138823)) (node (lf 64324987412517) (lf 810740297540993064) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 972862740790706184) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 891787498379329544) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1207006482449645572) (lf 138551552344148) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 516123) (lf 131952938696748) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 1130534357884059662) (lf 2056395) (lf 2056395)) (node (lf 16980549821) (lf 891790796914212878) (lf 16980549821) (lf 16980549821))) (node (node (lf 963870386419851410) (lf 117659824472116) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 581699) (lf 8265042165009354391606) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130537657895387172) (lf 7315726437) (lf 7315726437)) (node (lf 3227927) (lf 1107975676205858852) (lf 3227927) (lf 3227927))) (node (node (lf 57727649128485) (lf 138553498501216) (lf 57727649128485) (lf 57727649128485)) (node (lf 118760746287240) (lf 1117004865827618892) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104396091565) (lf 1130533262130511942) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375457) (lf 1107994372333289542) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 918841536971112478) (lf 4630814725) (lf 4630814725)) (node (lf 103915996881045) (lf 918826688598081576) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 698140415009931276) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 7305649320498383061004) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9961593105863866925062) (lf 138549069316126) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056363) (lf 918829987132964910) (lf 2056363) (lf 2056363)) (node (lf 6510338127) (lf 137998642053140) (lf 6510338127) (lf 6510338127)) (node (lf 17114833121) (lf 882806691967041556) (lf 17114833121) (lf 17114833121))) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 900825483825446976) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820014244) (lf 138004547862576) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309873) (lf 8707755005684329529380) (lf 3309873) (lf 3309873))) (node (node (lf 1053937981860438154) (lf 6420241643651337650206) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 112713566560397) (lf 138546787287118) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538450182222) (lf 138005084799056) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3195245) (lf 7969885260326791331908) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1543626759) (lf 107213927071788) (lf 1543626759) (lf 1543626759)) (node (lf 12416639155) (lf 1080981569588084776) (lf 12416639155) (lf 12416639155)) (node (lf 6510288981) (lf 85221547245580) (lf 6510288981) (lf 6510288981)) (node (lf 66528440295513) (lf 76972793921548) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (node (lf 1135012671898681516) (lf 9297978767246163886132) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 12986944728738600517712) (lf 882790749182656534) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16175079617) (lf 7969732112650693017622) (lf 16175079617) (lf 16175079617))) (node (node (lf 1351717) (lf 16107765832) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1080981571198697536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196222757368004648) (lf 138004548485228) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195205) (lf 107764488110128) (lf 3195205) (lf 3195205))) (node (node (lf 1062944631225090188) (lf 9150449838557864919070) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465414) (lf 138554572243028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986913395) (lf 134150821412968) (lf 7986913395) (lf 7986913395)) (node (lf 3424633) (lf 118754235842640) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11342520455) (lf 963880277192015907) (lf 11342520455) (lf 11342520455)) (node (lf 136901614297269) (lf 1080963977670213676) (lf 136901614297269) (lf 136901614297269)) (node (lf 778323) (lf 137998239137806) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 738668409583337486) (lf 1024123) (lf 1024123))) (node (node (lf 2080563219) (lf 105564793733166) (lf 2080563219) (lf 2080563219)) (node (lf 17114325175) (lf 131953475567668) (lf 17114325175) (lf 17114325175)) (node (lf 843811) (lf 138001058660388) (lf 843811) (lf 843811)) (node (lf 3449251) (lf 891795196571336726) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682362613892) (lf 16643981390) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120437257) (lf 963880277192114248) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792429613) (lf 138001863475268) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293523) (lf 130849266335792) (lf 3293523) (lf 3293523))) (node (node (lf 35737416622125) (lf 1134993975838146590) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 698139315229851656) (lf 16309182611) (lf 16309182611)) (node (lf 112434676557187077582389332) (lf 7231790284410349322248) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 16107724835)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (node (lf 11363716799950764670996) (lf 8264961092519480180776) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 119311441748167) (lf 1062934733338279944) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 74773770665992) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112711552835723) (lf 95668115193886) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564861) (lf 131952938745900) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130538755930636302) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 8781623034677966864398) (lf 2089087) (lf 2089087))) (node (node (lf 1543675913) (lf 138550545711156) (lf 1543675913) (lf 1543675913)) (node (lf 1630403) (lf 918834384776822838) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 16845832240) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 972878685588357156) (lf 3440927) (lf 3440927))) (node (node (lf 11342749833) (lf 17047617662) (lf 11342749833) (lf 11342749833)) (node (lf 13758980235) (lf 1117004865827668044) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 1130537660177088582) (lf 130307497500845) (lf 130307497500845)) (node (lf 3514795) (lf 130854232637520) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 878296496611885096) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 9150503887250951602216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 85221546786828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 8781388846397831544844) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10671480967) (lf 98967321215016) (lf 10671480967) (lf 10671480967)) (node (lf 4362575925) (lf 9371864819434403758126) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 1062934734143586324) (lf 8523604055) (lf 8523604055)) (node (lf 17114800321) (lf 101165002719252) (lf 17114800321) (lf 17114800321))) (node (node (lf 10671546511) (lf 12885590080) (lf 10671546511) (lf 10671546511)) (node (lf 1026930679425286276) (lf 9298077853035035983936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 135250333057072) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 90166933454884) (lf 3424567) (lf 3424567))) (node (node (lf 26941055082509) (lf 7084333437505344225310) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464516) (lf 1135024762163740750) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735783) (lf 138003205652568) (lf 140203907735783) (lf 140203907735783)) (node (lf 3244399) (lf 1062957271447371844) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 10134560903) (lf 10134560903)) (node (lf 135802505339063) (lf 1144046258022760488) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967257) (lf 1071941932861472780) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988130267224) (lf 9076861010750892507148) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013723795) (lf 105564659515436) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 7896071253637961613364) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 85222218137622) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1144052859925168320) (lf 101165136478230) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 99517413531813) (lf 13690847308) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 9298167925027583557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757233557544) (lf 138005085356148) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3162439) (lf 12348882992) (lf 3162439) (lf 3162439))) (node (node (lf 1433647) (lf 9371846796239801221150) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1144052852273938516) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 1071986464089030764) (lf 16443662515) (lf 16443662515)) (node (lf 3375485) (lf 134148204068944) (lf 3375485) (lf 3375485)))) (node (node (node (lf 110512261111941) (lf 112163272900684) (lf 110512261111941) (lf 110512261111941)) (node (lf 136902151184565) (lf 900814488709169196) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827037) (lf 891797947900542990) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 8781388847497343172622) (lf 2072827) (lf 2072827))) (node (node (lf 5838921751) (lf 117659421818926) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 1135006070466052148) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 1107967979624726550) (lf 3178761) (lf 3178761))) (node (node (lf 15503581353) (lf 15033172052) (lf 15503581353) (lf 15503581353)) (node (lf 57730333810761) (lf 1135017065582329928) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429788191944845590572) (lf 1130534361507938372) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490133) (lf 1062968266563715120) (lf 3490133) (lf 3490133))) (node (node (lf 1369129474381430824) (lf 1080987066475216926) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 64327403610133) (lf 137997836484616) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028021) (lf 828752500516749320) (lf 139104933028021) (lf 139104933028021)) (lf 11543085091))))) (node (node (node (node (node (lf 90119) (lf 12214362166) (lf 90119) (lf 90119)) (node (lf 12148170899) (lf 7527046293573482151976) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 1130511267736879112) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135043461982863540) (lf 972878683709308936) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9597722763) (lf 1144026468625399884) (lf 9597722763) (lf 9597722763)) (node (lf 1116998273120780456) (lf 9298059827641410191404) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827027) (lf 972855593092710414) (lf 1827027) (lf 1827027)) (node (lf 68727329366077) (lf 78070694674446) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118209782145171) (lf 139649654702126) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028272) (lf 9372080995515052818484) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 90170356203556) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 9076861016248450646038) (lf 3178765) (lf 3178765))) (node (node (lf 100067236446342) (lf 123159664394326) (lf 100067236446342) (lf 100067236446342)) (node (lf 110514274869385) (lf 9371954905720602493000) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639757) (lf 108862053679174) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359067) (lf 972885284000301124) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 16643981379) (lf 2483101701) (lf 2483101701)) (node (lf 134702322573477) (lf 7527172394363048755240) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 1130537656016338952) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538359) (lf 828743704692031500) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 918828891447050372) (lf 112160789856286) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564843) (lf 7527082325669036064814) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 101165472841748) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544365527102) (lf 828752501322055700) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 153937533648904) (lf 12214452278) (lf 153937533648904) (lf 153937533648904)) (node (lf 55531042086981) (lf 1135007169977630774) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 10402529328) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 882795692287361060) (lf 3227941) (lf 3227941))) (node (node (lf 3154485291) (lf 6420223629252828135454) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1135039061183922252) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368015970476) (lf 10402725968) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3342691) (lf 1108004267937939544) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221666949) (lf 107213658636328) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 131952670261288) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1130511268005314572) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372063017957968232630) (lf 972854491231944716) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 783713206178758790) (lf 11274928168) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107757) (lf 1135002771931168814) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1130537656821645332) (lf 15101321431) (lf 15101321431)) (node (lf 16980582625) (lf 1071938082557263892) (lf 16980582625) (lf 16980582625))) (node (node (lf 1581215) (lf 138551351017536) (lf 1581215) (lf 1581215)) (node (lf 98530627489893313900199942) (lf 963875879145603136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 138001998348358) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 8707836070477622345764) (lf 3375425) (lf 3375425))) (node (node (lf 95119232770189) (lf 810734799982854174) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 1144052852273938510) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1144046262788374758) (lf 1130534362850115672) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3228021) (lf 1062958370958999622) (lf 3228021) (lf 3228021)))) (node (node (node (lf 13355835527) (lf 1144021519950659638) (lf 13355835527) (lf 13355835527)) (node (lf 16577388723) (lf 7084360466799689891884) (lf 16577388723) (lf 16577388723)) (node (lf 136354476007638) (lf 1130538755796418572) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775325369) (lf 6051207674188580175886) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 98966046916740) (lf 123156845821996) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341871) (lf 1080973873811882036) (lf 8523341871) (lf 8523341871)) (node (lf 1843417) (lf 1062934734277804054) (lf 1843417) (lf 1843417)) (node (lf 3195139) (lf 891813891356016662) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 136353133035596) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 918844280381472840) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 1130512371275055172) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 972886377069330480) (lf 3391821) (lf 3391821))) (node (node (lf 16040452267) (lf 9298077834343338311710) (lf 16040452267) (lf 16040452267)) (node (lf 1513262256791076936) (lf 90170356359204) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 68727597867123) (lf 1099009161364930670) (lf 68727597867123) (lf 68727597867123)) (node (lf 3539325) (lf 1108015258624950376) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (node (lf 16308920467) (lf 7084333443002902364200) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 85221278613512) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 882780299124572168) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 138551552344142) (lf 13624500363) (lf 13624500363)) (node (lf 499739) (lf 1080976072298299436) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 1062934733740933134) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 101164599869454) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782145159) (lf 112162266251316) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559225) (lf 8265006136212335362102) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 1071946881670430756) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 90165322580004) (lf 3211535) (lf 3211535))) (node (node (lf 126456052433030) (lf 139652339056726) (lf 126456052433030) (lf 126456052433030)) (node (lf 972888033719779464) (lf 9372062992111659581512) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823949) (lf 108862053875782) (lf 132507057823949) (lf 132507057823949)) (node (lf 3490139) (lf 972886383511928902) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 17046683715) (lf 4630618117) (lf 4630618117)) (node (lf 101716973625493) (lf 9150485872852442087464) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 1130481581190922252) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440087) (lf 738667307924226060) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 43433863667727) (lf 123155906297886) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466523) (lf 9371810776238875213870) (lf 1466523) (lf 1466523)) (node (lf 138553499295948) (lf 891797948303196180) (lf 138553499295948) (lf 138553499295948)) (node (lf 9408965512754617893054) (lf 738671709728833556) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302683) (lf 16107618358) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 9371909859828724056118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 10402725936) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 891802891542118436) (lf 3506479) (lf 3506479))) (node (node (lf 11745452171) (lf 756691604454309918) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 117653516222542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324303) (lf 130852286480464) (lf 69826438324303) (lf 69826438324303)) (node (lf 3260777) (lf 1108015263054217324) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1006706695) (lf 900814488306475052) (lf 1006706695) (lf 1006706695)) (node (lf 1396180759362289686) (lf 1116985074618368040) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 5973401673) (lf 137998105182220) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 891789697402585100) (lf 2039929) (lf 2039929))) (node (node (lf 1155209) (lf 16107503656) (lf 1155209) (lf 1155209)) (node (lf 12685058221) (lf 7379517383576880857140) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 85222217875478) (lf 17114587295) (lf 17114587295)) (node (lf 16980385985) (lf 7231862349700968775702) (lf 16980385985) (lf 16980385985))) (node (node (lf 303139) (lf 13422461000) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 1135012667535818816) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892551) (lf 12349300840) (lf 1892551) (lf 1892551)) (node (lf 3522881) (lf 1107975676206317604) (lf 3522881) (lf 3522881))) (node (node (lf 130303739076749) (lf 7527091324072197799966) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 1144031961552699476) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983726) (lf 138004547862632) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3277175) (lf 8781623065464292442182) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1122313) (lf 918844288233209928) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 1080962878158569516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 738675560569667598) (lf 761939) (lf 761939)) (node (lf 16711884985) (lf 828752500919402510) (lf 16711884985) (lf 16711884985))) (node (node (lf 98966046916740) (lf 139649520484396) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114341567) (lf 918833285265195060) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 90170355744804) (lf 827427) (lf 827427)) (node (lf 3326211) (lf 1107986673470193686) (lf 3326211) (lf 3326211))) (node (node (lf 810742502202318980) (lf 14362001486) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 963880277192065096) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 972885282054144068) (lf 1941613) (lf 1941613)) (node (lf 3178833) (lf 118753162035248) (lf 3178833) (lf 3178833))) (node (node (lf 16040452239) (lf 1116979577060179998) (lf 16040452239) (lf 16040452239)) (node (lf 102158438002440724053245970) (lf 1130480481410842632) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 1108019659154571380) (lf 68727597867061) (lf 68727597867061)) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 688195) (lf 1204359) (lf 1204359)) (node (lf 64324987297813) (lf 7379517376979811090472) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 1130522262853320712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511223) (lf 7969885227341442498568) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9887797121270128132100) (lf 139651063988308) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1007679) (lf 1116987273641574444) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 1098963530759962638) (lf 1663131) (lf 1663131)) (node (lf 16980484317) (lf 7969885230639977381902) (lf 16980484317) (lf 16980484317))) (node (node (lf 963870385950048390) (lf 123157382692916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 1080973873946099766) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1107975678689460260) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 882806693040783396) (lf 3424537) (lf 3424537))) (node (node (lf 57727112224777) (lf 139653010145376) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1135019264605536332) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 1071965573368102982) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408225) (lf 118759604551760) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 107212987547678) (lf 9463472261) (lf 9463472261)) (node (lf 134702859460773) (lf 7896125290236420390952) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571270) (lf 1130485979237498892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 738667310071709708) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9961593105864873598982) (lf 139648580960286) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2056347) (lf 1080976072432517166) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 1130522263658627092) (lf 8523620447) (lf 8523620447)) (node (lf 17114833089) (lf 891813891221798932) (lf 17114833089) (lf 17114833089))) (node (node (lf 10551960965571011592206) (lf 109964048269376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840311429) (lf 8265042170506912530496) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 138004682096688) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 8781541981979301953572) (lf 3391797) (lf 3391797))) (node (node (lf 1417261) (lf 6641602572536254922782) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 139646433132622) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503516619794991923246) (lf 135250333057104) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3244397) (lf 891820485338775620) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764852231) (lf 1008913530458210348) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669491) (lf 1080987067146305576) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 137998105378828) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077785) (lf 1062926485121794060) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 95669054717996) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 7379562419573154644020) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1130511268676403222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1144052860462170336) (lf 738672809240461334) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 29140078370853) (lf 136352864600136) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 9150548936441364922432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 130854233006190) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227973) (lf 108863999754288) (lf 3227973) (lf 3227973))) (node (node (lf 1062952877763674252) (lf 900806792127774750) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 139654083887188) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896979) (lf 138005084799080) (lf 7986896979) (lf 7986896979)) (node (lf 3449251) (lf 1071975465952673872) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490004103) (lf 131954817695811) (lf 13490004103) (lf 13490004103)) (node (lf 136902151184567) (lf 8265006130714777223212) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007711) (lf 138001058480142) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 7969732108252646506510) (lf 1040507) (lf 1040507))) (node (node (lf 2080563207) (lf 112161863598126) (lf 2080563207) (lf 2080563207)) (node (lf 12819226783) (lf 1116991671688085556) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 882795697320525860) (lf 942187) (lf 942187)) (node (lf 3482023) (lf 972859988790345750) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049348) (lf 16912449614) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57730333745221) (lf 1008916274136907848) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930162339885) (lf 1062957274601717828) (lf 59930162339885) (lf 59930162339885)) (node (lf 3342675) (lf 134148203872304) (lf 3342675) (lf 3342675))) (node (node (lf 35737416622121) (lf 8265105202209998159902) (lf 35737416622121) (lf 35737416622121)) (node (lf 1089988771729391762) (lf 738675560167014408) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434528969722038816768052) (lf 7305577260705321746440) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 10603749406)))) (node (node (node (node (lf 873778601320824964) (lf 15033172035) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 101716973740197) (lf 1080963977401778216) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1130533257969762312) (lf 119311441748119) (lf 119311441748119)) (node (lf 113039213253971786519593014) (lf 972852293282758664) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 11610988677) (lf 98966650126366) (lf 11610988677) (lf 11610988677)) (node (lf 1548467) (lf 9298167914032467279916) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 698140415546802196) (lf 6510321741) (lf 6510321741)) (node (lf 69826975227999) (lf 9076861011850404134926) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5972877333) (lf 139650057355316) (lf 5972877333) (lf 5972877333)) (node (lf 1663171) (lf 7896125297933001785398) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 107762541953072) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 101166076461092) (lf 3473695) (lf 3473695))) (node (node (lf 12416524425) (lf 138555109113976) (lf 12416524425) (lf 12416524425)) (node (lf 1053954476615417994) (lf 1135019264605585484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 1107994370387132486) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539297) (lf 134152767570000) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 900812289282998307) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 9298077839840896450600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 137998104920076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 9076536751577721241612) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745222791) (lf 100066832859176) (lf 11745222791) (lf 11745222791)) (node (lf 4362575917) (lf 963865983540903982) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1130533258775068692) (lf 6376054815) (lf 6376054815)) (node (lf 17114734817) (lf 7305793440084505690132) (lf 17114734817) (lf 17114734817))) (node (node (lf 12819095703) (lf 117660629778496) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 963875879145553984) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986864231) (lf 138005219033136) (lf 7986864231) (lf 7986864231)) (node (lf 3359035) (lf 1071946878650286116) (lf 3359035) (lf 3359035))) (node (node (lf 59926672416805) (lf 9371729702649489375262) (lf 59926672416805) (lf 59926672416805)) (node (lf 990904631520952460) (lf 136355548954702) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058031) (lf 1062968269717995608) (lf 132507192058031) (lf 132507192058031)) (node (lf 3285391) (lf 972885278631592004) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 1135014320159031342) (lf 1122439) (lf 1122439)) (node (lf 12416639127) (lf 9372080988917983051816) (lf 12416639127) (lf 12416639127)) (node (lf 8120901705) (lf 1130534357749841932) (lf 8120901705) (lf 8120901705)) (node (lf 16712130805) (lf 5534689832924518449166) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161207443) (lf 112161729380396) (lf 14161207443) (lf 14161207443)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323098192) (lf 137998776270870) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1144050660901912768) (lf 891795194289455126) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 95119098552453) (lf 13690896460) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 1117024661869101120) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 135252279517302) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 129754720993328) (lf 3211591) (lf 3211591))) (node (node (lf 61026184060943) (lf 918821190637289502) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412361) (lf 9150593984532266614870) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 1130534364192292972) (lf 16577880275) (lf 16577880275)) (node (lf 3391869) (lf 135247849914448) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13490266249) (lf 112155823800355) (lf 13490266249) (lf 13490266249)) (node (lf 136901614280873) (lf 900814489111822380) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810643) (lf 1130512367651176462) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 9002749776382260445198) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 123156980039726) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702576) (lf 1144013269855010868) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 90170356006948) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 972859989864153110) (lf 3211529) (lf 3211529))) (node (node (lf 12282306695) (lf 1966164) (lf 12282306695) (lf 12282306695)) (node (lf 48933703852041) (lf 1144024264971288648) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429720636300764741676) (lf 1098986071620747332) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359063) (lf 1108004263508508720) (lf 3359063) (lf 3359063))) (node (node (lf 1369129474381414440) (lf 1117024659587399710) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 64327135043605) (lf 101165472743432) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 738665111048454152) (lf 136905641205941) (lf 136905641205941)) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p31842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc86990f301e209ec0a680cb218e05128a3cf3d1e5e0dbc29e8315033243b4205834b0eca1e4c3d89147004200a4793831b067a144c2ab51479e7a3cbc29e831506de102c1a5875d0fb21bf48a2c19900e5450e80d90c8a2833cf41c28f270a320d6c89fc53b0aad44f62b086910b41430e38290c30aad44ee8618704a2731c0c0fd87930e690d5618e835b06a9419e25b90668f6b1f6c3da51378a460ffc2fb51358fb21c323dec7cd0f7944ce0e0851f075a443a898c0c703ba07ea897c11d1da544b601c8080a257139c235473f8fd61cfc14d5129a12a3c9a893c2cf048544962a083d30691448e28685c8a243047c769511f8c6610f288ec31b0679446e1a49119816a40943b05117891e122421b5115819a39d2885c31b0086442a889c22b051144461318286a21f157c2bf510d8a16007a885c3bb067544261dc83b50931188e311851084d71a4436c426784ce09ac15c47a380e6048409180211e363b4c756823321791d663ed87a309f91bb63768758a20f1f643e5510584661822881c261031944061898029065d43fe2b085c8a0a310ac82850fd8bb21a4430150fb83620ae287cc029212543de01f907ca1eb0c542a1840d069543ce007801701d143c62738466a1df193c21590ed89ce11a2875c1231d5943a6813875ea1cf08cc07650e38eca438c2a9442589120ef220fc425083e1262872d0e10ab1438e3c987b0a1c342143d450df8b46143430150938626148c1fc832e887f0c741c39092887b10f4243843ea1bb01b481f50db8bb214bc28850d987f60cba86bc52f2129173618d85cca1ab0d6c1c285590a323c9a869c027004638da110c543082a0d2a044c03f0036022411082b8a1a31e4c38150cf80ba0202866c055010a0032812c7cd0e2129c6008800f0221299e00781128cc31764330864886a30c741a8424580ce0d52120c245053e090230fc06d2049046608c8ae3058e299a08cc2c1057a0afc53841158232005c08a460d8a76145c2ea85530f521f643e5861e8c0f01040b745ab8c1a140c30345a78b5614042d350cb8bde17c45a750c98a7a1562863c2f305ee063a862c0d7022543068608f98a1871d143d950178a56405a0acc14f005a070c0ac50c19f2e195c7cf50bf8bb242c285ec0d701d942ee33f867d0db5192e2ec86088c8f191c284864aa17315340c750b785da40d285ac31b09520cfa859c24d0faf1fb439ec7d70e7942c62a286ab0c8942be322864304da10e23e2c7db0f89088611080e69ec33d847ae50ad8356007a84dc05321350d2618a83489f633ec432b8fa6a157081415c50a98ca63e8a853c04701d142962a48510a147067c2a490a180be062a392c0730e4a1f6c37f509f8f5a1cce3e68732a13b42143b7509b862a0d24039875d0fb21bf284cc6511b71425e1c0836718191dee3eb877aa12b0c6c1c59093807a0cf2848c5110d02177c24c47df85b60c02379c7df0de61e5c26c508f85b60c0a3eac7e30cb21bd637a87d4a11b0b04345508b89421a22844c3130659421e18a8344a10b1f643ae5083829e0562345c6750d15176e34085daa1030c4c28c83730659176e2ed8498a0ff14641bb8558a0fb035c0745071a0e2136283dc12d05c203e409c5079825a0b94057813aa0b70b6c82d50778cee18543515075858e15e4347507389b641c6182906f8f361e743a6506d88361e0438e40eb81d60044078506b807614c411881a102e91ba600686e90dcd41a62b3839e86b301ac1ac506789b61a9c832c7e90f29418e09487990e2f1f5c38b4359863a10d42a583589ec33d6c32a8f60a0c30be4357505f8a36056282ec20d0571416e1608304a0b3011c07650579f2e3e6432a8fa0a0ab10a41ac50538036044a828c0d7022d1abe33f86ae8f930c6c024801e8f771f643dd46ed8dda1f22649cc9519261262827d0490f55413629980490675412e3c98758a0931f6c392504784260a0a395c0d905711bc6378872a812304cc0484353863a0d4a822c31d06a940fe18e903ea06f089c29885dd0c151c6681b87188e3f16b40f846f78dee1c7a344c6750d11410e2b085c6a08319fc0c785490a9a1aba81fc54f06a940f62a6818ca0770374088503981ae044281bc7eb0f2940d60d481f0a0670c741ac5031863a153c1ac502f8a9e063a816c1a90b2a075a815c7570e171f34385476b8fd61daa3dbc7cd0f6d40a625483bea04f1f6c3aa50258a9e0632005c00b0002147c2bf832d20471edc3e687568eff1e543b6c7eb0efd1bde37b876c8e5b1f8439650219ff21e5a3c1c79d0f051e0637a8780a03f1d643c98728a03b0b2c806501b8eaa1f6c3d550198bde0b1434650178ac2168a39cc7390fae1f8a80ac4ff0c89404e284850d0b8d404627f85010b8d403e2a28644a01b06a40eb500b8cfa0b4c2cf869a8df71bec39d824ca0131e8418150078f420c02802c15d059e074239bc7e10e6d400e18f8321093140061f6841a9fff08147fec1a9059e0ae23d0cff90e911d3e37d877f08351736297833c8b97172c28385cc8df31be43a746e58dca1e8427e4ffb81ae007a7fcc7e10fbd3fde3a38ff58fd61c627f9c7ef0e431e7439047e98fd61fa27f8c2cf03a53fbe18289ef8fd21fac3a34309896a12e44f7430786120a2c18344df87360ef226ecba507ba2efa236c4df08da13727f6c2d9060d) (ReplayFast.packedGroup 6 0x3b4c02c8f2f083f153c1c4904481a7020c76980d300aa4452069c083033e017c76980b7023e3ab4896835b070e034a196c3872089088e28c8556820311ec14d91210f1d034e79e8f270a320c4c05b80831e36067c30f824704463cec769915f1e86104432a853b019e38dc066802f1cea021406980f50aa61eac3d487db0fb21b9c3e5800d09f61882069c2231e763b4c04180b700c23c6c0cf811f1d5a033c71b8039019a39d4042802f0a9e062c0ee861f048e457c7a1841101621c3c38887db0f9a1d5438a909302023d0406990e6861f00f41c38080850b0184822426380661d72111c083044602da116c5472089088e1c48061207d02de0418f3d1e5e444c11680b706b60dac1b08f3b1e4e435c7a0865121dd02de88980831e7a3c6c05b8f3b0caa1f0205bcf0f1e8608b48898f1b04c63ab40418f3d0ca23d0486b8f27006644a402e864f1e5e0c546808cff22c2067c12f875f050e0a140c3818d0fb60c2c18782230a12142c27f85070a921d5415c8f3f065a06bc05b83a10c060e7c349841e9e1f3c6c8af8082845b444c79e8f2f01063b4c8aa8ead023e3c6c79d822d06c23c9c86b8f410ca21f068af8f42845b08b478744f9a1d20d22116ced322aa3ab408f8f3b1e360354889864f1e7a3cbc29e83150106340467f916122be067c3af87651e861f6c3c986510dce1f047a0831121ae0a24793822d0066455c79f80cd019e39d471b90cd07a6077c27c85b6a2ab444c78d864f0106067c8af91551e85442e295910a9fff0bc47ff51139e7a3cbc041805f22260d6c1b08f27007a02040cf8f1aa2431e743a151139e7a3cbc29e91211d5a3c6c8b087650f261ec48b1911322ce3cf2889c083033e457c01c8d0119fe444c8ab916920fa3b4a8b4cf3f1e5e3d0c79d840d010603cc21e80cd1cea0f4c5dd5163a2c21d943c987b11e7a3cbc29e9162a2af067c02f90a30a92079c0f69156a2270c3c889515d81ae45728b2c21301d944860418f3d1e5e14f478d819f22c21d943c987b122ca3cec8908311050e459e3358f410a2e154a8b2cf3d22c744a42a951618106457c7a1819f00be3cf4797853d062a0d2c110840b1da6097c0c681870a9202dc79f515f80be067c88150518d56191a131c08300723cf402e80d721ce3d043288f4304c641428aec26d022d456e01c907ca2b30e741e15157831a454e12a82b8a253020c79e85130a3244a28a6c0cd01051c362a2870ca29700f41c590cea243097c89040b783ba045409a80c11cea44941e98761204a02da8a0c4cb20c144be019907f20361d72882c26d207943f68708556a1db0e5482250eb8c4213b42a950d983ba045409a80b6a1a709843338286a0ab09846ffc54d031103c611580f08f6719bc87647a38f2e1de63f087788ebb0c4c28c90d88e070c5438146618a9a0984330408381063c3a197c313065d1c363558642867b01a413690b8811314a487e40839e3637fc19e905508161d74797831d1e7a0e0c0cc8d0119fe01b40908ed3086a097c7a1902f0a7619540ee81231d5a035c81c8135027e04f473a804f010601cc01090d3003e022411590bc81073cf438286fd0e8a1f643d9870d20fe02c47938083008e007a3aecf3d0706066418a853d00a60d2c3b2875d0f261f643d886fd21aa1e8c7a050d58a2e195c86450559bfe0cf478d90eb02423b4c034914c8e07103c1a5433d9e760cf43378f1a867b1c0c18e8f3b1bfe3cf482a835b06f63c9c86a84291da604747568047067a13fc8799044a1ab3cec82a835b21d941563818f3b1bfe43547569055085244ba82acdff1e76415438190d51d5a3c6c88280251e7a066408e8ed321da452c7a1807322821c128a5c06b0a964444131830d050a045c33080dd048545063a287b3228143563818f3b20aa37fc79e81991e36454c21384291e863b4c29d805122aa28bc8a590d4a2ab3cf43288f4104660c441445153a2921c0a8a6c0d704be045a8a0cf3d033245028a5d14b070a3c9a8a3c385208944160288ed3218f097c30f47358a3214e42ab47039e7637fc79e81991e5e0dbc39a8f1b0cce19b47a18f41220a1ec43c98703218e014c18a86671e863cf41b781990cda3d0488287a90fb21d741108ed30f621e4c38180d722963c9c02380ed04ea4532882c5170ca24322878c52f22091cd67978dff00a63cf41b7853d062a41540cc8f1b21e2102c1a587650f261cd48a38ed300d2097c143818705fa07740fe51479e7a3cbc29e83151bfe0dbc02990f108160d2c3b287930f623c6c82a8199023a3ab48a38391008e43cc07882331e82145c86486511e86440e2a69102a29f158435585c6a0ab068c3379054a29b3cf429d831506de014c1a5822108163b4c034811701ae431e8a68eaca0ab431c7698069229e0c742a79054a29f3cf40d190c71da637fc79783150a7a0dbc029912b0722453c205834b0eba1f6437e914d1d5a4546023907ca29f097c08a814908cd45360298f3d06de06640128072a1df43bc7a150c79e7a37fc0cc8051218e01b42a7904506b60e1479385192292109c7a1853b0aae452e0148f3d03321ec43c9870300e545260369030a18f37fc08e8ead00a203cc79e81a31e5e0c5429e836f228e0e4402390f1081611841a5875d0fb21bf486380f101d209ec06d814d099a1102863c0471e7a066467f854d0846)) (q (ReplayFast.packedGroup 6 0x3c4c03f80cf1c7602147688f4d0a92062c0c681dd016a40943b0834721ea103c7a7826d1dad3b4602b87cb03be4462755c0950162015c04183cd00be0d6c29e83490ec2409478e8eab0a9201fc067818b03ba02d40428e309d57020c1e6805701620d6c29e83490ec21dcc1f3845d00ae14f41a490850f521d843de855309d63c242db8f228f67081411d47138a9a062a04ac0b101061c4c22183890f66436c0678e35010a1fac01783a70eae1c2c04a471380be02c40418f19033e01ec8738cfb19fa3ccc798838d0e2640bc2a49157031a097c768811f01e23aaa3d7c5530c421e2c3d74713819e38d4042915f1e721954786808301620d6c3898f3703be43941f283a10752253479a4713a2be3ce432a853b033e017c2a490a3031a0774123825f1da2015482f80b50e2644d43c587a921d53c668738f18a24b079c15c51218362144288ad0e507c9444e2e88534a063406c2ad502fa06240ba882c4110c4143be3d58552a1d317fc19f50d984be43640c344f9a10a13e2871d0e3069116de0ef85b6a1cf017c81850e58a721dbc3b987bb0f5a16dc2758552a1bf417c76850db9e660e247a250d78caa3c248af8f14a1ab098c866d01b0aa542be0678e24a1530e8419f507987ca41de2ae87eaa0a3147c042802f03823d2e04b902b21113ca63f590270f5614642a94ea9826a38ce269814c8057409c02b83151d5238cc06a808500561ba2792c3a521011ece79283890f653c9679883871e513c5e17a82b880571fac0158ea89e1714548714ecd84663abe33582889cfb14542a9494d8a560cfa41fc54720651f8603f80b08f670e2c792470d8cca414227cc7a9044511a62ec865f0e1902c6041894d0fc2017c1a980b11cce39cc2348081007a00dc7388e251cf2016483a84151d02440c7374469833e39ba058c05f06a61f844a680831d9a01542348081004200f401b803901620f3427c87b3107d21d684e83e4907f20fc43a8f45023e3aba43ac53d06921d7c3b090270ee60f9c28c87eb065e115471c483f9d52047c79444f99e3e38c427c8f168fb73c4c78584f91c5d02c602a8f331e4a38d475583130fd60e9c04280d50ea61d5c89a800d0e1621d441f809701f602c40f98f0c88d3020c4a687e11d9a015402f83530322067c78c83cd00f2033c73e8f1f0a7a1f6c1a4864f08d139f678f8f1d0a7a0d243ed876108ba39f23f5c02f0fd53b3602f83531d9a020401e80371c553b360cf8ecc8a47148c1974e7587ca155c1d08f4a88d311a43b084d31cf92c465b780fd16211f8602f835301061f8401e8e7501013d2e289833a9db710547a54ed59daa103476d5075805e14f43f58ecfa1d20d2a27cc02f0fd614f427c4e2b9c563b5c7688ecf0a7a0f3402b802f09f21faa834c3cd081e2dba82fc40f08223ce22aec7730ead156e2ae84e90ab54136715840f1c7140be1e783cd1e6d40660308352a017133c0a24f43873a02427a0ccfb19fa126279fc3a721113c3e84484e906912536787801100ba020c79f8117129a097c73783cd1e313cbe3b983e4929b3c3c041803d129a01747974f3f80ba0d4a79ed01b04453cee78b83a71c613cbe1a987e18fc23ccc1b98f249e1f0174040805d06a6020c0c88f0f019e067c7378f1f1e32015c29e83cd0fb60d245b7864f0ec211443b98f1d07ce134c2344f278e8e0c0a78dc2230a3200cc3d59027065d3c3e02e83531ceb020c0cf8e749da70e841f24ead8a7a0d2273ec77307cd39ee2a383569ceb3c7c1b38f189c6f19442aa4d018a7a0d2484e83e68fd70e9c84047e186ce0d7479547db8a7a156c3d487ad210a1dcc1a483e500ae0e8471283a7075239c473d87d98a560cea3e6c7cd1e211f3e1e683cb1cf91f362068f148f8715240c547bf8a9a42ba1a2c06906891836328860c8f4f01a48ae47a586d643523cec31b21b5088618a82208f3719448544793829e417a3c8c67520e91e3625e9076827704b409d415b829e056a195c313065504e60968138826f04b409b434b862a0d2a354c6770d511a9633b86a48d4719dc35147518cea4062346c6750d190d1e18a83468d1f19d434746a78cee1a9a131c37704c5022632f80888e471d44391477d8f3a1e6a3a2c79d0ef91bbe3a286ee8e0b1d1438247418f261d02375c7930dd51d963c987648ed31f0c3b447438fc21d0a371c7e10dc51d9e3f087668eeb1fac3ba473b8fd61cea3c5c7bf0f9d1dce3e687728e131f6c384400d8fb2003227ec7a709f91e263d284fc88f71e4423d47878f1611ea3bbc78d08f51dd63c3847a8e871e2423d43ef8eee0fba3a0c77507dd0a6e3a1829a8dc71d0414d400d8dc60032375c6eb00191bbe377800c99ff1a4429490de8f97015c8924245863a09120acc52102b11f0618f90688f1f130c83c40e1826203822f1c6810bc50e7e18f839e86730c6c19c433f86360cfa2b6c6830ad90d5e18e835687ef0c841fb4145825e051234dc67d0d350cee18d833a8ebb01a4882475580da40ba38ac31b209902de256900a8107020c79780b700ae1c521a2c1150182061a069c53d062a43941a240838106034c0ed8f1a8e23153c3884715a29a39d2388c05d20891c3e05c801e8dcf0ddc89741db833e431a069c0d31e3507560ea82a103b513ee319867081a7020c02f80d31e7613ec20f80b689f7020c0698f3b00be) (ReplayFast.packedGroup 6 0x398403986ff209200b47c145b79fce108600685b71c451076210841d0931039e7f3800d1c46039c2dbc3811fc113ae1d0908881cf039c730800d1c46032c74f804f00e6032c74f8fe91fce14e473086fd21a21eec3d88f830aae13ac79985b69e73066c7d741c7838e0ae23b4d1471fc9039e7f48fe101ce0f3c0658e9e81cf3f9c010800d1c46009c7a880291f8200947658f391fd6145c3b48fd31fd214e473085570f5a1dcc1f283a10e2a0e147f281211e0e3ebc06b822f01cd3ce62998239067e028c0bb47699fd23f9c29c8e61001a388c02987690692426c3b08021004e00a43b98f511f8214cc7f090a907c93cde0918eca9c5714e41e58e2a8eef011c2e6476987963f821d8c32f2112128c1f683b10ed21dda292c52500593cce1e78fe09e5b08bc0ba4f2b8a4e4222791c5271e7d3b5e2a080231dad15b61cd856c9e2b08141374f138eb61c140394edb8a823b5e1e5909a9c7f38fc7834ed3801a388c08e8faf045e3b2a73cc54f031539860068e231f0606647f34e3f823a3b2a383c2291c7d00360678e790019072e1b38556801b3f840e5800d007a0e2c738400d9cba39847838fc1062600bc1d38ed3019a3a7c042805500be39847838e5d1f0644b40408ecb007603547a8814f037a003438380969da7072c1ad83891fa6016478783cb079a017c7f485e11d3d398672e8faf0396017473c914b1f8239841ad83891fa63f847f383a70fd61d5c3b983e507960f3412f8fe90e1e3a7a730ce5d039639e48a58fc11f06433c01d8f5103aa39840de8fe1074e0f045034e79833e3eba715d0fd06911f6e844901b0aad00b601681bd21050f1e2988174865b0814178826e83973ebc3ed8fe5065a3d440e5822f03b638aa0e5cfe70fb63b4c7f083871f8239e4030832d1ea200ec6f28de302de06dc76b85d30bc23a7c7d7915703960f1c72e4ed983f6427c2ad4ed79f5e1f6c030832d1ea239e401d817509fe3b4c1c38fc11fca14c47f583f902de39fc7f08de51bc6187c0c5825504b206a415c81cb1cba0e9c5cd4ed589fe4112769c7db00c239e41968f511d5700ec0404e81859e403273fc0a3078139e61968f5103423eba738c05f01011f6e3ed8fd3065a3d447f280cd019e3a7c7f08e5d00ae0d941e68fe70a7a0d2478e87611f821dcc7698714950308a48ab47db9fa60e3403f835b065a3d4401d8f831bca378c299817502e63f8416780cd1d3e0f340678e5d010a3ebc76891571fd11c4682487ab0aad0cb60668fe115023c1c74f8e711fca0cb43888fd306ca0f347c18e61089a11747f3851b01a51c461c38710865b01743ed80571fa6153c19647db80ba39e473f83cd079e1f6c7e94e7f9fce3f941be8d011fa6076c7d74a81819e2a0273cc35b070e3f4c7f38e75879a3402540ce7102aa3e0c72e81d5037a39d47f08a8100c200f47d78e77833e0202540c0f31fca3f4c21e840f06ca2a0273acf831cba06f40aa81d501e639c47f2838700fe3f4c21e8fe7081e06545064e719f8200d42938fe51f0603340678e9f1fc239741b881bd074e02147a54e6f8eb61bc40ad4e6787f60cba730c1951fcd38fe0e5816e9c7b149c841901f065d38ae7158f069c7706340c581751ffe05ca717c53302e938ae08f8eca9c4b14cc0b947e182b63d423edc22d1fd1120601a916502b50f1e0178085074e1fac815809687830f0424083c68f9f165c2e947cd8a32450c3f547bd8a7a0d9c1a48761210a1dcc3d48e748e1f07bc2a4818e8e07035c38790c48bc307bc3e144ef9daa103c76d44ed9e7a1faa1f3c2f304dd03c632683f50bc20382058c21301d5025602c8702805700ac058835b0106439c73980951cce01642768e77081e1ef48af8e810a8608843b090850ee61ea407887cf07ce11745dd84ef1cf103c66388c6f22ae047c0788e608f7b00ac73744ed810602c401590e71ce60254733805906b60e2c73c8e711cde457c740841520ea42ba04ac02b0fc21d7474090e71ce6020c05880951cee10342a1805f06b639e432a84ed0f9e421c5dd90850f5239bc277c5530cd6145c73f409580be0d6c1c58e791ce202543e784ed8a92063412f8e6e812b033c71283a720f100ae058835b010602541e680571d56457c067802b1e9e38ec2a1808506921d8481280b503ba428c7a681df1e2500ae0418095079a015c058835b0a7a0d2484287a90ec21ef43b990250ebe3aac02f819f019e0d0486c84ed071638ac1f384d30fb600ac2a9864f08cd00ae29e80cf079a13ac27785190b6e33e467b802b1e5a455c078c03901e113b604183cd00ae0d6c29e83490ec240940cf80cf22be1f342768e3d010a3b4405a8e2f03ba428a71ece390caa38fa717cf530caa3d22276c0570a7a0d2484287a90ec61e2c3b087bd204a457c0cf805f0aa613ac27685b71c5e1524851818d03ba091c05a80851c7e41343104e2f80ae0d243b1878b0ec240947a98e3d1e923b6420680850c4202ce07c80b28f9b015c29e8349210a1ea43b1878b0ec2409402f8f1121ae1f3478a8e2f0aa6021427680b50c42077412381869d57020c058835b012a3aac1c58ed71e56015c1e68f1d019e38ea78ec02f074e3c3a78cc4d90e861e5a787c3e50ee21dbc81390851e1d3b5e02b83cd0a7a0d243b0877307ca033c79d4eab812a015c04183cd00be02c41ad8eab1e8a))) (q (q (ReplayFast.packedGroup 6 0x1cba894c49d08a61352892c1710a6214b434d4f51896e3d42891c4a70f21446626486ae8ef71dec20250fd8b221614288509f897a427a87ac2df0d4943c616285f30d1943ae3c1841aa1cf027c04c801ea1cb081411f50db89120f0a86cc3bf21af14ac88e5007a00e1a327a9c4c51ea53cfe25286591e7e1a32180c3010f421a3a861c48f07851f5e3eb86a4875f0e641d74739858a1ce434650af8e7a1c720c4c549031142a62e082f900ca07c2851c7e90d4d427e30a86a4a0f3057411e50758be2196282fc5e5047d0f5e1cc83d6a09b019400f502f8fca1df426a502b8b2e3fee05181d69fd708cc2d54fe78b661a9a39cc739043515ae7fc8750811f075c047856b073d3f9623a84009fc3090c7e9c2ad03a53f0625285ed0d193ebe37a87ec9f071874352424d81fa09327a9c2e31ea3185c3524f4f818207c279fc6f50fc51e0e3c187ee9e730e7c24c4f37808a05ba783c0f30c1e09ba769c06b06a53b2e293802c9d5f00ec0b94e6180c63fea080c3ed02013976392802c9c4743443d8855a81cf0194387400d801a3d4479c8eae81ab009c3928706801b003471180d51fa6014c7f38e611e65035606a80e7019639721aac70f03de043406340e79fce039c2a380d500ce0d540068e23004e05547578e611f061c1c0d187290e1e434412f807300a23c1a757c0e70bc2035274fc51b0aad08b6033822c9c7f08bc0754de5874e2312291c3ff0a451f861ff8f1a8bc301942f047c18a12448a3b4c02506f2399a356c04102e51a562998f3e8d2710a481940d581aa3f9a058c0b102b5120629384808843010406841c78a66012471d40ed83163ffc0c640d581aa039c2a481c7001a388c0768e3e883b01a412f818c81db0354073854901da071e034818d04be3eba076c421001a388c74f804f1f063c1c07680eb1fd6145c0068e230332084c34986ff209210740ad81c6883b003420e8e228d2700347118073083b009c0e3ced31ea103b607682331f5d03b674f8f8301aa08e47a8841d038e03b220ec00d1c46066401f80471cba3f04383837b0e5243447a24239808a14c411c8174838f035407385491bca378c00b80d9031606340f681e704de0ae4119830d1d5d03560068e2301aa3f0401480e70a92071c7e9806d06aa146474f804f1f06066403986ff209240cc822839508523c1c0068e23023a3b2c7d780eb0336084c3f040d581ce15240e38fd300da03540068e231d3e3e0c027841d0ed117760218338883b039c2a4806d06aa00347118199083a01cc86887b10ab6193c37f90491bc6195c7d78feb03363d443838e5d1e6e010c29790f1067e0ed41dc85db0d5a404a20ec00d1ea6388a0e3c00d1c463d4c29e800d1c460dbc7c181991e9e3a7a06ac00d1c463a7c02780d503223f9c0e38fd31e661a4a0e3c41d01ce15240368769038e10743e08e5d0086039c2a4806d06aa06447f090d10f62156c32b8feb0a1b14bc19f41c781ce15240368355083a06440068e231bca378c0e38331070a3f947f086ff21a241243d8855b0c9e195c7d78feb03363d44013851b02b6084c2d586090d661a5428685dd0b9e07b48924fe18322003471180731ea7009c34947c181ce1524036835503223e0c0068e23004601cc37f90490d261c1e28d802c8dd314cc024833e883b06440068e231f820dec014851900e61bfc868902720921ec419790890ab6088c1d0853d1fa63f8420e87eb1cb910767e08519083a1a4e79c8f50883b039c036864f001a388c7e08029032215246f28de302b6084c2f88feb0b561a4c0e383952066107427ac08b0f81071e036822d01cd035674f8f831fce0034711819901ce15240278de51bc63ebc06a81890c3e06340f681e71fa6005c0078f331ea23d4c15c821f0422140c0ba40d59f5e0034711819901ce15240278de51bc6097c12c82551e0e071c0ee81e703060ae4383802120563d440208049008a39747e08ecb010a0c4c1bd851901aa01cc37f90d10dd21ec427a8556a05700840068e230332146c7998fd3208a0d6c81547079f5e00347118199009e3d4c7e9904506b61c1c7a880270a3640ae03986ff0e02434482487330f62056c0fe855b04260bf432782888e0f00347118707045239740b78f45036e44e27f4c73303f53d4e0068e23009e3ccc7a887071ea63972799c53d06de3cca0e3c25504b2039c2a4800d1c46013c0c58015001e01b47e9836f0a7a071c7a88f33804e146c79d41c79bca378c7998f531cba1c1c0e34f538a7a0034711836f00463d3e84d83cd1fc13cce0b78173045214042dbc1b5057115a62b481b481cf3fa47308fe701ce39742db8f331ea23e0c7a5c51b0a721c440164f458046013c0394f339e6643443d885b71fd23f9c29c8e610446155c7e085130a2e01247f58f451f5d3d260cd90c69e673ccc78385b701ce39747f48fe70a7239840068e231e92013402780531d3e3f4c7f084ed1f823d347f2813d1e953d36214838506a53d2e0068e2302463b2c7d7825f20713d262db800d1c46039c72e80231cc201ca799c5b7001a388c0738e5d0046398402880731f5e3ccc7a88fe70dfe409c0738e5d1fc21fac7e08049001a388c7f48e610b6e014479e85171fd6144c7a2c231033605d279fc04922393cf601185391e77430c0394f339fce146c0068e2300a216dc0738e5d0046) (ReplayFast.packedGroup 6 0x2fb401e803b188a462461c8c55032a1e4c394904b1e4a3132005c00b2316461c8c88c4918aa468c0cc8547004204c409987c9008a30c4622837b0a2a313479290270f56155c091853b206631442138c64a347461c037918b0042462461c85210326468c8d55191a30e462c010919118a946ae8c4908318714646029851503320dbc29e8f3aa30f0704037918b230e0ea48c88da700920664041870723471c9c39991a183f607748c680d0a30f125c24283c305460acc0eb9186a33f3c4c844519d826604bc828c1ef018d26ee1d69050815701bc068400b801602ac0cc8c55090a125c8c582b3001602ac0c989bb078a0a8c0eb8fe9a322461a79ec7b9209642224ddc049199502ae005918b015626ec191919d1e7926ee0558bed03820a8c15981d7092e12141e2919f180902ae15982a901561cc606681f080170acc05581dd23160a8c0eb800b004226ec3988bed007a00ec62291891872147c7f44731838207ec39887b5209244cc0ac8f3d9e7a012401e8bf69e7b301401d8cf69377125c2428c5d1842070401e83c5137635ea005c0ab03ba462c010800b23123cf42908fe9a10609167f4872680170acc15480ab03e2462c15181d7092e04c424281330f920f14022813302621f240ee8021025e002c12291a1234607040fd87310f6a44cc8d4ccab023a33546a091a584be29c28d1cc4506c6468a8d0c13302621f2403986ff0e02409c39981fb0382311428f91912111091662e8d7b03820eb4503819b1aad002e09981310f9209140288053026604c43e4812f2342002c08891a504be35128d2c05100163d248d2400b8abe30d40058cd4a34b157c6208d41001707041d6800aa34301440298d9719d23d246ab424580a60d6c8d191a1048a365a8d1c35b048a31228d0c1c103f61cc43da91331aca09162a782449e7b462461c8d0f03f61cc43da913319ee332e0238ca114cb04c4097811d140733cc66588b984be0442055cf3d117229948d08bf705460acc0eb918b015646240108a03234646940c751a7897245b28d2c02117ee468c0d18d0704be332c02891a500e60dec08e8cf7008e32828d2c5390a2a125c246848509261c0486887330f622a4c2ab8c6f06b60dbc1228f40a34714dc2a78cfb1a0e014c28a836f1e75280e099812f1406077c0638c6ea3432fdc0cc8d0694cb22e45328193233b065460c4a6594ca0a8c15981d723163cf4055855f231214840ac87270f6e15fc1d48733152604cc09780c71901299645c82a30566075c8c58f3d015646245f68c390a4200840c9908320921eac62a85390aae0dec1b78383188a312462880471e9a30c408e8c3491730a8c15981d723163cf40559189117230e45328c93832a3152532c521007a157c0108c93210522e62428497231600f41e282a30566075c79e80ab0abe462445c8a650a420564649c7270f6e46442bf4a9383be07ea532c03d19ee26ee1d68079140d22e601e819111722a4c67b48b9807a065446f83ad1ae502ae8c48497090a317468780ab1172308401e83c51af60eb450381951ba122e60558193117102ae62e8021092e12140c881590e4e1c2c1e18daf0752125c2468485092604cc0978a651376025c05580c719253cf615182b303ae125c098848502661f241e28f3d1af6468462e51878382237a79ec485092e04cc09887c9078a462c01d82a30566075c8ce8f3d17da062c29b8c550332461a79ec1c11e7a2a4e1d68a65091a0aa40c5854d0d5e2a4c2d98a8a9e7b30140c5854f1aca35cc029836f0a2a066479e519da33a468409981310f92066c6a051a18382467e1d688dea33b064462a8539230d466e029919980e644ee89d8222a31346648c48c58a33306f40e08d0aa31b04cc09780c6a3170a8c15981d7092e12148c58d33187a46341e18cef0386214c1d48d26a31b30f469982a30566075c24b8131090a04cc3e49195003e0f1468f8191063a0eb428f802f1a464664437908900fe1d6c5fd8705231946661b08d2ea32b04c40999194a32f01fc1c8519582e6141400f519385ba0c0a429c1310266214c00f5191a3220ea41d28c44a32331341d68d68a3170a8c15981d7092e04c42428133003e0c6c28283c5231631648c88d0b02e6066c6a95191863635dc0de8853074e36aa8c6c05300e5462e242849706360f148c6918aa31f06543888792a31b121424b831b078a06fc429918d188a0e94626518d863646328c5c5050636462c0e08853231b0eb41d48d68a31730e40b9819b188146260df8c38a30f04cc09887c9188a00ec0228bed18620dec78d83ff18c214c4620819b230904de07d8136a30b08c40b8518382f605f481951818b06163c288517f89424024347517d85b20924181917b8e7a1d2a8bcc6830ace12628bbc1050216007a2c6c1af03e116062c685810a2145d62fd86010a2145ce25b8f5120ca13625adc4b3096e2d6a7a8c2e31ea145c61a6838ca2df123c244843aa2db04ec8b5c71909b145a67dd8e1d06c63f12202c3ed089210128b3c06708811e4624f902f0f2141d62c983bc9f5f1a947d79074a2cb17bc2f88b7ca2c712843a8516187e603823f1c065030d1dee3bd87e2a2bb0ba426286a6a2ab0b0c0ab821ca29b14b40b9514784be1cbe03490388e3f02a438f41e38e5e078a8a1c28d049144e60348186a25f14b40b8472f8e42)) (q (ReplayFast.packedGroup 6 0x367e00580b101de022469c85d119ab0c7409881330f92007c0228d9b1956046c08e8cd49b370c740cc8d9f0f56409c6cd87eb023a046c66e4d9f8e6a088c29b853b117237aa6cdc13102661f2400f804519661fac6554d5b80463d140398051023646746354d3d833206f438380d50e4e013c028873303f6077408d918d18d534e60cc8c5119d234ac61c851b004e30d486887b11a72155c62285390a760e1462e83c5084e39ea69cc1990e6a174462e4c3580e6014461a4d2b833233a418e81310266007c0228c31023a30d608d8c3499d304c40998c4919d214f402987c9188a349e014919899d330e46248c9780a63cca077c0ef180a2fb40978c0f0fd60e9c3ab877317fe0fa42699188987b02141e98ed0940717442a2914e9173109c8194661832a1c1a077cbed0162002c1598131054604cc3e481d117ee06f40ca8f4b184215842e880ee86ab109c33040ef8a560c6c09881330b4a2a0c199801e811302c400582b302620a8c09980ef01122fb4602852b0f9207445fb81950e0e3d2c8248c210f5615841aa8657184a1a442e885a286ab04cc09887c917ee06542ad4089816206640448355188a156c01181990f561ec482490d10e0e01cc67b812100a6350466a8f491ac90d560588199026204cc3e483551872146c013855b0f5641240ad82130242048c61a8c31008e42f21aac355026604c43e48131025e0484501435583321c1c8248ce8811302c40cc800b026204cc32b865506aa1f241e2808918c2356c68980d51e96013c6f38c9704c21c3a1e2c19918ca345c06a8f4b009e37ac8ce8c9a86ab35fc0448d8281df02c400580ef0cae19541e2819906a90f16612808918510d5600580b101de22e461e90270f56088c058800b01de22e461e90270f561cd432a86570a6e14f40058d27078a17441aa48b98caa195c37f90d1204e1ec439a8d27227614dc2e885191171349e6f580891bcd33b6029834a81df03bc0cc8e2301de06648188c3c99d31eac2ad4355888612342498133206633a421d8deb18ca0d547a28c9a99d30d648a7812119d130f60cc80290646098c8498c3d18821fac6a44c3d80e6014c09081310266349c0cd8ced195e012c61e4ced825e33b2693c12f00e604840298d2719db451c075823319d9349e65790c7193d348e098804501d103be28c8bed17fe00bc0778191032a2fdc691826321262fd411c8c249a47440c614853b219903be07785370a7630a41309103031e066c0ee8bf7037a3b62077c02f0a3204c42ac86e70f562fd4813904921263b2c6128bf7046601140774c3d863a007a45cc02921f242241d088b91bce453c6f748b98a52022489e8dea8e53158485243c59b3e02246cd40b19a3604c409788b90162333c1e291910e510f160588ccf078a00e4394c11f19490f161e28cce883f14ec32a8558878b04845fd40b19a5e30f4097910d0162107c691853d078a2fec01e8d1f06c2346c693915f0fd6469469e8753199e421402c841506950f160cb8cef1a360114652812f234a0f1220fc0b1221a34bc20f8bfb032e1ca467780451949107e20f8d2a8e53065c6778d1b1e920f12058cd2f221a02c43948bfb0702349a394c03d1a3e0dcc693411b826204bc21481128163443461e8497090a02c401e8d1f1a4e0efc1d388c500fa252a058cd2f221a339c39480211a562fec08d80730162346a673c5190a36347c0248cee81631bfc82490270042339c69e8667227e347c0588045194a148c69c85d904621822058c02119de02c4025513f804201240238cef194a056c10982170c9634e2673d0d10f6244fa50ac16703a1046e098812f00a601446918ccf0852046c12f8d1a8e5344340108d2f187a002c289852b0a5a14a468f91ab142a012c6978bfb06f633bc67387290161339e8258ce6942b34e46778d1f05460abc01c8ca504860ffc10b8079142946ae6778d1f1a720a8c157819717f600e4652824307fe085c48951a38322065c68d8f2d19dd464609880e8a21b04c4099910d003d462e2739189862205328c3c37309d944366938d2f187a125c242831b063a347c1df8d2306e60e9c43783910fd61d5c3b983a706e603341f283cd18e5339e7918d2689fb04c4099910c82e3141c2d441598de213f2005d18b001605c468f8049007a33bc5fd8159032e34ba0acd18b001634cc61e81711a3e012467781c3007a2fec01081590e4e1ca438590d11a5e349c1d48381012e001c03943c5823a333a0b8c00b187a34cc8c582a30566075c24b848506460eb41e28ce7038633bc01d804517f632940b881231a5505c60228ca5230e46240b885311a720ffc4af51898336346a8c3c03b17f6461c1bd8d2ea30f252c0228ca500762fec098812f023a333c68d8a71022609c4230814c99cf121424b8323078a002c61e8d33075a0a8c15981d711bd002e005918b2312307401d8d0b19ce35dc62c80212322461c6e683731b5546460ca8dcca30f3b2c394904b230d4626005918b19ce35dc62c8dcd03320dec8c4919d1bba14e42768daaa313002c8c58ce71aee31646e6837b0332323c7a286ff204e1fac6d551879e4636aa673c03d008e307465e811d19ce04bc538825f1aa53fa6042809680170a8c15981d72316002c8c38497090a3fa41e18c0f03820ea446f4fe9a30e125c242803d078a00f47f451878042) (q (ReplayFast.packedGroup 6 0x36cc65984150ca20ffc5e640b180fa02c41548089186a35a424b8485077e0acc15181d11996020c0ca83c5140e01ec502832514150aa6044807d033e352203ec089186a02c40988133055213f40c8819d00fa13b46b98d071b1e0e9c01781bd0a4e420c1ae8709a03e4222276c497091a121424988470e121fac276875b0a7a1bc43308f408e13359467b853d0cc2146c38844fd811230d427e883d0e12211e1b383731ac91c2641e84fd012e15240c581dd055216b40448c350e1235945f6853d00ae02141e6911a8e1304cc0988709003e025c1548497090a022461a83bf00160e9c2e888828e1320f405884fd011230d404b85e105520acc151803b03a21c241d387eb0eae1d6c3b986f107ca198463783cd19f520f604480970a9204c4099831d10ae007a384c03b107a215403d8a0489fb125c2428089186a0efc04b85e101620aa41598131054604cc6b983a709fa0c7400f803b03a2341c0de88de89fb322c61a8d73026204cc6c7835d079a21f46748b66855331540588097055217846168549031607740c68089186a31140058131026604bc1b984fd0a5a00ec0ba801f063a31241e680571a02134c0a68271188113f661a8c4506e630b409881331872065427e801f063a31241e6884689fb30e40ca8c35188a00d428c8039186231048818c650a76088c78d87ab0f5a0ffc1fd90490e663184628815b03fa19b410982fd05110aa6044819f1881025e0448097033e31040588089186a025c0cf819d1a920a8c15981d1092e12141df82a909fa1c2441e8c8106e622e2384c4970112121461a83bf012e0a8c159819d03a2067c6a4800b00f2214a27ecd8f1a0e37446b983cb037a0e9c54542a9826204cc03ec31d0a9e007c03e9044812f022405881310266317404b8c4d1b4e0aa418e8e79003e077401d8083032a091612286608553025c6d38daf011230d46b48c4d0162361c1b08c3d0e11025e04482b30552025c01d84fd19a9025e058808918ba125c2428c35077e002c15982a303a2214c04b854f10af01ec8224097892e12141df80971516282442a83a7192630e242acd73032a33da04bc09710aa0e9c03d8a7b06ba0dcc6c748559aca0f2c6bd4853826204cc00f88530a0a143c2d485a510aa0f74365885698bb06dc6798c5d199533ce01d919498bb30d441e8c5d06e631540de8d0698bb30d441e8131091a124c0998d0319020c742a7801f007231740de8cf3218e440c8199045071210ea62ecc3918aa317461881950a723c6c1fd8c510712230a681cc35107a04c40998341117230e462a8097032a211c5148ce980f6007a45cc1bd074e341c687907711713356398818a999731340de8082907b20f46224007874e001a640c497091a12142498c49037a3d0261ac13102660c6c01e801e907b06f467b470f8076007a384c0cd19010f160988133107a007a04bcc35189102260588089078a1c3a003c35d005e0f9478e8771000e1c2404b4c35879631725f6cd7b0bc231e245cc3cb07c91c3e24b8131090a04cc62a8c191b4e363c1b4870f117206f45f648b998aa30646d38d8f0e1e0da424b8131090a04cc45c8bed9a0e1f241df8391129522e6387805306d2008c099812f03263b5c0398dd10dfe1c247f4905119151c3e0298369004604c4099812f074e35cc3e48d07032606f40398e5d0e0213a4399909b079a44c464543c5811230641e2813302620c7400f8047197204746718f4d0e1d0f1605880891b4e306462a813302620c7400f80211ae60f14683804519721c9c0998131063a007c0108c551b4e0f146838f491a9d1c9e08e8ce2878b0dd41e2901f1e451c3e0918dba8e0f469467143c583263b2a116c6b7029903be6058361180902260448131026603bc3e481ff83fe0dec1c08d6883ff303c1b98c0481df0224058812f01de2fb45fb8c0f037a0654383837d0e4e305439981ff05fa139c0a640ef826204cc1c1837b07020dbc6b48da31b0e0c6c7a6801f19ba011c08e8cb281ab370c39a8d6e811302c40778199011203546288ce91a5630e428d8027186a43443d885570a6e14ec45c83c481ab02c407780d51c46125c2428133026203543e483bf001614b407780b11a72066418e801f045a15842d281b702be1c3c6ad87010e664684058470f872a28b2116c497090a04cc09880d50f920efc05880ef1a720224116870f1ade0e541d38b6a8e1f02c40778cd501a908b609981310f92368c6cd8d6881ab02c4077808901aa1c3c1168d3d1bdd08b605880ef01aa1c3c18e8199026204cc041822d1a1e14e42768cf71996007a116c0b10106022468180ef01aa1c3c0cc8d5b0dfe409c3f58cf7070a08b406840d580460664099812f0a7a014c84d80d501063b5c6cb4d39816203bc0cc8089001604cc0978d390046367c711870f0a7a325c84d80830796365e1e68d0f20a231ba387c199092e123424284931e8203547a5804f00a2365c63e8cd90bc21c3c12f81a29da3359464b8cf69c47008c0cc849702621214099812f0f920efc1c88e231aca35a429e909b1dae0f346bd905118f1388e0118e231b0e14f48cd4d9f81de002c05880891a72125c09884850266367c6d18def1a061f246b783bf072a388e1d3894a9bdf066406a8f4b009e370c8ce8c849b3f002c058808901de34e40978d3d1b3e139c0a6831119e5) (ReplayFast.packedGroup 6 0x1c3c01080b1007e2fd40208bf709d630940ff8c210e6a1eac824815b17fe084c33686910b5507fe05580b1009a0c7439380ef0e1e0284098806d21ce002c1ad8385180a306428c8021007e2fd40208bf709d6309429485610ba21692077c0ab183202ac058800b221607fc0558c190156002c058910b180a013418e87270e1e146400783550f561cd42ab8c210a7639ec2138c28809b1da405582630c96002c058910b01de301428c8c0b0a7a1c9c60781cb0f561ea4842804d06ab41248138519004200fc020832f17ea0ec45fb404d815602c433c804d06aa0d2233cc67906ab0f341aa4679826204cc438801e8c9702ac3b48c1884c7215c0558263016113ae29182171cdd0d560658bf084c7002c08d839082ef032c05840d5806a149c84140ab80de002c05580d506b6442c0ff80d50156002c1ad910b1ae60dd46d3412b8082007a06ac0d5015604bc0bb831d0e1e04ac6a780510e0d04ae06a80ab025635cc0bb831d0e1e01046838527007e32e403680290e4e01cc37f902720921c141974177825635cc0148727001604cc6c7805302ee341c0e78041014e0e840398da70dfe409c84480cb09d2322c1e6909a82ef014c0958d7302ee00fc65c852700a600a4393800b025e01cc37f86fd1a9e409c82490850a46399c0ad8dd51b76084c294866d0c1217646ec82210e0d05de0958d730a4e00a4393813300e61f2437f81b7204e13ac053412b8016046e29580430cf5035609580ab0e4e05dc33c800f008600fc0208a8b02364674325851914ca1cd4111855b1a1e330429d864f1bd6355c13090b903ba03543ab875b0e661bc40fe815b05fa411a06ac7350a46098c6f3835501a92996007812f0f561ec4813904921a20cbc03980510e0a327c8d28ca68e0b0ec4532464b825e46a208dc043008200fc18e87270016046c67b8cab18f2146c02780730dfe434482487b102b6155c10b853b0a7235fc6c18be71af5046e0078041007e1c9c08d812f0eb6409c38287ab00e6088c02780510a7631ac64d826d14e1046e28c8727065e192c37f87ab00e6156c027805108b231ac08d8c848c97146419787272092192c3d890d100e6013c63783b118d1192e8248519065e1c9c00582230ab614ec3278bed194233240ad82130be23314294864a97db1c9c111853b0e6a412428c832f063a002c29183b11a1e345c6898be78ac2176429490a4951702ac0bb86790086010401f872719de347c6738ca5019631cc02780730dfe409c82483b1065d19e609584bb863a1c3a0bbc12b063a0084387412b81561c9c005812b004200a4013802509760eec7688cab0a5a073c0bb822f1a8112ee09980a7039e2f9a095c67909761c9c0058d8700a601cc37f902702560e845458bfa82571c9c02980730dfe4124813800b012604cc05381b7039e1e4c0958be7929a33da33cc4bb0e4e19e437f807300a6013c0658c7c8cf3024c393800b092e123424284930266409c8248be70cf242041d080a7036e073c3c9812b1e812f9e005852b0cf70eec19f46798e4e002c7688d6502aa14f484d80cb079a2fb225dc041007e010c0498727025e12ec37f807300a6014466c91a51a8912ee3938ed12092409c3938519065e04ac6578cfb076303940ad412b8a320c4c393812b00a614f4039909b0dfa434484287b106960ec433c867b17ce053c37243b1897614f428c81cb21120e641d84bfb877635a25f6c13318f231bc1dd81cf014d2d9e1dd8390815701f403280aa951714648444727801606445b38bed0a5a282403e800f141605d41178069151606643938cb895172d9c0c88bed141201f40348a8a97db2fb4697819719dd2fb60cc81931a0d2d9e3b4819101622fec60c8a09032a2fda545c191199e34bc0cb8cef0a5a282403e800f234604746524a0b9a9e066468d4a0980822822376c6ed226d282629681cf02e5215e03b870c90a70a2434882428ed3017c386c0cf00f9002e6d5870d0016033c62c470d983a214c6a9800b18b21da4021831b0e1a364c387c131026601b400f470d8e1e342c0138d330326215c647804f00e61bf484283cd21361f2c1a385431bba102c6f182610e191da63878d0b1aee149c01a8485092e0ef442b8c8f001631640998a0b183a0dd40278a0900e61f2437f81b7204e029c01f8cbd0ed2354c6df812f2315282e15982a3026600dc0e980a694131c3c68581971b991f2629380350e4b1c94841470f826204cc5048a0b183a017c38787c9063a35dc1ae8d9294172824098813306d20dd46c98d7700da1f22504ca0900ca017c0368c8f1a6630746e681991b26373429e8c1d079a426c01290f3197928260058c59008204c4099801f063a364c42b8c8f079a21c4099813100163164020801f063a1f2445cc0cf0721215e00580cb18b1002e049800b191e019403e470f826204cc387400b90ae3074049805f0015215e054809301552156034825f030d214e1c08dcc908f131409d455d8aba422241ec04523291c467fb83028e1301b473c44fda20610ea276c3671ce90f162628f531fe641ea154c3691dad02c603e80b100ca2fc2058c0a901a1025e3158436811300d429387091d9501f603e8da7011230d403e8d69012e15240058131091a124c09982a9031a02c4296803b02ea007c18e8d871a92440c20e906b045e09d46db8cdd0882))))) (q (q (q (ReplayFast.packedGroup 6 0x43363a387e9213d397616c82df166135ee17a8d7a83d30bcc72e408d83d2023285cc2e30c3a42cc42b509b8a5a426a857c20b0571426e01d8174a1073fd43f48d2b055a1c7e174871ea10337fc0c486aea0f30124717507783ae074c1e3c041078d41b60ca81931c11419e020803f0475071615f81c498df170c63750518a92171a826c2d119921a6a823d07d1fcd411611f80450479410626282e90271211e1748846a07f00f41e04b779fce00ec11d445f88be2ddc22c8b849b270c0c7fb8d92a07b0d341c949f781fa03e44fb50318a52168a811cd3d0d4d407e26586ae9c833d7c78481c31c81402e8578248a003065c7004fe784763c740b94da39b46364a7e9c52d0b451aa630e86a89f6317fc2fc8c449f071a0c87d4f538212040c00f4f4d80d23d2a650c68119413d2e0f885698a920632046c08d0ad13d1622c8bc89e7f176480a8602849b18641264f3387e61262795c9ef060b0afc1824f238e3a1c5c0924d9785e6365a356cf1d0d5a08ea695c4c505d23fd43f48d2a9e3b08ec298823e98bb081462e4727897e11243934ed78f561552664c23d0a5a3322768c2c71f813b3e3f786a89d9712b42c9869a9cf31fbc390870e9ceb0b7c1824e6f899a0512733c62d04dd2f461028bd09cbb133408681449c7b153432245838b72160a715c4cf200538963db87ac9c470ab411381d29bdf185c32c4deb867e1ba402181d09bcf017c81e4de38bca08f26eec3f10c4a17e4665472787da1c9a697cc730cca1b825ffc2e9098a34bc8ae4a0b94162ffa6ecc3611c29375602e81109ba30ab40e84dcd87ee126207fc4bf05d2215c07f8d2e9b870b9c84f4225844a0ae26dfc05d022d36ee39e824e9b6f017c3894db383e215246d7c05f031936ae1ad85589b4f00e41204da39fe64572660c2f91981367e17b8ffc9873164461c4d9b889240026cbc63317a30434137445f88be115c5e84d93898a41ea6c7cdff0eaa061c034843c9acb081468b8fff0d0235926c3c2d90605337626782fb19b9360e10380d7047535fe160868c9af718fc3574d7783520b442ca869b0462074a6b9c60f0d4935be26089709ad3165437e4d659ffe1a0c62245838b0615b20ecc2cf03b208ea6adc15d03a9355e2e29060998317142e18cc082cb17fc0b282409aa7165c0ea4d4f8b8a35262a68c7299cf1a4411f4cdd99ce33746394d458d2209026a0c4c11fcd34f663287f09a73437421e4d338c3e10f2697cff3027134ae3528f0702711c7e8ae871f108d347e23e90da9a371a0c0d682b89a2f0b3c0b485ff0479344e2d685d29a1f179412040c58262081c7fe40c3818a030a685c5ed08b23cfa683c5d50ca21bb2681c06903153406257849899f711245e84cf78c0608fa679d0230afd33be16e87110e1d33b62b081d299d30b3c156822503a1339e19e904100ca13e266ec0e7208201a40a24cd98662322a66ac2ad05420acc6574b29855a0a8411e40c38186007a4e8cb2901f62742665c2090bc51bb63768522999308f411f804502e518ae3159140998b081c00f4cc19ffa082428841e38f1e0b940f14c6b8c7a31aa65ecc8b001e00f48198392995732ac0f84cb987360e740da4cb380860e52657d121057132ae032818c994f2a2c1214ca5a15e093a650c2090571327e18d831d0719326e0349040992f05a40ea4c938e2241ea17fcff705fd323e00d811699170e541c680612065321602f8186990302340da4c7d82ce075263cc21f057131ce26782fb0d5d31be2e2851098d718dc2884c69835a15b2632c6f9060531862e1856c98bb0bcc15c4c5982ba1bf411d47058e461c1262ac4bf02713146167815d0dfa090a626c165034531260d48ff0988b06142884c41840a30520ecc2ad03b117a62f487588c4f189c318851087cf08141f34c39859e05a4618c1a903a530b62dd85bf0a2130a61ae8f1c984b19dc833425186c209421d8c3830761098e0ce826298430b048bf4c1d86ce38aa3e6c3670f99072e29e81ca983314e473e40b18a2e02c209bc4bf026d30561679078981706547a54c05832e325a5fdc0351c791d0618c874087df0c641f746a5898a1a9242bc2e310ad2fde01a8f2a97eb14c48c24bf1894a43c25f6c37921f1148e0198522844301641104be79f62194432a8fa495170124712435380da0d4a532c2e91fea1fa426286a50272183c079843a8d4b0ba43524857897a3e0a3e4c4b709b11da66298c5109311c9e8368138853b0a9c14e81d28e1f12fc07d81388e1b1364383d0650d491c161cc84a308f51bf6156829f02ba074a33dc1f1010e413233cc2cf1fa608f2325c2cf04fe05747e990788c530b047e0462388261d0a30dc6290c4513e617d900a89d70ecc1db84988903066c88142518a7a00a428c8251219211642288ecf065d094601487ab0f52409c842832f089233b2127c2510526093a1d8c51921f2195c8664355a0921202131c05f0a9a071a095c131026604aa0bbc4270c8d03be2b085470b8d02c629d86510ab102ae30d8758809b018c063400b8ed202ac60780ef17e2013460a80b10e4e002c60c837d02ee302c1c983cd00ae14f4885834909f230120bbc04d01561da418e870f0162003c0218395207d03be055876902ed0136077804d00c21c320ffc0a30b4103be00580ab0e4e03bc1ad804d070a301460c8519063a) (ReplayFast.packedGroup 6 0x1a4e036854f0d2643b2928cd511a8635743f08ca8a1db153c03690eca49f349c0cd8d46a49b00a479251f3833647cc2968d54a3e7349c0cd8af19a8e15ee3418681063a47ca274d24b1a4e066c0ce86830d0214dc91084e90af636446e7831d0a5a14422bdc19b1a4e492c29b9221033a13a434186810a7235542968511063a0e446cc85d110f113a624a84830ade0ef429b81910d061a046a183a509d23134288831d072221ba274c495090615bc1de84e909e200a41d290890eae409c3db87ab0af635442ad8d5d0bda17bc578524b8336067460052498f6a17a42bd4d27833606746938c00a48b10ac92252358ae200143ac4d618a921a0c33f83cd0b9e07bc5f94d279a4e066c6a84d279a4e48842a686830d0214cc18d90a506de14f4029819b032235646b092350ab61ea484283490796352a693c36f0a7a014c0cd81911a4e350a922c6810cfe1534136864c8ccf1a0433f86672489491e1b08522a4771a0433e923aa48b152c2138642a0ff195c83f52439b02195c6b852418a320dec880523f9b3a19446d04e379c6e0e042ab4e378d06125415b848b090636246da90911c6e36e28c5c6810cfa08c4336918aa3131a0433e8231231148f6118860aa47708c48c55239862242ea91bc5471b2100963418495056e122c2418d851ace0c7484840238046009461952358cfa193c32890071ab948ce1d69088a46348c46b883731b4948c61bb837d1ad548be1be8d4aa45b19546b0522ba4560d9c1b98d66a45736241b08d6aa453033463f5227819a31da912c6551a99488e2a285cea4431a0c340831b0a66144290fc51d07f20e94195521d8a32145c6c0455d874a147c2ae83e89c7306fc71c521b86ba0e9428f834900024222767c4c505ce1e3c2d987211d9d48663e4906f1b0d485e16f84a118c9485616e84b920e5330633f8cc0878f08c41e3521380ba44b2899c39b07853cf61d6802f1e7a44ca69ecd3d21e9465625b919521e948460ab8f088e0f12dc38342e181f20b848b5512985be1a2426d4c6585821f24344cc650f3d100622985ed094e19d41f684b322521e543cb87791ff210043468689051e0e8c3ba520f8bfa47b2906c303231a1d32905d06f21b515b62c3856ca4130af418152078966112c26c477b97e217cc3bd513785ce1c32128c05304a113b602b84eca17f197c85f4c61836231826a0c2e71a81083e107913685470acc005856f0546075a787c35d1e1d1c0e03187029f5f0b7c7d7511b8262446a510d07b1441481624e90a3896e428c26c435788520d5a5bac44d08b611545ba4e57863a395a901ce1106e6387a900c2c70d1947fe00d80e8a3fb0afc69e416d82da14d24d9c4b7097226ca8fdd12311b947e640c882d0bda20a28fbc4b7097212cc4fd51f585ba1c3a1abc06b06ad47ce2a78510a3e30ba46124f918eba10da7aacf9103320dec7aa4f919f120d8c7c84b4f969e3d6a8ebd1d51c22475c70f51ef89fe0d5a8f6c2d10d3546568ca87ee8e0f1c1c26d51eb896e1f2416f90a3a1461e528f4c4b721e9479e25b82df20e54796236906f060d478e06d80e8a3c30e4418d83310a21477e16f8c24a3b7476c68e407180e2049a8eec37b1f7131760978c5ca3b730040cc8d50a3b319a411f51d5a3aa3efc1b18fcca3af0d8470b51d586de0dec7da51d38942127444a4e75858239d28e8c52d0b51473e079843c9caf153c8c04e07837e06f472b4b4f9c0e06647d147d7894212745a742538fae094a8e6cff70609472e22a8984a39311542268b468e8b1d143a651c785d60bb43aa51c5893e12744af51c38c2e24aa711c2cf1c45220624f849d1101470616891750d351c3625b870ca37f12b41de51bd85ca45aa8ddd067014d46e6050801ea36f128446951b58a5a3aba0b8c4ff02e146ce29585d2a363090411f82cf02e546be250849d130546b67e18fd506de386a8d5c2f50d5d3f861678fe0a35300e412149b9934a26e28d2c2c10605468e15f82c111d945ae25c916b027131e61148c789e2f19fc1028f16a34314bc301519d855a0a84121519b88ba115422d8b7a967b128424f8b3ca333331415c51958efa136a803c50909fe180a4dec45d137927ce1609006937b11544f949b9935226f40f989b8a01318a416090089e233fe48914e479c8e070c788471989b61c6409d49b588ba11545a649a78942127c24e8b9e934b26d44d381f5134926d60fb81f9136945b625c82dd22d93c7611f85d919ef3c7467b518d8efa11b2647c44d179b117422a8bcc8cb7117432d44178966105a5abc44d08ba2d5a00ac015191d1c7e3f48ff503520bc438f49f7951644bc30383c093a327dc4e8518b8a6218128c4c5310c15059613f8164a30b05d400b8503042145fe034903a8d530b8c354508385e2420a10dc2bd043545f6160868ea2f70fcc07082b1093142462a59090a29f03942024b3185c20ba459846e3834e0b0c3715147894e1d4273cc2e91cf2427a8a0cd8722f6093a125c20305b2361c8bd824aa27f0b4c15c513d866e0f02304c52f0c1144ee29685a08c5b18b43574d9385d2364a811c2df204544de1fa85e2a243198c8905131840645f2890c6690bc5446e340820f057144367fa87e90e3d1ce62f984a501ca1ce287dc2bd21b51aa625e86a8a1f303944be50f18bd61d620afc15f014a075286dc2df0605)) (q (ReplayFast.packedGroup 6 0xe001800701271a0c33f90508007001c57884e90126000c5048c57078e1f846174003800e016c0558af109d221046e78d310f9a147c02b83cd07ca3c3c3b8876f00061ed48139085226a486c05a84f103e615fa420c00701562bc43f083c70fe714f457884e9192231d42a4819917e631dc8af906b083a327464c8c6d0ca23c2c11047e189d217821e3c3cd10ea16d2049c00700b6024c1e347c58a92173a1e3c0d309d2178463a40938f8a016c0698093000e02ac9258af109d20f1c32787cd03321fac3ab877307ca0fa426990bb0bc215246b08c771b5e00ec13891f28f9b178464643c781260ad415281d706820f1c6e781c1152229ec927838c8f8b174400343c78a7a3ca2069c057079a30a2003c05b01562bc4274800701a6377c5048c5f1a6e0f1c6118dd30a7a14643f590271ab21eac835915f1d56154a1e3c1991ba5034e2b785d300b6001c92585571bbe0e941a08af109d22e4c5b583cd0722325401d80d309fe05cc15a82a50192075a069c34115e2492c5b5839109d2122c2488d59083a457c2208ceb1bda10545d04007a4960f2c0038b932496016c1a083cb000e2bc4069855716e20e441d38c5b078e13fc27482b50556017c0c587bb819207c21e3c05b074e492c2ab8c5b09d2355479683c7197e37841ff8bb08aaf1a0c33e913a800f492c02d834107962bc427486830d0219f42e98a090a5a16a400390fd10e221f41c883a718863cb48358cbf18c60ffc444400780b60f2c2748a0924961a0c33e852d0b5206dc00380ab15e2155c1d38c3f0332310c5f78f2d20d600ec2a68cbf18c605d463387b78426341a2abc05b079613a4504924b0d0619f429685a9036e001c28c8af10f6e42248138556800f001c62b47b78a5a13a45048033005e30cc7968c428aaf0f2c578877107c9034e1d28b9280b735d46b580ab15e214f402d8c7b0b6a1d943d88d2115e213a40cc8d43180e41ac02f9103243a361476a855280b7034c29e80ab15e213a469081991a86301c02d906b220648746c28ed50aa61ea484290870442102c66b834584be0d12069cd6b09d20f2c1e68d7d0bc231ea055caf109d21edc6b580ab195a08e46ba853d243a034c62385570f5242142da80cb18f516d602b83cd1d59034e04987b7015632b402291f3045e350a055c7b724960d0457884e90d0619f40558d79141214b42d08c471a42034c1c885d11afa30f40668c7a81a717443e68d6a81571edc9258af109d21a0c340867d0ade02ac4208a31144e28b42bc8a050ba6429457884e90cfa14c40b487c51b0102ae3db8d750a7a2bc40718341072202ac29880d31b0a038c8af925081a71edc29884ff1aea145429e8af10aae1ea484280e309d2088466b841d24a102ae1a0839100760e343db8d750a2a14f457885570f52421427486830d020a9415881750fc2361476a822119ae02ac8528549109610748ec40ab8a2a14f46b585570f521eec3d583151afa0f2c2af85b501a6211405547e18d061a0491c8341071a1edc6ba85150a7a2bc42ab87a924960c5427486810cfa21343f988430ae21b94331884b0bce180c6c047cd9afa0f2c51447b78f9a32dc019924b15e213a43db8531146a14f46f287e11b693796792901b24a928d66d48dd7074a0ffc51a47b78f9a147c65b803315e21a0433e87b70a7a155c78d87ab07f60ffc8138f251bc91ede3e6851f196e00cc925834115e213a434186811b520e94513884321120e443ab803b0f6e05cc0db910f214a374a3e6ccb715e21a0433e87cd1b5a14b46d4853d1e360fec1ff8de59b4a495c6da47cd996e0d0457884e924b23794693864f0f9a36f41fd925c8f9b13a424a848b0906124429e86e70f9a370450487689bcb32dc92c924b06822bc42748de5198e0ffc92ec38d1455496692592591bca373c274925b9412315a6f2c4e91bc9496629e9187196e496429e8af10fc2331a92cc6810cfa14c492bc6690c05495629e8222998f13a46f08a0918c532de6638cb71c7e352a919c02f2465331e65b8cc7074e0e9471f8c4309d228246aa518b819e316a663d24b09d2231265bd24b06822bc42748cb5197e289c6548a35231632dc1c783f920d6331a8c5c4e90cfa28fc8c58cc70bda19bc51e4cbf89d20e941d38cbf141230ca693c5311a4d490660f81991a6921267a58c848bd316bc42485e9149948e62a68510a46b19bc91c4a138d0219fc2a682610c891f165188a2b0be6284a2fac5190baa19442a987ab204e1f14920832f065617d491a8c1ea1c732446bc80570a32438a796c0451e59494e32786511a4e3722927c66f1aa1349e340867d0c052bc61ad8d27249e1c54578925306d20d8c6b5525398220d746034af19a4e0d6c927871515e230346b383751b11493e1ad8695249713a424a8483077e28241de5097a12e30441b78d889a4f017c693523b9b2235d41ae8da89a4f0d6c69351f389d20ad4152816f02ea14b40eb469389d21a4a8cfc5330af53b5632786511a8648ec6c04eab9bda19446f44af195e215ea693c4e91d552bc61ad806d1da91a4e0308eaa89d313a41ad90dd249d13a6274819b1a9513a6693819b09d214c457844e9a496066c0ce819109d247cc927854f0af648842898693233e155c3d59027249a350a8cfcd7519ca00a41d28051233d43b62ab87ab204e4934656811d19ad) (ReplayFast.packedGroup 6 0x1566a18009000a34840cc8025000615ec28984e90e12077430f8af11e9209846c28ed50a763b6487681b702a1009602a86810d06000c18e80ab1bbe151c28885311bc200146bc80291b9e2bc427487090bc207740128d351922013c03986ff0e02434481387330f622fb40fe80b11b820bf400690d31aa902ae02a8d790006373c28c831315e213a433e867f0b5a14e42bd85311bc200942e9822314ba296c3d585e9148d015602a8002804b009400180551a690096001831d000a492c34081991b9e155c055854f21f9000e002806f0012492c0018af109d2359c6c88391004a36545048c4b1a4a0e9c0cc8a26804b000c6b38d9100120014037839124962bc427483a5144e06646924005800600140128c0c805f0f3c63f4025800613a45788d671b2200946ca8d25005e04060678c4a805f146479e89bb1b32178463f40258006359c28c800924962bc42748a090156312c0db802f074e1fac3ab90270e161eac7f48c7f0bc2366429c85531a8e46248af923e800b0014012810100aa307a080c0552316088415b810100aa37043408683063a377c2a385110a6237841fc800924960e9c3408683063a151c28885311bc201841d142b7863a1a0c3408d791afa14b42a385108443088402a8d7884432bc429c80090a32040411085530f56409c3f580552315088618e924b0d02193c69382210cae19546f08df10aae02ac2a590fc84430c743418495056e122c2418dc11b9214b432890911b950406030803b09d20402012c00500aa373a002caf1004a00141108d75019a32340678d311376315a110c061007613a41108d7d02021a04341831d0a8e144429892431ae2360428a806115e213a430f82471a863d248818cd71b0a14ec2ea84110f5d088601d84e9044215ec2988af109d20d2c69d8de90bc232644dd80cf18c50d2e00483a50ade492c1d485d30696371a1d4c06115e213a424a848b090612442f083a307f234b464489bb019e1da21d1c57b0a6213a430f854f20660e8c6a6865709f62e721d1c4e9091612447a484fc8657487c32b90270f5639f2110c06102030e240404005804a0c74004924b15e213a434186811836308c60385150a8e0c4c1d285110a62309c08082211cfa1eac3d49027220e3c9490f832b000a305c92484f70a8e187c03682472066102c21386211855088660d853b185601b488191db144e28f433183948203194432b8c2b182e199c6004025804a2ff40048025180e0e941898c1b0a7214542d6856f063a492c57884e9056a0aac33e82b10922040479e85d3156e2fbc51d8ba7078e01048ed80671e92440c33d918901c230ac613822f0bea17cc5794025801216b42b7924b15e213a41d185150756174c1d483a51e7a2dac1c483c70192009462985310442318a1e3c5ad056a0aac1e343a98b5a0ad415583a901920f1e0f88708875315bc15a82a503ae311c1d481c1151d0eae5788009249615ec29883aa8443088490f43ab8b5a15bc69085d31a760e945b58389069634b2012c03b09d205cc0db85150012000c57883ab004a311c76a83a91832389488743ab807613a40b981b709160c742418683092a0adc84885390a2a01840048af1074a443c3dc87b520961eac3f58f251cfa319c019865524a630cc1c4912c874700242b78d75074a35d42d6924b15e2174c5b583891b7a15ec2988dd706970fe45cd4221a04e195c3d58c1882a308bc79b410183ba1c2202dd093203641fa004c0031b1200246d680558a5a15ea004cd4b000636246d4805b1b6a001c00481b71ad614645f48af109d219cc30f806d1e92091c1308cdf1b72175429d81011b6217846948c8300aa154c3d487b1220e4344310840b082239ec6d28389182200a48a241018a76175428c83130abe306430687ab0f521a8434f87b5204e1d64883910f0afa054400281530c420e8c1d5868702020cba02dc6810cfa14c491e8d4a8013000c6c48da924962bc40048c4f015636b402d83c71b69016e02d8d4a81571a0c33e91d080b7001c6b585192466409c3d583ad00b619946dc853b0aa5016e54881c11a5100260018d891b5235ac57884e90082181c0b982130a6236d40038d4b045e32d428c85230dda409c27990ee800f194432b8db91a96199c6d2400395e213a4055805b000636a429e8519000e36d411080090696313c3038d4b045e32d492390270f5634a40cc8c110aa6457c84c434ba49602ac02d80031b52001c6da8221001236b429e831515e213a41a58f37045e352a1a5c5192466409c3d5904b075a36d433e8cb507fe2a3443f8b9f0ae61e242f3855284432bc42748a090a5a34a40cc8c111a9600ec8af8f2d23e636e43db8cb4801306dc02d80031b5214645788dad09e236c42af8009189e0eb467992328013000c6d68da909e236c42af80ab00b6001c6da85190a7a0c5457880411a52174c0cc8c111a96457c6dc85d50ca230643d587a9204e1d64842852300121fd41a582210f9632d42058cdf0e06320a278c0030156016c6d480071b6a146429e8af109d234a40cc8c111a96457c2a48db9083a194466f855321c20882003c0071a510f1e2748bf51a95001e0cc8c1120d6352a001c05b09d2000c1d283a7000e496c6e74007800e024c2e8800700b6000c3f0853d074a02ac57892410fe60f346aa90e322be41ac00686511bc1))) (q (q (ReplayFast.packedGroup 6 0x110c64f44fd904a165c2b7860d0fc20c7418d8831105a1ffc40a84b709420b1c1ef868f101e1f941c6877d09f921fe287850510fe16922f3c5e71131222627385f4910b000c0e9487f895a168a43ac2c120e121ce15e8d8690bf1284170484d893a2062425c31d0636212c8b4836106df0dbc707484b863a0c6c7d985511f891f8635c87e0908b113407d916a9087210422e84d890830b0434447b985f21ee240ec3dd09b51f8e414845d105a128425a84d90f2e3fe431488188fc3207417e867f09a6053409787e309361f8427d86b3102a12d4414882d0ff60b0422e84d90f2e1e7c42086f91b0e0c1c40481f903ee08143ff8d9f10011f8640784d30fc121067fc880510521d44416481d8d82203215bc2b71f3115ae2b587968feb117417047f3889a0b82343c68710d11fae0018e3a8fc719fc715460d895a18323f0c46b09c51f3609487170e960c0a0f1c1a7015e078a3dcc5c103e11ede2ca8c308f6b1e848c94705898604b41f6870523e91ebe15e8cee8e2b0b7c38a47ad858233ba3b8c5fd0eb30b4411f4733840a0bd473347258bda27ca38ac2bd219a436a385c1470ff11c0e1608d868e030f743c846ffa4161f22376c19f03191a8616f870c8d3f2024418885710391a4e067838e89ab419426a468787ba21aa306c31f063641d2303cd4110bd17d618e831b071a138c40745e9898e10da2f3c8830af22162223c4471ecd15f626384388aaf3da478681c31c85138e2ab857d09c5155e271835f06e2155a2bec31d063615f47db837d1f6515f61b583651f75138e18d84e30af915fe1e9888c8afb0c7418d8fb51f860dcc7e645738032004c040455d819e075227bc1bd1cb5138e2718fb906c23f52271c36706ba3efa09fd1d506da0e0c1bc8fb6827b132c24c4097912a0c94442401d812e007441686c51049025e04b807188aa206200ec809003a006408b8111027e13dc41882e3096e04f4079849b0026110c23190a309b241f440c880f0b5a1e543cb87990fd23fe438b881517e201c46a088050ff6200413f903503e21ffc15682a120be4802190c4e31042110c009907d09361214241850506421e543cb87e91ff22fc44028275102a13dc4188d4110023ffc0bc87ff02e6343c90044f78d722092190c4d909ee12e408687f8812f126c23e831d003a00641908117101210dc04b860f10620b8c3864557863a0c6c7d983771f8915461bd8dd88a47148c70683651c1d148e1b8835f1c2913f622184d8812f0c74190809689f70c7418d919689ef136425a84b3111513ce44683dd110513c622a887289d300dc65944479efe10547714429819e109e7298083037a3dba1e3c53b06ee146432a90d4875709648a943a98ac215940f843a781ca23221d1c05f22590d2e027838100e50d1602980270e4902261d38088865f174c0ea8a82856f06547ac42218a3606540e540b197c6295c2a88b82800b00d41974003800a352c05880051b4a13a40019079244214cc54582311e5a36d465a86e907fa15243e7897e83fb18bc21b41fb812a334a058c151000a352a004d225245a372a002c009000a13a40018a8b036e4884299831b15e21a0c340848b0cfe124421f86e9212a42942a687cf086e02c45268a5d148e295401181fb079616cc6c684471db102c624580030a66001421f9095092248842a6843709d22a2c374868306361a0485287cf016207f45e582211b8e35648358f2d1bd20ff46614221800614cc002843f01620f2c1e7922883fb122c248843703f60f2c1e78d471b1a368463f8411068a336a058c48b000614cc002843f212a1244910854d086e13a454586e90d060c6c34090a50f9e2ee405881fb9b3237b42068dc6816300240018533000a10fc84a86e924421534341831b0d0242942458491086e13a454587cf1772008c33f8bc317620e8483c8af1016207740c28b250c3a372c22391148163321456081f703be2d0413892268047349469f840d1a5900260028003244213a4299831b004600241c58dbd1aa241ac7968dd719760ff46de8d910d061a042458491214a15346e98ddb086e0f2c2068bae8047000c1c38692800b000c0028023233e3642011c0b109d2000c29980231e5a41e41188005244214dc54581b706361a0c34081fd1b3a32c428b8d25033238dc3d690a50e6636640fd8a93023a077463f8cdb04be1f8a0fed19f000502c600180050a6615ec6064023800a000c910854f1a8d00161a08003000a0e4c34a40058162000c341831b0d0214cc852815123b63564002800315e213a41e581fd1db6291c11c80230236174a002c00509d2373c6e98a090552315a0fec053000a0aa460e8517198d02c61a0868300060c6c3408533214a00142748a8b15e2307c61183cb0162291c5b891db0726054627392348163165c3744025804a2a2a02ac3cd07963252012c0a30e29002634a8002800b000c2b784e915160ad415281d709d2000c54580a30dd1000e00184e90c3e01b42a7800500de0aac158800921ba40cc1ca8429084e3394137811d1c7e32ea004c0030af614c428984e90e12077430f8025000a01bc004924b15e219f433f8055074a493481387ab02a234ec05891db04c234fc29d86510aa502c651380b1072a34fc3338d1c82a3493481387ab0eae1ccc1d28029033207f45208a3f0ab61574055c45d242d) (ReplayFast.packedGroup 6 0x313c01b8e768fc320cc0cf8a068067147c001822301060e9453d81c1187600cc0cc80cf17f100ce001867d0fb600cc7f58ca28447147c01a81bf231d0036001867d1b5a34346e780350a4e06541b987e10cd6003411187ab2092056c10985aa801b14ec509800c8fc3004c6e780030d061a0429a8de10fc21f8e29b85108fc3000c6868527006a19f4111805b0f56370481390490c0e19bc002815b0be22e323c8d0dd1acd1c7e0e08c3a8d3f26ac5198a11063a28a2011c491091610dc69680231a5234dc1b283cb16dd18360018d11037e377a303c035204e412400285f302b517d629486028bcf004c17882051ffe031409982a320ce060c00f45a585de407a2bfc2ad054208ea024c04915163a047174245832a06f4122450b8026026c8dc44fd9c0638241b38e04874f0e9c45e44fb89f6292c2268a4889f711542248a528937472424d44f3802614b439444e3802604ac03e44d18022299a24dcb4908922d4a18fc1f9060d0c766a08ff30f1d0c6e30a90f482871d1c8c940979fea47d2038c2df096e128443a402f81820bdc81a401d89420b0400cc68909b1004e40a8889104212d418f831b003a11f4038814323a613643cb8ff900260efc1de882d014615bc2794013911220840a188250fc201c425a91d309b21e5c00e848b1ff21e543f4848d0a16006400984cd10321694408882d0d3e2fc41ee879102f2201407687fe80272094444801d104201c40a18607096a474c3f0801309b21e5c7fc87950fd20c7418d84d1100200bc41b849b1072179c8b682e107a6219436d8fb30e3e224c04b84fa89372224412882123a613f4160868f064315bc2e94143904a183400e88891042004c0a68143099a0c841ee88108643208403884fd063a0c8436284671f860f4c7eb43219d321b1423340c987a63992017c79f0df21e547fa8825111220843f084fd112e20ec22a916d0f1e0b84054886110ce0bc40f881a910b60afc8c9401d805e126c412801d0c1a0c843cf86f90f2a1fa430388890026053441087e109fa20c406482df05ee03040f881a90d261ffa190c889104212d42bf84e309b100764448013029a126c41084b5104a1f8440c845509b21e543f485a505ee03040a2880d1112208440c882d0fc617d4190801c90130b7c8d24801906a0f7416e916d110e0f3c851402f904a222441087e100260534426812f200600bc0608819100220c422a87f985ce16cc851402f89fa00ba385c2f71e9d1a4e15f83028c0f004c40645e78c0e223a2d2c0c9102915fe440888b09b1004e009882484a7080c12944f185d615fa009c6d30025135626a8f508027052c41086cd0fc220a441884b708ba474c26c8795102a052c41087e91ea23504009880910021c7c38544e38886138c278457f84e23c522b9c2e90e1d143e1888f5c8a0b0c440d144fb90a221bc891887a819320c46a08800802715fc064814b10420c7c18d8013077e0f042f3849b095a15bc3f0850f111615cc26c4013904a15fc18e831b0d26052c41087e1019215fc41888150026141427d817306b60e8422180cb101e11b404187951fea1fa418e80cf028e1fe4423915d07a63d9470a81930b49203e0a588210fc21b342bf88310026141427d8173063a033c0a387f905d2203c1e583cf1ce63a146f991a7032646da407c8310ff20ba48e990a28b4b0c7418d8fb31c2a3a545fb8035009e3c4a2bfc80f0afe21642d2884a90b303242bf80cf0bcf0c7c18d83bf10fe0f022d2c14b10420f7c446457f901e138c0a586d308d515ce3cb8ff909e620b2287c4b710d113ce34782c70ffd03260a58821019221c4287850509e621ac2d244f389e6032418e831b1f8e3ef47ed836110d621e2279c573019213cc36688791096052c410888310da15fc0ce80828ae7032427986cd10f215cc42544f390d6179a064c505063a004c18d84f307220324041807f02e5032644c886b09e613f40648f750aff06fc42c40c991320c7418d839110d613cc42c81c3037e39147b280c90afe3a1a44cc50f0a0a21ac2d284f306223e6a442c1c3037a3dca279c14b104213cc435c4fd0a1e14142e986cd0b51218e0018d0519f20fe468a485d8de61a3a419c003010606fc6944687856a221202ac36707023832017c02f00aa36c41e98c82805f13f418e8d99005e3622311c4a507da03943bd44fd89fa222441044fd8d0e21ac27e85ad110220cc8ef8622906713f4440868710d616b444c462389fa2204343886b096e16b461284db05d20b9c43186231066217443ec0c103d120de8ef91f110651a1e27e883710e2222c43585ad028e1a1c44091ea906f13f441b8871944e21f41f08870944f0f741ef886e906f21ac27e85ad111620d41748881214520d641b83dd1069224e2318c9e85ff0bfc8fa486d863a0c6c1f08f711ec60d847b2486b904a1f844184869896a224a431c2df05c6218a311c6770b5a1e543cb87e90ed61a9c351829505be21a4436886b0732188c1ea4899913230924ddc4b70d4522561718c2489fb209430688250fc220c425b84fd0b5a20b42508c2509b60a2c16f8797101a3fe434686d323f11fee28c8035032a1f6a27ec825063e0c6c30684fd077a39fc3ff849b104a1f8441884b7105a16b440a83df101e13ec3fd8895101a222c851889985d21c2a44ac2df03f21a9c4f78e749117)) (q (ReplayFast.packedGroup 6 0x2ff4013834b21a21ec42ad841f0c9e284c69f400580020012011cf110e91001600280031a6234a46788d3700e634941e580531452065c5fe915f02a2008a029c00319e2146c0c8819f183a014c5fe4073800633c40a78d371a6214e428d8d29000a19f42bd80510322067c74f8bfd0f564124039802702b63484297852b1a7634d42e9855f171621dc8784073800633c474f87ab2092146c33e80350fb60e9469a815b0a5234ec8b283b10c0e01cc696405180da0d4c2458491218e440c02841b9a45648ea002d0dd1a6234a41b38d2480030014000803d21ae001400080d5807a125424180cf07860ce2003cc8d19060d9c63f4001800a001c00190dd006606e400080831a1234345fc8cfd07022a0c28a81990396174c3d490850b6a0352000c67f0376425c0ca851b151207cc3d587a9209242143c98001004e30446068c1d1d5a358461141f3832a07cc6c4853d1d3d07ce0ca82210ab63a7c3278613142636820ddcda91b9e306c6c8852103260da41a241b98066001c341867d0a56442c2d185a90ba205640dc8da91836315c6c88dd303260aa20dcc01302b21a0433f9097032a2a245028a7d230214dc0be8e9f14c61eac2d990490cc2317a0acc00302b100ce00380030d0619f4019852b2216168c2e8805b02b3020c6848bf919fa30ec68881990551016e0de8c5717de30146254033800600cc02d81591a1a373c6028d9482b3016c0068043000606fc6848cfd033214540298c1d0f7a18341e680d598e20226341867f0a9207bc2e7405b80062fe40df8c1e80a3054421d4033906636b2006c003001a1c7c686400d837e06f462d400780060ad415281d122161a1a002c003000a34246d48d750a4e001c0db800d18360dd40c9834521ba3642006c2b5054a000c06781d0800f00146ba8da90fc20014006803302a2000c6848193183606441d18cbb1aea0ad41558dbd07f629fc0de81f3000e315c55885d10f7500ce0028d750626000c6848527006a36a400686830d0219f40a88dbd010e374c00380330b520e845fb87530eae1d6c3b986f102b6084c02d8dd707f2014202dc66b0c0901460098213000634240a786830d0219f433f860b16fa2dfc2888dd70bd614dc37285af07c900ce6de80031a12149c01a8beb0ce619f433f85290b1e375c84983f90eb62fec5158b6916fa2dfc37881b90376448c0ad87dd042a459439f8b7b05c609e458940079b7a1a0c33e90311bae0fe45bc4005801a000c341867d000a020c6b580350a4e06540438db10a7200cc00387350ff61eac1d090490b52056c2948db522ca016c30380731b49001e0018083032a021c6d885391ad648ac918837b0cde304403080070cc21ffa003c0030106149c340867d20921eac2aa80070bea36d2019c003010606546b58035056a0a940db81d10f2641243d5873506f605646084005801a00cc0288005010f1744049400586e6000c0028d11032a033c11140058006001404381910746457c6518d19078e0544682408786e6021c0a88863033e28aa043c6810cfa19ac2fa40058a720dcc341867d032a02243fd8e9f07421eac82480d5036e16a429480cf0a3200d4824815b204e001424a848b090619f42488c630c0e016c2f880730ed10146006803306e6000c15a8495054a120c33e8051077e07442d385d1010e00a40cc82230a723b6c8c390dd1895088e0018d110112317a043c08718450146006803306e61a0c33f8051010e308c2e89050810f000c5fc8195006a1464341867d0a721cd43fd87ab0742409c824800501aa056c0db85a90a52309c303805b0be2305c039c66f17190146006803306e6146400184950916120c24880290332021c11185d11a221cd476d87ab0f623d0481390d10a9e15ec88080730a52218c02883571999088e1b98954810f0dcc341867f180a021c82890dd16e236641e780cb18fd021e0098c05033200a41b985190ba2088c39a87ab0f62409c82490d1000a056c1a5807301ca014486e8c7f19b632c4043803f1cc1088e86e8d988067000c67c8033037a311c11180cf180d088e001822319f100ce0018cf90066301c111cc050f2100ce15a82a5000600cc0e88159802600dc1588491033e0e8c02f90cf01c2439a019c00319f206540198c070446067c5024033800633e41c0802715061e4c2e890491afa1eac29c8e9e801b000c15a8495054a120c33e867f03a60ef40068cf91aea35e40a78521037e065401985350cd60cac5438a8914f6213c5028a850ae2067c6038a13004e36143c9853b0c220562195c2231ae900ce6ba80330447054491840338026000c67c8d79037e0ad415281d30d061a0454190a50ba500362418495077a000c006851f006614d433387e30656020c6da8833006a06541118793245641240038ed68657004c3f180030d061a041d2837316d6088c2e98d150a220cac2a28d051a3219bc3288b6c8fc7004c00182b5054a074c34186811a1236a40df83a514f62a3c1ae85d3246e1442333c0130d061a043f14033801a120c24a83bd00060ad415281d30cd62004019853b0cce20141d28a7b037e284c68c4805942636e2333c373245648c43338db89003000c15a82a503a634246d481bf074a29ec3f0c37102a236f2019c483092a0ef400182b5054a074c019837324560dec0418c11032a01843f083ad0fff) (q (ReplayFast.packedGroup 6 0x2c82290cbc3164a368c4f6451f83fe019417680c5007e033c02d80690a1f3ba475c811d1c09073e03282ed03520b24650803f039e090429480cb09fb05440f840b180ca00fc27e80b1039e3512058c2ed059213f436786c90a1e01940ff8fff1ffa06a465080c51fe21bf4711869b02d2010405b833f08fe11f40dc90b1028e033c02d806d00d20e4422080b108be11ac4e88efe89fb06a428f8ff102d201940ff82ed018a0b2427e80a3019e016c0368deb072113f60d4851f1fe201940ff82ed1ffa1bf4012806501960bb40d481ff1ffe3ff428f86fd02963d2c02f806d12a623347aa84fc8a3f0194051803f00ca073c12085290a1e0bb42d080cb0751143e03282ed03520b246508c3901ae032c85b406583fe3ffc1768ffd03520b2480281d102ce019412880bb1e95019616481a905da32841d28065216d00fe0d481ff05920bb401f8ce905460ae201fc1ff007e0bb406280e8827f04fc29191d68907120c28790011e11120e8368f1f033306646fe43bd818607c20ffc2ed0592052c0a383bd0562000c11e8683056a1a0433e86030da6197c241868703fe0742241c2b1000608ec11e8683056a19f48188483001a419c87b80cf019603a478a81a3002e3d2a241c68311c6226c4738217093a115417088da877b0ac4001823b047a1254241867d0cfe14bc2ff85290dae1a1c1de85d30a3e16b400688ef11c6226c47088e711be127417483dd1849147e8dd906723fd146638881388a2b06746d745138cea12943a14511836215b2279cff70f1d12460fa87de883f113426c43fb89660caa1fcc3f3020a10ea1f2c63b0c6a009a1e3d06f09b10c061608300874b06a41d243b1835240d41d2d00d09e607421abcf2302710d5607d872686a7076c1c6434b84be32120e6c1c9039a0ae21a2ca8b236a0f0219cc589004d0cbe2b08547004d0cae24e84d885570b047e087a10e050aa62ec865f0c91094e021811b067e14bc34d401380264702128c0131989088e00991988443004c7a9421780263ec210ac01318dd030e00980c283f7004c66041f3802632ba0e5c01319a9070e0098d648377004c63541b9802619ea0acc0130c3504ae009812a82a3004c394414f802643f2080c0131889035e0098c2c81ab004c3134095802645da049c0130b01021e009918080e7004c8ba405b8026439a029c0132159014600990a4804f004c288401f8026007a004c0091d3a0f347e7400987960f3c74b4007894212dc42e400180a2000400180090346009c0298d030a92001c33f91db1466284486e8a290b6636646888c051845014e00080030012068c8ed8007004e122c155867f0562011c03281450d3d002602f8007004e0004028800921ba0aac1588053008e064402d80cf000601cc6788d371a4a34a40438cd080e7000c0398d991a22317c6d88093044101ce00180730106302c6274073800612542458483092201cc7a08c3b187a033463840738a36302c6258073186d021e28d807380b2307202dc027010d014e043924521ba014c0c880cd00e6347402d8d5881271eac824866080b7000c04987ab00b6412467e86610201024e0018e9f19e9016e00187ab0f52412484287cb18e219840678c2e80a7017c0c590cf229600dc15a82a50006074424a84830cfa0efc0b8800d065d001e004912b0012139c00182b1054a00040048669047a198c02d802721ba1a0c15a848b0cfa124404986d3019e03340e881b9000e0254029814701aa003429585a281ab298453580af136d024e02d802721ba19f433f86dd037200f404390d70ba5021e341867f0f89016e02890dd212d009e0048027225500ce252877a804f004c04380090cd2198c00090dd00061a0c34082ab0562016c85285e10066009c13780932296444a019c009000201448ed86691a3a00cc0494095a0b2119406b84408067000c15a82a50ba2074c29a90970066281202dc08700060a94000805121ba0ad415581f1019a476c065909703a2281468e805b02b1021e0008003056a0aac0d1873100261a04341817d0a22021c00080030346002433480d50a69022601e833880e714ec29c8dec8013002402880010006054467a40478e2609bc0c34009a1ba000404480010d02053c004852f0cfa000c15882a50eee08ec30540098026014428d8001001206ec0a7807300061a0c34082a5091619fc1588491047a011c29585110a6e15342ac84370ce21ea45c08a2f171e2ba484284bd0302351c04a8b19081a0b8c12940478002355400182b1054a000411e80510a3600240dd814f00e6070c6a380530a7a432402387a9210a025485e8cd28387000c15882a5000208f4028800900e62ba4338860f03861a1c53441c38cfe01cc57681bf15ce1b443698ae515ae12dc16f8f2b21e906ee0008d4c829f00046a6807300a2000486e80891a8600246a3814f02a3065468e414f8a7a146c12890c90dce30043d587a91952053c84281fa80131a04245867f0922193c3df8008829f035c01c835480e7000403980508113000c67a4073a45e3532029c00319ea357410b8ca8801b000c0068cf1187e070c69a405180023542013c05f056a0aac42440058dc61d22000c001000a34c40a880130d021a0c85285130a9202246948d2d06fa122c2488c75004e014420e8d2519a210e4834402786fa000c6788191033e) (ReplayFast.packedGroup 6 0x170431548138c2e42cc7a848119a561e522dbc455179d036600d80d90b6d203e6478f4517bd20362f8865c86331164072831890170af448a43398b360ce213cc2790bfa3102377c6ef11f91fb66dd87ec8fff12e43ff48078dd61e22402c4a109b6408489148019316470c4c747ff896a27aa025c33300951fee252917c8983130481147f78d0241723f9c2df05ba27ea377c98f1a8225ba08ec11d0ddd1e2608e87888dd7047437547eb835608823f3d07b12550ef617b812f0b2e0b3c0d48c391d0232842f580a501ae03141de47e3818a3ffc08b47e188ba2eea336c45d0cd91f7e4c58751122915ae250856b0a411f6e3f48d7282ab0b442b7869102a91ede06e87b68fab16cc81147cb85be0afc6a081f51fdd1f1625080070dce428a3dfc6f30ea11ef67e0902108a51ede03481168f0f0f742d991de8a970b740fa91cd0f1d053e0d482f11ffe32842f58185029d0556121815503890d662a583588eff18fc278462f8c6613c21acd03306b2019c27c46258c5e1894013477784e200fa3a2c2f50c6e1aba380c3f119951bde31f806c8ca7030427c45398ca61a32189c4cd012a051208ec11d0625147e0d681ab1e7106e60dc917c823b047422a8816887f41bc3814403a0461b9c61043d98d22174a18cc2bd0be21d141814317896a1c0218ac2fb0c7e2f420a1c06d0dc104ee1ec86f7027504760a1881f0a3e050c40f811d096e19dc18c831708060c540a3880a8807050c40f811d096e100a18ac43f0fed04760a1881f105e04743fb8823062a1acc415451f893a205a18ac4b90a3d04764098143103e12d408e84ef102d047608e881b0286207c41184b5028e202c18a83170f2a1e7c3b586f90eee16b41ec80a903d214e23bbc4cb1af614e640386b30e0620aa05cc0bd0172007a28fc12d062e0c6433a84a10e861e5c28f443f825a3c6208ec11d102d100e18c831709b2100c3ca8291051e1dd220bc4a10a721d42201c319062e006414a82971e31047608e83138286207a08ec417097a102c0a18313062a12743bb84031ada358c2328389023a300a201c4170eee127425e840b02860c5420184651b1610fc08e8c128807105c3bb849d097a0c543bf811d89b20c4c18c83150f2a1e5c3b6877908320474201477f8efe362c1c58c088eff0e141c38c12887f01848f7843e8eef127425e867706320c5c78c44178eee050c18c8315062e207c41787f70966105c1fd860f0f2a31cc3b5876d0b5a106407984f901520f64409441786320c5420b877f07f51e1607287b68eef050c18c8317025a12fc07d87770f0a1e043918139052e1e1c24e881e8f7745741e788468e8b1d1420347b78be2101a0a1c14302921fda3c8c28d04991dee1028d968287050c3658822828720ac3bd87910296202c0a184a5102d1ea653287938e8e15623bdc6bb0d3a1dec16e88272012205a0a1c2c10cea04b418c83170eea050a3c8c4c3098a22423bdc82f0d86202a3bbc319062a03ec20c4773859242aa203c40708de10223b4c1251e0e19623adc5e51ff214d23acc0c302891d5e22e8b428ea711748f2473984be09848b74735840a1d62234d0c108d2415a23ac587004d00ce22a8bf100661f9423a877d09dd1cce255869a8c17381c30547318b663092394c59720391c9e33390ce8e3f10442068ee68e2306bc04846fd9dce3bbc2068eea8de3175432991048ca30674328415b832a056a0e6c1cd02e51b9e2b78d1283c716cc0f146e5823e3b72279c4f320b51b8e250902f17e11b3e1678f168d3f0bdc2b6416182c230c2298c61f1f210eae02f803b0a621faa134c26904ca0ae20dac1b507551a1e10591608cf7066c79646738a663cb223dc4a7073211ea336c4a10bde1f543a846678022003c08b4651807639c2324c25f04aa0382313c13100b60a8a30dc1d50c1b41e41e042b7856e020a1d8c2f10352060c33e82d30762016c09890ae87630b4c33e82f103520a8c82e83b08c17221472246078b3e02dc11c81d484970af412541cd8006073218dc4b7063518160978d9e8aa30dcc2a842638006098a1fcc4cd07f101b617c806c8beb09d439945b586ce16d20e5c2a7039517ae15286868bb3162c634422b845603aa2d4c2bd2261070e13a81c2838f48840e345a7800631e20e5c2b50395160626590610a220f92106c20d0bc515ee169859f1ff515c60518d528adb19f489f456185f20ae22afc2d30f6d0c0625083008ab7090c336823a8ab30b048c945558ba2075229cd021240d07fe0ff82930e7114de25c907a8a6b12846bf452388ba45ca229c4530655148625c845d0a3f128426c450f893a0b82277c4550655124e25089f287b73c847af81bd1c950f1e1018738855f0b7c0ffc1b917e107ee0fd81ff1d860dd475f41ff86c60da476041fb9bee37d41ae8df8839f13bc86f8f3083731f9c37c920881630f1c183406d8b821aba032c1310266007a01fc1ff05da0b240ee81b70352031401f8065025e124c157848d0546419c11d823f0372057409585e700be01b485f8a0b1abe052c0518069088202c428781cf147228744e88a4507b618646678ed919c5073e462849f07ba26b43f98a18816328dc5218a5307ba143a032c065014607fc17682c90352073c7f881691942019406280410372035c0fd85ad01623ffc0a3851f0a420f744f18ba91b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287c1ee884d093e28744bc881b0f921e7c37c920912ea1f243cf86f922e60c1c47c8911124e07dc0fa810d118e16144704a1f875a1acc50ec3dd12e5286650c8b3b07be2cca50cc3e107ba2cd2434c45d214520d61d6893b07ba24e240cc2bd2045201e4d188d511de24d448f8d7f02ba09fc10282cf1bc51da646a88ef04f224d2344cd41127519e62bf85e501c61da232ec78f116d0ca63c2832586520c9c4034035858617c407287850cb2197410e812922aa00d419383250a763cea2c2c595040a20d40ae8273054e06b433c826f0c8201ca2bcc79f0df2423a289c2db0a250eb61d68e3289eb251c4a484b711ba201449c43d788aa11744c043ad87ae13d41d68579157621a455984b509b61e5c3cf8ff90df21c0c5548ab50c5200cc55c877b154d15e61eb84f5075a15e425a895c8af3269c16d84db0f3e1be48d289688a2707d42bc830087af0eb427a83d70a26161447c849f096a20743cb8ff90c97241489188d68b0b16144bb897911c207d440c458585b6468c24f84b50f0e41cc0fa88ee8a270f5c28988f9093e12d440e879f0df2241440489068a27127c16d851312ee25e41608819096e284c0fb84db12ea231c3cb879f1ff21be48be8d7f241215bc2f2864b1221144e16d849f096a1e1c40e87970f3e3fe437c882d2412268c46a891f058245f46bf8a130ade179432589a087af144c34488f9093e12d440e87950f3e1dac37c83d70b091a268d182db0d12284c50e89748d130b6c24f84b50d122072289c51311f2286450ec6b912e5286616d897712ea0b04509c45d24191676381892e8a27127c25a881d0f2a1dac1eb879f0df2144c2c2c9050e0623ca289c49f096a20743cf86f905b648242dc882d06060b0448e88d3133616146ad44f589ea0eb428988f712ba25ac2d991c523bd144e27a83ad0a26127c2ce88f9096a20743cf86f911ae241c3a9c2bf21b5167624f859d11c225e415f81f523cd167616d849f096a1e1c40e879f0df223bc0fa83048a27127c27a83ad0a26213447c897312f212dc8ca84db0c1e1e7c37c920912221b144ba881b0ea613540fb8927118e0bcc086859c8a27127c27a83ad1426144c2ca89071a26477a289c595093e12d440e879f0df21e1c36282db2412268448f875303ee23546ad815d013e026414e85129427240424f8787133913d627a86b312e513d627a87318d66259227ac49f096a20743ca876b07ae337226bc1f511d10eb649d88f5075a1cc426b84551279135e59e89b5096a13d426b49b58d72250a1d6c93b127223d439883ad136a12d459e84d714231e5c7fc89f3a3f6251a1d6c4b50e622cf41d6881d09eb1e543f48d4112910eb64da8731167a281c2dc89f30b0a0e6425a84d70f2a1dac1eb84f505060eb2418c947128a458c48543ad8dd220bc2d58fad1c9a0eb47c545b985f6027c04c851381960c4a1ebc4cd1af607a42d683d689eb1cc426984af127a0b3c59e84d70f321bd43cb8ff90b0a0bec33f84cd025e251c4a285ed0d1a1964147860f0a2631cc1f585bd0b72126441084f51061281e26986e08e631cc449c4a058d8a250a398c73111e9278e4f189488e6327ec24f893b0e6225224fdc6b312851cc6173873089230afc24849f38b0a07521ebc0a907ad278e490894513a3117426ac4b709a920662508818936f2d0c5a28b0b0eae45ca373c6e7204523166ee85ff004d205e8d18865023117268c28f4a83171c2482a825f087905d601e833e801f0b2c26588171af618fc2a48d03031623142e484f1001e05d24d6c0f30efd231646285c884af18e4320825687af12d41eb49ab80a60742462c1ad19d9226683d8aaa912f45cc50f46978d2e162479c489380c640ea433c5a703a1095e12b8866827b19fc09e489188ba1154527442588fa1092447c2ad01c2014a41cd0ff107122362658d7a91170ad40e8488987e213aa443c503202922160eb85d3035a488a3a8c7511205220e0d58090907320e42e44751920a1d4447848818c72009a43fc3f110fd0cf619e84388d0f041c343487f8c72083243dc43d07e242c243cc45512fd05d6280817490ef0e341c98875807a1432438c45516f121be17681a90596407443583a90b411cae098872a90db158c2d0462f81e618ba435c1d70a5a0742434c4a1093e2aea433cd1b004d2196162894690c70e0c1bb8e0e90bb17b44a247718bfa21743b84861871a00f41c9485da08a41f242dc1ad0b0521661678c588bb31aac2ec485188ba2eaa427cbb717663d44591484d85be0b6c561484b895a004a2ecc5d907c9212610a85808def132c37b483b893a24f234fc5b31275186e0d4869e82bf0b044d140a5814a057c30d482582623cca04ec825013a007a41cc1ad03ad158633f81a90ac11c6625c8718906f043c083801e906b05747f84833896a1ef2418c1d703aa06ac0b48167004e0254029831307e2459a417c82f15c22d8c2f98b4c905f432c57185ed15b516162c2859107ca1744639482d83ee0c1a3bdc2750ef520ae2d690a28b3b09cc78a458b8b3a162c0134825904a007a414c5fd016d209e334866f047d197e32f8665047d0896001822486df45a42a8836f1f651d6617b875880670394019482580a63d0a411c3f10bc5208600d83f31e71207e22e845517b5206e22e84551765206616091e6902f06246ff85a4902b) (ReplayFast.packedGroup 6 0x127c26c846d096e197238cc4b707ba2014475430986120bb438c844512e91c660d4879513424434459431792e60c5c4744707904a007a26ec9a312f20c5c47744d5a2c6243a086c4b5058e1ef2007c707001e2adc4268707001e043426a84a1174e1adc5d444d5909a1c1c007810d09aa1af45d444d5821a003c383884d09aa051c45344d585ca135445480af0e32469c22e84dc89ab0b9426a80af234e11745d244d5972a2e6422e852105c245ac3cb8b1d01e63fe431f84d4909b1c1c0078ab7001e04340a3895d063a229a383c00f11ee1c1c086800f113226f40a386d3109926f64de86b7134d26f63668bac909b04340078707113222a436089e905ca2132454cb990d6e2e5a44cc14711320c7436689e691331b345cb4707801e04343838ab3096a22643608abc91331b4c2508ab908ba13648b987950f2e2aa47fa87e91ff2275c82086a522c603cc30784f1154d1c1e086800f0e0e226435e896a913304340a38707021a003c44c86c113d1226638384a1021a003c17288990d82213244cc6c117311c1e08681470e0d204e5ca852316391c1e086800f0da60b9c250870713be27943a8c5b310d11c1e17384a1063a2e5422e83c50a4244dc8b58b1d0f2e183c0798ff909ab13c48b18aee801f135400783dd11f1135626a8a1d001d13560078813021a1b4c1ee897709aa19761ee86c112f1135626a845d07ba25d226ac3dd093e12dc26c87971ff21e543f489751ea2458c53491370c1e46f40798463924e13c4488426f91d6135446d41e1896a12dc4f8400f801e0784542810c82ff08146958906801f0784480849f0972136c3ca8ff503c21c1c08682e50f1e1c6409c80f302fe1af42e5907b001e0484592846304ee09bc03f8e0103be382a137c709223d05fe007849f0972136c3ca8ff50f1e206a007c10d10260784530865d0972127c26d87951fea0b9409c80f30f1e1d4454a863f111a0bbc165831104de1524007820b107205fc02d47518f2e3fe48918bc08cbb12e424f84db0f2a3fd43c78a3c83c3204c086865d03c2275a32ec10d0da6043440981e10cba051c4de465d821a204c0f08a83021a204c0a3846d0f2a1fa46a088a903c31b4c32e81e10ea21b0422e8aca8ea319740f0849f0972136c3ca8ff50ea212e422e88988ea31e543f486a50c1e3fd482080f309e21d4232ec6d303c2197436089068cbb078453f849f0972136c3ca87e90d4a183c7fa904101e607843cb84f11495078624f84b909b61e547fa878f03c21b4c40d41e18da61b040f0849f14c212e426d87951fea1e3c3cb81350cba3fe453d41e18972127c26d87951fea0b9409c80f30e321e3c3f48a610d4a4574175860f03c20c442788a6a8e0f043451f87070da624024ebc14711391c1e0868a3f093e280435e870713ae051c22d89dc93af1af438382e7184a16cc0a3845b13ad1c1e22182e50e3202bc383845b16e52a160a388b0940328fc08681470da61af45004707896e0b9c38384db0c1e1e547fa904121ba473a525cff9149516462c88c969507051c36088b694ff127c53147518f2e3fe43a84a7d85c224d2530c49f14c129ee5e28afb22c62f1a535c677025a1df43ca8d2b04020a6c4bb82c5122119767fa82eb0d8209c432e4a69828e299e6a088a88cbb0814695865c94c70b844794a3d947a25e251fd19b147d298623687951fea1e3c52bc2e1124d294e162889e949b01e40684a4b893e1d4251fc10d09a611ac51f487188b621c2523c8b1148b0b84497416b80b60ce40eb81d5035a014c0b58026867b0cf421b4a3d88da1e543f48a3a8cbb19744bc49ff88aa2f5a409c10d10261b3450e481d80e6332a409c10d0d92207408688130d9a27fc22e8a3c93ff127c18484db0f2a3fd44ff4a0188da1e543f48ff5140128f63668a3c948725cc48085b3133927fe4ff8bbf0f1e2b22520c4b5088928fe1888f96947b11b43ca87e91fea2404500ca01147735044b94a0194021e3c5e14a399fae3dbc0ef8e98903b1adc0864813828e04323c3c13122f519d617188128907127c3c3447b8cea11ea0e6c52d0399111624f881c846b0c44241418b8316363a112c23504490fee22283fa8f0b11643c2415b8a36056a3b9c2eb0ee50eae0ce83aa8c4711243114a3784ca45fa432c2bd10c928d6169902c8697067c1a5451985ba14622f3c2cf0bcd28c622a92048d370b4c2ca869a945f48245758703159d26fe16d82df05ba26fa516c0e31fcd28a615f801890a30b6449748438942210a2c2c455093a1612426cabd10a202bc8d348358b5a408a373c6e703711f5616e8a268f8b0f7424f881b097213643cf86f90ab225da1d6c45512d9043671983ad021a20d45148a2d109a1f545cb8b9917261f1422a8b908fab28b425a8a2b11ee1f544b54a2d8d722592515c2c112d128a61d6810d106a28a45ca8ab3172e0b6c8048b9094530eb40868835096a28a414582db15722aec3de8ab49453269c25a89691086259a513c45d00310eb608683ad0d8a25921d6c10d12ba20d44b286b3075a213616d82df15790eb647b896712d616cc8e28868821b04341d68835109a289a3e2c2c10f8921361ee89730d7221344bb8979058212dc2014a27821a0eb441a83dd12ee25d447c82db143f40244b6410d821a0eb41ee86c512e5231e22a8585857a0062086c3ad106a)) (q (ReplayFast.packedGroup 6 0x1fa426a8e791b86227226ad1f709b21e543f486ee885f10bc481898b07c222ca201c40311e911b60a38948887f263c48383e1116d100e30a913687c30b94422416b85820b7c90b88091e4e1d243f48ff90a7247a209ec6f70dc1008616e8c92801f00844b2813d0d8a003c09e881500420f844b584b712720b7c515840312d104f6010896509a6003c010816b08da04f44b5416b801e00841f0816b08da03040f4893912ce249446f82bf034b3d444f790da82d7003c0b58a35034a027c04c84f5087d05ae26a800f0042269c23682f7018207a47378813020a042c1ef816b1295135600784d5146a027c04c846d09eb0bdc060831289ab269c00781a907c2008423680c10e1607a42d691df112a2c22236ce3307c30f84010896487c31b4c01083e10d8225aa1f0c14707c110fe0108967114e0f1449243e18042257445391c505d20f84010896708ba21a41e791a687c31b4c0a38021001e1b044b584b70d9a269c26d87951fea0f8421f907b124910fe4f289d1139d0f8625b86cd134e136c3cb8ff907c21e541389083114d0f864b484d512cd05ae0d4805b09ba3d2a010c3e102d6008400784d3027a28721f0c3e102d6008424f800f018207a421f846d0d6213d48d185771b0e1d243a68ff90efa136c25a85d7152915de53a8927096a201449944f5818213e408580f303d20bdc0d485b91e96401449785a909ea1c0c48e44f5893e1d343be84db096a2bd2236c43f0042003c06081e907c205ac27a846d057e26644288a1288db030427c80f303d223ac22e846d0f2a1e7c39d86f911b60b6428ad1431b0d13d6010816b001e03040a381e907c2134c0d485b91a9e1b8416981d1095f1454068443f80420f84231442f828e25121f0c16b0042003c269813d899a01b42e086b305ee04bc060870b09f216340d8842f073e12bc09e426f87d61dd20b1c163034505ae010800f018207a413784f502d6267424f88e9057e24bc43c921882d70bdc0608e6f021604140f4849f035240d402d8f4b0b5a40140b583e1087d05ae2a48e6f020a042c0b5443f818207a40d482f71cde0414085805b1e964014079843e89eb00841378463828e250a0b5c2d3202605aa137c021001e0bdc0608e6f02160414079814703d209bc23184f50aee0f744bc849f11c20afc32e83ad24311976010800f018207a449345d7a24625da2bbc4f5001e008406081e9028e0bdc73780f3020a042c13784630aee23bc15f893505b20c0c3a691cb231915de079849f096e0b7c26d87950f3e1cec37c85770d26236a2bbc2df04920a3486d44f589ea0f740108147127513d60078021018207a40a382f71cde03cc082810b04de118c36284f488c7030417b849f03521b1481a805b1e9616b48028463087e0f8625b82df23be1a9c1f087f101a21be403f8a2e887f24d42d48979160e12d421f844488c7127c4a484631432137603f80d088c72254490426f8042003c17b80c11cde042c08281e9093e15dc32e846304de0f7426e8979057e127c310897489bb0bdc0608e6f01e607a42eb8a99051a236c33a88ea84df127c13782bf09ba0afc24f84b7225109be47788eb08ba09ba32ec05b146915de2bb80208c4312dc16f8a268baf2a6425b82df144e2a5a2bbc1470a7f134c36d44dd9342284c16c893488c700840078147018207a424f8463093e278a231c3dd136d0fbe7fa904101e634ca1d7c2f121550cb61ee89ec865302ec05f801e80430084719432784ea0cb2192c8db224624ca184c2750bcd0a6e25c849f09b2111426d87c50ead069633e82f103520b4c51a83b1013e026405f801f0e561a1a0a9c455006b11745ec402180420c2401a86c9133500d63698021804222c40108309006a266c35b899c806b12e4010800f05da21340a987950f2e1e647fa87170dea41ec49787e90d4a183c7fa904101ee03cc3bc873709e2266422e81a911d2246401a897e82a712e424f84d9088a11745df40218612008408ec6cd116900863608309004202b636689a2804312e4184849f09ba12e43ca8ff520f6008436689328043003c1768795221a06bc0d2865d210609c40c187951fea410407a80f701e61fa4352915d108e12e483d87990dea1c5c3cb87670efa127c20580eb0d0e007c01080ad07ae0472056c60f0a7e127c48d88d91006118c489861107ba02b42d783250dd60ebc2bb8788823b14fc3bc873705d219dc09688a9073202b42d787430bae0ca4161829b02a61bac08e87d10f120fbc31083270f090ca647587fd0652238a454c97511c200d44b6465d89720bb40d4910d0f2a197244cc3b1019628d232ec49f09bb136422284ef08ba2eca184c4dd0612003c45886bd0972226432e8ff520f624bc13b9083133919763ee865c91331af417681a9133a213625c910d0f2a11144b944dd8da60c2600783091332137445885210f2e3fe432ed12311d11376458845d093e0b8426e803f04e224ba26ec84d0f2e3fe48b1891886131b04007830908ba197426e468588ba127c29082e10f2a1e5c7fc912322c6226447744dd88ba1a1424f84dd096e45cc26c87950f2e3fe489191631136226646d88d904e2420a32ec49f0cba1e543cb8ff922c61c6445b889f22e600fc13888a08e3306a4176910d14fa1ddc48f4309801e0c244d0871912e9213622e849f09b2148425a89ec8cbb) (ReplayFast.packedGroup 6 0x82e10584b517762ef455f82c105b6284a105c4db0f3e1be410c82db11f906e617e820b03722622105ca41053627aa0dcc98d093e1e5c7fc81b906121f7a09bc1370126003c1658093026e082c35b83b1093e113425984d90f2e3fe4474832d22460f744bb432d900a266a190c7971ff22394891898c859727ec24f893f0966113450884d8826f04dc19082cb012638cc17d812f0cfe003c19680c107aa13e2196c09319ba38ca184c67f05f203140d482cf0f7242a405d862700b6285411142cb828e0b2c188803e85970c241d882cb114203f40078115065a0c4477443b18d82024a190c093001e0c8449f89430d721acc24f84b3089a13643cb8ff910610c8609b83090126051c360849f089a291a184c093001e1b040a387ff07ce1e547fa83088597127c22683e114c504de049867f09a604dc10282cb0eee18140a642cb859604dc007893f0642024a0c0c20504e60602190c9430d66127c22684b309b21e5c3bc8205059e38cc1908169047a08ec2f280e3080a24f20b4c15d02d10c8613a89471276251449e83dd080105a633f82cf18ba06ac17a8205025e346c0b481670376088463985e109f1060660a818100e50b2e10580930d82051c458849f07c22402105c0930d82003c4c441378642024c007820b127e127c22684b309b21e547fa82cb0152030409b88a2859706a43dc894284170c84049800f0762051c04986b7093e113425984d90f2a3fd416586c1116204dc054886f0306016c313820b0ac10ec636089888643024c007832107620c840a389b50642051c485849f0966113426c87970ef2251449e84838be2453a1d8c147127d0c8624f83210762228c1f088f487630ec421fc6c111610ec624f83e10d822402190c1b90ffe127c26c84450fc21af459f41b98f2a3fd40dc88ac84f30f744b741b991fa1e3c4b741b7889a0062049c1b90126127c00781b704f2263c49a88ef0966113416c8a2884f3003c04981b9093e06dc4c784b3089a13643cf86f911de1244483831f048f05e446a41ff896611340ff41b7893e06dc4c784b3089a13643ca879f0e761be449a82d901fa14520ffc57909b106de24f81ff040a263c259844d09b21e547fa91f5036e091c33e88b70c0a241a123c49f0966113426c87951fea47d40db87971ff2081445b890713461814160868f0ade17aa0dbc4d90f3e1be43cc86f50e2e08141678247036e20b413c867d116e23543b482f318ba05741398c150cf2268213cc4d90f3e1be441682db0f2e3fe410981b71346201c42189a083ff127c13c898f0966113426c87951fea47d448388b701820ec448f89a303fe261213cc49f05b6263c259844d09b21e7c37c9209123d06e604982790372127c22687c90f3e1be4350861d06421d4c46d4321893e11343e4879f0df20b7c19088e909220c1448081f902f2233a190c49f089a1f243cf86f90ea60c84362849f089a1a8430a88ea8643127c22687c90f3e1be48d190da84f306e4049800f04f21d343be84b7064109e63a988e4838b11544bd41b98126003c0e281b904f2127c22686a10c2a187449786c5126109e624f827913110f9e2228bb886131f9c456427989a61b1440788010d4106e60e281b90126003c24183e7093e120c22687c90f3e1be435086150cfa0c2424f844d0d4218544cc8279119d0c264168901061226621f3c5950d8a127c22687c90f3e1be435086150c1e0f9c21f88d1105a240a241c49f1312134c3628595101e1a843e4860f0f3e1be421f83e7119620b447e443f8cfa3ffc2f384851aed0f9e0ae82731ab6216414e809f20fa3c5214cc7eb07cd0716049800f093e0a64226842f093e1f243cf86f905be428c2d681c505be0c0c1608905005e22d20e2c49f090607144bb4299896e0a643a6877d088a13bc5d7432189de25ea14cc2df04330c0c160898c8373024c00781b904320a6448c849f089a1a8430a86c512350a6648a8219a1f612dc3a6877d088a0b7c24f82bd003211542268bae8373024c00781b9093e11343e4879f0df243ec48e849f089a071616f8c6482af0af40fc8157038a0a6410c41b99312127c40584b7122a0b7c811898d0b5a0c840dc44138c3a43aa201c4f109a201a48628fe68127024c4ce8093001e250c0a38989093e10bc45843d580d21f8a056c07701a1024e24f800f0806024c3698b5b129224fc21f844d09b21e543cb8ff9015a237489181998d8a251a056c76b0fd2030417b8677093e40d449d85ad07320f7435389bb07aa0a5420987748127100c24f800f015a2d6c5ab8949127e251421f84d90c2a45cc17b80c10f2a1e5c3cc89210fd23fe437a878d0b5a40d4385817913e60ab415081850306196c32c85e50ba6024c0cc8cc904be440c0a284870bc5066646088dd12160a248978157242200ac0cc40ad828e127c27a898f116e268422685390d0a02b229cd2070f2a29f444c8719082e268a27ad1f7093e13d429c844d085e136444d87971ff2448c08e4539915a262c34286cd131913d6176849f035213d4226842f116645cc45087771132227c20b88b489eb22b44b7910d0f2a111226acca101ad100e24f800f080613540a38949127e23d422682e70d3e428a26ac49f0da610fe4a4893f114610be17488448807127c007842f08ba10fc0a38949080624fa21fc42f087e11748fb84d90f2a))) (q (q (ReplayFast.packedGroup 6 0x16440d681ab0c4a009c3e78547099a0b3c0eb815d054e124e189809508820fcc05c44918602093424984a105b612444b985b310f2428a248c2c10921124e25b89771a821fbc3be84ef1305124625b88350f9d120e41587ce86030b6c8d1830111da23bc47084a10b66428c22a88e286030b6c0fa8301134625e425084b5239641c2180c7cb060225da055c9050156241a23ec4a1123911be30a870c88af12744c043018a260c020c0c75b03010c0616d849103ea1d1c3a6849306021fa43be851d094212dc6a091e90f92136c27785d508b617dc79787c6836f12cc16c82c1094206da227c0a30b2e18342b842ff85ba0bfa165c2cb00c7018c431829880c70dc41be837f1c250136031905300990f6670e91ad06d63852165d2031c350a6e22b844f1791058665e850c817b01ec03b801e8083120c169867d0082058409780bd03521c2c17b861b19420e94062809f00b615240bd806906721d64165847d23d907fe0ff87830d5108be097856d03a606ac04a41d381c202e40a24189847241f40e981d5054e0a6a0aec09f18f902f60ae84831322165405e81890ba502f6020816105e6120c09782d3040a346c1ec867d05a631740d582f3040a165434d847f08fa11bc0b38221028a02f4447822f008d11be0ea8fe1013e11ba0aec483008205740b0812f05a626442ca8d69053a346c28a83d980e615241ec45158b2a356c04f815d053a1a6c628847d08df41f414dc0cb028905860b0814c808301040b0c6cd13210106241846f1322053451a855f008222640d482d3025e1c2c06082f70c3616ec2e4829b02c20142047c4990d2e023a268c4d1101d11be4a0846f122e23fc16f92090e8e1fa46a08970897b1b340a6448391ce2644362848283ff12f40ff448393221b3424144f5994a4102268c45119f5120e4a0848313260afc23782df06061d1c3f4892d0c2e35bc87a4483829a11bc24188ff018207a44c982df057e0c0c3a387e9213e261a1aac2e90c2a0d5224fc0bb0b191216412850a89071f2c4b8446f93221acc4cb444588b2203220fc0fb17fd104e14686fa880b32e425684f91902032c2c383c28803483c36f43ef8f821d121f3c3e70b0e166442483e50bf61c021f3c4ad23da318442586010b8a16020ddc5870b3206ea1eec59910950f56156820909f90ec63488cc8865b1f6c1f7432585ea18b2137c4c5025a19dc1378a64829f0b3c0a743218df211ea18bd04523c5001616d8203000a1242184c1bb0d5d078e0fa81e28597388c83b429b835205ec0f6911b00b50a667dd8fd506f238720b0c2d30b360582126c3090125082e30c80fd089a12cc7f680b10e8e11bc3a74093849a269c1058093059625a409b879f0df2024c38189388417082c35e82988417024c007829b12c20b2c4d381370f3e1be43ca873b12ce082c49c42cb81260b2c492429b828e269c007809305960c5c58f8ba308ba0b8414d4317889a229c170892485970b2c184c29901261cc2165c09312ca024c14c800f0596258449c89a7026e1e547fa91f5114e25a425986b912ce210c16d81b911ed02c622e80b08597024c14c86c112c90a6e0a389e0852f113425b82e30c3a0a5c237870c8533024c13c8964852f215c07e8412852b1be487d428f88ba1efa13cd1c504f2024c007828f12c225ac22686a10c2a1b144b3428f945625844b584b3089a0b7c00c427981260a3c13c4291835e007a147c147127109e61268093238a04dc3ca8ff5114e15cc4b5424d801e024c4b041ff81fa18746cd4181859e04bc1798275040a4394822823d1a36345c11280d5053104de259841e8127024c0ff86b103fe060409b8093001e093424f84b3089a13643cb8279057e1acc4cc8973144e0e6414a82970e860fb44bf42798d6623a2126c49f131623944b7845d057e12d400c824d05b60b6447e892b03722622126c8ad131612e43ea41ff830204dc8d18093093e003c147824d0966113426c87970f3e3fe437c8d8703fe192c19281b9062e266a0dcc4cf018201b40dc84f883ff468c24f81fe849b25bc25a8321088906e60bc875c8303024c0dc86b10301082e16c87911b0d06060078093026e06e4359820b0302127c22684b309b21e5439d867f04f204bc1488999120218147ff8201125e0b641264291893e113425984d90f2e1de44cc8919090625fa0c0c49f089a12cc26c87951fea47d4458812f05f6287424f844d096613643cf86f905b6482448c849f089a12cc26c879f0df220b416d87950e760b4c4cc88cf14260a341268181125d082e35989888303081468d8180837304dc049800f0372082c148899b093e12cc22684d90f2a3fd48fa879f0df21e5c7fc85350bca0b2c14d88b0859712cc2268919143a1b8c4bf429b8b3a04bc367827502d22ca2148c20b026e0bf4503420b81261ae4105428f84f204da105c00f012604dc0dc820b051e086424f84b3089a13643ca8ff523ea22d2147c20b0126003c09b81b90432127c259844d09b21e547fa91f51166105c184889e8417003c04981370372082c482849f0966113416d8977133e0e645138291051e3c641f689828417127c0078093026e06e4259844d09b21e5c7fc820b120618a447d420b893e082a13cc2fd1c65082e259844d09b20b6c42041b983721ae44c441b9931206e424f821904f2082a10cc5c1005d) (ReplayFast.packedGroup 6 0x15fc7a5420d85ee04bc0d482cf005e028c65083a4801f003c5034201875240c2086c1a9059e2852007c24d09a61b7c00782130156134c233810d037712b48f68c610c0217ec03982151a9104366a782d10d2216642c3810d018213e403584ad05ee04bc01382090402028433381bb041a123c17ec0d105d700f41df4201a0fa4474121823f039a068409f8950821b353c06084f900d60bdc0978027197a08240c0406b80d604320c0d07d048608fc0e681a10725003e10980ab001e0f9c26986de82ff06bc7a141378a0613fc32641258aca168a055c181024a02c404980ab0d9204dc1f084a1093a1af41004137824a024c0588181046202ae09b82e50e1e0f8439087ef093a46bc36686b70156261209bc8b10d9a05fc09b87950fd210fc4598dc3116d09e607e89d28303060404980b1024a0bac36086cd115a1b4c5e6827885d706044c441ff92ea249c40d917283c3267418e8972830302c409281e103021b040ff427985ca12e413c84a105d509e64bb831d134507fe0ff86d304f107fe0ff82fc830306040584273a35e0b844994181830209cc18083ad063a27fa180c4a105fb0b9425c82eba34e1364057879514ae0bac10282711a5625e2139c2fd04e602bc25c81ff09b21e543f48a3b12f109ce13982fd85fa115410042fd8d9209e640d831d103d09ce17281ff234d060635e818104e602bc40d84a105ca45ac079877f14ad09ce0c082e5094221e48d341818d6e1af417291af030202bc40d916b05c203cc3bf8b26830306048d341e1824a024c0f082318da622c20f0c1250162024c45988b10d820782117c2c70f7a22aa0f0c8b108ba1b340bf81e109b21e543f48a67116d05ae0b5898c84171d5419e416b931605ac4c74201976a0c745ee41ff893a261418e896c83eb0c745b241a7893a22aa0c4c4a11319060622a8bd482ff128424e89f482d312744bf40b7893a23ea058c8f1012602dc09286c90d7a22740588905094212e426c81690f2a09f4175817e82d32274482885f11e502de04981251206227405b845d02d20bac1028271097223ec4838811065505a647983c5120d02de44e86b7097211740b482e1120a23cc05b828b108a45ac4d688fc82d3128424e8ac6824b024c71940b7824a240a049c147016e024c47a40b7828e02dc049890a82cf116c486410d86b220fc63940b7816e024c0868463049a051c2b8830102d21ae441d8b57127612d426c87950eda251449e892102ce24fa086c46303021acc0a38947127623744a2810d127906060a389b482cf0fb407e861908350576225846e816f024c0a380b682ab23442f688c8816f252405b8a05128a24f424e82e70ea224ea05bc947129224f422a893b09421fe2055c2e7213e2662049c09311e202ac0498918815702ac05b82db0126244425a86b31086247205bc0ab0126246435c891a8157024c48f82db1222244c2d98a308127024c05b824d01560554359890082ab02ac17e84d3120e0b7c47d849d0c420afc46b848309b502ae48282c1015623f425981258f7a23ea055c0ab120a0b04250827311e60b6451384b511f102de0498903024a02dc47e844d0966241c48082df0d8a007448240b7816e049635c8900816f1dec4838901096e23cc16c86c5120a0074058c45511f5024e0c0824d0312049422e809302aa028c2cf80b71ab617940ae830712fe1d2473f849d0ef20c8c7f280b082bb07dc467415585a205742568093099e19fc09784d702aa3c5c1f784051972040c6e64155925e082c4c4412582ba117404982fd0312059c26b82d1095a0bec33f82db025e0c1c3a387490e961d3439687170efa25fc229847708f212d447082bf034e1cfc10082b9080a32e407981050216049428580e302aa0f0a0c4c09305fa134c32786e081270574359809305b60574359818903fe133c17d81f50b2e15c40518d5b02d242020fac4b505b6468c0fa41ff92de25dc259884283131acc16d800f0602468c0c484b503eb46bc51341898d6609cc4938977055625b20aec2fd0c9e134c36f8279092607d42ca815d05a2193c26980a3095a02dc2b8902b1a3e0f0c6ad81891c4608c415381ab091e074c117822108ce1f3c4428f610b5a07dc46588d5119207fc45f449383b20b6c24988ef130a0afc24e8a268927124c24e88e30f9625b2249c2db144e21a415f85b311c107d632782fd0a7d076625b84b512f106060fa818082cf02dc051859f1ab6076430086b10d66133c17d82730bb20a1c0b38c7283b3028c30341678146167c16881d902ce15ec41c81ab0a8e124a0fac1f50d620fe6359899883eb07d44cd82db10f2007418ac4b512e507d60fa80930d7215c40b48301133e262c0db893086030b3c81581ab0b2e057473f80a30b22216c2b884cf05f60f941898695092602e41c283f883eb1ae416d91a3133e25d447584a1096a07d48388455130109ce0f4888d062a09cc2f041818602060226dc4ad0b3e1002180c4db06020bf426986df1052093226dc3010d8a2684362845705b60934241c59502ba1b1416880a3095a02dc8158d5b1a3e181c71183c3054e123c1178c8f09050c061808491933a1b144d04301860223a43e5897286031b1447587cb12e9060618082db092209344d189a10942136c4c78137036e1e5c0c0893489b7268c610856f133a377405182cf2056)) (q (ReplayFast.packedGroup 6 0x304071846502fa0d4400081790d8a46bc36986b905ee04bc62681a301a2447411b817b013604fc338801f04a2183c027870b057208942d682bb01e203cc5ba8201096606043ca87e90d46256a027c00f01aa09fc10980ab0252056406080d1013605ec128816301c604bc17b86c5000231340be81a3046e0d4488e81790542079c11f85d320fa013a071c27f02b2137403f809b189a0fbc0bd9183003e0e4c1fd85d30cc6083c06b40d58252084c05580c1077a003c17b816d01aa038c13a866b1b660ab415082eb010243cc17e824281c739c4050803b007240fc120857f0b1e17e427e40d582da003c09486c5235e084c05580c1077a0bdc097807b02c6035413a866b1b660ab415082b50cde04042e99149236a0e3412183b70766038c8f184990962106c037906309b1040610981e70155035610980ab02da01ec0b1800f025203041de82f7039e040411386710e1636cc31885bb19b20352080c2130156003c094816d039e01ec0b1807701820ef436986c50d720bdc2f285ff0bf205cc06b870b093e174c8a482a1036215fc2b7838d02020e940718323028a12c40e2844d235e112c26c87970ef210244c141c5a35e07142258b59165a2f848d19218839f03041de82f7071619a411381938e16033c2e883c082db084c055800f025205b43358275018203440508163064a43742698465077a1ae433281cf0e16174c15682a10b1e435c8a68421027e064c4a841cf842602ac09485bf0b5a003c0b68275018203440508163064a43742698465077a1b4c36286b905ee04bc332841d03ce05142d384b1075a064e0e7844d087e111c0c98405235a0e041eac3691f990eb6269846512a20eb424d85b72346408a1d6d1ad07be25ba0b6c213015604a417b83bd01820eb4113870b0b5a134c06880a102c6003c19284650d8a46bc35c86710c1e1d740a284b102da0f5427d84d90f2a1fa44dd88d482db2dd40b643ad842602ac09480c101a202840b1800f064a437426984650d7217fc2fc85cd01ae1c2c0d88217027e25441ea8404864b0c9413a866f0c3e0e4a192c0c107de03440508163077a0bdc113870b0b7e16ec8a4832523c2090410491e322420e4a113c2ad05422ca41138cc915160eb21f7c5ff0bf2035c33485d31cae0e4a11bc5f9046e0fba225c4a10de6422a21fce211bf6105470b4405942e0a5c51943d589a60f52200c47f21850f56232844d169d0ea60e58caa864b2a2c1c882fd819e0d12175c03b2351083617b8e6f021604140b1850b149908060b684b716b64504597416d89b21e543f486a3131d058e06082f71cde042c08283130a1605fa0acc07902c504a600782130156134c0608147041a04a413a818302b2133c2fa8325020605e42e181e70a16085c7a1822101a20d146d3415984ea081410686dd05a212b42008179076104a60ac82130156030409484f9001e1ac410682f704020ea42d18fd305d63d3415682a1048641f487b803901a1056610980ab02523184007816d018213e4175815918e608542fc8ddd041e05ec08b42eb84fe05948ad8c4c844f4114823416d842602ac17b80c1025213e47a682a1001e1ac4106814709a605b411381e71a5d05b663084f905ee3774315810b020a171410a8291118a0cdc0b641818656253a094c4d3028e1b7425684010b32084c055800f0bfa0b4410680c105ee0f5417e9149080a19bc13f8665030210840a28489096204a406782eb21b104a6438843f0486038c09480d10776475c4a888c3088e064c0e7443f94120342210c66720fa05cc1214181842602ac10680c105ee04bc1c98861030201bc0678345028a090c25880e3025304a420dc44d038904a609487170f320cac1f0897a880b084c05584d3028e1b7425682fd22920bdc200859901820f5400785fd05a208341d88771047a41141fd90d7009f03041fd8b7509a611940c88671140606748eb804f1f2e0024588404f9e0637ec7368ef31dfe3c0477b8517009e30721fdc07f16ce137217ec21301560bdc26981470dba19f409782d1095a10042cc80c107aa0ae40d78587001e377473786250626072c0828771014219bc1fd90dd222e0bf2175c0a105d50fee05e903c87df40dc0f943ad884a05121acc2f7025e06a461c82cf09aa00ba183c03b08410a461488f4a801f003c12642a9836207c2035cef7082a3f0a007c00f0816134c035821301560c1c15481bb828e1b6a035c24d042602ac060800f0816323c2698467028e1b84256821301561b7c1ac812f05ee0b440bc84f90f6e3e0c1d691ed0b32199c03581bb20fa090c0d08181223a475c4aa43e187f625fa0ddc2130156134c0a386df0ca6003c20582130156134c0a386e10dbe0d640bc87b70cce06ea1d6c17d00e506ee168907d19ce06ea1acc213015603041ac43a584a2411a1acc2130156134c0a386df001e102c27c835904be0a1a1acc4d30dbe13e437082d1041a06ec113820507610c0633f867d0dad089e33387b7208d07fe11a861f15160e42007c147001d062611391ec82d71e543f4884f12f212740ff400f849a084c055800f06020c1c154818902d624fa154c0c1099e06e43dc806d09f20ab415087a70a9a01a41548243090208fa183c2d10b263b2c30085fb01ae174a180c0c105ee39bc0f4810b020a142c0bf80d1062601e401d8039050e) (q (ReplayFast.packedGroup 6 0x4e039803500261b4c1eb4035817600d40098213015612e425084d90f2e3fe43ca86d301aa1b041389083134223bc768898481ab1b3425c84a109b21e5c7fc82e1125204ac05fc5ed126102ee01a80130da6003c36088b3001e22dc25b822f113500d600986c10176004c366821301561b4c05f8271097246bc06a84ef006a136206ac7952106268a05fc0bb00261b34369815304e502ee00986cd001e22d2009c00f09a6053400780130d7a02ec05f88b113362674250842f131102fe00986bd133a003c00980bb11620ba44cd84a110f20b848b5862f125d02ee00986c900e7003c719401380260932025c065017a034405f804b003d01960d780bb073a026c048401380260194102919b191e134c1808213015601cc1f3888d0c7e1b840bc84f105920c4444881e7208e0ebc03d8a0a80e7323c2698301042602ac36f80d50dad019600780132336323c2698301042602ac032807f00e60f9c3708311030101ce8cd807f042602ac647844309a60c0436f86d705920bb418884ad025205f407880730a2219142ef884b0ade05b2032d19b191e110c269889100ca0f9c37080ef1b5e07fa032c6df05920bb418880e303fe187c6d7854d0879004e10980ab026e05e409b8205042602ac03282f909a6004c2338301001e056437082c90622043c31b863d0312233c5a780cf068a04fc11e415980ca134c007822c827f33fc29783c0826f134c0078065045a003c8d78a46825746bc13982e12402236a032c4d30dae12b436f8311042602ac009800f00ca05e4102904d0bf6043c0c28642821f0814164840280e704a425680f102fa144401380730412207418b823e80cb043c009864709a61b5c09484ad0dbe0c4410980ab05da0b24180815900ca033403a807f019e05fc88e817680cb05640d1817b02fa0194095849f027d043e00984d30dbe0c4410980ab05da003c233810f169e033406791491b660d1415b81e7001205ac1f08bb8821f04dc24e810e827f056400f8251044605f47c181cb07ea2072087ca5d112e2962009c4d30602084c055801307ce1b84164813f111a1dfc0f38107021e01f41d7413f842602ac00984d307ce1b841888301001e04fc0c9846b01de0b2426583e702b206040668075019e0a140bf8251003e0fcc21b84390e5e3c720c9c13f042602ac00984d307ce1b84188830100fe06020c4c60303e633dc691823c83030b2417c8159189a05ec03281810412094410a849e830303bc17c81f3057218d40f385a4827f084c055801309a60f9c37080ef062204fc23588cf1b5e2d3a09fc1810662084c055801309a60f9c37080ef062206241038193078233fc296824101d201ec269813f0dc1064e2808503019e142c1a791e08313140c26986e106220b2467b90f30319060610980ab001e134c00983e70dc20b2417c831101c603bc26581890b4a08541f8843b030211aa0c4c2f90d5618d41d44181842602ac00782c905f20c4407184cb0b4a08541f8843b08820e2409fc1ff119d03be2e2863b0b49004e26986d70dbe084c0558301002603560bc8311040a04a425682ed05920ec482685fb01aa19040f980270262125c26f83c3214e1ab206ac20505da0b2427881850306041c0f9807d8a1601f2009c2130156134c36f82ed062203bc00980d50dae04a41648159223a04fc0668075019e05fc0bbc3c104a233fc328823c827f134c36b8129042602ac36f831102b2447425682ed05920c0400790dd0a0a04fc0bd817d00ca04ac24f851104a2007c0398027047e0fcc411872f0872183c25881810f2a1fa44ed86a516fe143c58d40d5801e084c05580d5169e033406783451b660e8c2bf40d5936604dc195879513620cb446a401381de134c36b8129095a1b7c188821301560bb4164830101aa01fc0be80f10a22004c03980270ade1c041f8816d80160e541c9843109d504ae8099043031207ca06ac0ef09a61b7c188821301560bb4164800f01c6035430f843d1bce2d3a077c4d308d61b5c09484ad0dbe0c4410980ab05da0b2418080ef00fe05f40788511002601cc013856f04120fc4411800b084613ac31c84d308d605dc1c840f180fe05f480990430b8e072c1cd84df07860ccc04d81a302f604ac11140ef89a611ac36b8129095a1b7c18882c90602084c05580f1040a0ec40778511030a004a077c205059203bc19990471fce13c48c881e704cd03be07788b9078104a627f850107b903c610980ab001e134c36f82c905da0c44071846b0dae12b406a80f103264134094816c83270bb424f8207017a07fa078c31105da03c4094d09503fd035610980ab001e134c36f82c905da0c4407186d7095a26cc09b832b0f2a1e5c3bc89b102520354156904d0bca05b41918333145a101a0b6c5110d2217ec03991bf084a0d342478e3d088104a600781370b5a04a209bca1b149e29441e289ae825326cc19587950fd226c48ae88d481e3404c078817301de0e440668077019e3d2c1e08cff165103be1a680ef0203137c2e340f1814201ec1e0832f0721038e5389047055a224c7a640d59fea4434510404f840a0ebc001823c801f093400782130156134c09486b9018203540bc827f02fa05640b180e308ca013c0788671026e44740c9819d165103c62ff85f90396035c385404f89a6084c055800f01aa09fc094815902c6) (ReplayFast.packedGroup 6 0xcc4b6416b8156065c250800502d600cc4c2416b85ca00140b58afe832f065c18e820d12ee134c25e420d800a07820cbc00505ca03fc8e591a7015e25e20b5c455234e02bc57d415d894212dc14740ff81fe0016007821b000a05740b584cf012601b435985c10c1e065c12680710372030401784f9023203cc3ae820d22822b420b5c21b000a01c4117816b0d7208b412389cd1392272c4e286f708ba12d44e082d90039091e10d8071045e05ac35c822d000a12e416e82470582210c0108b010dee2b4a123c005123908b610d800502ba270c5718add15c2128437b822c82d7086c00280b102d6091c35c89ca848f0014058816b045e273412382db108612d44e2416b84361ae425c824705b600140b588431235074e41b843a82d712e412382db045e0014581845d02d602bc0e9916c848f08bc002815d13862b8c250824708aa2b6a123c2e5000a05748d380af15b108be359821a845b1fd4566421b801e001448c41d3893a2bf20cbc00502ba242a0b5caf910862bda002c0050d7205aa0c9c8ad11fa25bc2a588e482d708bc4cd86b1000904f64a380331279001609e83f9000904f600286b3027a25fc359845d01ca17c418a80b8827b1acc0ae89428173127415e84ef00321e5c1498737043502360b588aa800b001404680331301023600284a102ba117433691630c1e1f943be84d9096212d449d822d05ae0b6c35788f90b8225ca002c99f049a084c0ae84d308ba092c4c681d3000a04f405c82d5046e1b82002c247000a064c4c1890506460b6c18c4005842603ac269815d049a091c125898d03a6219416a808d0009064e1268e7f0b2e266a05cc213050603ac2d582fb025e19fc01f80c102c618ec31a84f90022064c2158337032e260a046c2fb025e07a44468687011a032c05c86e10b061fdc2de85d1227a009a002c8ed12ee241449984b505b60014513424b80e2266a123c15d128d074e0ae8e32833306644cd415d8d6e003c0ae81d2845f00cc4bf41d38d8224620dbc1b71319057635e814702ba1b040cc41b7931615ac4564199916215ac4cc415d8d82266a094c0870785044e02e8112821f002421340a58146167c169900c80e3043c35c815d014a01c422684b30252128426c87971ff2043c359800f03322114145868d0d8220ba0ccc6b314a608bc4e5415d814a01c422684b30252128426c87951fea003c8fa889e8253043c35980a5001e2472087c0a500e2003c44f891f085e12744894071814a1134259824d012608dc060800f00e21acc2678147037213e4036881701e6183c08784a109b21e5439d824f1211043e571914115a901c6052800f028e242c22684b3014a09340498237001e04a4362891d094213643ca87e9123e2364087807102b305e40fc88bc8253051c09480a5001e242a094c0a5001e246c12680a5012608dc007891f11b20c6c16f91fc814b04a43608e33028e04a435c80a50942113425984d90f3e1be420b8129128a06dc904893105b606e44814129814a128422684b309b21e547fa84170252056436988b30ae626820acc1d3089a12cc26c879f0df210bc87d88a28253051c05284a1089a12cc26c879f0df21e543f4824d025208dc0ac894911de06dc18f82471269056605284a1089a12cc26c879f0df2188c87d893c825305644a481292411056687d868911e904fe4a286ff1341029605286b3027e1ae44cf413f814a1acc0b58982814b029409f81990d9a268c0a388b505d246bc422413f814a113415e86c5134646bc37f40a582ba02940ac813f03a725243d788b682b305644d0898502d712cc277849d03a50566126823702b20b0c259816b128a24f441d84ef03a717c43d1914e82d7113425982df0e2a115c00c40a5814a0576366899f134639e40a388b4814b02944a3899f0e2a268a052c4d3014a053209fc13f1cf21ebc4a2413f91461c5445940a5896602944a489a1057a04a451380ff893a2612052c2130816093414b816b027e056405280ff124104fe173815d03a625143e5813e83a7127438a893c82bb113425984d902ba1e7c14a894482b3056446e416b82d623d2052c2f3095a164c05180a50af6347c1e182ad0356123c11080eb03a5089e0bc8226846f030401780a30ae2089c0bc85bf095d07d60fa8b42845f27144e68833138d08b690487a122c5089e2cb85710402028c74040ef8c3a03ba112c037207d085664784d080c7110c031421188b60a6a100c44f13ed05ee8cd845e821b0b740bd409f813e0432055c213015507fe12e825683e7129439241cf8262208206cc13101b107163058082836306c472381c11c7106c67a384f71ef9065e7c38fa507fe3aea0c9c21103e506261bd81971e75060616e82bf060a48540b6874682f70ba41728aae82ef07c40c281ca82db3fd43f487ba82d705ac058413f827e25e2002c47108e600120b5c8fd0e2a240a0acc8eb0e2a23ba0a9ca6f14f2092c53a4143840642e207fc71501fe24c209fc71512e904de7708f6f081e3d92095cefd1fb2103c7e5412985b60b7c483410f923e215c48440ff90ae27bc43940f1873e3402077c7ed10ad038e2b7800b09d5035607f8b0c817f0a8478e40bb817e24a2039c85d127900fe2678142802712844cf400f849a134c10980ab001e004c0a682cf03520bb401f80a30546219a01ac2df0039))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c7cb83731f450b2e1bb83711f310b1607f84c102b10b0e020822c83eb27540fa8aac8567159c1e1429f85360d9c70f429b852e0a641be83651c310a661c0837f07a90a5e1ec91ad07060db47e24295815e23d2149c9a9141e288c18e8a24851f1c7c7ca428d85ea0c22117c40d081e3c1202ac22f06de154402a423b8476156c14342778a5e1cca117c36f045e0dd41ae8e18845f384c1b48fb6843b0acc28f41a784d244e207bc943133203dc4c44189933626744cc897f08b209da07bc64f01ee062402081a70f5a08ba0c4c0f7133222c416e91f51fea1c843a387ef213e267435a8559133503de0a480b881cb0b7c69e402988b203942f882dd057a131487d8faf06ae1d243a583190f9a184c07b87370dea00a410e84450a4e0622145c149003109de30b82e30bda37bc68584130fa5059e13b889b0292059a13bc8e904ee238a13cd1a319dd09de13b88dd05ba059c13c88eb20121b2c47642798da2059a13bc14b02cd0406821810084e703ec13c42678562000c11d425d8082051c370806d899a09740368cdc84bb051c35c860f008208b408e815d05820606685813482d705ac0b487030301095e14f8dd08273130c09c4251863a03fa002c00521f101060028040849b0014598424b800a3972123c00509d908c600283e2845f00145f2422d800a2652113c00507d1086e002892c841b001458a4201800a2c3a0ecc0051691074e0028986839700144ec41b7800a22ba0d3c00513f906960028b5c8333001459b4197800a2b7a0c0c00514e505ae0028a9e82d3001453b4167800a239a0aec005128105660028996827f00144b1413d800a245a09ac00512f9047600289928233001446640ff800a25c207ac00511fd02e600289908163001455040ab800a2e1a050c0051709024e0028ae4811b131416e80f91b2641ec146900a80e318fc0e940638c76355a025c091017900d606b81cb03e100ce3408683004d00761ed81bf038238c200cc00512a5004e804894e802300145368a9f17e22a6a007c00f17ce3ea2007c5e50f362f9c7d540078596018c003829906ea3efa003c38123b90016007824d012601940098005123e006423e801d00e22454003889f0182051c11b816310fa242c08c8011014224240689219017a059a003c0130066242c00e8005123e200c00c847d123a01c4049824d122200d446c80070da6246a003c2c705d204b425b867708ba148443487bd0e1a45ac8d380070f2a16c42d7861101ea0f442ba87890e821dd201ac0a30e5100ce0098093003a09344888019123a11f4002891f0582364c484822711b205640c0401d8026246200cc013000a247c1268093014a236448c80710d8a1b3448a891b12160b7c15f891121b6284c0d2874702da242443e889e80270064009887908aa0f5c00e84a1006612dc01a86d3127900d616282df0dcd007622a89828033004c1eb86c510f1004e00c80130096023400e8147046202c200ec04b0026006404684b7012600d417182970156007417b80c11cde03cc05c85a90fad02e602580190026023425b813c803b22d400e88a28157263400e893e806b12dc49980351241023604686cd15090236049808d01560a5c05c80ff05ee030473780f30b5220ea07fc093049a029444d88a30586069445986c5116102e649f82bd034a262c36289888157023424e8928811b093404980a5096e001426c879f0df243ec49088dd0a460b0c502813e8033004c00288b708da006400289a3058a128402580ab12690066009804b000a24d445b81d908da024c12680a5000a23bc16182d901fe0062009c04b011a04748d7801301721b4c5224013826a0b841e28012826b24cc0ae8930817312e443280b909b212843eb8d9312650476046804b1d521b34364892f078a266205cc7950f3e3fd437c853721f62482046c04b011a001449a885f13450236049824d014a12e4002893511de03e416185190171012e04681690096051c08e88b4816322cc0ae88b48097024c0b4808d016212dc0cb808d026a02c40b4816b036e024c0bc824d01d646bc0258201033105ae04984b702d6065e13b90830f2a46bc26c416b885e39e40094169811a02c425b91af027b04f426c408d82d61b34542816b01261b2412686cd059a023407584ad014a02c40bc9125131205a4025c68705d2093404984d30e1a45ac30780f30306142c025846b1a7105ae04680b1096e024c719887d127e0b7c4bd8585127d0236058816b0d92065c0a3808d1165065e2178e7908ad05ae03880b107c21e7c37c90fb128502c60198005016202e64a486cd133902c60028491000a02dc4c285f103b202e2019c005130a00cc4d140ab85b2076400c4093834e02c4055809302d612dc0cb90fb0e9a1df427788fa832f02c447a416b8162065a09ec79f0df243ec09e40b18156051c05880ab012612dc10684ef127a05ac4b6420d8f2a1e7c3f486f91a8243ec49d41a7828e02aa05bc0e5130902c6055814701fe00140558093130a252416d81d9118d02ae058889d016202ac05b889f023b00cc45540b7816e02c405581a705ce12dc44f88ab118e228c08e88b082d716cc40c40b78162001445b40b182d602dc058803311f502de106816b016e0ba405884b9120a23ec46388f50d9a2402106c16b032f0014483416b82d6065c055831d1222) (ReplayFast.packedGroup 6 0xfc23381790182099408181090d72193c232814700820bdc097915107160094068800500b6142c02182d5014e06bc3378ca9057100fe0a381490172010402e81b90db601740818109029202e40dc803f1da6004c0a380410182193c0bc80a101a243dc28580250bba018a050c149017201740bc864f037200fc0098147008201bc9098025046a00140ae815905be08443e6405d807e052405c8ed301e6051c02080c105ee199c83e80c500ba020406486b9015609fc05040c9828e052402086db028e0524037804102f6049c38b874b019e02e406082190b8205ac07f8651021d031601f8ed3011708040094063800a07ea01fc149017200fc32786b9011602fc0678062817f199c83e81470292010406082f703ba13747a6802503520014140816f1d623a9c75e82451c4d022e0c28cbd007e097c1368671030a0884032808a807f052405c803f0372052402081ba807f051c0a48041017203043db866720fa085400686db1d7600fc3dc80bf0009030e0ac821b01de074a055c13d02b2086c0a181d2814305f436d8165006a17e40ce8240804b028401282bb05421c2c2d682c502b9028610287b6804b047406082f7025e3e0c0508f4d056a0092050c275042e4392012c12f05ee0ae40d781411f0602e41ac80c10cce3f9c05080c105ee3d3415087b71da61c9c00980d1004a156c1004025804a0152050c0a1014e03446df80df01e1028605080d1068a19ac12140a1819e209c3358ca7072901561c880550025025616d81f2811b03247634005800a04f2045c1611915018e8a48392806f3a8c7528ea1048e397a017c6c7008100667348ee71dda091c774401392aa004c4ac86cb0031004e00c8013029624da009c9550032004c3688956802700bc4ad82df002500be00c86bb12ae052445282dd0025003601b808d072a024c04580330a5617ac2978335056a0a9433e82b1005e097c034818d0336063c031800d020a0524385814701d216b4161824302d20b140cb400d806e02341ca8093011600cc19883350a56097c0348111003617ac053800c8117097c01b808d07260314017842d08660e540348093031a066c0c7806301e6022c04a8a712076044400d814b01420a0c05580d101ce07ac0f2822305a2030c275894c8187174c0c440aba212029c08d8c488143052c00d819b04fe02840689109014e046c14e86d1015640d441290112169028636381eb0196079436882b905aa0754275852b0b4242d42b18824812b0524045c25f006e02341c980c5005e10b4219839500d2024c0c7808b066644240508105012a030c0bf40a184be0314034818d031e40ec05084dc818b04bc53884ba81570e7c2b382a8811700dc04683930126097c034818f01160344060889301430794050408b808200bc01b808d072610b4219809304be01a40c784e9015602540458d008157097c034903b0222006c05381a90143053418691c70571023601b829f21ba097c0348063005e03cc145808d0c1e22944ad84f51245024e01b8063005e097c034903d0a9e1534100828b011b03cc08880df086e12c426381cb01560834126907b0e3a1cf412782490142080c049827d011a066201bc02f04be01a40cf834b083a00dc298848b091a131c2668dd5207640e40ed814d008213fc0cf82ed059209f406282b91d5e401c8ce41db86220a0201bc25f00d2067c2b481db005e457c88b841d069611fc06f8111041600dc0a382808417097c03480df022200bc0cf841d09fe0d2c0ed886106a60254032833e806f020401b803d013e05241df804102e2174c05c4063805e097c03484cb0416018c376825c8417132c0348cdd0416037c088425d805e0a6c265825f00d2018c0c6827f04ba09ea14fd0dd040109760a4825c84f70a6c12f8069005e132c031818d04fe0be413d867f14e2044400d813101be0aac07381e520c2088c21a82d1029a08041c986bf053d0aae33f82f9018a04c400d814d0996018c0c6827f0cfe1afc35a80d1014e44240038395053f2c5c5bc8b3917120aac5c5427b8996097c177827b1936018c20e429b8622097c14182978d721aec05c402fa29200bc1c9829704be0a2c08a429985f24462017c25f00d2067c6df8daf069604542b487270262037c0178149071a010405c870b0ba60ad40b8814109d50a5e12f835b0402067c393427180ce20fa133c4c50a3105a616082c702d108d609e82bd02b9080614b829b05320a7c70b41d989560102022c3110402052c02081470d82011411681b702b2420c3ee8bf1026901160a580450279007600e8e4083030f3407f404f9eba3d5c1238e82808b1ddc1648271029607640c084f102f201140f3804f047204648ad8234808b06040c2804509e106063bb826d0302059a006c00d02cd013e0bc8183040a08f441e804e83b30b2410281d90cbe09c40a5804105ad076616482710f66099c2788183030a138c3b981e7008b0814138818305921ddc02282670f6608fc27181790ee60eac35681e501a101160a58183028e0bc424f90c5106e011401c8179046a04620c0c14b09e2183c0ec82c704021b4c0c0811c85af081478e4201829602e20ecc14b058506967ad86e51d6106260c4892e832f065c0d281d9078e0802050c0a10156185c1064023857e008c18142cd8b3211d2165c2cb1f0a3e1c1be8f888597)) (q (ReplayFast.packedGroup 6 0x174c0a940bf80d202ac04480cf031200f488e90d709fe1004142833c8157437401240a7819e001a052cec3023e3bc2050c1bd02cd01a686e8068811f05bc4c5407380e6251a045c0f5060501e607e80f9115901a6034808e8027004c05f80130116384403c8e168117004c05380c31f6901d643d819880d301d403480a480eb022c05080751f6d022e7dd808b1f89029604780ab018a3eca047c08f1f723ed40528fbe811f03047e1808f1fa9030603c80c11f99010609a804081ff03fc02041998afa01020cbc6b50081063e85a8040831b40a40204189898e01020c0c461008105fe365804082f71afc0204171899201020b7c6d1008105ae36a804082d31b0c020416589ca01020b1c4e100810586254804082bb0a640204151819e01042a484a902a20acc0134159808220dc09a4157808212a419780270ace024c1e140d387961504069414d8bd2010206ac0d516a105260a4804080a307c480880508297168c2948670828f139c02041458082139c01241438582099a0a0d009115504fe3aa8c850049034e06980c8827b14ac0ba413587e615f2097c131003d040e67f8102817f02fc05080751c1904ae13a9082816346cc0ba406d8e120cf2033c06d00cd024e1dc84848027004c7dc8e0f01623eca009c12b0026024c7e1412b9c2a022c70d41178296045a08ec93b052a228a04ac8b3012a227208cc8bb063a13cc52f40ff898e187c298857c81eb0afc0b340b9838a059a020c11901fe001407a80b902b216cc08b815d008208b416084c0817302e435c811d022e057400280f505b601041169009026904660a68117828e04ac08c81b7022e02e2095c6d30171046608c80b8822f047410d83c5022d04660a381b7008a03d412881178d820562088c3cb079a3a4a087c0df1ba9004600883c080d704ac0358411081a3bc2085c51701c9034e84e80d282131bf40848f8f082a3e9a084c40f051d041610282cf054606a404f8e8105e207340e8410390fe0b32078c2c702cd03be4b68975201225da074ce4f1ca6103c716401d838a06c4050801c81cf0ca438840e586b6154a069c35b0461032e1ad822681930d6c1a440c786b60d1a009c379002503161bb801281870dd400940c186e6004a05fc37f002502c61b6801281570dac00940a786d2004a052c367002502861b2801281270d8c009408f86c2004a045c35f002501e61ae801280d30df4009405d80d20172038c4cb00e101d61b8801280db111c207840d1dc901a61178eff082a3f8a033cedf088e10447b6405d9dea3f342088fd080b721fc31c85db22de0e7441b40558802347c1e1843b07362202023c1f7158900fe02d89aa80730104273803900821ad40a486cb014a00ee48081e1116100e602084e100aa033406781d905a619f4033803900f201d403f8035002600fc10e81d103420b2a01cc0670082138402a80cf029600bc0ec82d30cfa00e401d805d050e011c39981d710ea06ac0d681cf017a01a2023c02f0082052c02a80390076017414384e103b20b4c33e85890b361a440e78175008e426c11f8209067245c4034c2cb0025011e06781d1008e01dc029403b80aa033c020814b005e0b4c03d803b007a075412b8853008d017602a80390d0e010427080cd019e017402f805280bb0a8c16981d703a221ac348909b0e6a07fc2d3825b087610f403080348073010427080cf05460764169867d007203a48f1801b011d015602a805d000d019e02086cb0296018e01780f6802f006c00b80c680ab015402ec4e7008101560ec82d300aa028c129405585a601540e8857b0dd1015602080d1029206a40d580c700ce0092003c007072a004a023c01309ce0b2a021c2a70352011a01fc7d904ee0cea01ac48f07e6220c00f402380462f6c2f98b04804717b42f78afe803b155c00e8e35037e394200ec1bd03823cd200ac889010d004602481d4800b0bdc0608149008202e40a3801103d239bc036810b020a005411b850b02c6034400e8a4d060e4374909803d044a163c36d80b91e9a0a8415680d1000a37745bb823b012600d2002c281000a3ae47138eb71d6a034c73140158182052405c801105ee39bc08581e9058604140368147008200fc00a805b02ba092c0b38023027d00fe2df903502e2174a00ac0c101a203040a480b900220bdc0218a4d0626127c0cf819d007e174400a40438182004417b8e6f021607a40c6401d89ba034403d8290802b00740b3401182920104060801509f2051c00886da807f155481a40258726022a008c0110292030400a84f90436074c07e80c2802300548a480110c1e1994331814902f20bdc0608145096213e40a38041025e00fc01281c301d50096012804f1eb100fe0a4817905ee03040a284b109f2051c020812f034a009481a81c30b5a08d40ae902302b1009608c815d03f2468c07280b080230bdc0608149017200540bc8145096213e40a38041064e08d40ae8159000a0b7c08c9023060616b43a490350ba61cb439b8ff9027a15bc0ab8010802b05040a480b9025e00fc23384650c9e1ae401287b7017e033c00a846508ce01040349149022e015406f811b0ba619bc89085bb0b7e15a40d191e1000603c2012d1490086052405c803f08ce05e423286b90c9e051c02080c100aa01ec83e802504be001475b8e6303023ae2021c1490172) (ReplayFast.packedGroup 6 0x17c0799111007a20dc083814d222e0fac1f8803501ce026c00c85190e361c8c4a38949052607d47fc847b1f820c740028ab4807b051c0b78013005a00c406780cd0292007c037803d0892013a02fc06100fe05bc08b828700d2019402f406f80c201fc0b7811705123dbc6d28e991ca602bc1e98fd71faa0914540808280d30184067816500f605ec0a38041033210f405e848f07e2190402580e7025206cc1c685cf01610196030816f00fe051c08b828704c201aa02fc16f02fe045c0bd81490055011e7ee81951eed00c60308133026202f4607402d828e01bc0124013828e00b470a8fc3002604840918ef122a23b0a016c1471f1a3f14030838d1f8601fc7b2802d032a011a016cfc500623f2428b8fc300be3f2c32a853b00c20e3403f8f651b561eac82480cf1c9e00b4023c083001a19cc05240319f8a3f0c02f8fcb0caa14ec030838d00fe3d9401890790106065428d8dab0f564124330804680633e341098fc51f86017c7e586550a763d94030906b0466020c76181950a3600c46d5904f02b5017e8af8f8c808f033c727401b8e12017c00d806500c20ccc0b08855028e03448ac80ad0786100409f80bd092a0e6c023864904b2075411580d88037018402f833320aa15bc1dd800b028e03440c5813f2142058c007825504b2142428381cd000a006c033867d00721a640da406780ce05bc4674067822e052414986d901de15c400f80690231017e02f811b027a0342032c0cf0289017e2e9814920aa051c09f800f00750176077805d1f1a04047ce405d822204d47c940478ce641e4545821f0dd2038404e40459312250c467816703f20bfa00fc17f022e228c45a80451156007c16f9008808b05ec45b401f82de22ca00ec0a302d5001600280450289003e0b891aa800b0524002806f001e00740b7817b02fe011c08b801f1156043407d870f0e3a1c5c093804f88a2260200fc0ef015626fc00f87cf0b5a064c07e82c109822682023c00f003a00f60b7817f022e05ec015c97b004f03c4055401b8766006c04883f7056a13aa00fc09b032203c467789a5012a22d200ec00f00c201140a3838d0662001403b807d004e007c08a8113009a037c00e85cb052e022200ec161003a290c33f817109320e6c146401f808a0014007814700c2009c4c48067026e183c1d080cb0ede42140158449003e22ac5d88ac5052e3b3c5eb402b9ef63d9c06685b51d11009e0668005001e01840a380451312009c08b804708920d2c7488fa31f1e091c7cb402780ee01f41c6833110c206446db818700ba06540158109151619ec12c82550146027407081cd0801007e228844917a500767ba8f811ed6091c7454019821a04e2007c147003a045c0678045071a0cc44308189000a033403b8009001e05bc017833d091e0fcc20081250095003e0228191071a218419880cf0312033403b80091516001400c848f07e6478c200804b054e1594013854d087a0d2c3e182b70afe1abc304800f009e07d40fb89028033062419e4009831200e40b580350a0e07f40a683e50db215143e7400580e200141c58158800b001403881910012045c00e833102de035c14380cd02ed0016038819100120194002803d008a017c040801f07160cc40b780d702fe174c30180870a9a061400780bf022a0424047400980ca00140388191008a03340ac838b066202f40a581770012006405fc3f301fd006608a80bf003100260668191008a01c408b815902960cc40bb838b000a457c006843d02ba0a1c0178079087a25cc4c4806b01aa00220bbc2f102ed056601e81911ce105460c483f302b245e40a68625201d052e038833102a103c64c587f320122632061c0ab11562d1c5a68e7916a102ae49f8949128a0d54451409b81e2468c4a3407180c201140a3838c80c3051c00e4045a1ba0114198854f004e0e6c0c88061070a0584198833322921c24032819a808b153c0224047808e24f2022d0dd01360f0406182cd0b16052c0c6839d091e06448a4861f0e1206040038045015601ec0384045911a011436c414b831a0e6c1e08191028e322c30f87390c66052a061c09b21ba030c198854f02c2009c1cd81288187026c72b83c08137437406190dd019e058400384e906620ed404d91490337062481e834f00661c1a0b5c161004e162c89940d5889222ac25f80d50a320b044cd406180c20c3a03ec13100f9000601983310001004e1c7801281df05bc4ba80ef02d624ea077c17f02f605bc0cd8bc705be03ba0cdc17b033605244f882dd20122eda0cdc2df143d064e4c688b5083e268a025c0cf019a012a0bec0cf00f6054e07380bc82833adc75c8ebd048e398a09ac3cf1d1904061e583d31d1d03f63d68140818b13ac19f40c383024522060c9471272242c8a3894480f301e407e80fb114102fe1398b2b01f227e2055c1610a8e0402034c9b901ea33bc0c940518a4a3f7200ec0690d2a02ac034803d019e435c05580512032075400e407980f224aa00ec01d02cd022608b80f680a301a4055803d00a2478c03480ab007a017c04080bf02f20014028903902fa0a140cc405180d202ac01e805f010202fc0bc817d033e30d43288189011205840328117019a033c00f800107e62094275839b050a075400e814d0c1e1e74120911d0a0603040f381ed0d5642c40b780508183))) (q (q (ReplayFast.packedGroup 6 0x3416e800f032e0064804899a8037003c0cb800d133500660078297001a2662007c00d0292267401d800f125e03e46c9814301ea00e44cd401382be00e407a4003801a262400980110032130c0968061074205248fa83ed089203ec38d871d0f0210641a083430006034c1e683c90e8637146708c8703de013200cc00d002f05244584013801a25ca008c117001a250a007c061001e0cc41998013019e40f40198010802705848ac83c3106e0154320916e802306241da81830125003e05383c0801b05fc008800f1cfe045c04d816f02f6052400f800d0185004600780610782033c0c08006801f05840a480610662174c2d6816302fe007c00780110682151c1c3803300260d3c077807d02ae130c1f8849922120e5c06880a90275004e0a4801f02de05ec08b827101a2028c061827901e225ea008c17f0292007c2e985ad0026003c0b7817b022e0524008802a8027051c012806102c2033c8ac80bd00ee30d40b1807f0ba60cc4199817b02a2016c05f4011822e03ec62a8bff1fea25240af8f26801f05ec08b82e905ba2522006ccef0055000e001814700260184012807f00ee0334067800d1faa3a64729853d00ae02140648761204a02d40ee87c3147100360308147004a033c066838d0006004c007800d1f32004c0a3800300c20e3401280cd019e003c0068f59002600440a3800300c20e3401280cd019e003c006807700fe14f40308e8f00ae02140648761204a02d40ee81df0f863e72008c013028e000c030838d004a0334067800f1c920036008800d1c590046008800d1df10046030807700fe00440068e6a802314f40308057010a03243b09025016a07743e1801a801f051c01280cf019a018403f838d022e000c0098059081e047c06387650f62003c041801120d619cc7648ec50cae145c29e80e48023004c0a38003022e009406680cf001e020c0308059081e031c3b287b1023e01fc0a08f99047214f4860810b1f3d003e0308059081e031c3af9049001e3d647cc86611c91003e08f806100b2103c063875f2092004403f8ecd001d00467598ec50cc238a2007c06100b2103c063800f22be011c0088e45032a3952008c06100b2103c06387630f161d8481280171d363f7c04285430021005e0308059081e031c3b1878b0ec240943af90490a7a19847438f79010a004605986f0801f1d943d8875f2092003c0088f710f4a3dda008c66100a1003e72a87a51cb100260be80608007051c004800300c2009403b807f10c2007400c80cf002e1c4c0078a55033201042478152801f051c0078f5900c20e34012807f1516020c05080e88013051c030838d004a01fc0018a8b0106007400780130eba033c0048f971f423d64724840d037a2832004c061028e009403f875d00ee0e34001800f22a2033c0668a8b003a004c88b814d07e602f402587110afe1f0c1d3808c8007051c007800300120184012807f003a03ac1d38eb880130184012807700fe2184167803f040e360c11e88770146010c0e8400380c2051c012807f071a0074016803104c6000c21e806b1195000e0a38061071a21842998149004a01fc016803100ee071c284800f20f200e400e8019146e45448d88023022e0a5c87480a3000600442008d1f052601b452a89b10f5a296a001c0a3028e01841c688610a66052451b802500fe00b40188077038e142483c82cf000607240e681a704d207ac0048114804700e48d0401d805a003c0a3803100c2064400e838d004a0adc83c8077000603b428480050dd1007608b800f003200b4009801d0d3a381401180cd0201008e0c880611c0a3e7403d901102e60ada00ec00f0032051c00e8b61052e2d7c7cb8459169500760078019028e3d647cb81f9154a0a5c55184591539003e00c814700c2009403f8023001e052408b800d00d610f45aa80f5008a27e200bc06b087a2952007c017028e00942ae8147004a033c0078019003a19ac08b826a803b005c01a814700c20e34430852b031e00e40078023003200b4018801d02c61264071886c806b0a94445401d84ae01841c6852b0072009403b807f10c2123c08b80cd110600d405e820f01b605d4893801d000a0a040c28066802f003c0118061028e009403b807f10c20e3400c802d0062000c83c867320d614cc545821f031e00e40a480cf002e07340e4830b0db209d401e8487091e043c0258787019a01ac1078079006e1ba477b8efb07fa0014524403d805a00c40b180c4802f41e454582290092075c2e58053002e006a007c02300c2051c012807f005a00c433f829702d20a24143800f1502051c012802d0062018403f829702d20a241438023001e19fc01e82cf22ad00f60a38025003201841c6807f052e05a41438023001e033c0cb90170171008e0a3915f004900660a38025028e05bc0bd8149003e0064011803d01e6013c2d68bff08d22682027c0cd00b900f600f817f022e05bc0bd8ee901f600aa011c019019a051c0b7802300d201d402e402381e600640a38149003e0334030817f00f601fc0b7817b002641f401e810701be03740a681011d723cfc4438bff1f3e46c405b8023160d00f6030807f028e00f43ae814c807b018405e807b019a01fc03b80cf091e039c3e1805c8033051c0a4801f098604b4066806100fe01dc067817f00f6045c0b7817b050e) (ReplayFast.packedGroup 4 0x62414b87a91339000e0a488b10292007a000c0050006045c00085931285000608b80050292228c001856f00c2251c003800b128a00340bd85971292026c73c868b127e1f740c4818100023fd45328847091e0fcc004811c801b001408b89428017001408b800a800f001408b8007001705bc4a14007800a045c03940058016000c003859302de05ec2b78005001a00442f68015001d0046008898c802b1fec2f687dd012e262a002c061000e05bc0018593001617942cb80f50292000400f807f01de130c010801502aa001405d401591a624cc002c87f0009002e0038149003e000c2b78061000e05ec0b785930b2e059c07a81170292002c4cf898313460d5422c802723260604000874700fe46d4214816d01dd002e3da908c800f052445882dd0006045c4bf800701ee2664804899b0072065c07a8167133a25cc6c981e3125e24040c28102800f052445880030ade0a5c4ce84c5005e266c16082af0ff600ec01089190fba04ac497400180c206040c480030ade002c0308007207a000400a40118292267c45a83551345003e0a488b28007051c001400d822e0524455893d001e25ea001c00d000625fa007c7ad1305000e00184a5001a266c007800d022e018a007c00d022e250c00184a5001a006c00b4003801a052445880030022)) (q (ReplayFast.packedGroup 3 0x5bc0bd80030002259c4d08981094600244c58189030205fc4cf80ef00170e6413787928013000c33b8007000a1c14077400780c200140b7817b0006000408b8939129225141e28e79124224fc0c4818102fe251c49d84a7063a0e6447a826f0fba448c0608167029e060c31340058006045c4a182dd000a26640038197133640244bf400780c2045c00280f7030206244a180011332000c16e8965133a25cc1cc897f09464024137899b00721d1c0454005822e250c001802f13360b040028cef131100160008117128600bc4cd800312ca04b414b8005133a0fac2628559064225ca002c117128600bc4cd81470006) (q (ReplayFast.packedGroup 2 0x5fc4c180ef094e002a006c00700060b74002817b201200340bf89a2801b001c00182dd2012003c1e280290019003e002800102fe25a2006c4a3000a000c077831d073205fc0038061000a05bc0bd8003002224cc48e89050312060413781790e8e464c07a809f020a02640a78183025d00260038061000a) (ReplayFast.packedGroup 1 0x3800502f6000c004800119de39e40094001800e00040048061000a05ec001800d12f626144af81890302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31842 : (runProg 6 (evenMask 217) (s31842,get4 s31842 0) p31842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h56 h64 h72 h76 h78 h80 h83 h88 h103 h104 h106 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s31842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4136 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1254,(R Z5309 u56 56),Z1254,Z1254⟩,⟨Z2157,(R Z5988 u28 28),Z2157,Z2157⟩,⟨Z2990,(R (R Z6818 u28 28) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z191 u76 76),(R Z4596 u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1460 u76 76),Z5467,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2315 109),(R Z6138 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7093,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z538,(R (R (R Z5111 u14 14) u56 56) u78 78),Z538,Z538⟩,⟨(R (R Z1628 u28 28) u64 64),Z5640,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6372 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,Z7379,Z3353,Z3353⟩⟩,⟨⟨(R u83 Z971 83),(R (R (R Z5175 u14 14) u78 78) u106 106),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1837,Z5776,Z1837,Z1837⟩,⟨Z2762,Z6560,Z2762,Z2762⟩,⟨Z3719,(R (R Z7674 u88 88) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4172 u14 14) u78 78),Z35,Z35⟩,⟨Z1336,Z5362,Z1336,Z1336⟩,⟨Z2220,Z6014,Z2220,Z2220⟩,⟨Z3023,Z6867,Z3023,Z3023⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5061 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1486 93),Z5502,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6178,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3229,Z7179,Z3229,Z3229⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5127 u14 14) u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5676 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6456 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R Z7517 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z1029,(R (R Z5191 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1924,(R Z5803 u56 56),Z1924,Z1924⟩,⟨Z2781,Z6596,Z2781,Z2781⟩,⟨Z3765,(R (R Z7710 u28 28) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4276,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,Z5389,Z1357,Z1357⟩,⟨Z2241,(R Z6058 u28 28),Z2241,Z2241⟩,⟨Z3045,(R (R Z6971 u28 28) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z5077 u14 14) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1504 29),(R (R Z5562 u56 56) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2396 45),Z6218,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3299 128),(R Z7249 u104 104),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5143 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1765,(R (R Z5728 u56 56) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z6494 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3591,(R Z7543 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z1111,Z5235,Z1111,Z1111⟩,⟨(R Z1973 u104 104),(R (R Z5833 u56 56) u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2822,Z6636,Z2822,Z2822⟩,⟨Z3824,Z7761,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4420,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u83 Z1395 83),Z5418,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2273,Z6090,Z2273,Z2273⟩,⟨Z3082,Z7039,Z3082,Z3082⟩⟩,⟨⟨Z455,(R (R (R Z5094 u14 14) u78 78) u103 103),Z455,Z455⟩,⟨(R u29 Z1565 29),Z5605,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6267,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3316 128),(R (R Z7335 u88 88) u104 104),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z922,(R (R Z5159 u14 14) u78 78),Z922,Z922⟩,⟨Z1821,(R Z5749 u56 56),Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z6528 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3645,(R (R Z7641 u28 28) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z1164,Z5279,Z1164,Z1164⟩,⟨Z2041,Z5862,Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z6680,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3875,(R Z7810 u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4144 u14 14) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1287 93),(R Z5319 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,Z5993,Z2162,Z2162⟩,⟨(R Z2996 u106 106),(R (R Z6833 u28 28) u116 116),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4624 u103 103) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1465 u76 76),Z5472,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2319 109),Z6144,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3179 u64 64),(R Z7111 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z555,(R (R Z5115 u14 14) u78 78),Z555,Z555⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5654,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6380 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,(R (R Z7501 u28 28) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R (R (R Z5179 u14 14) u56 56) u78 78),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1853,(R Z5783 u56 56),Z1853,Z1853⟩,⟨Z2769,(R Z6572 u104 104),Z2769,Z2769⟩,⟨Z3735,(R (R Z7691 u28 28) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4180 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1344,(R Z5374 u103 103),Z1344,Z1344⟩,⟨Z2224,Z6022,Z2224,Z2224⟩,⟨Z3030,(R Z6909 u104 104),Z3030,Z3030⟩⟩,⟨⟨Z300,(R (R (R Z5065 u14 14) u78 78) u103 103),Z300,Z300⟩,⟨(R u93 Z1491 93),Z5523,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R Z6192 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z7205,Z3237,Z3237⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z5131 u14 14) u78 78) u106 106),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1730,Z5693,Z1730,Z1730⟩,⟨(R u113 Z2553 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,Z7524,Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1070 93),Z5197,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z5813 u56 56),Z1940,Z1940⟩,⟨Z2785,(R (R Z6608 u104 104) u116 116),Z2785,Z2785⟩,⟨Z3793,(R (R Z7720 u28 28) u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4297 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1381 u19 19) u28 28),(R Z5397 u106 106),(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u12 Z2246 12),Z6066,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3049,(R (R Z6984 u28 28) u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z5081 u14 14) u78 78) u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1527 93),(R Z5581 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z6226,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3303 128),(R Z7269 u104 104),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5147 u14 14) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1788,(R Z5733 u106 106),Z1788,Z1788⟩,⟨(R u113 (R u83 Z2614 83) 113),(R (R Z6502 u28 28) u104 104),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3615,Z7548,Z3615,Z3615⟩⟩,⟨⟨Z1128,Z5241,Z1128,Z1128⟩,⟨Z1978,(R Z5838 u106 106),Z1978,Z1978⟩,⟨(R Z2836 u103 103),Z6644,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3848,(R Z7773 u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4520,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1403 83),Z5433,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R Z2293 u76 76),Z6102,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u128 Z3090 128),(R Z7057 u28 28),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z5098 u14 14) u56 56) u78 78),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1569 29),Z5614,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6278,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,(R (R Z7345 u28 28) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z927,(R (R Z5163 u14 14) u78 78),Z927,Z927⟩,⟨Z1825,(R Z5754 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R Z6538 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3675,(R Z7655 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1190,Z5284,Z1190,Z1190⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5922 u104 104),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2952,Z6692,Z2952,Z2952⟩,⟨Z3880,Z7844,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4156 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1304 u81 81),Z5330,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2199,(R Z6000 u104 104),Z2199,Z2199⟩,⟨Z3000,Z6841,Z3000,Z3000⟩⟩,⟨⟨Z244,(R Z4647 u103 103),Z244,Z244⟩,⟨(R u29 Z1472 29),Z5478,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2323 109),Z6152,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3195 128),(R Z7121 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5664 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6388,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3385,(R Z7505 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z989,(R (R (R Z5183 u14 14) u56 56) u78 78),Z989,Z989⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5789 u103 103) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2773,(R Z6580 u116 116),Z2773,Z2773⟩,⟨Z3741,(R (R Z7699 u28 28) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4188 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1348,Z5380,Z1348,Z1348⟩,⟨Z2232,Z6034,Z2232,Z2232⟩,⟨Z3034,(R Z6948 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z5069 u14 14) u56 56) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1495 93),(R Z5544 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6200,Z2382,Z2382⟩,⟨(R u128 Z3291 128),(R (R Z7227 u28 28) u88 88),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5135 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1750,Z5701,Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R (R Z6472 u88 88) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3546,Z7532,Z3546,Z3546⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5204 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,(R (R (R Z5819 u56 56) u103 103) u106 106),Z1948,Z1948⟩,⟨Z2804,(R Z6616 u104 104),Z2804,Z2804⟩,⟨Z3799,(R Z7730 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4332,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1385 u19 19) u28 28),(R Z5402 u106 106),(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨(R u12 Z2252 12),Z6074,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3054,Z7004,Z3054,Z3054⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5085 u14 14) u78 78),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1533 93),Z5592,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2433 u103 103),(R Z6248 u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u128 Z3307 128),Z7311,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5151 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1812 u103 103),(R Z5737 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2648,(R (R Z6512 u28 28) u116 116),Z2648,Z2648⟩,⟨Z3620,Z7559,Z3620,Z3620⟩⟩,⟨⟨(R Z1142 u88 88),Z5253,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1993,(R Z5844 u106 106),Z1993,Z1993⟩,⟨(R u128 Z2868 128),(R Z6658 u116 116),(R u128 Z2868 128),(R u128 Z2868 128)⟩,⟨Z3856,(R Z7785 u116 116),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4560 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1440,Z5441,Z1440,Z1440⟩,⟨(R u45 Z2300 45),Z6116,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3102 u116 116),Z7085,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5102 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1590 93),(R Z5618 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),(R Z6356 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3328,(R Z7362 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z931 u81 81),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1829,(R (R Z5764 u56 56) u103 103),Z1829,Z1829⟩,⟨Z2742,Z6544,Z2742,Z2742⟩,⟨Z3690,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z1198 u88 88),(R Z5291 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z5958,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2962,Z6704,Z2962,Z2962⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4164 u14 14) u78 78) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1328 u28 28),(R Z5355 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2211,(R Z6006 u116 116),Z2211,Z2211⟩,⟨Z3009,(R Z6850 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u72 Z276 72),(R Z4716 u56 56),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1477 29),(R Z5487 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6160,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3199 128),(R Z7145 u104 104),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z5123 u14 14) u56 56) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5669,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6396,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R Z7513 u28 28),Z3460,Z3460⟩⟩,⟨⟨Z1008,(R (R (R Z5187 u14 14) u56 56) u78 78),Z1008,Z1008⟩,⟨(R u45 Z1873 45),(R Z5795 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2777,Z6588,Z2777,Z2777⟩,⟨Z3760,(R (R (R Z7706 u28 28) u104 104) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,Z5385,Z1353,Z1353⟩,⟨Z2237,Z6046,Z2237,Z2237⟩,⟨Z3041,Z6952,Z3041,Z3041⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z5073 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1499 93),Z5556,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R Z6210 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3295 128),(R (R Z7240 u28 28) u104 104),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5139 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1760 u106 106),(R Z5713 u56 56),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6482 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,Z7537,Z3566,Z3566⟩⟩,⟨⟨Z1096,Z5211,Z1096,Z1096⟩,⟨Z1968,(R (R Z5824 u56 56) u103 103),Z1968,Z1968⟩,⟨Z2815,(R Z6624 u104 104),Z2815,Z2815⟩,⟨Z3816,(R Z7741 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4356 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u83 Z1391 83),(R Z5412 u56 56),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u12 Z2258 12),Z6082,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7013 u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5089 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1554 29),(R Z5600 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6258,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3312 128),Z7316,(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z906,(R (R Z5155 u14 14) u78 78),Z906,Z906⟩,⟨(R Z1817 u103 103),Z5741,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2652,(R Z6520 u28 28),Z2652,Z2652⟩,⟨Z3639,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z1146,Z5272,Z1146,Z1146⟩,⟨Z2003,(R Z5850 u106 106),Z2003,Z2003⟩,⟨(R u113 Z2921 113),(R Z6666 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3866,(R Z7801 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4576 u56 56),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1448,(R Z5460 u56 56),Z1448,Z1448⟩,⟨(R u45 Z2305 45),Z6130,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7089 u116 116),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1594 93),(R Z5630 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2501 49),Z6364,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3339,(R (R Z7371 u104 104) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u83 Z967 83),(R (R (R Z5171 u14 14) u78 78) u103 103),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1833,(R (R Z5770 u56 56) u106 106),Z1833,Z1833⟩,⟨Z2754,Z6552,Z2754,Z2754⟩,⟨Z3708,(R (R Z7665 u88 88) u104 104),Z3708,Z3708⟩⟩,⟨⟨Z1212,(R Z5299 u56 56),Z1212,Z1212⟩,⟨Z2150,Z5976,Z2150,Z2150⟩,⟨Z2976,(R Z6756 u104 104),Z2976,Z2976⟩,(R (R Z4124 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4137 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1255 29),Z5313,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,Z5989,Z2158,Z2158⟩,⟨(R Z2993 u106 106),(R Z6830 u28 28),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z194,(R Z4608 u56 56),Z194,Z194⟩,⟨(R Z1462 u76 76),(R Z5469 u56 56),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2316 109),(R Z6140 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7107 u28 28) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z550,(R (R Z5112 u14 14) u78 78),Z550,Z550⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5650,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z6374,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,Z7380,Z3357,Z3357⟩⟩,⟨⟨(R u83 Z979 83),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1838,(R Z5779 u56 56),Z1838,Z1838⟩,⟨Z2763,Z6562,Z2763,Z2763⟩,⟨Z3722,(R Z7680 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4175 u14 14) u56 56) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1337,(R Z5365 u103 103),Z1337,Z1337⟩,⟨Z2221,Z6016,Z2221,Z2221⟩,⟨Z3026,Z6876,Z3026,Z3026⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5062 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1487 93),(R Z5503 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6180,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3232 u64 64),(R Z7180 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5128 u14 14) u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1712,(R (R Z5680 u103 103) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z6458 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,(R Z7518 u28 28),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R (R Z5192 u14 14) u78 78),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1930,Z5804,Z1930,Z1930⟩,⟨Z2782,(R Z6602 u104 104),Z2782,Z2782⟩,⟨Z3767,(R (R Z7712 u28 28) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4280,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,(R Z5391 u103 103),Z1358,Z1358⟩,⟨Z2242,(R Z6060 u28 28),Z2242,Z2242⟩,⟨Z3046,(R Z6973 u88 88),Z3046,Z3046⟩⟩,⟨⟨Z340,(R (R Z5078 u14 14) u78 78),Z340,Z340⟩,⟨(R u29 Z1505 29),(R Z5565 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2397 45),Z6220,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3300 128),(R Z7257 u104 104),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z5144 u14 14) u56 56) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1783,(R Z5729 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2589 49),(R Z6496 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3595,(R Z7544 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z1114,Z5236,Z1114,Z1114⟩,⟨(R Z1974 u104 104),(R (R Z5834 u56 56) u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2828,Z6638,Z2828,Z2828⟩,⟨Z3830,(R Z7769 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4472,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1396,Z5421,Z1396,Z1396⟩,⟨Z2276,Z6092,Z2276,Z2276⟩,⟨(R u128 Z3084 128),(R Z7042 u28 28),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z459,(R (R (R Z5095 u14 14) u78 78) u106 106),Z459,Z459⟩,⟨(R u29 Z1566 29),Z5606,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2474 80),(R Z6270 u116 116),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3317,(R Z7336 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z923,(R (R Z5160 u14 14) u78 78),Z923,Z923⟩,⟨Z1822,Z5750,Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z6533,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3647,(R (R Z7644 u88 88) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z1172,(R Z5281 u56 56),Z1172,Z1172⟩,⟨(R Z2052 u8 8),(R Z5863 u56 56),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2942,Z6682,Z2942,Z2942⟩,⟨Z3876,(R Z7821 u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4147 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1292 93),(R Z5320 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨(R Z2997 u106 106),(R Z6835 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4628 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1468 29),(R Z5473 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z6146 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3180 u64 64),(R Z7114 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z556,(R (R Z5116 u14 14) u78 78),Z556,Z556⟩,⟨(R u128 Z1639 128),(R Z5655 u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2513 113),Z6382,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R Z7502 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R (R Z5180 u14 14) u78 78),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1859,(R Z5784 u56 56),Z1859,Z1859⟩,⟨Z2770,Z6573,Z2770,Z2770⟩,⟨Z3737,(R Z7694 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4183 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1345,(R Z5375 u106 106),Z1345,Z1345⟩,⟨Z2225,Z6024,Z2225,Z2225⟩,⟨Z3031,Z6918,Z3031,Z3031⟩⟩,⟨⟨Z314,(R (R (R Z5066 u14 14) u78 78) u106 106),Z314,Z314⟩,⟨(R u93 Z1492 93),Z5529,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6194,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3242 128),Z7206,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z618,(R (R Z5132 u14 14) u78 78),Z618,Z618⟩,⟨Z1733,(R Z5694 u56 56),Z1733,Z1733⟩,⟨(R u113 Z2554 113),(R Z6466 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,(R Z7525 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1076 93),Z5198,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1941,Z5815,Z1941,Z1941⟩,⟨Z2786,(R Z6610 u104 104),Z2786,Z2786⟩,⟨Z3794,(R (R Z7721 u28 28) u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z87,Z4304,Z87,Z87⟩,⟨(R (R Z1382 u19 19) u28 28),(R Z5398 u106 106),(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨Z2248,Z6068,Z2248,Z2248⟩,⟨Z3050,(R Z6987 u28 28),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5082 u14 14) u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1528 93),Z5585,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z6238,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3304 128),Z7285,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5148 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1789,(R (R Z5734 u56 56) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3616,Z7550,Z3616,Z3616⟩⟩,⟨⟨Z1138,Z5244,Z1138,Z1138⟩,⟨Z1983,(R (R Z5839 u56 56) u106 106),Z1983,Z1983⟩,⟨(R Z2837 u103 103),Z6648,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3850,(R Z7774 u104 104),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4524 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u83 Z1404 83),(R Z5435 u103 103),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6106,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u128 Z3091 128),(R Z7060 u104 104),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5099 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1580 93),Z5615,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z6280,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3325,(R Z7346 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z928,(R (R Z5164 u14 14) u78 78),Z928,Z928⟩,⟨Z1826,(R Z5757 u56 56),Z1826,Z1826⟩,⟨(R u113 Z2726 113),(R Z6540 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3680,(R Z7656 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u83 Z1191 83),(R Z5286 u103 103),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2083,(R Z5930 u116 116),Z2083,Z2083⟩,⟨Z2953,Z6694,Z2953,Z2953⟩,⟨Z3881,Z7846,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1307,Z5342,Z1307,Z1307⟩,⟨Z2203,Z6001,Z2203,Z2203⟩,⟨Z3004,(R Z6842 u116 116),Z3004,Z3004⟩⟩,⟨⟨Z247,(R Z4648 u103 103),Z247,Z247⟩,⟨(R u29 Z1473 29),Z5480,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6154,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3196 128),(R Z7124 u28 28),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5120 u14 14) u78 78) u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5665 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6390,Z2522,Z2522⟩,⟨Z3386,(R (R Z7506 u88 88) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z1001,(R (R Z5184 u14 14) u78 78),Z1001,Z1001⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5792 u56 56) u103 103),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2774,Z6582,Z2774,Z2774⟩,⟨Z3756,(R Z7701 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4212,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1349,Z5381,Z1349,Z1349⟩,⟨Z2233,Z6036,Z2233,Z2233⟩,⟨Z3035,Z6949,Z3035,Z3035⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z5070 u14 14) u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1496 93),(R Z5551 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z6202 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3292 128),(R (R Z7230 u88 88) u104 104),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5136 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1751,Z5708,Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z6474 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3547,(R Z7533 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u93 Z1088 93),Z5207,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,(R (R Z5820 u103 103) u106 106),Z1956,Z1956⟩,⟨Z2807,(R Z6618 u104 104),Z2807,Z2807⟩,⟨Z3800,(R Z7733 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4336,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1386 u19 19),Z5403,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨Z2254,Z6076,Z2254,Z2254⟩,⟨Z3055,(R Z7009 u104 104),Z3055,Z3055⟩⟩,⟨⟨Z406,(R (R Z5086 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1535 93),Z5595,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,(R Z6252 u28 28),Z2435,Z2435⟩,⟨(R u128 Z3308 128),(R Z7312 u104 104),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5152 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u103 103),Z5738,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2649 u56 56),(R Z6514 u28 28),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3632,Z7562,Z3632,Z3632⟩⟩,⟨⟨(R Z1143 u88 88),(R Z5254 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,(R (R Z5847 u56 56) u106 106),Z1996,Z1996⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z6660 u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,⟨Z3858,Z7789,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4564 u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1441,Z5449,Z1441,Z1441⟩,⟨(R u45 Z2301 45),(R Z6122 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,Z7086,Z3105,Z3105⟩⟩,⟨⟨Z512,(R (R Z5103 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1591 93),(R Z5621 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R Z6358 u28 28),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3331,Z7363,Z3331,Z3331⟩⟩,⟨⟨(R Z932 u81 81),(R (R (R (R Z5168 u14 14) u56 56) u78 78) u103 103),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1830,(R Z5767 u103 103),Z1830,Z1830⟩,⟨Z2743,(R Z6546 u116 116),Z2743,Z2743⟩,⟨Z3691,(R (R Z7662 u88 88) u104 104),Z3691,Z3691⟩⟩,⟨⟨Z1202,(R Z5295 u106 106),Z1202,Z1202⟩,⟨(R u109 Z2122 109),Z5960,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z6739,Z2965,Z2965⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4167 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1330 u28 28),(R Z5356 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2212,(R Z6008 u116 116),Z2212,Z2212⟩,⟨Z3011,(R Z6856 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5058 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1483 29),(R Z5489 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨Z3209,(R (R Z7146 u104 104) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z564,(R (R Z5124 u14 14) u78 78),Z564,Z564⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5671,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6450 u28 28) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,(R (R Z7514 u28 28) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u83 Z1017 83),(R (R (R Z5188 u14 14) u56 56) u78 78),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u109 Z1905 109),(R (R Z5798 u56 56) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6590,Z2778,Z2778⟩,⟨Z3762,(R (R Z7707 u28 28) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4252,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1354,(R Z5386 u56 56),Z1354,Z1354⟩,⟨Z2238,Z6048,Z2238,Z2238⟩,⟨Z3042,(R Z6953 u116 116),Z3042,Z3042⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5074 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1500,Z5557,Z1500,Z1500⟩,⟨(R u45 Z2393 45),(R Z6212 u116 116),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3296 128),(R Z7241 u28 28),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5140 u14 14) u78 78) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1761,(R Z5717 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R Z6484 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3572,(R Z7539 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z1106,Z5213,Z1106,Z1106⟩,⟨Z1969,(R Z5825 u103 103),Z1969,Z1969⟩,⟨Z2817,(R Z6630 u116 116),Z2817,Z2817⟩,⟨Z3818,(R (R Z7742 u104 104) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4368,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1392,(R Z5413 u56 56),Z1392,Z1392⟩,⟨(R u12 Z2260 12),Z6084,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7017,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5090 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1555 29),(R Z5601 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6260,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3313 128),Z7318,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z907,(R (R Z5156 u14 14) u78 78),Z907,Z907⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨(R Z2653 u56 56),(R Z6522 u28 28),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3641,(R (R Z7636 u28 28) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R Z1147 u88 88),(R Z5273 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2031,(R Z5851 u106 106),Z2031,Z2031⟩,⟨(R u113 Z2927 113),(R Z6668 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3868,(R (R Z7803 u104 104) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4584,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1450,Z5464,Z1450,Z1450⟩,⟨(R u45 Z2312 45),Z6132,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7090,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1595 93),(R Z5631 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2503 49),Z6366,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3341,(R Z7374 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u83 Z968 83),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1834,(R Z5771 u106 106),Z1834,Z1834⟩,⟨(R Z2755 u56 56),Z6554,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3710,(R (R Z7667 u88 88) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z5302,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2151,(R Z5982 u88 88),Z2151,Z2151⟩,⟨Z2979,Z6772,Z2979,Z2979⟩,(R (R Z4128 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4140 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1281 93),Z5317,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z5990,Z2159,Z2159⟩,⟨Z2994,(R (R Z6831 u28 28) u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z195 1),Z4616,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1463 u76 76),Z5470,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2317 109),Z6142,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z7109 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z551,(R (R Z5113 u14 14) u78 78),Z551,Z551⟩,⟨(R (R Z1630 u16 16) u64 64),Z5651,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6376,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,(R Z7386 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u83 Z980 83),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1846,Z5780,Z1846,Z1846⟩,⟨Z2764,Z6564,Z2764,Z2764⟩,⟨Z3724,(R (R Z7689 u28 28) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4176 u14 14) u56 56) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z5372,Z1341,Z1341⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,⟨Z3028,Z6887,Z3028,Z3028⟩⟩,⟨⟨Z292,(R (R Z5063 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1488 93),(R Z5505 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R Z6186 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3234 u64 64),(R Z7182 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5129 u14 14) u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1723,(R (R Z5683 u56 56) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z6460 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,Z7522,Z3489,Z3489⟩⟩,⟨⟨Z1042,Z5193,Z1042,Z1042⟩,⟨Z1936,(R Z5811 u56 56),Z1936,Z1936⟩,⟨Z2783,(R Z6604 u104 104),Z2783,Z2783⟩,⟨Z3773,(R Z7715 u28 28),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4281 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1359,(R Z5392 u103 103),Z1359,Z1359⟩,⟨Z2243,Z6062,Z2243,Z2243⟩,⟨Z3047,(R (R Z6974 u88 88) u104 104),Z3047,Z3047⟩⟩,⟨⟨Z343,(R (R Z5079 u14 14) u78 78),Z343,Z343⟩,⟨(R u29 Z1507 29),(R (R Z5568 u56 56) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6222,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3301 128),(R (R Z7266 u104 104) u116 116),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z776,(R (R Z5145 u14 14) u78 78),Z776,Z776⟩,⟨Z1786,(R Z5731 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2612 113),(R Z6498 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,(R Z7546 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z1117,(R Z5239 u103 103),Z1117,Z1117⟩,⟨Z1975,(R Z5836 u103 103),Z1975,Z1975⟩,⟨Z2831,Z6639,Z2831,Z2831⟩,⟨Z3843,(R (R Z7770 u104 104) u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4508,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u83 Z1400 83),Z5422,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6094,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u128 Z3085 128),(R Z7045 u104 104),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5096 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1567 29),Z5612,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6272 u116 116),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3318,(R Z7341 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z924,(R (R (R Z5161 u14 14) u56 56) u78 78),Z924,Z924⟩,⟨Z1823,Z5751,Z1823,Z1823⟩,⟨(R u113 Z2714 113),Z6534,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3649,(R (R Z7652 u88 88) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u83 Z1186 83),Z5282,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5864 u56 56),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2946,Z6684,Z2946,Z2946⟩,⟨Z3878,Z7825,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4148 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1293 93),Z5321,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z5996,Z2197,Z2197⟩,⟨(R Z2998 u106 106),Z6839,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4636 u56 56) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1469 29),(R Z5474 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),(R Z6148 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),(R Z7119 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z557,(R (R Z5117 u14 14) u78 78),Z557,Z557⟩,⟨(R u80 Z1644 80),(R Z5656 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2515 113),Z6384,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,(R Z7503 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R (R Z5181 u14 14) u78 78),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5786,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2771,Z6576,Z2771,Z2771⟩,⟨Z3738,(R (R Z7697 u28 28) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4184 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1346,(R Z5378 u56 56),Z1346,Z1346⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨Z3032,(R Z6924 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z315,(R (R Z5067 u14 14) u78 78),Z315,Z315⟩,⟨(R u93 Z1493 93),Z5539,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6196,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3245 128),(R Z7207 u104 104),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5133 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1735,Z5696,Z1735,Z1735⟩,⟨(R u113 Z2555 113),(R Z6468 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3528,Z7527,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5200 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z5816,Z1943,Z1943⟩,⟨Z2787,(R Z6612 u104 104),Z2787,Z2787⟩,⟨Z3795,(R Z7724 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z88,Z4308,Z88,Z88⟩,⟨(R Z1383 u28 28),(R (R Z5399 u56 56) u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2249 12),(R Z6070 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3051,(R Z6989 u28 28),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5083 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1530 93),Z5587,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),Z6240,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3305 128),(R Z7309 u28 28),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1799,(R Z5735 u106 106),Z1799,Z1799⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z6508 u28 28),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3618,(R Z7553 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z1139,Z5245,Z1139,Z1139⟩,⟨Z1984,(R Z5840 u106 106),Z1984,Z1984⟩,⟨(R Z2838 u103 103),(R Z6654 u116 116),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3854,(R Z7776 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4532,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1406 83),Z5438,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u45 Z2297 45),Z6108,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3094,Z7061,Z3094,Z3094⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5100 u14 14) u78 78),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1581 93),Z5616,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6282,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3326,(R (R Z7347 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z929,(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),Z929,Z929⟩,⟨Z1827,Z5758,Z1827,Z1827⟩,⟨Z2731,Z6541,Z2731,Z2731⟩,⟨Z3684,(R Z7658 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u83 Z1192 83),(R (R Z5288 u56 56) u103 103),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u45 Z2084 45),Z5954,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,Z6696,Z2958,Z2958⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1316,(R Z5345 u106 106),Z1316,Z1316⟩,⟨Z2209,Z6002,Z2209,Z2209⟩,⟨Z3005,(R Z6848 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4668 u106 106),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1475 29),(R (R Z5484 u56 56) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z6156,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3197 128),(R Z7137 u104 104),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5121 u14 14) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5667,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6392,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3425,(R Z7510 u88 88),Z3425,Z3425⟩⟩,⟨⟨Z1002,(R (R Z5185 u14 14) u78 78),Z1002,Z1002⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5793 u103 103),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2775,Z6584,Z2775,Z2775⟩,⟨Z3758,(R Z7703 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4220,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1350,(R Z5383 u106 106),Z1350,Z1350⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨Z3037,Z6950,Z3037,Z3037⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5071 u14 14) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1497 93),(R Z5552 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2384 45),(R Z6204 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3293 128),(R Z7238 u28 28),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z724,(R (R Z5137 u14 14) u78 78),Z724,Z724⟩,⟨Z1754,(R Z5709 u103 103),Z1754,Z1754⟩,⟨(R Z2574 u116 116),(R Z6476 u88 88),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3550,Z7534,Z3550,Z3550⟩⟩,⟨⟨(R Z1091 u81 81),Z5208,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1957,(R (R Z5821 u103 103) u106 106),Z1957,Z1957⟩,⟨(R Z2808 u56 56),(R Z6620 u104 104),(R Z2808 u56 56),(R Z2808 u56 56)⟩,⟨Z3811,Z7734,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4340 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u83 Z1388 83),(R Z5404 u56 56),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u12 Z2255 12),(R Z6078 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3060,(R (R Z7010 u104 104) u116 116),Z3060,Z3060⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5087 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1552 u78 78),Z5596,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2456 u64 64),Z6254,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3310 128),Z7313,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z883,(R (R (R Z5153 u14 14) u56 56) u78 78),Z883,Z883⟩,⟨(R Z1814 u103 103),(R Z5739 u56 56),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2650 u56 56),(R Z6516 u28 28),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3633,(R (R Z7633 u28 28) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z1144 u88 88),Z5265,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1998,(R (R Z5848 u56 56) u106 106),Z1998,Z1998⟩,⟨(R u49 Z2895 49),(R Z6662 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3860,(R (R Z7797 u104 104) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4565,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1443,(R Z5450 u56 56),Z1443,Z1443⟩,⟨(R u45 Z2302 45),(R Z6124 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7087 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5104 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1592 93),(R (R Z5628 u56 56) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2498 49),(R Z6360 u28 28),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3333,(R Z7364 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z933 u81 81),(R (R (R Z5169 u14 14) u78 78) u103 103),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1831,(R Z5768 u106 106),Z1831,Z1831⟩,⟨Z2752,(R Z6548 u116 116),Z2752,Z2752⟩,⟨Z3704,(R (R Z7663 u88 88) u104 104),Z3704,Z3704⟩⟩,⟨⟨Z1203,(R Z5296 u106 106),Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z5962,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2967,Z6754,Z2967,Z2967⟩,(R Z3958 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4168 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1333 u28 28),Z5358,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨Z3018,(R (R Z6857 u104 104) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z283,(R (R Z5059 u14 14) u78 78),Z283,Z283⟩,⟨(R u93 Z1484 93),(R (R Z5490 u56 56) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6164,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z7154,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5125 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5672 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6452 u28 28) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,(R Z7515 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R u83 Z1018 83),(R (R (R Z5189 u14 14) u56 56) u78 78),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u109 Z1906 109),(R Z5799 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z6592,Z2779,Z2779⟩,⟨Z3763,(R (R Z7708 u28 28) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4256,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1355,Z5387,Z1355,Z1355⟩,⟨Z2239,(R Z6054 u88 88),Z2239,Z2239⟩,⟨Z3043,Z6955,Z3043,Z3043⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5075 u14 14) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1501 29),Z5558,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z6214,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3297 128),(R (R Z7242 u28 28) u116 116),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1762 u106 106),Z5723,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),(R Z6486 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3575,(R (R Z7540 u104 104) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z1107,Z5224,Z1107,Z1107⟩,⟨(R Z1971 u104 104),(R Z5826 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2818,(R Z6632 u116 116),Z2818,Z2818⟩,⟨Z3821,(R Z7743 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4380,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1393,(R Z5414 u56 56),Z1393,Z1393⟩,⟨(R u12 Z2261 12),Z6086,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7029,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5091 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1556 29),Z5602,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6262 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3314 128),(R (R Z7332 u28 28) u88 88),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨Z920,(R (R (R Z5157 u14 14) u78 78) u103 103),Z920,Z920⟩,⟨Z1819,Z5745,Z1819,Z1819⟩,⟨(R Z2654 u56 56),(R Z6524 u28 28),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3642,(R (R (R Z7637 u28 28) u88 88) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z1148,Z5276,Z1148,Z1148⟩,⟨Z2032,(R Z5852 u106 106),Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z6674,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3873,(R (R Z7805 u104 104) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z183,(R Z4592 u103 103),Z183,Z183⟩,⟨Z1452,(R Z5465 u103 103),Z1452,Z1452⟩,⟨(R u109 Z2313 109),Z6134,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7091,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5109 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1606,(R Z5636 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R Z7375 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u83 Z969 83),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1835,(R Z5772 u106 106),Z1835,Z1835⟩,⟨(R Z2756 u56 56),Z6556,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3713,(R Z7668 u88 88),Z3713,Z3713⟩⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z5303 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2152,(R Z5984 u88 88),Z2152,Z2152⟩,⟨Z2985,(R Z6795 u28 28),Z2985,Z2985⟩,(R (R Z4129 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4143 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1286 93),Z5318,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2160,Z5992,Z2160,Z2160⟩,⟨(R Z2995 u106 106),(R Z6832 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u65 Z221 65),Z4620,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1464 u76 76),Z5471,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2318 109),Z6143,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3176,(R (R Z7110 u88 88) u104 104),Z3176,Z3176⟩⟩,⟨⟨Z554,(R (R Z5114 u14 14) u78 78),Z554,Z554⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5652,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6378 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,Z7390,Z3372,Z3372⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R (R Z5178 u14 14) u78 78),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1848,Z5782,Z1848,Z1848⟩,⟨Z2768,(R Z6570 u104 104),Z2768,Z2768⟩,⟨Z3733,(R Z7690 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4179 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1342,Z5373,Z1342,Z1342⟩,⟨Z2223,Z6020,Z2223,Z2223⟩,⟨Z3029,(R Z6906 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5064 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1490 93),Z5512,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6190 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3235 u64 64),(R Z7204 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R Z5130 u14 14) u78 78) u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1729,(R Z5685 u103 103),Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,(R Z7523 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u29 Z1044 29),Z5194,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,(R Z5812 u56 56),Z1937,Z1937⟩,⟨Z2784,(R (R Z6606 u104 104) u116 116),Z2784,Z2784⟩,⟨Z3774,(R Z7716 u28 28),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4284 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R (R Z5393 u56 56) u103 103),Z1360,Z1360⟩,⟨Z2245,Z6064,Z2245,Z2245⟩,⟨Z3048,(R Z6975 u88 88),Z3048,Z3048⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5080 u14 14) u78 78) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1509 29),(R Z5570 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6224,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3302 128),(R Z7268 u104 104),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5146 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1787,(R Z5732 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2613 113),(R Z6500 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3614,Z7547,Z3614,Z3614⟩⟩,⟨⟨Z1127,(R Z5240 u106 106),Z1127,Z1127⟩,⟨(R Z1976 u104 104),(R Z5837 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2834 u103 103),Z6640,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3845,(R Z7771 u104 104),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u83 Z1401 83),Z5432,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6096,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3088,Z7054,Z3088,Z3088⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5097 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1568 29),(R Z5613 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6274,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3319,(R Z7344 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z926,(R (R Z5162 u14 14) u78 78),Z926,Z926⟩,⟨Z1824,(R Z5753 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z6536,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3672,(R Z7653 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u83 Z1187 83),Z5283,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5899,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2947,Z6690,Z2947,Z2947⟩,⟨Z3879,(R Z7835 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4152 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1299 93),Z5329,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,(R Z5998 u104 104),Z2198,Z2198⟩,⟨Z2999,(R Z6840 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z239 65),(R Z4644 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1471 29),(R Z5477 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),Z6150,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),(R (R Z7120 u28 28) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z558,(R (R Z5118 u14 14) u78 78),Z558,Z558⟩,⟨(R u128 Z1645 128),Z5658,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2516 113),Z6386,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,(R (R Z7504 u88 88) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R (R Z5182 u14 14) u78 78),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R Z1866 u104 104),Z5787,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2772,(R Z6578 u116 116),Z2772,Z2772⟩,⟨Z3739,(R Z7698 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4187 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,Z5379,Z1347,Z1347⟩,⟨Z2231,Z6032,Z2231,Z2231⟩,⟨Z3033,(R Z6947 u88 88),Z3033,Z3033⟩⟩,⟨⟨Z320,(R (R Z5068 u14 14) u78 78),Z320,Z320⟩,⟨(R u93 Z1494 93),Z5541,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6198,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3263,(R Z7209 u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5134 u14 14) u56 56) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,Z5697,Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R (R Z6470 u88 88) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3542,(R Z7531 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5201 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,(R (R Z5817 u103 103) u106 106),Z1945,Z1945⟩,⟨Z2801,(R Z6614 u104 104),Z2801,Z2801⟩,⟨Z3797,(R Z7725 u28 28),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4331,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1384 u19 19) u28 28),(R Z5400 u106 106),(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨(R u12 Z2251 12),(R Z6072 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3052,(R Z7001 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5084 u14 14) u56 56) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1531 93),Z5588,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),(R Z6246 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3306 128),Z7310,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R Z5736 u106 106),Z1800,Z1800⟩,⟨(R u113 (R u83 Z2617 83) 113),(R (R Z6510 u28 28) u116 116),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3619,(R Z7555 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z1140,Z5249,Z1140,Z1140⟩,⟨Z1987,(R Z5842 u106 106),Z1987,Z1987⟩,⟨(R Z2839 u103 103),(R Z6656 u116 116),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3855,Z7778,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z141,Z4556,Z141,Z141⟩,⟨Z1409,(R Z5439 u56 56),Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6114,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 Z3097 128),(R Z7084 u28 28),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5101 u14 14) u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1583 93),(R Z5617 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),(R Z6354 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3327,(R Z7351 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z930 u81 81),(R (R (R Z5166 u14 14) u78 78) u103 103),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,(R Z5762 u103 103),Z1828,Z1828⟩,⟨Z2734,Z6542,Z2734,Z2734⟩,⟨Z3689,(R (R Z7660 u88 88) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u83 Z1193 83),(R Z5289 u103 103),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2107,Z5956,Z2107,Z2107⟩,⟨Z2959,Z6702,Z2959,Z2959⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1327,Z5353,Z1327,Z1327⟩,⟨Z2210,Z6004,Z2210,Z2210⟩,⟨Z3006,Z6849,Z3006,Z3006⟩⟩,⟨⟨(R Z270 u8 8),(R Z4672 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1476 29),(R Z5485 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z6158,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3198 128),Z7138,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5122 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5668 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6394,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R Z7512 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z1005,(R (R Z5186 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1871,(R Z5794 u103 103),Z1871,Z1871⟩,⟨Z2776,Z6586,Z2776,Z2776⟩,⟨Z3759,(R (R Z7705 u28 28) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4224 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1351,Z5384,Z1351,Z1351⟩,⟨Z2236,Z6040,Z2236,Z2236⟩,⟨Z3038,(R Z6951 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z5072 u14 14) u78 78),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1498 93),(R Z5555 u56 56),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z6208,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3294 128),(R Z7239 u28 28),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5138 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨Z2575,(R Z6480 u88 88),Z2575,Z2575⟩,⟨Z3564,Z7535,Z3564,Z3564⟩⟩,⟨⟨Z1095,Z5209,Z1095,Z1095⟩,⟨Z1967,(R (R Z5822 u103 103) u106 106),Z1967,Z1967⟩,⟨(R Z2810 u56 56),(R Z6622 u104 104),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3813,(R Z7735 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4352,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1390,(R Z5408 u56 56),Z1390,Z1390⟩,⟨(R u12 Z2257 12),(R Z6080 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3066,(R Z7011 u104 104),Z3066,Z3066⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5088 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,Z5598,Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z6256,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3311 128),(R Z7314 u116 116),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z894,(R (R Z5154 u14 14) u78 78),Z894,Z894⟩,⟨Z1815,Z5740,Z1815,Z1815⟩,⟨(R Z2651 u56 56),(R Z6518 u28 28),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3635,(R (R Z7634 u28 28) u88 88),Z3635,Z3635⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5269 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2001,(R (R Z5849 u56 56) u106 106),Z2001,Z2001⟩,⟨(R u49 Z2907 49),(R Z6664 u116 116),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3861,(R Z7799 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4575 u56 56),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1446,Z5459,Z1446,Z1446⟩,⟨(R u45 Z2304 45),(R Z6128 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7088,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z5106 u14 14) u78 78),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1593 93),(R Z5629 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),Z6362,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3335,(R Z7370 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z934 u81 81),(R (R (R Z5170 u14 14) u78 78) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1832,(R Z5769 u106 106),Z1832,Z1832⟩,⟨Z2753,Z6550,Z2753,Z2753⟩,⟨Z3706,(R (R Z7664 u88 88) u104 104),Z3706,Z3706⟩⟩,⟨⟨Z1206,Z5298,Z1206,Z1206⟩,⟨(R Z2133 u106 106),Z5974,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2970,Z6755,Z2970,Z2970⟩,(R (R Z4123 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4171 u14 14) u78 78),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1335,(R Z5359 u56 56),Z1335,Z1335⟩,⟨Z2219,Z6012,Z2219,Z2219⟩,⟨Z3021,(R Z6863 u116 116),Z3021,Z3021⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z5060 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1485 93),Z5501,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6170,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3228,Z7165,Z3228,Z3228⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5126 u14 14) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5674,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6454 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,(R (R Z7516 u28 28) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u83 Z1023 83),(R (R Z5190 u14 14) u78 78),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R Z1920 u103 103),(R Z5800 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,Z6594,Z2780,Z2780⟩,⟨Z3764,(R (R Z7709 u28 28) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4273,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,Z5388,Z1356,Z1356⟩,⟨Z2240,(R Z6056 u88 88),Z2240,Z2240⟩,⟨Z3044,Z6957,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5076 u14 14) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1502 29),(R Z5560 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6216,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3298 128),Z7248,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5142 u14 14) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1763 u106 106),(R Z5726 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2586 49),(R Z6488 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3589,(R Z7542 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z1108,Z5234,Z1108,Z1108⟩,⟨(R Z1972 u104 104),(R (R Z5832 u56 56) u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2820,Z6634,Z2820,Z2820⟩,⟨Z3823,(R Z7748 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4416,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 Z1394 83),Z5417,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u12 Z2262 12),Z6088,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u128 Z3079 128),Z7037,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5093 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1557 29),Z5603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6264 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u128 Z3315 128),(R Z7334 u88 88),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z921,(R (R (R Z5158 u14 14) u78 78) u106 106),Z921,Z921⟩,⟨Z1820,(R Z5747 u56 56),Z1820,Z1820⟩,⟨(R u49 Z2682 49),(R Z6526 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3644,(R (R Z7638 u28 28) u88 88),Z3644,Z3644⟩⟩,⟨⟨Z1158,(R Z5277 u103 103),Z1158,Z1158⟩,⟨Z2035,Z5854,Z2035,Z2035⟩,⟨(R u113 Z2933 113),Z6676,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3874,(R (R Z7806 u104 104) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4593 u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1454,(R Z5466 u106 106),Z1454,Z1454⟩,⟨(R u109 Z2314 109),Z6136,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7092,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z531,(R (R Z5110 u14 14) u78 78),Z531,Z531⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5637 u106 106),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2506 113),(R Z6370 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,(R Z7377 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u83 Z970 83),(R (R (R (R Z5174 u14 14) u56 56) u78 78) u106 106),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1836,(R Z5773 u106 106),Z1836,Z1836⟩,⟨(R Z2757 u56 56),Z6558,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3716,(R Z7671 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z5307 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2156,(R Z5986 u28 28),Z2156,Z2156⟩,⟨Z2987,(R Z6798 u104 104),Z2987,Z2987⟩,(R (R Z4132 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31842 ok31842)
