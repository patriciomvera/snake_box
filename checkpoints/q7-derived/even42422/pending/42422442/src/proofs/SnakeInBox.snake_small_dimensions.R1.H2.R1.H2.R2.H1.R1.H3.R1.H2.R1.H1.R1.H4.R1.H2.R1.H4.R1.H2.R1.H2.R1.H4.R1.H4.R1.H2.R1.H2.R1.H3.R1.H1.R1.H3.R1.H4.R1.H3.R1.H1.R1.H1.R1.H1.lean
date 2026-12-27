import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s35354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 1108015261108060268) (lf 57349)) (node (lf 99517413499013) (lf 100066497396790) (lf 1107986675215024184) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 9298059818845317169180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1008906378532094006) (lf 1892547) (lf 1892547))) (node (node (lf 4899020807) (lf 3490145) (lf 1044909887320686600) (lf 4899020807)) (node (lf 130304812916909) (lf 112158642372675) (lf 1099009164921700462) (lf 130304812916909)) (node (lf 15772246155) (lf 954849988058923038) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 1135017065716875336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206178758790) (lf 5234778128) (lf 7231952420594004721684) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1134993975837704208) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 116556688949288) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798484) (lf 138000521609230) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5972877333) (lf 4496818216) (lf 8560036937906308562980) (lf 5972877333)) (node (lf 1564861) (lf 1135017065582231568) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 954858784151830574) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 138001058758712) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3473729) (lf 9002677715489687502856) (lf 1335435)) (node (lf 127005338427527) (lf 100064014393398) (lf 882806687940509752) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 774706000279437342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 100064014483510) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3408241) (lf 828759097855115276) (lf 5033287691)) (node (lf 11142328842320922066958) (lf 963886881576763476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323533) (lf 94566456066088) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 1135024762163740750) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161436819) (lf 774708756574732316) (lf 1071938082557329428) (lf 14161436819)) (node (lf 30239992635415) (lf 918828887084204048) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 8264952087519248678956) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298262528114529304756) (lf 1130537656821645332) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286299) (lf 94568939257900) (lf 936856485638996004) (lf 1286299)) (node (lf 4362575917) (lf 1008923970718318608) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 95665967972398) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 138001058037816) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 936839991085285384) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 117653516083264) (lf 9076861034940148318264) (lf 10920724715757726105608)) (node (lf 57729259986953) (lf 9297933719155262193694) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1008918473160097856) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932933) (lf 3342711) (lf 936831195394785294) (lf 42333143932933)) (node (lf 11879694508) (lf 1135030262339436640) (lf 11879694508) (lf 11879694508)) (node (lf 12322920480632667160590) (lf 98964502642728) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735119) (lf 1130493675550572552) (lf 8523735119) (lf 8523735119))) (node (node (lf 117108525670533) (lf 1008892084880957468) (lf 8781397859094644441110) (lf 117108525670533)) (node (lf 100617327796375) (lf 1135002771930857488) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 94566456229932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1112522164304265398) (lf 96768030367780) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551816850382935736334) (lf 95668451000366) (lf 828759099599945766) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 774704903049543708) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 963869282075672628) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 1130534361507938372) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 7305793433487435923464) (lf 4764852231)) (node (lf 59926403964941) (lf 954873085252239432) (lf 1071971073811923014) (lf 59926403964941)) (node (lf 128106595131529) (lf 918821190502973470) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 123153758814272) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707908) (lf 3506559) (lf 1107999867072856078) (lf 918828892453707908)) (node (lf 31339638464533) (lf 85767141687312) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 918844280247222312) (lf 16309215443) (lf 16309215443)) (node (lf 24696946792) (lf 137997836812296) (lf 24696946792) (lf 24696946792))) (node (node (lf 5838921751) (lf 86866653634590) (lf 936857584211116054) (lf 5838921751)) (node (lf 4362543157) (lf 963870381587218448) (lf 4362543157) (lf 4362543157)) (node (lf 1007709) (lf 9298122878036193493036) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 96768164585510) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 900818886352986164) (lf 114360350081062) (lf 303139)) (node (lf 175926223028284) (lf 7379517370382741323804) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843423) (lf 954862082686828596) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 129756331991148) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 792710509358055432) (lf 548883)) (node (lf 1026919682631049378) (lf 918834384642531382) (lf 1107994371796418630) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 7896125283639350624284) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 7896107283534492270646) (lf 1925283) (lf 1925283))) (node (node (lf 4899086345) (lf 3195235) (lf 1107960283043397640) (lf 4899086345)) (node (lf 130303739076749) (lf 116561319460942) (lf 1108015258624950360) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 9298113863140357341214) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315742765) (lf 1135019264605536332) (lf 7315742765) (lf 7315742765))) (node (node (lf 95668115988614) (lf 117658683621392) (lf 8560117993903508357140) (lf 95668115988614)) (node (lf 134702859460757) (lf 4295294992) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 6715398563727063498796) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549875) (lf 1130493676355878932) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825377289) (lf 123156241842216) (lf 891809494249029668) (lf 3825377289)) (node (lf 1564851) (lf 963882476215304208) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 95665967857710) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 16845766744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3178821) (lf 675614716802023432) (lf 1089541)) (node (lf 1035927981061849222) (lf 112161125400640) (lf 8781541992974418231352) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 86865713889310) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 1008906380545622070) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3506545) (lf 936857583540027404) (lf 13624270987)) (node (lf 105015240155303) (lf 1135023662652096579) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 963865983540641832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 8265105231896812109908) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5704425491) (lf 819740898585133084) (lf 792723704437309462) (lf 5704425491)) (node (lf 65424633159703) (lf 1008900880973791248) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 7527091331768779194412) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 65428660084791) (lf 138000521674774) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286173) (lf 107213927071788) (lf 8560181053094384680996) (lf 1286173)) (node (lf 4094074909) (lf 123153758814224) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 963865986225324078) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 1130534360702631992) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 828759097586679816) (lf 11074117765)) (node (lf 3154485291) (lf 123151745310784) (lf 114362363347012) (lf 3154485291)) (node (lf 57730333745161) (lf 9297942726354516951070) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927719) (lf 117653516173376) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136196747268) (lf 3375485) (lf 792724803412082702) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 123153758814275) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 100060793061416) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438324271) (lf 138000521560072) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954848892909928580) (lf 85770363232284) (lf 114361021677590) (lf 954848892909928580)) (node (lf 135801968320663) (lf 918833285130780688) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 7822338316140471222316) (lf 5973401685) (lf 5973401685)) (node (lf 2023609) (lf 891802896575283236) (lf 2023609) (lf 2023609))) (node (node (lf 10671546511) (lf 963865988708352046) (lf 1071953479478394918) (lf 10671546511)) (node (lf 4228309039) (lf 6641611578635998052380) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 7527172400960118521908) (lf 15101321431) (lf 15101321431)) (node (lf 3473693) (lf 108862053744710) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 8707745983091911983112) (lf 9597689991)) (node (lf 11068532857727317475340) (lf 112155421147171) (lf 9076861042636729712710) (lf 11068532857727317475340)) (node (lf 8560226109437932765320) (lf 1134993975837982750) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274537) (lf 9298077857433082495048) (lf 7047274537) (lf 7047274537))) (node (node (lf 17043571204103) (lf 89620666875920) (lf 9076861011850404134926) (lf 17043571204103)) (node (lf 93089501971846011145191444) (lf 85770362912784) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1135017065582231592) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 1130534357481406472) (lf 7986896979) (lf 7986896979))) (node (node (lf 118209782145171) (lf 1008893184392585246) (lf 1062963871335940118) (lf 118209782145171)) (node (lf 12416630964) (lf 109955995140112) (lf 12416630964) (lf 12416630964)) (node (lf 778267) (lf 810743594733699118) (lf 778267) (lf 778267)) (node (lf 14020088513050138345532) (lf 1130504672680280102) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351843) (lf 98961281540148) (lf 1044926379995103270) (lf 1351843)) (node (lf 565315) (lf 9297978754052024352796) (lf 565315) (lf 565315)) (node (lf 942181) (lf 98964502855732) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 138005085552756) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 8781289765007005958152) (lf 1204357)) (node (lf 1368103) (lf 954863187500105782) (lf 130855843790958) (lf 1368103)) (node (lf 8412670172896167502018) (lf 963856087936253980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 918834384776822838) (lf 7315726437) (lf 7315726437))) (node (node (lf 9195012228) (lf 3178857) (lf 6789041407241773760524) (lf 9195012228)) (node (lf 8707709976289488486540) (lf 123156241842254) (lf 9076870070726705397868) (lf 8707709976289488486540)) (node (lf 12249124504285601103884) (lf 1134993975972691998) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8389501005) (lf 8265105227498765598796) (lf 8389501005) (lf 8389501005))) (node (node (lf 149534722326536) (lf 123158389325840) (lf 891794095985967124) (lf 149534722326536)) (node (lf 9002857885867424759956) (lf 116553870016528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 8264925065921484406828) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 1130512368053829652) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261038683465875464) (lf 138551552344104) (lf 1062946280089419812) (lf 1261038683465875464)) (node (lf 1466523) (lf 117653516173328) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 900815591442022446) (lf 8389402717) (lf 8389402717)) (node (lf 3482023) (lf 138004682637422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 792723703497785352) (lf 4630585349)) (node (lf 57727112241189) (lf 5235040320) (lf 1062963873617641528) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 1134993975837786142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 954873077803057216) (lf 15906676901) (lf 15906676901))) (node (node (lf 42332338626571) (lf 3228021) (lf 1062926485121859596) (lf 42332338626571)) (node (lf 131404458762415) (lf 116561319805012) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854107422429315212) (lf 819754091852234792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 1135024762298269782) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704425477) (lf 918823944650850332) (lf 738672808166719510) (lf 5704425477)) (node (lf 93696104703966975552176150) (lf 819750793317302288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 819749698637578284) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386390102) (lf 138002669158422) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10478164998020038606860) (lf 1008900880973979692) (lf 1062963872275464228) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 774704900767809564) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 7527091336166825705524) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 1130512371275055172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 1044931879700856840) (lf 13221798021)) (node (lf 15772000427) (lf 138546787147840) (lf 1044942872669519940) (lf 15772000427)) (node (lf 114912455614661) (lf 9297969747952281223198) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 963886874261880896) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 3473789) (lf 1044931880103510030) (lf 95118293049477)) (node (lf 12282405043) (lf 138551552360572) (lf 12282405043) (lf 12282405043)) (node (lf 15034097864) (lf 109955995140136) (lf 15034097864) (lf 15034097864)) (node (lf 131407344877742) (lf 1130511267736879112) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 810737553727979550) (lf 7305739397988488773654) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1008905279020367888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 954857684640317484) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443580601) (lf 137999715860516) (lf 16443580601) (lf 16443580601))) (node (node (lf 14966579343) (lf 95668451393582) (lf 828753596807315494) (lf 14966579343)) (node (lf 8523341871) (lf 783712105525526556) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 8265042163909842763828) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408159) (lf 1130534361642156102) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 8707754990291166740488) (lf 10134610055)) (node (lf 97318390292621) (lf 954875276826345539) (lf 134154378182744) (lf 97318390292621)) (node (lf 1663051) (lf 8265042151815214858270) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1008916274136858696) (lf 15638241481) (lf 15638241481))) (node (node (lf 43432789811215) (lf 95668450738192) (lf 675621313871790100) (lf 43432789811215)) (node (lf 101716973740197) (lf 810734797835190288) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 1135019264605519912) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 138000521592844) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 89620801896478) (lf 1062931982679998486) (lf 118209782145159)) (node (lf 499739) (lf 117653516058640) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 810743598894448686) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 137999850078246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 1008905283517022260) (lf 9076861025044543668262) (lf 1351717)) (node (lf 1614019) (lf 85767141982236) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 963869284760207412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 138004682096728) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 936830095480487944) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1008906378532118582) (lf 135251742343256) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 954848891365916700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 954863182198456374) (lf 7852630117) (lf 7852630117))) (node (node (lf 13422895238) (lf 3342697) (lf 792723703766220812) (lf 13422895238)) (node (lf 61026049810471) (lf 138546787237955) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 918828887084204072) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824868412175078228012) (lf 963886874261880910) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013707411) (lf 8456265744) (lf 1071971070456479764) (lf 12013707411)) (node (lf 1499191) (lf 810742494416699408) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 7379508371979579588652) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 81372115566612) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261056277933621256) (lf 783720904101576748) (lf 7305739405685070168100) (lf 1261056277933621256)) (node (lf 2056347) (lf 963886874261880848) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 954858784151945262) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 138005219508342) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 8560027915313891016712) (lf 2483200005)) (node (lf 31338833158153) (lf 116553870237760) (lf 1044936275599753272) (lf 31338833158153)) (node (lf 57729259987013) (lf 774706001621647390) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 109959619084352) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42332338626565) (lf 3162487) (lf 6789068429939049660430) (lf 42332338626565)) (node (lf 8781442908838841073806) (lf 1135024766928781398) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 98961281417256) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960527) (lf 1130481580922486792) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516339626131) (lf 954848888547205148) (lf 6789149499130388987926) (lf 99516339626131)) (node (lf 105015777091751) (lf 95662746484752) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951430) (lf 954857684640202796) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 1130537656955863062) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684861581) (lf 810743601377476654) (lf 1044925280483475492) (lf 12684861581)) (node (lf 12684992669) (lf 85767141785628) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 900818886352961588) (lf 8523620447) (lf 8523620447)) (node (lf 3178773) (lf 107760394633284) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 828737104132898824) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 8456265792) (lf 9076861041537218084932) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 819741998834958366) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 1008923970718318656) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907278172292) (lf 3383707) (lf 936857583674245134) (lf 774704907278172292)) (node (lf 16308953267) (lf 810733698323546128) (lf 16308953267) (lf 16308953267)) (node (lf 5839151123) (lf 117653516058664) (lf 5839151123) (lf 5839151123)) (node (lf 7449976937) (lf 138002669043720) (lf 7449976937) (lf 7449976937))) (node (node (lf 3691241495) (lf 86865915412510) (lf 8781478923887937257494) (lf 3691241495)) (node (lf 35737953558581) (lf 900819985864507408) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 94566456344620) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1024123) (lf 1130534359360454692) (lf 1024123) (lf 1024123))) (node (node (lf 15033680028) (lf 98966985769012) (lf 936856485773213734) (lf 15033680028)) (node (lf 12819226783) (lf 7822230220953321111580) (lf 12819226783) (lf 12819226783)) (node (lf 193520556818520) (lf 7822338320538517733428) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522847) (lf 13959913560) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1062963870396416008) (lf 13355901063)) (node (lf 103915728511141) (lf 1008918479804039244) (lf 1099005866386817128) (lf 103915728511141)) (node (lf 7181295691) (lf 7822338308443889827870) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 8265105225299742343240) (lf 15906726091) (lf 15906726091))) (node (node (lf 81605370723237347941498886) (lf 100060054863888) (lf 747678907909849108) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 918821190502694928) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 123151745400872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 76974069055500) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 98960543219752) (lf 6789149506826970382372) (lf 963870385950048390)) (node (lf 516123) (lf 918844280247222288) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 819750798149206062) (lf 1827027) (lf 1827027)) (node (lf 2072801) (lf 1130537658029604902) (lf 2072801) (lf 2072801))) (node (node (lf 88255274414894044227608610) (lf 1135006070465912884) (lf 101166881636408) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 1134992876326354972) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 918834384642506806) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 1130534363923857512) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3522863) (lf 1130538762238869612) (lf 548869)) (node (lf 125906229502117) (lf 100060054945846) (lf 107763951403076) (lf 125906229502117)) (node (lf 117111747322053) (lf 900805695837372444) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1135007169977516086) (lf 1892515) (lf 1892515))) (node (node (lf 4899020805) (lf 3514795) (lf 1062924286098604040) (lf 4899020805)) (node (lf 130304007577741) (lf 112163273293900) (lf 1062977062656868440) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 963857187447881758) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 954875276826361932) (lf 1941613) (lf 1941613))) (node (node (lf 86871016292486) (lf 5235040272) (lf 7305739396888977145876) (lf 86871016292486)) (node (lf 134702591025317) (lf 86869874556944) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 123153758814248) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936101522781667380) (lf 1130504671069667342) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 3825393673) (lf 112163272884264) (lf 8707610890496253411364) (lf 3825393673)) (node (lf 1548467) (lf 109959619084304) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 963865983540789294) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 138001864065092) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3506497) (lf 792716006916276232) (lf 1335443)) (node (lf 819750800901554310) (lf 107214598553654) (lf 936857586492817464) (lf 819750800901554310)) (node (lf 127008023060679) (lf 783713199668396062) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 9298113876334496874550) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3441009) (lf 114361021595660) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 1008922871206674499) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 810743593928343592) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 117656200593486) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 8707908119275567382548) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 94563234840592) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 9297969755648862617644) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 1130538756333289492) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 94562496806956) (lf 8707745998485074772004) (lf 1302683)) (node (lf 4362575901) (lf 1135024762163740688) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 8265096203806836424750) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 1044936279022436408) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 747672310840082440) (lf 11074084997)) (node (lf 10920940896786378440712) (lf 117660831105088) (lf 936857587298123844) (lf 10920940896786378440712)) (node (lf 57730333745221) (lf 774706005782396958) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 1135019264605519936) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3449251) (lf 675618015336906766) (lf 42334217805837)) (node (lf 11879694508) (lf 1135030264486920288) (lf 11879694508) (lf 11879694508)) (node (lf 12322920488879339945998) (lf 100059853537320) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523735087) (lf 747682759421771784) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136348821) (lf 1134996726765027356) (lf 9076545764274534137878) (lf 117110136348821)) (node (lf 135801968418983) (lf 95665967710224) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 900814488709169196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 138000521789476) (lf 2023669) (lf 2023669))) (node (node (lf 10551960982613777399830) (lf 95662746656814) (lf 891809494383247398) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 8264916049926136627228) (lf 4362592303) (lf 4362592303)) (node (lf 8523604047) (lf 1008905279020466228) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 1130538759554515012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 936856483759947784) (lf 2617434119)) (node (lf 59926403915789) (lf 1135017065582231619) (lf 1107999870830952518) (lf 59926403915789)) (node (lf 128107132035209) (lf 86866653610014) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 138546921832512) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3539327) (lf 1062927584633487374) (lf 1171471)) (node (lf 64325255864357) (lf 954848888546885648) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 109956397858856) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 1044920334828765192) (lf 1990771) (lf 1990771))) (node (node (lf 47832447049751) (lf 107212987547678) (lf 8781541974282720559126) (lf 47832447049751)) (node (lf 3825639465) (lf 1008906378532012048) (lf 3825639465) (lf 3825639465)) (node (lf 761883) (lf 963864886713696300) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 96768164323366) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 918833290969448500) (lf 1044949473900167206) (lf 319523)) (node (lf 175926223028280) (lf 7527091322972686172188) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305041) (lf 963869282075787316) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 138004548681836) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 936825697433911304) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 100066497511478) (lf 13960085592) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 9298077833243826683932) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 8265042165009354391606) (lf 1990819) (lf 1990819))) (node (node (lf 40134926016521) (lf 3260771) (lf 8707908112678497615880) (lf 40134926016521)) (node (lf 6936768500368374268044) (lf 117653516173347) (lf 8781713156148537688168) (lf 6936768500368374268044)) (node (lf 12249052438445024641036) (lf 954849990877544478) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8389501029) (lf 112158642389068) (lf 8389501029) (lf 8389501029))) (node (node (lf 9346855575561) (lf 117653516083216) (lf 8781478922788425629716) (lf 9346855575561)) (node (lf 134702322458773) (lf 109955994943504) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 783720897457799212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662549) (lf 1130494775867523092) (lf 16443662549) (lf 16443662549))) (node (node (lf 5972860937) (lf 123151745310760) (lf 114361021792292) (lf 5972860937)) (node (lf 1564843) (lf 1135019264605519888) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 7527172397661583638574) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 127555161251944) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3195205) (lf 8707538817509052563464) (lf 872488965)) (node (lf 8486322024707295297670) (lf 112155286855744) (lf 9076689898154307928120) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 900806791724859422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 1135007170112225334) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 114358605250572) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1135023667417153620) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1008901980485435432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598572) (lf 963886876946251860) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3557007381) (lf 89620667170844) (lf 6789140491931134230550) (lf 3557007381)) (node (lf 93694038668630720082395158) (lf 1135001672419213328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 819749695416352812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975162455) (lf 1130504671606538262) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10478020865789331144716) (lf 954857689941966892) (lf 9076689887159191650340) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 138546921832464) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 1008901982499110958) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 1130537659237564472) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 891809492369981448) (lf 13221601413)) (node (lf 3020251147) (lf 123158389325888) (lf 1044949475913433156) (lf 3020251147)) (node (lf 12101460469257547055112) (lf 6715425577628246376478) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798663) (lf 123151745400896) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3391869) (lf 828759097989333006) (lf 95118293049483)) (node (lf 3691421747) (lf 123158389571680) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 1008906378532012072) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438291535) (lf 828747552714588168) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087519248530) (lf 107212853723164) (lf 96767090294806) (lf 954862087519248530)) (node (lf 7010591510958326464662) (lf 98961281417232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 7896125292435443646508) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577798329) (lf 1130512369127571492) (lf 16577798329) (lf 16577798329))) (node (node (lf 12819095703) (lf 1008901984982138926) (lf 1107982276497424422) (lf 12819095703)) (node (lf 4228309023) (lf 783712101364776988) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 900818886755680308) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 138001997561926) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 936857583271591944) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 112155421147203) (lf 127557308317784) (lf 11068532865973856059404)) (node (lf 1044945627757707400) (lf 86869874835486) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047028777) (lf 918844283602698312) (lf 7047028777) (lf 7047028777))) (node (node (lf 25839664226311) (lf 85766403489808) (lf 792716007721582612) (lf 25839664226311)) (node (lf 93091568025198314593337380) (lf 86864103194640) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610195) (lf 109959619084328) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 1130537656016338952) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 1134996726899245086) (lf 1071971070590697494) (lf 100615985488007)) (node (lf 516157) (lf 112155286831120) (lf 516157) (lf 516157)) (node (lf 680011) (lf 810743595673223214) (lf 680011) (lf 680011)) (node (lf 16980549869) (lf 1130511269750145062) (lf 16980549869) (lf 16980549869))) (node (node (lf 1368227) (lf 954862087988478004) (lf 1062940778773020710) (lf 1368227)) (node (lf 581699) (lf 819740902544556060) (lf 581699) (lf 581699)) (node (lf 827459) (lf 9298113875234985246772) (lf 827459) (lf 827459)) (node (lf 3227943) (lf 138005219770486) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 5534689829625983565832) (lf 1335429)) (node (lf 30239724216359) (lf 954863182198366262) (lf 135253890302070) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 1134992876326469660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 7822338321638029361206) (lf 7852597349) (lf 7852597349))) (node (node (lf 109960357789828) (lf 3211625) (lf 7231790286609372577804) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 123151745400899) (lf 9076897092324469669996) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 810742494416699432) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 963882478899740748) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 138549404860432) (lf 114359142121492) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 138546786926608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 9297942734051098345516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 114359141621780) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261056275651919880) (lf 10939777064) (lf 1071953479344177188) (lf 1261056275651919880)) (node (lf 2056371) (lf 123151745400848) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 918829986730311726) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 138005085290612) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 6789140484234552836104) (lf 1409392645)) (node (lf 31338833174537) (lf 13086867520) (lf 1071971072872398904) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 86869874638878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 963880277192015936) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 3277173) (lf 8707908114877520871436) (lf 42333143932939)) (node (lf 131403519221903) (lf 1008923977362178134) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 98960341893160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413527748780) (lf 138005084799003) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5704687637) (lf 89620667285532) (lf 8560027923010472411158) (lf 5704687637)) (node (lf 93696104730989123407757334) (lf 95661806960656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 900814488306450476) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 137998776336406) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10537312397) (lf 1135001675037114412) (lf 1071971071530221604) (lf 10537312397)) (node (lf 12685058221) (lf 810733698323644444) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 819754093462863924) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 138002669535300) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3408207) (lf 1071953477465128968) (lf 1105927)) (node (lf 11745452171) (lf 138551552344128) (lf 1062957271447437380) (lf 11745452171)) (node (lf 128106595147973) (lf 810734802801426462) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1008922871206674496) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093893) (lf 3506557) (lf 1071953477867782158) (lf 112710479093893)) (node (lf 12148170899) (lf 85764591550480) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 112155286831144) (lf 123159329734856) (lf 123159329734856)) (node (lf 131407344877742) (lf 891797947497889800) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2080563219) (lf 819744752982736926) (lf 936849887629606934) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 1135006070465789968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 963864884029276204) (lf 6510288981) (lf 6510288981)) (node (lf 1908921) (lf 1044925283906158628) (lf 1908921) (lf 1908921))) (node (node (lf 8191210140077751713934) (lf 95665967882286) (lf 8560118003799113007142) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 810733699129049116) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 9298059832039456702516) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440927) (lf 1130537660177088582) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 9002902895471056437256) (lf 11208351879)) (node (lf 130304007577771) (lf 963882476215304259) (lf 135253889826904) (lf 130304007577771)) (node (lf 5302231115) (lf 9298059819944828796958) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 1135017065582280776) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43433863553039) (lf 98966985670672) (lf 792723704303091732) (lf 43433863553039)) (node (lf 101716973740181) (lf 819741997224149008) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 112158642372648) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 1130504670935449612) (lf 16577880243) (lf 16577880243))) (node (node (lf 819742003734659206) (lf 86869874860062) (lf 8707908120375079010326) (lf 819742003734659206)) (node (lf 1007677) (lf 123151745286160) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 819750793988456494) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 1044926383417786406) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 29140078370853) (lf 1008905279020490804) (lf 882806693846089784) (lf 29140078370853)) (node (lf 1630403) (lf 954848888547180572) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1008905281033994292) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 138005084799064) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 666607517547266056) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 1062977067220303976) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9298122869240100470812) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 963870381587415094) (lf 7315693637) (lf 7315693637))) (node (node (lf 13422895236) (lf 3195245) (lf 936838891842076684) (lf 13422895236)) (node (lf 61026049777679) (lf 10939777102) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 954857684640038952) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1135023662652096590) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 711654507528044572) (lf 1098992668220751892) (lf 14161191059)) (node (lf 31339772698647) (lf 819749693805658128) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 7527082324569524437036) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443416757) (lf 137998642118676) (lf 16443416757) (lf 16443416757))) (node (node (lf 237595) (lf 810742501865848876) (lf 936849888569131044) (lf 237595)) (node (lf 9224227824150015983770) (lf 1008922871206674448) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 963865983540903982) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1130511270958104632) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 8707601867903835865096) (lf 4630683653)) (node (lf 57728185999397) (lf 116561319460928) (lf 1071957873766629432) (lf 57728185999397)) (node (lf 40136939708425) (lf 7527046288075924013086) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 112155421147200) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 3211639) (lf 936830095883141134) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 117658683949142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61029271330831) (lf 954862082686615592) (lf 61029271330831) (lf 61029271330831)) (node (lf 7449960495) (lf 1130484879457419272) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525670547) (lf 954870333855924252) (lf 7305658333195195957270) (lf 117108525670547)) (node (lf 101717107859607) (lf 954858784151683088) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 963864884029161516) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 1130538756467507222) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345229) (lf 819750800632234030) (lf 1107975676206186532) (lf 14832345229)) (node (lf 16980091053) (lf 1134992876326158364) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 918833285130879028) (lf 6510338079) (lf 6510338079)) (node (lf 3408153) (lf 138001863344196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 8560117987306438590472) (lf 4764803079)) (node (lf 1417261) (lf 13087260736) (lf 114362497564742) (lf 1417261)) (node (lf 128106595147913) (lf 9297978755151535980574) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 1135024762163740736) (lf 16040911047) (lf 16040911047))) (node (node (lf 918820095354028164) (lf 3408255) (lf 114358739468302) (lf 918820095354028164)) (node (lf 16308920467) (lf 819740897712504848) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 123151745286184) (lf 14430150867) (lf 14430150867)) (node (lf 202317522370664) (lf 74772696489992) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 5838725143) (lf 107212987432990) (lf 9076626829067826954262) (lf 5838725143)) (node (lf 3825655861) (lf 918834384642424848) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 7896161321232462676012) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 1130537657895387172) (lf 1040507) (lf 1040507))) (node (node (lf 15033680028) (lf 98960543318068) (lf 8707745999584586399782) (lf 15033680028)) (node (lf 1441187619047702584) (lf 9297969746852769595420) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802136) (lf 7896125296833490157620) (lf 193520556802136) (lf 193520556802136)) (node (lf 3178789) (lf 16846028888) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 1071971069651173384) (lf 13356032135)) (node (lf 97318390243469) (lf 1135019264605519939) (lf 1108013065641574504) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 7896125284738862252062) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 9298122893429356281928) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370723245044590043142) (lf 10939269136) (lf 828759098391986196) (lf 81605370723245044590043142)) (node (lf 134702322573461) (lf 86866653331472) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 138546787237928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 64329148440629) (lf 137998105247756) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 963870386419851398) (lf 107214463729704) (lf 7305658340891777351716) (lf 963870386419851398)) (node (lf 1007679) (lf 109956397858832) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 900815587818078254) (lf 1827019) (lf 1827019)) (node (lf 2064608) (lf 1130538757541249062) (lf 2064608) (lf 2064608))) (node (node (lf 88255274378863047984037892) (lf 1135014320561684532) (lf 1044936280431722552) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 85770363207708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 100060793143350) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 1130537662458789992) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548871) (lf 3375413) (lf 1130537662861443182) (lf 548871)) (node (lf 125906229436549) (lf 900819985864613942) (lf 114362498285638) (lf 125906229436549)) (node (lf 125907840344261) (lf 918820091125661724) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 100064014368822) (lf 1990891) (lf 1990891))) (node (node (lf 40134925950981) (lf 3539297) (lf 1071931485487562760) (lf 40134925950981)) (node (lf 103915460010125) (lf 116553870327843) (lf 1071986461069115480) (lf 103915460010125)) (node (lf 1679437) (lf 1134993975838097438) (lf 1679437) (lf 1679437)) (node (lf 8389501035) (lf 963882476215320652) (lf 8389501035) (lf 8389501035))) (node (node (lf 95667109314694) (lf 116559171977232) (lf 936849887495389204) (lf 95667109314694)) (node (lf 134702591025301) (lf 98959536488464) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 138546921832488) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 138002669092878) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5972877321) (lf 10939383848) (lf 828759099465728036) (lf 5972877321)) (node (lf 1548459) (lf 112155421147152) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1008901980485582894) (lf 2056395) (lf 2056395)) (node (lf 3227907) (lf 138001998282822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3522881) (lf 6789077433839769534472) (lf 1597587)) (node (lf 1035927981531652258) (lf 109955995164736) (lf 891813887195267128) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 810734797835272222) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 954863185017077814) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3457393) (lf 96766419206156) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1008922877850550356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 95661806960680) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 123153758814286) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 810737553593761820) (lf 9076861015148939018260) (lf 1220629)) (node (lf 65424633258007) (lf 954857684640038928) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 810742499382820908) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 1130493676490096662) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269907) (lf 94568939372588) (lf 936857585150640164) (lf 1269907)) (node (lf 8389140541) (lf 117656200593424) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 954858786970566702) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 1130531062167699512) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 8560036922513145774088) (lf 13221568645)) (node (lf 10920940896786378424328) (lf 123151745286179) (lf 891820484265033796) (lf 10920940896786378424328)) (node (lf 48933166948361) (lf 783713200876404766) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 112158642372672) (lf 7986864231) (lf 7986864231))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 792723703900438542) (lf 80999653353768227677749252)) (node (lf 1450158) (lf 123153758814243) (lf 1450158) (lf 1450158)) (node (lf 12322920488879339913230) (lf 900819985864507432) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 1130494775062216712) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136283269) (lf 1135014318951071772) (lf 828759098526203926) (lf 117110136283269)) (node (lf 135801968418967) (lf 819754091852234768) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 900814491930394668) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896633) (lf 1130504672546062372) (lf 16577896633) (lf 16577896633))) (node (node (lf 10551960982613777399822) (lf 107214061289518) (lf 114361021808678) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 9297933718055750565916) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 1135006070465888308) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 138002669551686) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 882780299661443080) (lf 4764917767)) (node (lf 11068316684945203691532) (lf 109959619084355) (lf 1044943972181147718) (lf 11068316684945203691532)) (node (lf 1044949476249747652) (lf 954849988058808350) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 918844280381472840) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17043571204107) (lf 13086867491) (lf 1071934784022446094) (lf 17043571204107)) (node (lf 64325255864341) (lf 963856087935844368) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 954873077803057192) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 1130531058946473992) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 954852741804097566) (lf 114359276339222) (lf 100615985488019)) (node (lf 4362543145) (lf 1135007169977434128) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 1008900882987483180) (lf 778323) (lf 778323)) (node (lf 14020088513050675347516) (lf 138000521805862) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 352291) (lf 918833285130903604) (lf 1098992669428711462) (lf 352291)) (node (lf 175926223011896) (lf 819740899323330588) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843421) (lf 1008905279020580916) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 130855843618926) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 792711608869699592) (lf 1106053)) (node (lf 1026919682161262724) (lf 100060793167926) (lf 127557308907624) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 918820094346887196) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 9298059833138968330294) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 4899282953) (lf 3309923) (lf 9003074032256896827400) (lf 4899282953)) (node (lf 8707709976289488486564) (lf 117653516173379) (lf 9003074085033454960744) (lf 8707709976289488486564)) (node (lf 12249124496039062568972) (lf 9298122870339612098590) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 9298113888429124780108) (lf 7315693645) (lf 7315693645))) (node (node (lf 149534722342924) (lf 123156241842192) (lf 936856484565254164) (lf 149534722342924)) (node (lf 6936804533563976614036) (lf 112155286634512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 7527055302971760164908) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662517) (lf 1130504671472320532) (lf 16443662517) (lf 16443662517))) (node (node (lf 5973155861) (lf 123158389325864) (lf 96768029818916) (lf 5973155861)) (node (lf 2056383) (lf 112158642372624) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 900815588220796974) (lf 6510321749) (lf 6510321749)) (node (lf 3416479) (lf 138004279984232) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 9076473698983914684424) (lf 1409359877)) (node (lf 31338833174565) (lf 5235015715) (lf 114361558040632) (lf 31338833174565)) (node (lf 963880284776317062) (lf 918821190502776862) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 918844280247222336) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3178869) (lf 1044949472155336716) (lf 1155085)) (node (lf 131403519221927) (lf 116559172321364) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1135002771930857512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 1135023662786642004) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704491029) (lf 85766403784732) (lf 7305649325995941199894) (lf 5704491029)) (node (lf 93696104730989123407855654) (lf 94566456066064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 7896026213243641315372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975162423) (lf 1130511268676403222) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10478164980977407000588) (lf 954857684640227372) (lf 114360215863332) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 7526983236581629083676) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 1135002772065714222) (lf 16980353229) (lf 16980353229)) (node (lf 3440913) (lf 1130538758749208632) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 114361021562888) (lf 11074183301)) (node (lf 11745468587) (lf 138546787123235) (lf 1062963874422947908) (lf 11745468587)) (node (lf 12101532526851584983048) (lf 810734798640676894) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986798631) (lf 138546787237952) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 3416479) (lf 114361021612046) (lf 112710479093899)) (node (lf 3557187603) (lf 138549404876924) (lf 3557187603) (lf 3557187603)) (node (lf 14027423944) (lf 1135007169977434152) (lf 14027423944) (lf 14027423944)) (node (lf 69826438094895) (lf 1130504670667014152) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087049461892) (lf 89620801191966) (lf 1107982275423682582) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 954862082686615568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 9298077842039919706156) (lf 6510288983) (lf 6510288983)) (node (lf 2007273) (lf 114360216412196) (lf 2007273) (lf 2007273))) (node (node (lf 14966579351) (lf 1135002774548742190) (lf 7305739406784581795878) (lf 14966579351)) (node (lf 8523341879) (lf 783712102304301084) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 7822320306140008218676) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 1130531063107223622) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 891787498916200456) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 112163272900684) (lf 129756331606104) (lf 11068532865973856010252)) (node (lf 1044949476249747592) (lf 7527172388865490616350) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282128667113555558440) (lf 954873077803106376) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43431850270727) (lf 89620801110032) (lf 6789077440436839301140) (lf 43431850270727)) (node (lf 93091568025198314593337364) (lf 774706000279355408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 112155421147176) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 1130538755527983112) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 1134993975838007326) (lf 1098992668354969622) (lf 118208171532423)) (node (lf 499763) (lf 5235015696) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 7822230230848925761582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 1130512369261789222) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 954862082686738484) (lf 1071947978161979430) (lf 1400995)) (node (lf 614467) (lf 900805692213428252) (lf 614467) (lf 614467)) (node (lf 843843) (lf 954862085505450036) (lf 843843) (lf 843843)) (node (lf 3260711) (lf 138004279394392) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 792714907404632072) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 963870386754863158) (lf 130853695766616) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 85770363322396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 9298077847537477845046) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960357789828) (lf 3260777) (lf 936830095748923404) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 123158389325902) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 819749693805658152) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 1008918475173527628) (lf 7315497005) (lf 7315497005))) (node (node (lf 82814444134824463330082835) (lf 138546787147792) (lf 1044949472692207636) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 8456044560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 783720901618548780) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549813) (lf 114359142408212) (lf 16980549813) (lf 16980549813))) (node (node (lf 1261056277933637652) (lf 8456265768) (lf 1098975077108449316) (lf 1261056277933637652)) (node (lf 1400987) (lf 138546787237904) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 7896125293534955274286) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 135251742343195) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 936838891573641224) (lf 2483134469)) (node (lf 57728185999399) (lf 116553870213155) (lf 1098992670636671032) (lf 57728185999399)) (node (lf 1646665) (lf 6420241643651337650206) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1008916274136809536) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559941) (lf 3309941) (lf 9076861010750892507148) (lf 15944059559941)) (node (lf 7010555477762724118670) (lf 1135024764781297750) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556295) (lf 900818886352863272) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 138005219033115) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 85767142006812) (lf 9076536757075279380502) (lf 46732801187861)) (node (lf 101717107957927) (lf 900815587817930768) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 918828887084367916) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880279) (lf 1130531059885998102) (lf 16577880279) (lf 16577880279))) (node (node (lf 12684861589) (lf 94568939765804) (lf 1098992669294493732) (lf 12684861589)) (node (lf 12685058205) (lf 85766202261532) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 9297978767246163886132) (lf 6510338135) (lf 6510338135)) (node (lf 3391763) (lf 107758045659163) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1107982274484158472) (lf 1006706695)) (node (lf 15772016811) (lf 8456241187) (lf 8707908145663846449220) (lf 15772016811)) (node (lf 110514274869385) (lf 819741997895434270) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1135023662652096576) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 3539325) (lf 936849887092736014) (lf 112711552835717)) (node (lf 16308936883) (lf 774704900767711248) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 5235015720) (lf 1728595) (lf 1728595)) (node (lf 16040935598) (lf 1130512367248523272) (lf 16040935598) (lf 16040935598))) (node (node (lf 3691175955) (lf 819741998096760862) (lf 828744800714293270) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 98964502642704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 1008900880974069804) (lf 5973385289) (lf 5973385289)) (node (lf 135256306679992) (lf 1130531060825522212) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 15100797085) (lf 819754099167117364) (lf 8707691956389057855526) (lf 15100797085)) (node (lf 12819292335) (lf 7527082315773431414812) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 900818889976905780) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473695) (lf 1130538759688732742) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 114358336815112) (lf 13355835527)) (node (lf 95119232770189) (lf 963882483530252364) (lf 1062977069367787624) (lf 95119232770189)) (node (lf 7181279307) (lf 900806795349000222) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 109959619133512) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 98960543219728) (lf 936838892378947604) (lf 43433863667727)) (node (lf 134702591025331) (lf 86865713807376) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045637) (lf 116553870327848) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 138002669076492) (lf 16309182643) (lf 16309182643))) (node (node (lf 963857191810515078) (lf 95668450738216) (lf 9076861016248450646038) (lf 963857191810515078)) (node (lf 516147) (lf 138546787123216) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 819750794927980590) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 1130531060959739942) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078338053) (lf 1008913530995081268) (lf 891813893100847160) (lf 29140078338053)) (node (lf 1663171) (lf 963856087936139292) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1135006070600597556) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 138005219033176) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 8707529810309797806088) (lf 1597575)) (node (lf 100617059360903) (lf 1135007169977540662) (lf 1108015262517346412) (lf 100617059360903)) (node (lf 47834058006599) (lf 963856090620674076) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 1008906378532208694) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3285391) (lf 792724803277864972) (lf 1138699)) (node (lf 11142112669538808283150) (lf 8456355907) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323589) (lf 963864884028997672) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 116556688949326) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 89620666974236) (lf 1044916484390453268) (lf 12013723795)) (node (lf 65424767508519) (lf 94562295316496) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 810742496161595436) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 1130531059751780372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 810742495423397932) (lf 828752497295687716) (lf 253979)) (node (lf 1548349) (lf 1135023662652096528) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1008901980485697582) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 1130512370469748792) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 792724803009429512) (lf 4630814725)) (node (lf 57727112224777) (lf 117653516058659) (lf 1107986671322464312) (lf 57727112224777)) (node (lf 57730333745223) (lf 774706002561171486) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 954875276826345536) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143965709) (lf 3252619) (lf 666610816082149390) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 117656200593475) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879339946054) (lf 1008905279020367912) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523735143) (lf 1130485978969063432) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 963859940924637212) (lf 936839992024809494) (lf 117110136283283)) (node (lf 135802102669479) (lf 963865983540641808) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1008900880973955116) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 747687708499165220) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 95668450885678) (lf 8707908128071660404772) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 85770363011100) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 98961281515572) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 1130531062973005892) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 8707691939896383438856) (lf 1543626759)) (node (lf 24741897609229) (lf 109956397858883) (lf 1044949476047650886) (lf 24741897609229)) (node (lf 128107132035269) (lf 819742002056183838) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 117656200593472) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3441023) (lf 1044949472289554446) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 85766202163216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 138546787123240) (lf 16309199059) (lf 16309199059)) (node (lf 24696963180) (lf 85221278679048) (lf 24696963180) (lf 24696963180))) (node (node (lf 3691175943) (lf 900806791725080606) (lf 936856484699471894) (lf 3691175943)) (node (lf 4362543159) (lf 100060793061392) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 954857687458938924) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 1130538757407031332) (lf 2072827) (lf 2072827))) (node (node (lf 1835166) (lf 107214463828020) (lf 891803991590617126) (lf 1835166)) (node (lf 1441187619047702584) (lf 810733703289798684) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 9298077846437966217268) (lf 15101321425) (lf 15101321425)) (node (lf 3195173) (lf 127557308735592) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1098992667415445512) (lf 1122313)) (node (lf 130304007577765) (lf 112158642372643) (lf 1099008065410072684) (lf 130304007577765)) (node (lf 15772262603) (lf 9298077834343338311710) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 963880279876485192) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 4496818192) (lf 114361021661204) (lf 96217938911371)) (node (lf 103916265447589) (lf 963857187447488528) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 8456355880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300533) (lf 1130531059214909452) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1543675913) (lf 107214597963816) (lf 936839992964333604) (lf 1543675913)) (node (lf 417835) (lf 954873077803057168) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 918829986595995694) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 101166881374235) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 98966986276916) (lf 1071957878195994680) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 900805692616146972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 954863182198341686) (lf 1925351) (lf 1925351)) (node (lf 3522861) (lf 1130538761970434152) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548875) (lf 3391797) (lf 1130538762775740532) (lf 548875)) (node (lf 810742502000967812) (lf 918834390481076278) (lf 108863463030854) (lf 810742502000967812)) (node (lf 112713432342661) (lf 7822338307344378200092) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 900819986267308086) (lf 1925315) (lf 1925315))) (node (node (lf 2751602697) (lf 3162467) (lf 1098953083654438920) (lf 2751602697)) (node (lf 130304812884133) (lf 116553870327875) (lf 1099008059235991640) (lf 130304812884133)) (node (lf 59928551661581) (lf 8265096195010743402526) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 1008918473160114252) (lf 7315742797) (lf 7315742797))) (node (node (lf 95668115988618) (lf 116553870237712) (lf 828743701202665492) (lf 95668115988618)) (node (lf 103915996881045) (lf 100059182333968) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 6641611587432091074604) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101521842143284) (lf 137998239465486) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5973155863) (lf 5235040296) (lf 882802294994272292) (lf 5973155863)) (node (lf 2056381) (lf 954875276826345488) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1135002771931004974) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 16846028976) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 936831194992132104) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 112155286831139) (lf 8560181064089500958776) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 819741997224230942) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 963870384271835190) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3482023) (lf 936849886958518284) (lf 13624254603)) (node (lf 97318524510375) (lf 1135023665269669972) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 95662746484776) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 138546921832526) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3556941843) (lf 819744752848519196) (lf 6125057705276382412822) (lf 3556941843)) (node (lf 65425170161703) (lf 963864884028997648) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151174) (lf 819749694476828716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975260727) (lf 1130494776001740822) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1269899) (lf 94563235029036) (lf 891802892078989348) (lf 1269899)) (node (lf 4094074925) (lf 1135030259721961488) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 8265105211006091182126) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 1130533261190987832) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 8707610875103090622472) (lf 10000375941)) (node (lf 1400875) (lf 123156241842240) (lf 8560181070686570725444) (lf 1400875)) (node (lf 57729259970569) (lf 7379481342685233922078) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 116553870327872) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 936838891976294414) (lf 81000834017446539126980612)) (node (lf 1450156) (lf 123156242088032) (lf 1450156) (lf 1450156)) (node (lf 123709085556937) (lf 918834384642424872) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324303) (lf 96767426232328) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 810733704834072708) (lf 89620667678748) (lf 891809493309505558) (lf 810733704834072708)) (node (lf 135802505322663) (lf 98960341893136) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 918828887218683948) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023657) (lf 1130511269615927332) (lf 2023657) (lf 2023657))) (node (node (lf 86441664369572064459407374) (lf 954858789453594670) (lf 1044931881714122790) (lf 86441664369572064459407374)) (node (lf 8523358271) (lf 774704906270769180) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 98964502741044) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 108857557303323) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 8560172030501967134728) (lf 4765048839)) (node (lf 11068532865973856059428) (lf 109964250038344) (lf 1071965570348023878) (lf 11068532865973856059428)) (node (lf 936859236700815496) (lf 963857187447767070) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1908841) (lf 7822338331533634011208) (lf 1908841) (lf 1908841))) (node (node (lf 43431850270731) (lf 13087260707) (lf 8707908115977032499214) (lf 43431850270731)) (node (lf 64324987297813) (lf 1134992876326060048) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 963880277192015912) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 1130533257969762312) (lf 7852679251) (lf 7852679251))) (node (node (lf 118208171532435) (lf 963859941058854942) (lf 1044949472826425366) (lf 118208171532435)) (node (lf 12416639157) (lf 100064014286864) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 1135001672554086444) (lf 778315) (lf 778315)) (node (lf 14020088513050675216444) (lf 828753601303609382) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 417827) (lf 98961281417251) (lf 1107999868683468838) (lf 417827)) (node (lf 1597507) (lf 7822239228152575868956) (lf 1597507) (lf 1597507)) (node (lf 1843409) (lf 1135006070466002996) (lf 1843409) (lf 1843409)) (node (lf 3162407) (lf 138004682899566) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 936826796945555464) (lf 1138821)) (node (lf 8412526040113556504708) (lf 954863182198259747) (lf 129756332163180) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 954848888547295260) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 900819989488533558) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 9076861008551869251592) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 117660831105102) (lf 9076861061328427384936) (lf 8707655931444491223180)) (node (lf 12249124504285601153036) (lf 963857190132301854) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315693613) (lf 954875279644983372) (lf 7315693613) (lf 7315693613))) (node (node (lf 149534722342920) (lf 123151745310736) (lf 882786896731209748) (lf 149534722342920)) (node (lf 9002857885867424759972) (lf 5234819088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 783720898397323308) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576213) (lf 1130511268542185492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155849) (lf 138549404860456) (lf 1044931881579905060) (lf 5973155849)) (node (lf 1466539) (lf 116553870327824) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 9298059828740921819182) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 138004548419692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 6125057697579801018376) (lf 2483101701)) (node (lf 22542605918217) (lf 10939383872) (lf 1044949475108126776) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 86866653413406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 109956397858880) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740152582155) (lf 3195253) (lf 1107999866938638348) (lf 24740152582155)) (node (lf 105015240155279) (lf 116556688949315) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 95665967710248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 1008923972731666518) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3556941829) (lf 107212853215260) (lf 936838892513165334) (lf 3556941829)) (node (lf 93696104730989123407855638) (lf 810743593928343568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 8264961094718503436332) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 1130512368188047382) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020038606868) (lf 963864889196724268) (lf 1044949473765949476) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 7895918118056491204636) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 819754092523339828) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 891820488761327684) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 96766150770696) (lf 13221666949)) (node (lf 11611234443) (lf 138549404860480) (lf 1071971073677705284) (lf 11611234443)) (node (lf 12101532535098123517960) (lf 7527082316872943042590) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 6912794663) (lf 8456355904) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 3441021) (lf 96766553423886) (lf 112711552835723)) (node (lf 7717937171) (lf 138546921832515) (lf 7717937171) (lf 7717937171)) (node (lf 15034097868) (lf 100064014286888) (lf 15034097868) (lf 15034097868)) (node (lf 16040935654) (lf 882790748243132424) (lf 16040935654) (lf 16040935654))) (node (node (lf 954862087519248516) (lf 783715955963707422) (lf 7231952421693516349462) (lf 954862087519248516)) (node (lf 9076653869361651925142) (lf 963869282075574288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 918828890439909420) (lf 5973401673) (lf 5973401673)) (node (lf 2007225) (lf 138002669273124) (lf 2007225) (lf 2007225))) (node (node (lf 12819095695) (lf 1135002771931029550) (lf 936849888703348774) (lf 12819095695)) (node (lf 4228243487) (lf 9297942725255005323292) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 7896107282434980642868) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 1130533262130511942) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 8560181037701221892104) (lf 13355786375)) (node (lf 97318390292645) (lf 954875282128011340) (lf 130855843250264) (lf 97318390292645)) (node (lf 1044949476249731208) (lf 900806792127774750) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 963880277192065096) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 10939072528) (lf 936831195797438484) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 783713199668314128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610181) (lf 954875276826345512) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 1130484879725854732) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 1135014319085289502) (lf 1107999867609726998) (lf 118209782210711)) (node (lf 499755) (lf 116553870213136) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 7896017207143898185774) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 138002669289510) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1466531) (lf 963869287243235380) (lf 8707908129171172032550) (lf 1466531)) (node (lf 680003) (lf 918820090991345692) (lf 680003) (lf 680003)) (node (lf 942147) (lf 8265105214304626065460) (lf 942147) (lf 942147)) (node (lf 3309863) (lf 138004547862616) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 6789068426640514777096) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1008906383028650038) (lf 134152230699096) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 9298113862040845713436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 918834387998048310) (lf 7047258149) (lf 7047258149))) (node (node (lf 109960357789828) (lf 3309929) (lf 936831195260567564) (lf 109960357789828)) (node (lf 1433647) (lf 138549404860494) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 900814488306286632) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1135019264740130892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 10939777040) (lf 1062963871201722388) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 783720896249823248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 810742495222071340) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 138002669142036) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261056277933637640) (lf 13087260712) (lf 1107982276363206692) (lf 1261056277933637640)) (node (lf 2056363) (lf 8456355856) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 918829989951537198) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 135251742384246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 738665111585325064) (lf 4630618117)) (node (lf 57727112241161) (lf 116559171977280) (lf 1107999869891428408) (lf 57727112241161)) (node (lf 48933166964805) (lf 6715389548831227346974) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 1135017065582231616) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740152582149) (lf 3342709) (lf 5534689832924518449166) (lf 24740152582149)) (node (lf 8781505959783715651750) (lf 1135024762163740739) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 43435743043599) (lf 918833285130780712) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735147) (lf 1130480481410842632) (lf 8523735147) (lf 8523735147))) (node (node (lf 83418980840616371454885892) (lf 954852741669879836) (lf 792724803948953622) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 918829986595848208) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 94563235004460) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 1130533258909286422) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832345237) (lf 94566456254508) (lf 1107999868549251108) (lf 14832345237)) (node (lf 16980091061) (lf 900805692213231644) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 819754096684089396) (lf 6510338127) (lf 6510338127)) (node (lf 3424531) (lf 107762542116932) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1543577607) (lf 3490127) (lf 936849886690082824) (lf 1543577607)) (node (lf 15771984011) (lf 10939777088) (lf 9003074065242245660740) (lf 15771984011)) (node (lf 128107132035271) (lf 7527091324072197799966) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 116556688949312) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 3359103) (lf 828740402667782158) (lf 112711552966797)) (node (lf 12282388627) (lf 783712100156669968) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 116553870213160) (lf 5839167571) (lf 5839167571)) (node (lf 16040902830) (lf 114359612276744) (lf 16040902830) (lf 16040902830))) (node (node (lf 5838659603) (lf 89620801388574) (lf 8560117995003019984918) (lf 5838659603)) (node (lf 1515577) (lf 100059853537296) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 1135001672419491884) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 1130533259848810532) (lf 2056315) (lf 2056315))) (node (node (lf 1294492) (lf 98960341893155) (lf 8781478932684030279718) (lf 1294492)) (node (lf 12819292319) (lf 810733700068573212) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818524) (lf 918833285265195060) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490079) (lf 13959364635) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1044949471886901256) (lf 11208417415)) (node (lf 130303739125925) (lf 1008918473160097859) (lf 1071984268622545000) (lf 130303739125925)) (node (lf 5167996939) (lf 918821190637289502) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 954873080621727816) (lf 16040960235) (lf 16040960235))) (node (node (lf 81604190059559036492267526) (lf 100066497314832) (lf 738671708655091732) (lf 81604190059559036492267526)) (node (lf 99517816152213) (lf 900806791724777488) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 117653516173352) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 85221547114508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870386419851410) (lf 98966985670696) (lf 792724804888477732) (lf 963870386419851410)) (node (lf 516139) (lf 8456241168) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 7896026214343152943150) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 1130534359494672422) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 1135006073083625524) (lf 114361558761528) (lf 55528894341157)) (node (lf 1728707) (lf 1008892084880932892) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 900819985864589366) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 1130533264412213352) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 8781316786604770230280) (lf 1204363)) (node (lf 127005875364007) (lf 100066497904694) (lf 936856486981173304) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 1134992876461064220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1135007169977630774) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3375473) (lf 6789149493632830849036) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 13087260750) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912724033677) (lf 1135001672419213352) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 1008923970718318670) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161207443) (lf 107212853018652) (lf 1062930883168370708) (lf 14161207443)) (node (lf 65424767508503) (lf 900814488306286608) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 7822230229749414133804) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664330421) (lf 1130533258775068692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 221203) (lf 819749701120606252) (lf 8560118002699601379364) (lf 221203)) (node (lf 4362575925) (lf 116556688949264) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 1135002771931119662) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 138002669436984) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3375433) (lf 6789149491433807593480) (lf 9463472261)) (node (lf 57728185999369) (lf 117658683621440) (lf 8707908139066776682552) (lf 57728185999369)) (node (lf 48933166964745) (lf 7895981169550786134046) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 963882476215304256) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 3277175) (lf 6789077437138304417806) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 117660831432790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423038629232654) (lf 1135006070465789992) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449927727) (lf 738675560167014408) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516339626117) (lf 963856087936163868) (lf 8560036930209727168534) (lf 99516339626117)) (node (lf 135802102669463) (lf 1008901980485435408) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 1135001672419377196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805995245751) (lf 1130494776941264932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302559) (lf 918829992434565166) (lf 9076861023945032040484) (lf 1302559)) (node (lf 1564735) (lf 774704902110019612) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 954862082686713908) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 1130533261996294212) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 8781478916191355863048) (lf 2617368583)) (node (lf 59926403964965) (lf 109964249645128) (lf 1062963874557165638) (lf 59926403964965)) (node (lf 114912455598217) (lf 900806791725056030) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 1135030259721961536) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828892453707914) (lf 3473791) (lf 1071971070053826574) (lf 918828892453707914)) (node (lf 1482805) (lf 918820090991050768) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 8456241192) (lf 14295916691) (lf 14295916691)) (node (lf 24696963176) (lf 74775045799944) (lf 24696963176) (lf 24696963176))) (node (node (lf 5838659591) (lf 89620801503262) (lf 8707745990788493377558) (lf 5838659591)) (node (lf 3825655849) (lf 954863182198259728) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 8265105209906579554348) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 96768163627035) (lf 2056435) (lf 2056435))) (node (node (lf 1835164) (lf 900818892459933748) (lf 8560181054193896308774) (lf 1835164)) (node (lf 1441187619047702584) (lf 819740898383806492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 918833288486420532) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 138004280246376) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1140924423) (lf 3473761) (lf 1107999866670202888) (lf 1140924423)) (node (lf 103915728511117) (lf 112161125810252) (lf 1108015264664830060) (lf 103915728511117)) (node (lf 13758980235) (lf 918821193858514974) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 1008916276150272072) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911367) (lf 112155286593552) (lf 96766956077076) (lf 96217938911367)) (node (lf 103916265447573) (lf 1008893184392282128) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 1135023662652096552) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 1130493675953225742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825393685) (lf 10939269160) (lf 747687704002871332) (lf 3825393685)) (node (lf 94905178124558540946620442) (lf 1008916274136809488) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 95662746632238) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 101166881923128) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 98964502765620) (lf 1098979475960266808) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 8265042150715703230492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 963870381587300406) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 1130537662727225452) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p35354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c1d08d2281bb00fc048801701b905de0bd801902ed503e0f48049040d1ace08b81468d5f1acc2fa86aea81b131c2d184b28ff7229c3fd47fd904e1ff2a05c6410cd9502631b820ea80f14042c4540581460362a01c3d50695500608b8174a46748bc91986d924614ffe07986c521bd4b36151875b25994ff640c889883f7078401a826303f54fee08b814ca7f3050c18853f7814603729fad20f24221b64906422b8cc208aa9f9c105049e028c14953f187e216842d18418a7df173429c53ed865e4fae46e8811918620429f4c4dd0ded22be41a88c7115d4f9e0518102a7cb0bcc0a353e383da093c01353e1803618329efc3eb083d4f763f088b3913a22ca9edc2d107354f660278148a7af07ac32e860ca7ab4b3c3cc53d3a59e22429c5c01927154f467d582e11e412176461885ca5831d6496053cf808a105a9e6c60d0ebe1bc42c453cb83c200d430b81fea793002c3ed88c50ef94f1e1bf881b11b22052465c8cb0f1b1e3443d85d4a78b0e943b243ff87d20ffa849c035007a424a2c3c8c5106515de2bb858709554f0e0f081fa8ecb1d643b253c180d6024a9dfc75907561d92376c75f0dd91f7e3d187de8ddb1bb42c453bd85c2185c01c81fca7771854221866ca773045c0a440e187b21b5206fc0df001e03829d5d3ab0ba94ede2d3840309554ed60ce83cb02b2070a9d9c19d079e03d40e2537d87864df2387c71d0e1e18329d8c3af0d2e1da29d7c3a50b2216d49d6c5d727570f84248c8811106208a246c48d0abe12429d4c58d0aa217429d3c75d0b521c4c3b653a58b361a4496053a38a56053e3c787d28297052c008814e813707a402186350606083204cc09b001a02623c1c04f08251e0600587830f014e8633e8482886701e4219539f8bae1dd49ced2b110f14e6e43e87bd91861ef2219c3f30a6e197c21953998c5210429cbc61703f54e560f5833b04514e4e27f85050b114e4632b8228a71f07ac32b8226a71b1ccc2f4866ca717007c081538983ba16940eb538785b20e6a9c2c5a7095d4e0e38d8754a7030b441a6537f809e05329bec3a507c14dee02793798a1205329bbc8c511214d4e0d09352a6eb045c0bc53738bce07729b8c3a125514dbe26d8588a6db18bc2518418a6d74d9c33647898f1222d29b4c5310b114d9e3ee8892a6cb11449a753638c6e014420a536190ee20ba080c1c902e6007c08047dd918e1f729afc1c9020d4d7622b935b8caa4d3a9acc11907354b2e026830b02991f960e492ca8f171e2c3f240ab834e02aa153c2a9054e0e6a9abc89d10d54d560548102a6a716241c381bc885b0fcc2165351a66211aa9a7c3f3085d4ce60f59338a6870fcc9a153398452195c331846a8f9f4ce43e7534d8d6a0aea9a5c4bf26931e443ea53478c621ab2965c103003e05ca42ad2cb10a94d1633b86cea687198c21753418cc208a299fc11d02e54cf608b8172a67706a40ef485190a24ce646c8878a66f050409d8026a66b169c28653338cbe4cc61f98432a65f21942eb532d87e6198c219532b83d6198c11553298b46131c25553278d061b723d1c8bd0f454c7630a931ca64b2364428480b8b4612aa3cac79510154c8e463882aa643198c114486191b2218298fc7c510f51e463c888548ff323343fc4865a57e21ea431c88310c91e3e3c788629027219444188128fc720bc43b87e290d320ac46388689013202446187c6a55717c49558828a63b186c3704005800a000430a83ff0cda4c6e41588c711254c660d181a70205235e46b86dca62f202446188cea62b196436753138bfe181436753118be617d4367530f8f96234a986c6c126061b7c46bc8d711b2227a985c145081e1452984d2e30d262344983c6dd114b1e4445252e3875a4b8a982d2b111914c0e3ad85c30d821dba980c35525ff0e3c15f52fd83da07bc1cd52f98eb6170c1e386c125f20f7a97dc24d05214aa63ad92a8a5f34a943ba52a98d824aa297bc47f0b114bd63ae83bb0d4e1db296ac75925a94bce0078102a5e301c408152d787824b5a977c7910f5e0432976c81d0f8b23343e247b1a55e0f723c9c7930f614bae40e8807919a201a974c3f507ee1622973c4d70a554b9609286f90a1d4b8e2cf86930ed14b8616892dca5bf0e941d18c00a5bb09341d9839aa5b7066c2cf81aea55f4afc40e47978eb20ebc34986dd113e22843cb878d10a2232c3b4855b255d4b661628290a5af0b2c19752d58b3e1d9a969c633082d4b463ed92cf918a1f9a36bd2a507c51b5636a85fd0dad4ad662f810981e24ad2083c107002e0422443c8e307ba20963ca882490071e54401477f8efe221c2f852cda5921dd2965c8a711bd4b2646f8801914e2002963c6c504921b74151889f0fff23643ff52c5822e009a961c4db0a1d4b0636e876911424afe46688caa57b01a408152b58eb64ad295dc19d078a0f840e292b990364ade46c87cea56b17140ce86c107a61dd40e292b391c21f5e44187d6a563236446b52af8abe130a956c5f111224aae4628886a5530f1c2e18775254f0f84952c8d711b2206a951c3a303360f8405d882303621f2e3c987caa543066c05d81b1253f043494ec7c5119a1eaa1f2c5b70bad0f8e1f2836b07c54a6e0cd8593074606ba94cc19d0b760f140e152978d8a1b7a2edc47d095117662ed855b0bb14a561ae83c107c5) (ReplayFast.packedGroup 6 0xcec435485ba33606348d6481980da216a3f8c8190fe11e7e11a879e90670f640ee47e783c60fac3f388330432512c210534180da51e2979c34902f146ce02093c0a06b11fc2574335866a0e6a460c091117b003c082486b80ae20de0bc801101211e9e01d93bb263646c2200d3d30cd908a60f58349268103ee9798090813b1e0441a405784e240d4200823f2336027402d8057234902761389035080208dc8be823f2336027445d88c0813b09c481a8401046e45f40f5823f2336462c8d283eb0c8211041148517084220dc45e87a7013a43d48d68185225e0cec03b9395267a088c32e81bf052e0aac8d990c70972021c07d409da06a09c48d2864107d611041148517084220dc45e87a7080208dc8be81eb047e466c8c58f4f1e9a21ac897833b00ee4e54111865d052e0aa415591b3218e12e404380fb01f206fc04e809f28264cfc84d8369054e50c41da80d8845309c481a91a50882100411b917d03d608fc8cd918b29220cec03b822904461974155938d2366431c41b84b9117a1e9c8c58271206a100411b917d00ee07ac11f919b0676088c15590c705520a5c7a78f4d02ee05e40df801f0022047407d82a70216426ca1881b901b12306a28912e913307ac1148227066a0a9a435c17d2069216e0f5944e880340d41388401089246b23cec4f9083f21ec20bc8cd10b5100681a936d22fa0164138936d22fa190c20b83f3083e145c8d69035296a43d4a42912f0a6214dc29a8079236e230418c933d0802468444c8895112e227443b886b0f3a0724863941d286e06cc27481df0b9e1562200c27107d2185401893bb1126225c463887710561e740e48401218e13a4a56536d882e4f3c8d69439206946c61f48615283d105e20f8517235a40d41388667234a11b41f5864100b6108441d8877112e528c0c591b521ea502c9dd860f23420fc402784169133013c1388f4f1e9a19b4a12860f0c2646c48da850908324db4a2b441fa35a40d413893cf2922107c8db863f27ca045ca5b807911764dd48be831903c6016410c87f1103222649bd54b784e2107c8db91ad0cce4694236942f8a36339a9f2d035285e46b220fd491279e462c81a8f4f1e9a0cfca5a90f5022e4dd40bb8017001a014c03c807700e2072c8d2917d218e107ca0e81b327ca50c406c54b5a35a062c81a54b3a5da0f6aa53c3eb294d501e0d981de8a0f141ca0354b1897239baa57c1e30536085aa36c3e9080150ee0f182188f3f078c321946c8da7078ca45829b2875107e0f182710c820fac3cf879d103221dc41e88990fde107c10b8297284a46c436291b30cb21b4aa56d437283b426ca0e94ab8216023a115c07703d60d24115538d85560ab4863948b2365230632181e304321fc440c889911824e32a1cc8bb287152a60d98146a6f74eec33691a10c2646d4182937a917707ac45d54a78a3a108202bc05900ae07ac8be405780b2015c8be912f11770cec45d54a580ea4cc23c6c78d10b5528e309940aa89f1984a2754a18cf21622996c07b26594ff69fe879ea8b714cca2d488f8fe217c440c888ea93f0fcc03c8537086152762d3850e882f142420b539f8b724e7aa4dc6510ce5226e463889aa933524c8d054978c3e13dc3825495839205d2a32c00f28c9524e0228092902b236440a837ea92344bca42d451206946be242946884e346bc13887532909523e1d98314a91b035c0a45477897251dca455485a3364f3c0359485225d4f3e8cd93cf2069522e32384b927bd52260208092885f0fcc32a845b085d521e0f588baa8a71ccca2987f0a8fb1cf41a8427184e240d48d787530a294e460f593908a2b51f48cd45118a2215c428a5485830e46b2a41c73d0a7d52060c0947aa8ff0fc420b547da35a0634a3dd0f528f30104048547781f251d6a0a8836a8e715fc2bd8538a8e300fc048546f807e024aa36c31b043151761f8804b28b951ae17f82f307354aae33a92aaa8d306cc06d54678366075aa32c1c90205518e155938ea8c318043018026a8bf0fac194941b287e50aea15883aa8bb129c20a44a5894a12642c4545b8a5e1622a2cc2970209515e24b8588868f016ca1a434386860d1c1cd427184e246baa2ac4530ce5514e40c88c09113231c44485f0a88f07ac11447898f1220ba45cc8c5117109c68d6818f288d029602381b3014a09c406c5451830a46b2a27c33d045151361f4803108011b4e33b86d2a897145ca24c31902f1511e3a9919aa88b09541cd54438062508aa20c1e30c9a0ca410c543f83c6193c10c543d8cae4e52a1dc83b2856085aa1cc185225d50de0d98047277150d61f5864b0a361082a19c1e3058a0a5c10d83290e9246daa18c27f04e20e6aa17c18b21e950b69918834a85721dc3f7542990ee1fbc10d9427852e0b12a12c6110cd9508e1f4861f09de10029e7c18f235915061f98455279d14fe29f85790a814d0e03d9342a843136c29e46eb8dd618cc306541f89e21002969c3f125a54c861949320a83b00bc015909aa837192c2928420a833011c00f80a527ca0e6aa0bc8770f390d4e32f806f08610d461a8838906a54ef60f093bca643078c99047eb81ee1faca0ac8bd0f4d504e008800d02e550460068174a643190c031821888570fcc215431780ea10ba189c31707060c4a45dc07b26411cc62f887311112231c45d417b874a)) (q (ReplayFast.packedGroup 6 0x50fc2e78099086a0c641b483050ab24a4c277925908be49faa5cd4b903b952fe0c39240a97301049bb91f10c9e0a54874805d20064004a3c8099003210d4a53883d0fe2061c92082c503be0b1c14b83d9049a0ee40d9821b057e0a4c1cd831926260c0416e429580d20244a5c91f101320a5402191bf04624a3ca5ec46324fd52e603482ab118146ee03488b58086024214ac069251252e48928295251e22d48f894bd24b200ec278889d001e010c8df8623013201a421a845b28da46ec93454bd808a118404a54bb84b60b1a14ac295251252e4892944b24b201a443554b980d251e214ac63b0c860a548f854b788b249fa8ddd1bb105152d600f814ca8b346fc30b866c905700f4a3681fd09d220aa259c643046e085a256c4ad0ae612caa24d2cf237646b400f9448a377193c03392cf28b2085a898d1310a3a46eaa56c3d7069d529e03294a6a257147489554a38baa1ed443d549f85a20c32a4cc2550c19524628f8732a9171c6c38c8418a90b0cec0bb54818a1210628d5c5fd0d5144b68d5912ca8f71c6c28554658b9e0772893c51d224d518e1eb81dca8bf01bc048545da6261d02a2bc403029151463e2929aa89f196c998479f80c61e7aa1fd427043550f62d0850ca853185433654198b4612a2a0ac61504315026309866ca7d3187ca3640f9a31a147c8cb400b801603e29f2c045279f18a420a53bd85a20c3a9d9c06f012546ee29291baa26344c428d9134a7630b4c09152e3a5c64612005d41500154e962d393a18a1a15fc255539980da4b5a8d5c51d0a3e46aa9cbc415082618cc28745eb83c60c6c3cf823504321fa42f58780a5a71424969536380de10b2995c47f01553d267a48f4b0b114c061ea9300a6174adc0e153098c5e105297ac651262219ca971d18f046a45da96bc2ad0cba089a950c6630861236632a8430919b069ca0c48c78eb24e92462c7592611230e1d692a0917f011c9e746d38c8e1b4a080c07102011f9603887e484e30fc413848a780e6025244ec0690121216e03b885a911b10f4a5146eb87e21baa445c06728bd220e0f0939691031d649d848778b4e4c2a0d7c19b035d07060ce81c0838b06740e241f983c207e20ffc1e103fd07f60f081fc8363066c0d841ab833606aa0d6c19b03590ff61f483fc90eb0d6496b41c7833a071a0e1c19d0385086e0f1821a88430fac210421783c6085a10ac1e304291dc63ad87708eef1d6c3bb47738eb61dca3b7c75b0edd21ce3ac92e28ecf1d643b347698eb21da23bac75b0ee9209e22193e48fb3209c3ec47cd904e1f323e0c8270f811ece41387b28f6f220c3db48719106220242bc88310ad2136441884c88f721dc23d478790ee1e1a41dc8771075212e453884a9087229c42147f5914e1fd23d7c8a70f5d045646181148fe7230c3f947b5919a1ed21bfc8cd06fd1e16466878490932334424481791b2205a406c8d9101921be44e88be8f43231c3d0477d918a1df22f8c88d0be121b644585f08adb21d42b6484590e215b240bc86d0ad91ede439856c8f6b21bc2b6447b908a11ea1bfc81706fd04563db81148f0b1ed408a400b8f0a002a3bec77d00151e1e3c3800aa5c3181435552d58cb610aa8dbc061291546d60359470a35b019ca1f435387e60d4a1a3c43f068d0c5e1f98316a34b07a4a0451a18ebe4fa20fdc61d03f5424e01c9092a3370fd49d0518b8b8a4eca8bec23b27791e0e1f88782a25f0fc49cc4123834a048a37bc75f0ded09660f68258844f07ac113422583d60892241c3f5090506f60d081bc841f07a4107420d83d20832104c1e90411082e0f4820a844707ac111441387e2104a20cc3f108311a063b0868088630fcc21842dd83de0b72273c3f709cd081e0f4820683a7068c0e9476d8eba1db2863c3b125a910561f8841488230fc4208422980ee08a27a7c65f293d3d3603b943c916b01cca31482f80f64caa40cc3f126c51e9e2d692f484e3127c20a405784e2469440c8057225e01ac03087a68a2b136c29c427180ae44bc035827111761452138c057225e01ac13887a7a18e51940484271a25e10cc8db917d04e21e9c8c582352336015ca278455234246b421a806b00be51ec138861500ae44bc0358f4d1e9e4f942789429105e0c64048887728260da445a81cb05be4b8417a91b50dca1c12a14c2710c86078c9f29429105d1e9e1388057289e11548d091ad086a45f4321912f00d61e9ca3d544f8132015aa25c4430f4d50e6389877a8433190c0f184010431507e17d839a852b01b40f582ab044d0a3e1478385052944be8d68057283e01b4a40912ea86711549a7541fa25e015c8be8063103201bca4091aca363110c8d8541d8cbe4d3aa0dc06f269d4f9601d91b0a79f06cc0a3801f01b14e3632d934ea6f719dc354537780da024240cc05704e2199c40c912f00d60264048804508c94db602090f48fcf19043f39377281520668d6918b04e2469432083eb087a1474210883b10ee1fbc0c3919b28662062979c62f28b94b8616292dd058d43d60358090a1370f54970481984e2469402b917d00da206421a8439293120668be881900ae4d0487a485b822e4bca415c2df0299206602b917d00da09c442d8819106a231c41591ad28e2426c01991b1234221ae02280909033015c40c91b700da09c48d2864107d61084a0d8517225e) (q (ReplayFast.packedGroup 6 0xc2c284820f0832035c0a55175a9e649fa892d1af009e03148f890e9052a423ca4d928f046e190c8ba92d32526184c9448449224945d606291f1052a423ca4d928f0c8643a411b843520061e6496780552876505c44b917528ee49028bac0c523e2190c14a908f046e46bc027831b22ea19b408b86170c2646fc949830b26f151de06291f1052a423c874949b251e190c11b9003282e225ca3b866ca937526c22e927ea93718a4a4d80a4a957206c1f054778c1e185c30991bf2526014446648bf8c6e22faa34c04d29dd20ae311882a8ddf1bbc16e51b18c6e01448d8539580ee4e52a2cc04d0c6a0c2c10640c5818a48729b9c04b08254d7e31b805108314a46053919aa00320741ef483ba2ea0a540c1908e818b029415686d4814b031405290e8818b49fca69937322e90296a3b928f200246fc30b883b014a42d4948863d018a0a5484791258f42400e01580552955400694494d322ea0a548479291018a40048f880591076029485a828521d251643cc92cf28ee4a3c259829726bd4006a2c94d322ea0a548479003200201dc90e912524b20144a6e9468a8b3534c8ba8295211e516402c805523e243a414a908f2512063c920833b0fc95166a69917510760a5484780a5216a00ac062808f021649fc874937383924dca892d417112e4a44a3b928f0c7a03149dd48cd8606083245fc05128fd20eea3b928f052a20ec84740a5a8ee4a3c14a908f014a20ee22492888f43505c44b866c814b49fca3b928f014a46fc30b94db107649a40628295211e534c8ba87a128b24964a708047036650dc35984e905be20c4a3647a18bf60fcc14a908f200601e4944818b031e449492080470366045c0a3802703ae0bfc0e588cc814b0a5484794e1243a400c800827b0366029445f830705ee1e841cd91750396075aa6dc83b24d20a54847802f006246fc92c863728b249faa34c18f248151662288270907720ec02391afa9b6449241dd29128ee4a3c31e80c5235e43a48db883b112e4874a2c929128ee4a3c31e80c504f6082c307866ca35f028c14a908f235e00c40169259224a51a424f927ea35f028c14a908f235e496493f849f28d253828d7c0a3251251dc9478615252218f406294f5104e0ffc8d79124a9eb4c8c44993baa9e718a422e8270a9e3013c9694271809609c2422c84b1089535e31494d6a80b06cca0254ef8c5653b6180820ca9cf0b8ca7354eb80f24d6aa74c62307fd0a16324802b02160a12a73c62103f9538e23e8680a9bf0b441a75477852a423c3a99476a7ab072403893e6913301ec44c42858536023c9ea8216818b4a4414280c4a96f11149444285850a4a3c14a908f296e47c411791bf009a5382a6dc29529be423aa5bc295211e534414a908f1e9a51de920818f25110a160068295211e08dc11f823d23e2490490e91bf00a201340249259224a42d4223828524d2016ca5b91750676088c14b82ab21d2027c0859476850b0a54847823f248208dc8f888bb02fa45d2062d291052a423c8019001050a42d406294e3237e539c9478237047e11048f89241243a536c93454e7a9c646fc3159289086a0a54847843f24d2539632a8672a9c70a548478435047a08bc94791f129c649a403d935aa9c70a54847843f2511031614a908f018a4a3ca7191bf045e08e48f892411e9a5346a689174a9c70a548479003200218ac10687a122ea53948f8823329c64902a72c077287d538e14a908f0602538689294df83164a223d0c295211e060c0be924106024492062c295211e021c0159003200208dc11f823d23e2490490e91bf29ba006403d807700e649a48ba90e902fa027c8db9125106a0c043d08207028e096c0d480c4a9bb0bf444c85f3041a082c178826f054e0e6c19c8222a9b701ec331889905fb09e417e8206a9b34d7493f54d788a61052a6ac663044d0a1614a908f050a46fc11e822f04724a3c8f892411e9a45d4a69c295211e53460c29288850b0a5484794d324820a148f8823729a1534e14a908f047e534690e928f04f652f2142d00320024874142827b0416503c2f985f505e222641538017044a096419c839a850b0bf414254cf8c6a08329b3c03d087207f49b3940aa99b0b441ea834ea99717cc9a754c98086025aa63c5f3041552f6315820a89e300f431184f105c220c6418878b03f90a5614a921c89e313c4a364285850a081aa1fc6570c5646c6a238227041a426c10545eb8c6e083214ad4bf24fe4a242f591f100da532492c943f224a531c85a8033052a43a49cc9291297a49a48db8835264613c48d8946d251e183c32b84630ce55326022845f0129531e2f591f100da51c2a62c637041552f693f8459013117ae2f5928f297a0262a61c27b041510be037842ea96f060494445eba51250fc89285eb046246fc02190f5030245d204ec3eb013a529a2f5c643251252fc14a90e900be50fc89294c3237e010ca5b92412896496431b820b04f642d404f803321ea45d408985eaa96f0a54874943f224a52fca6191bf0c86017c04d92930c2619b444892cf296d530e01c8617298252eea5d8882a983190c9b554bf886a0262a1fd43f251152e618d8218a96f509c10b543f808250fc87a9174a87f0104a1f926900de52dc049543f80824ddc8f8864f297e026421a94a7107a1fc441c93570a3a0a54874805d2972) (ReplayFast.packedGroup 6 0x576e90581852291576632f852f0861575e2dc85d4abab050cae9c71b0a1d57462da85930ba93bde77d8ef70b114e8e9d181c2ab9f4ac43ba87710ad20c8c40a50b5838a42d408755cd8b82056c0e155cb8a9a1762ae4c5d5273a1dcaae3c4910bad57162cf81b0ab87013c28394fcab8302f40d8409580da0252adfc0432a65128e24b84a30b110cce3208615281600c444988912646161ca3685492b190cc61998375066156f608c86ee8967016425955bb88b251ba415d3230fba20aaa40c04f290156e601e862328d9505611a9414ab6f01ac9ba55b58cb61b3aad9c00d269d56c62e7877aab5f100c23744018802085aad6c49d0d511b4e03386d2ab5300f431193c2a7c300749f05497826604b456c4fa38c2a0ffa7b9c4511e793d4e99787689e7b127440c4ee3809256a2765c0512a653b0e7a98ee31d8608d47654ebf9e7a3afc7714f678f12525a7a9d5ad1ecd3cf679e8f73045e3d4a79ec237047a3cf27b3cfa3046e3d9a75fcec304623afaad6c23f04663dcaad5c6572b2d56a631882890415539631294e4ab4f06940d386070c12009aa99c27d2a653f860208148919b18d4466483b8caa20ea0edc1db1fc14b4696893c2ab4b06940d381eb00f6009aad1c0770676088aad0c5c70389567e1188056ab3b167c1d88768ab374ae41ef54d580f653527c5c2670ff620827b0cf61046e3e2aaccc7cd11aa1da2acbc6250ce556560d081a303ad561e317804508be561aac9c7090ded07660d081a303b13f263ef80c69f6f0d9c1884faf9f5e10fc21d8fb69f5f3ebc2228fc8ab2319649a2558f809e1acaac6c05b0841562e33b93d6ab1318fc3365587893a1052a30c1a5034e5182ac2c31d1961560e386831083b706840d185e703b556061e283de8f431e84047557f8e9a1db28d8c66300f646c2104c303041155f606181b0aaf718bc316850aaaf3173439e816f0a7955de1ef8811103d55d63b0867d0b1155ce0f681eb056955c62c9928e828b051438d8510aadf059c0b68026aadb136c286556b84a60aeaab4c58f2a29559e0438110aac309240799560aacb16d42dc8e5caac711bc2338655266155861e886cd2599557e2c9954caabb164caa6931f0ba9556e2db95598b26553498f85d6aaaf176408695558f662212aa9c1bd29e212b2aa8c63329e251fcaa7c0d303791f3e2bf857b0a7909b63e785d484d309b41b78268aa9b0eb405d81b0aa97134425647b78eb21edaaa4c679090513f626b854909f94a469488588a37b0e84a8e5183a07646f411b9182aa8f199c3aa42bd8c0a1c8215cc2bd07160ae2440c58f11962202aa2c4d7102d550e391834c8f6f1edc3b455418d2a544aa9fc5950f6954f636682a2aa774a943b955398cc20892a87c4e3024501ce0398222919f543c46755378d8654d61e985c70ee954ce318820a90070a8c40184c2a8bb0494a2e55318b361da2a97c6f109cd54b619d8077267954ae37980dea69b038c9a655298c620822a93c6c5054554961be82eaaa471ffc15155218412547e31a86310ed95476124826aaa37166c44055198dfe4a22a8bc37505d95456239848eaa270f1ca88c6c10b86235aa87c85d09f9543610e9402aa171e1c2f85509878e1dcaa5bc5c3296d541e1d586ff0ecd14ae431852aaa0b17141e994b6aa071b0c3ba550185a20c42a7fc57b095d53f6317947e8f6f1edc46954fb8f621d9a962c247258953e695787689027204c19754f78d82235aa79c57f095d53be4268488a7d70cbc9f58772a9c311cc244528987564a243b354dd90221f4aa6dc6330829536632e8224a9a74ac43ba54d1845e471aa60c7cd10bd52de3608774a9370a2ca4ac631041951de26d853aa8bb1be4188545588e6130aa14c1250625509e36188d6a80f01e499e48d791ae1dd29f4c65928b94de695981c4a62f197c21552d390aa12f2962c1f105154a4e3668774a51f04ac0d75289a62e0bb293fc77510aa130a934c4d50f6949663978772a4af47c424548039006216290ec7bb032147c642587c890c7218c47051bf8cbe506a426c84d11a546be2418588a2eb2344425848e8f771f143dd4207809a081a892c1510e460d3a874c079085942d63d787d4a11f18ac021820a907718a4a2a46278c4e18a492b479b807a539c3f194228f3301c496242958236009a06fc11905b90296038949480ab029402a8295211e4874159810703925342062c4f727d1015614a908f018a47c48d78055045e449402691be80ab45d414a908f21d2015406f9259006242d40479417112e49a43cc9429251d1e6614a908f21d201548ba80df24b200c485a808f0f321e6c991883aa4d31e648ba8295211e43a402a80df24b200c485a808f0f364c8c06291f10c864a3c41dc295211e00c43a8928928464a4a3ccc0c523e220ec3cc864f0c8649a4947807929b11e668ba8295211e43a402a80df24b200c485a808f0f324b3c06291f1042e509c90e52418c864eea41dc83b248142d693f85e7052a423c874810b216a501c8d75175852a423c06f94b724b1037e8d7804f224a037c9445125a35e03148f88295211e08bc1198237237e4904a77928e81bf449485a80df22ea4a3a06fd125216a46bc06291f1052a423c22492d3243a49fc0d9849f01be096c13d91bf005e530444152d3a24a42d48d7804f0c1e185c30991bf2526)))) (q (q (ReplayFast.packedGroup 6 0x77c2d887150eda1a0c1448cdb1956332c68192951b471b0c983882085130ecc1c481dd07165a243bd87150f4e077c9fc96eb0b621db418782890d06073c6d194d9044a588480886572d4e403485096f382164122a6cd4d92d4e0f8c86591c110420a6c98354d9a9b238026d1cd851b465a9c8ff91f309de47e2b78c28903795b4e1d982f12da55bbe818823120795bb609684fcadd710649af804b05155ba630086070d9d5b9ea3c804100320522b72c65d0da147f636a91fc835b02f40d656e387625702808ccdb2022077404383d720920d7c70056e187624b6ab6fc4e10e6a1c34b2a502d8e5e058481656dd89ae4e8ab48c3d30b8e5a44a9a56db83660a2ab6cc2d1069501ce1b38072a26f0fec92450c9810e084cb6a806b00d244dc0e990c902c217340798e9ead8702b4b6156d7a56e54e2b46c3b10b3e5a32b6ac21320795b4e13b839aa1a323249589258a01b403486890caada33b247c0823f1f1940460369010a1a308fc86856cf80d605cab66d023030e413aa6cc21306be4702808c3b328f251c40488201061a0e3c145407380e65884a6c8cdb1b0a021c73090111c9558062d59600ad970e6c2c280aaad93139c2c441638b820f4c92c81632d215ae61e796b8a43b0ec490e92daad8f0bdc1cd56c5901a1f0ab61c7cb2b75404636680f320214b661d98201027e0c32460c069118120461d892d88663204419856c1ab2a426a41bc06b106d5afe15d82b50cba5af60369446a19f4294827810b219d5aee21a866cad731b0cb1696b7a56654d2b5ac3f909f55ace2df9502ad63504c87a56af87b24b72973c54925cd5ab60a881d2a7934f2c01a93c8ad571cf40b7834eac3316acb0c55398b8e4ed2111d539105e088c03b853ead430b44b44909b0ebe5a82b1ec1252c795aa607885c521695a9e1b2835d19954f769ee8704ad4b0e943b34275834209d41cd56a3a7ae0ad23b8c6c30db90cb61968770ad430b4484d83d50ec257cab4fc6590e8146f68de83a10ff25a0a977d61b01e24bbab35d66b2b815a760568292ad371dac149569987160a4ab4bc3a32b814a4e2e19292ad2b0f14b0d5693884a14fab48d2b303854496ade912503855a3e2b8857f096159260f79648a69b54d49a695a0ad1b1da498795baa9ff15bca7f52d9a57e1f141d9859f28ba56ec3b4838f015a4b62b45c76104a20e6ab44c3b304061c64187562d8b8e58b2b43d5cf053d5a163c9810eac83035cb2052d98d064b62b41c81d07c1560e16a9582a5df4bbc3ea5681815a4e12196c37d05320cb2b3fc3cf038959f60d282d325b959ee2cf83b12cea06bab2dc0ff2cb547266c28cdb058a084c8e45611aa362134b085679827e553ab3bd1b503a559d698790c6ace71fec3e455e1880655b213ac3b304ea5782b38c17903a54a460dd80d7252159be09c813f004d59b605e884b2a2959ae97683e0ac3b169cb0e5669a5720f829fcc3b527f1599e95c81c4accb1a0c3b256118b361a5cb0856638286077aa46c0472919598607984c2acbf01dc11346398d4a18e21cac38f070a0e54a4c565d871e0e14187565b81fa009ab2cc46d093a11aab2bc5970ed1595616a86f6aca7591c3554f679ece00eab28c30f06220134105564f87820f82b26c015012134be1ae8d2eac970ecc0a185ab037a0a24189564985a6009ab23c62d0c4a1d52b22c3b325ba4bf416a860cac87169c20196030a1556661d7859f2b3257f2b20c5af037958fe7718314ac7b1be418a47938f26208a12cc47d08fe0962b1dc04b08dd526697e9499073558e602494bcac6f57f4b1ad2ed07c558ce043810eac630a2418a562f85aa0e6ab16c0ef038957c6af88314ac57566c9da559f808a43d28f2d1e52b3e49e2b14c04b0831589e00f8178ac4b1284267562388de11940379330ac4301b4111561f876606840de82f325b9587620184a8ac3703c42e281c4ac33050c0de5617815a0442b0ac3a52a61584e38d95f8ac2302fca8a560f84a2538ab06c3c50389582e437886cac1320941f0560787ae0e6ab02c2510d01530e02494c2ac0715fc25456018766050c06b81bcaa631a44a9855ff828657e2afec59f2a9918e62028638abf70494afcc4030a2157de439859f261e5532afac36507c557ce30695ed043e0d32af8c38f052557be1478293049a0b12af6c7370e761832af5c1f105920c3aaf0c1b3061952b616894acabab02fcab355538b5e554aa13c3d1284d4e7e3ad939e866710e419948998cc622629b3c62326cd0a1602f8284a82b110ca0a4fb78e363edaaa8c6332aa1540e1e89502ab8b16acaea55618c265622947c5c32ac149061d4928e833f08d49204115833e04523c2c19f0f0911ee1f6847aaafb0eb4abe55bd8b8e578292cc3cd24b156ee1d895c4aa0f01bcadd54e9807a53a2104c6350411189e3128626a887165ca8340c5888a510a01dc03b01894efe3d893be85f70becade54818c665202ad2c3f32b49531602894c4a7cb11849f252a180f64a828d2c0512349579e1e992b72562579aaf4d505273a0f92af3c5c72bc2070c39181510a7957962c785d6aa4b5494132557d8b3a55f2a7bc5b929ed578e0a081bc9f6f0b440a18fb6abc30f4c3b9545d8762167c3e292bf035e517486355df8b2e04b41d881aea4b316fc92c55dd87420f6aaa8c4110b5e5542ae0c59d2b81) (ReplayFast.packedGroup 6 0x33499554298df250a2a22d56f28890c961ec8a91152a59447438e9f03923e2cab7816d0649594654a8e9f1d0e51161ec85cd03a603fc07e8f8b288a009c09c950eac5f136c99ac403266955ceab982d12bd60f541da81a1062204fc09c81b32c5e17e4b28562f804e596c12996caaae70f540f5957303925b62af5c16b2a1955ae0e89444a9bb0d7c66d54d98c5a1aaaa22c2d3072607bc2428f8b2dba596a102c13f040a0c4a9bcc07705714dbe70096ef1cc14b1e4438774a397021c81651c983da07ac15b50c9a9ba0caa84ed53507a6171c9bc501180d24f9a804d6b72a713e5e31886aa9f2b1cbc3bb4f6385a21c6438695f29ebf1d84a224da389b6357e2d384030a1534462fe86aa999705ac0b280268ad30f2cb0d432d8ebe58ba192c2532ad60ad4190c65d288d08962d3936e80e715a41b38072813b4134866810b214501ce68890110ef6077c2d88275076e15a41ab87150eda4b1c1248073010e336c6818ccb07425bdc3ad8d5e80e709d4688877b03be1c542b48357076e16c43b68753258e1a0c3a482c1202201cc05680af017e02dcb0c81bd024a04fc04e8e011c52368cb7b409d84921a0c808900907425bdc40d881d103e1fe43de8267032206640f0815d02aa0c84192882f2c42089482590510c7610f404e432184260ca41908d031f2e3e5419643259ec63d7c19291caa013336c7308e412dde1b0c34d822323921b44b6a865b21ea14fa039c77b076e077c2d887150eda1a0c13a8569058234448de8e0119b601cc10990092c424272039c1dd03663b8c18a838919b601cc86494712da94b1e3418d651a7a368c1f151fd81c65ab27c5c5af076a59e27bfd47928e206f2192c325102934be27185888ad334443bd81df076a16c438a876d0d060774697856905a25aac7bf8e611d4a0f0c07992c69eff4a3c1e88e9f1c965acc7bed2a52ded15a66888d2f0492077c3bd83b50b621c543b6868304ea0b0c80885691cc238a41d096f706ba206c40e8f7f1efa1fe4af588148ad309240ef877b076a16c438a876d0d061d740d0875b1f1659d41d096f71036207495887f92ce60b241bf85692a053e2e124877b03be0ed42d887150eda1a0c1c4830f03e259d41d08f8b2ded357e36194d9103534be0ef81dd1a221dec1da85b10e2a1db434182750586359469e83d10d8634bc16896ab1abe16fc46b4d2f9aca1b0c69791fc9b3b0b44b514d1184ea36146d58d1107424aa46ce56f787420f82b7ac7d32de31ef40ca56ab87ae5aaab77ce531cb25bae2df872f24b2152426b81610a555b760d092e90b5e29e2b18c71b0b5658c2892c5c707a64adc9589124adb70c3431a8310ada70f5c1a656a387ae59cab43c3d101e61b342e18473100559d69478e4aac0f0b44b035673861e0e6c0f8824704cd59162e085492db958c60a192c2ac3f0c3c3189650abd757ac133425984b20e6aa9ed67304d553661e887ff2d0d53461e383e0865b0f24958880d065a20526aad4b71aa94f262e681d2a7470d7c983c08703214b7695783e0a4ff4abc863504587a203cca9e503f8f7a064a817c5cd02de074a808c3c907a238a2806c7cb11c132aeb3a95fc931b08ec8e347bba07e40bc11d90448ee303cc08642f98b824e8a17bd29d02210bd63dd8198853f166417c427584ea0d5c3bd875d07660a7c0ec81df03ba16c43b8824d07b20e6cb3e92fd2c3e0bd406880cb0eda0f8c351869d050620843d7927f131a5914b2d82f7004d1dc6162877b201a1a9c3518683053e077c2d881d904ea0d5c3ae83b30e2a0d9c3a983e31042229480896d30ee232ac0de9619027e10649628ac5105e11ac04384d320994b1604c809100de133c2324caba01a1a0c14f827506ae0f8c41088a50ee21ebc93f477199561dc4681527f815a559a562cac5231e5344828501187660e241c5901105160c040de5011876606ccb18500d8ef6077c2d883b30e2a1db2562d6ef046e08f48bb429f84ea1dec3ae83b31496291c14f824d03b2077c0ee85b107b259f496e961f0e2a0b54068876d2cb61a8c34e82832d460aea14fc2c51b0a336c13a829f0ef51fce2e1927e853f0d5c1d9871506ce077c3d38e010b62021c72083c904261db43418e610d861b7446b889f1142228c2b3855b0ffe21243f9848f053e090405692c4861716641d182f9825a06ba13ac77b03be0c2c0ec875d21360ecc2d887150eda1a0c80696a707c6206c95882751c520f1ca5b8e1c84eb1dec17c81df04ea0c2c3ae81d9213607741d987150b621db4341827d062604fc80696a707c6206c95883c1158a340ca5b8cf8958b1dec3ae83b325fa093484d967d25ba0b5438a87a70eda1a0c351869d201a0f041f1881f0f7a208445287af10364ac413e8313024a096c16f901115922b140438191021e044437084cf02ba055404f93c900ad404692c901125d2173455950118d061834b2d90110b861dcc3ba87230d6a1d5415f866f2b55404674f87392a8e1b82806ce011cc20f34a888e4a86170b1413a42f983ba09d41ec82c4851301a403682b484eb1dec3ae828904e90bde11082b4851320cc144877b0eba09d60ec81df0b620bdc3b583b3061609d41c782f905190c2e1d9828f061606f217bc5b10eba0ecc3b6900d071e0bdcb6d831285ef0ecc17b96f0a01b0ecc1cd8277061d0a26a31877b0766)) (q (ReplayFast.packedGroup 6 0x5f0e2bf85730a1d5f061db876caf175e2c47054d3a9a621e2bdfc5b92a115ef61c48381061d5eee2dc97b9878e4eb2bdbc5d909220f8abdac11b02915ece2d8876caf630f1c9cf57af8b22163c67857ad8b22164c5735619876a5862bd5c5930b1e2b7abd4c4472491581e0d196069187164c46155f181aa57c425657a3809651fa932c3a303614946bd1925108764992bd3d7a320ca5e9621c906caf4711042239244af43163c2c68e3caf3f3d3c3aa504fa3f2413c11c918caf3b16442c68aaaaf370e94a6857998c621ac2bc1c3b52cde5924bc157978b1e16345c357958c5251fabc9c5910b1a3952bc8c5531b495e3e2a9854d1ca1599e1e392dcac53164c2c7858d180d57c602895f0ab9316e4ae442d385a60e4c16a96c8a3a70ed4b248311061e07a4b37519f878a0f828c0d25b24d6110483a51798c5e104282dc62f2c512f161d183a1074a2f12821c06f299140e62dd826d038540ce1e296668f7740e48219033046208f43dd5043a07208fc11a87baa06740cc11b9178a07340e4821822d04721eea821d1d3045e416a81cd19f230208cc81c5037af1e40dc118823d208540de81b823722fd5e3e8dc9081045e47a2af8c3b30096013caf851c7af1e47048e3823f20795e3ebc79051046a4122bc7c237046647eabc6c5cf03bd5e2e43885d6af134abc1f152dd874a4b74b525787a57e546a852d0a504c64632bc2c5910b1e16347465783837a009c2b88122af030d941ae8b06aeff5ddc827818921fd5df68a5904f02fa43fabbdc8710bb15de6aed904caeef47e4824818b21f52df62a98b7caeeb0e841d28b2aaee7155c225c08908955a16b4283e28a4f16d429357719a160ebc6c35627802e589a865c70b21955dbeabe92ed2ded1bce0d186f303a54c16a8193052a615db626d95e6aed74c143b457438df25d0a15ec62d057a1aa295dc3a525751bce1cd83450de55da680590ab0316425243ac3c110e903ee03480faaecf003c0068102aecb07bc011801b02ea0d52379c11d0de60b72bb1c1f319b55d862d4850aaebf18b4390575d910e4962964d2c905415bf6b7e88a0ac830ee4b20575b873e4aa2af1c5ab07720344af1533f80ee4cfabacc23120ed3e561e68f94ac5b0f44b165349a6925152babc5cd28410a961ea82a4aeab4adcae65753a8f2010400c814caea30b2c404424b873e0bb2057c24b015e09aaba7c04d051534861cf83a11a415d361d28768ae971cd42708538ae93138c09183930b114f3632f93ccae8f04cc27e574584920e9c1bf5743824a0bb2a5ac00f29695d0606881bcae7f4c449bd573d8dda1c82b9dc3612c6a4902b9cc3bb07355cde08f858890eb0d6443a57318b4e12c4b9884aeae6b18c4354480987522024b6e5733803e0064082573188061342b97c35b065d51161d894448deb1bd427182dcae5b0f1cb8f572b8d4e4e9ab94c12505d159e61e99678a58f0f1c96344e589ca1bdab93c3d90c06182436791c8ae4b180c30486ce81b7007c06d534da56e4ac49a6570f8dfe165c09992889f2b16fc7ca566b874659aa96dd2db218e0494b875723875654c2b90d6dd261e510ab8fc36129664902404c13510114fb60b093ecae3b0b5c1a75719a56e4ac4ad0953501c65c62b88d2b72e215c6e251850aae331ad415f57178caa1832b8ac6c509855c4e9589502a05f0f5c817571190365772b87c6f925855bc6b7887c6ae1b0844195570b8d2654429f6c3cd0e5e4fb492c57058c625c12b36d66d11a15c26315820ca3430b6438591a0ae0f08f48fd570580860832152d2b7256244941c7934c85430a941bb82a0ae074cd42bf93b6aaef134402b4875aaee21d2b79c59f24815b761d48599026a06baa8cc59f026a5462ab9c7c5103a55aaa6ec4db29b955ae1e083dea69b0f4c9a654dd8e4614f2a22d6e3261e54c29d1c3cd296d17ae02885eaa6df0b2c2cf812b2482202640482eca1ab004400c8090a1971c5c306470785220a3402494ce8e070fdc1f8850a8bd31c1c2f48702a14f429c82b810b21a90c961e394b684eb0e8413341d1a1425bcc865407383be1dec03981dd04ea0b1c0e8871506ce55ca0e8c0730ef61d740ef81a1076e07741ec92fd0b6209d4ab581bd027204fc0e887150eda0b1c192838f05760ad433b92c58cba1b3a192c77b00e61d740ef81a1076e07741ec92fd0b6209d4ab581bd027204fc0e881252c321c543b694dd058e3d7c1cd96f904a61d4c962936f07c6207c3de8325159638a46819445274605847574325a9ba09d403981df03ba06843bd83b70eba0f6497e956b2c3216c40de813f0736094c16387150eda04e40e88f5f2df21d4c962936f07c6206c9588485078e52dc70e925906494dbe525944526dd4b1626786ad013a18bc962556b876e16c438a876d058e07741ec81b32e060e3c16a97050d361a84ab596dcae0b133c06e920b21fa062c8265703836658fab80c61703f95bfe1d0826aadfb1fe413556fb801a0522b7cc3b72c3e1db2b77d0db2156042c83a56e98622013418756dd856a0aecb7493d683a30744974965aadb30f34a8856d58b8e0f4c0e156cb876e1c7c2d4876c812b00fc04a55a187a65682b5bc089021d5ab62d384b10afe144ab53cacb0d822a52b51d2ed2bb959e61ef92b92a715376b5394dd1c0159d62bc81d2ace7108c236565184a6) (q (ReplayFast.packedGroup 6 0x3ff4a2c850b1ffa01347e084a90836001c82193f91dea53b42348ce1090e3f8ca998f86a9db51647f480070ec21d7c0f4862b29da3f8c24386c7299153b631589838ec21d7435446c793061b1a9fccfc11dc63f8c9fc8f86a99333942778fdaa7f33f04254841b000e1d74a61827b0c5611a46748ce10d2e325a821cfc109523e1c8218ef501bb09ec06e50439f8212a49fc8fe3090e410aa5fccff0d2233baa34c037308d4fe63b0875d2e69410e7e084a91306001c670841b0ec21d7c0f484650c561b1a7fecfc11e2d3fee11f8ce919d6339ca9d8cd09ff3045c0524fcd99d2339437f8cb49f831d747dec5e70ef53e5e3b08f73855a5b9277ecee71f2e3b226bbc04d29d9223e36286c31ce91b1e337860c800f52fc00384350d8e22fcc1a44a98b0a15d42558ee309511b1e44786c7009a5c241c9946928b24fe4a5f80071aea179c0ef4d759f8a3b6421f8fda911f52fc003888f0bd660d2447c5750b02574a363c6c7297e001c7728fcd087e60ea363c007297e1b1cc218ed48d8f001c220983c818f3b642208fc4800f10d40039043111d001e363985f086a35d47de88191aee3b2c4588ff7000e18647fd80c71fd935dec2f8f8c916316142ba8ecb301e12ba003cd7530be1b1c7de98270cb63fe42be83f303d215d43b08585073218dc9e68ffd2f963dd431d94c504b610d445f88190bd63dcc1388ff71dfa19d47f680c7000e3fea063d45930b5001e01581e309d2121416f86e50e0a022445688b10efe1e8c00380c69aeb1b1c2248d75304e196c7f886370db256b47658fee9aeb61147e086d91f7e3e5c7c1488f8d8e3b4421a8ed9304e196c77494c50c6e617c7728397070e3dcc138984105211b1e1f98761072e16143af83990afa0e342ba839303d20fa4c1f8615088e6184be593cd0c1a18ec32d94c900a601e403a806f08523af41aa82bf1d723b147768ee906520a6c0f18d771aea35e410d86c70e4a223aa64d83f088e07a4c30843529921d7c3b083f30c1a196c77498411d916186c1f8443088e10d4a65806f1dc160fec2f983f1dca10d4821585f83d218acb8b57cb8ec21d7c1f997caa58b1d849625425a84a56b63b0875d1f1e56b47c3585d8ebe19841a48740a89b10e401d53218c2a111ca264f99a6366062794cf011122161c31b83f10c860164a1d831909660a5c3b08585073215f42ba81e902023ca499081611f3256349e68f84b0b7062c78e5859a7160292c2bc5e71fb55c5e3b0875f07e65c5a9fbc04904f64fdac2ac3f327991f9e2209819112e063ca0b87e7200601c47835853831e062478d42b385661b52c28c0710fcd613ec208ee8b09b063475d584b831e3dc2a24c44100b222449678587042e108414b85170daa3ea436994491e0522364468fa0b0931b647d45847890e0ffa7cbc7610eba3e5ac22c7612b69610e21e8ee0b0831d843ae86d91dce3e5e13e8f96b07f11147f64f3b9dda060c79d583d88923f2ac1dcfed08823b82c1cc31d06523caa445cf691e563e744458facb06f1cbc7d68f7b06363ceac1ad8351dc23f2c21d8fbab06b60d4768843f1f6160d621b84451da960c6c188fdab0673e8421e8f9cb063110c7d9582f9f8a10e47d9582db05a10e421e8fbab05b3f2c2218fb0b0573dbc0338fc4b0530d3408058278ec21d7c0f483f10c6e1832c12c6410c863db2c11cfef2b0e3f6ac10c8bf098e4d7ac0fc6332fed607630a84392815606e277861f0e096066321866cade304b4b78829e85470f0c1f0836f0545605e361939eb02b0ebc3498f52b01304b4b70931f301114ce2999316b02711f425758118e7a05cac07c27b2989603613d9638b01700f40ff51ffa3fe13bc8f958098a8a5742a9dc3c70b7e54ecbcd58078f8a5b82443c8872a115e2e2dc978b2a1160161169040b00707cc1b191848ae715fc2b9850ab0031724a3b57ff8b4e142abfed2a10e7a521ab7dc0192df55fee2c685b50f1a13f29dfc39f0d264efabfcc5a503795fde2d092c290cb167c2e88865218d5286abd86a90ec25282bfac2cb27d95fce1ab8754afe30e9434994f92ded5f0638a97c0af5b1b04bd5c3e52a8f1b74452887e95ab156c2c997ab2f5a16345718add15d20f1c38987a715aa0e84bf883572fe61a0c1f0881b10424ac445295090dc21c8caa357f3afe2164cbd6858d15c62b74b65836115b15fc62c997ad2f56163457187130f4e2b5456e83a115d20f1c1ee881b256252dc570577baef6208abf7c655085557fe33784648e3b1a8438e876c919f510c37f88ce838f0f4c0e341ad8b3a06b2ab8c71b2bfd4a4e1e892929f6f0ed47db44e5875255c216dc2db09c95fb601780568fcf019c3f3544980e25122ae7c3cd2b9d54961d395248f6f0e943db4f538b223d4abf5c3b52cde592418a57e98aae154c71857e7879a35cabebc3a32fad534e39e8538852b16e4a6985d4828b1c6c381814528f60a5428857e599be330c0b18c28afc70f1c1e183c11af15f86a78830cafbf0ebc3b357dd803e0522bedc5910b262512becc54b0aa22a82bebd4b303615e8e31497a2afab1f14aef57d38c661062be8c0770cc95f3e1e295ccaa37546c58e567f81de59fabe6c017001a0362be5c6630c19416e253905a96fb155c5be57c9845214e2be3c23d045e478a12bc2570d015e9692890652f4a4202be2c5f30861) (ReplayFast.packedGroup 6 0x13ea541c3c707bd27d6233801d2c992446488807313e929b62f085e525d129862a98ab093070f9454448b18aa62982457d30f2b3920b637c81252cf51f9e34186c7815a5a32358c3f307e210fc9214635807e58ea19cd2190a4a452a19ac339066917760d980452f9a0364049801f28ad144e99c83d5271d14161d786930b221da2181c50d29b6143a148c49d0c5a104428284ff0ed652842ee84c8840f00f4a36403780a2001cad291b0800f00dc148800709d21ac2003c29106063e7c7ed8037304e15f41c683930b02001c7ef985f0ca6195c29c834d030e0634798818f1e2e56dc76c400785220c0c7cf8fdb000e51640c68f16800f0a447ed8037304e17ac16f80071fd2184c1038fe70db218d47f14303852200dc2f586370aea16041818d770a1e1ac2103c65b0cba19647e2982b040e3faa148c7e70d8e144c14894591059223639c8538905b614cc2646c78a2600dc2f582910606516478686c70fcf00dc22f80988d8f062c7664513852200dc2f5871b006e17ac14883031f42516445f845f30a63b82148c037298a0a4431b8d770aea1604287982126be59040ef4291806e0a4445f845f08ba1e8c01b8291117e117422f98270a261b1c77e46d38cc21d52363c7550cb2260a289c03705224d7c24f8387093a22fc228845d0bd60e4c18898270c76001c289823f0d8e3fcc7e58efb2812224444b8587282e060cac690031e66145c7fc8f068d8f00dcc138291117e11749af849d031e144e7d388af0ea90a4601b98270c7617ac16f800709d20a4422f845d08a2144c7668fa51f423eac7ce861300b6081c7d686611ed208dc44688910b0e5124a538f2a8a2700dc148845108ba117c1c385eb07260c4409e9827000e144c32c8661105a603c36387e71dd63b8476a8ee91d8a184c0c382350da63af4c288eb88fcf08fc330818f03063fcc7e58f711df63ccc30987e6905b00dc148845d1f1a00dc148845f08ba5b44c1385130cc21964228863b0c6e001c76494251f0a22442c392cf006e001c7c88f65236e3ca2289c037052211742894291806e17acc138f3d013220b43d188b1270600dc04c9827000e0a443ae87230e723fea148c037304e1964a628f3d072e0e1c31b8271309e0a424c1c6d91dd122c604c87a31f4e4e0c457c659309120b601b8f3d0132609c31d800730be19443298657105a3b347ce8fa71f423ea47d68f6907d619d41a381e3106a3eac30c86e5111120b61c9838d0ca6195c1a688af105a33141ae8cd0915f15f42c085391d8a3bb476a8ee1063a146c704482d8cae08ccc2547a39f4a1b1e7f6818f1dc91ac69af88b11f0d18d67658f868c37334c1ae8cc68a274e0c2f544a987621ec4ace44699eca08d47c0420988aa4d8a103c6e5286a22bc38240dd88c2026204dc6d91fa1010e021945e806f3f0401b403ba9ea508a01bc7610eba12a47fe80371f8a617c7ef87a300763e7c01b8fc530be3f7c04d8fb30c2a001c3b0865b08d21b447c3827b055a3bd47b78f9928d100ee01b8fc530be3f7c01d8f6f00f61b647f392d71f0d00ee01b8fc501ba3fa47d9803b30be3f7c36c85128077617c7ef864303c618541f483f3000e1d842c2875f073215f42ba81e9279a35dc3068feb1e2e196c372803b25563f9a06ec0371f8a617c7ef83f30ec21d7c0f486350c1a196c3d1409b9f6600dc7e2985f1fbe12a43ae809b1dea081c7f1848701ba3fa41048cf10d263262234c23f046a3e1c76c93991edd081e3b0875d2f3103767d9848701ba1be47d985750eba16047ed850b09de3a3206ecfb3090e1be42ba85811fb6142c27786931a91026e7d980070092503c10582df0c6a3fa404d83011e2e3d9c37287491fd5026e01b8fc530be3f7c024820b0c6a3b8c7f184a901ba3fa47d985750eba16047ed850b09de33bc64d869719fd00de7e084a908d21b1c30d8fdf01363fa43588037040e3bd4024940f041603741808f17289a20a42c38f87000e4fdc78291b70a274c447f340dd9f3e08fc76c80dd1f0d081e7e084a908d21b1c30d8fdf01361ac401b8fe30ec2144c10383011f3e08d47b78f870db23dcc7f34513890e3fa42ba875d0b023c5c28984f71a921a4c74646b18d623e1a01bcfc10c363f7c7f180370f471b647f340379f8200dc5418ef4806f3f047f1825b0d8e186c7ef861508d2001c3b08397070e15f41c680ad006e121ca348291105a3dcc3d18f6f046e3b6402191bb1e0a027c06481a921ea074c0eb409b8ec23e1c3588fe30db23f9c7b98f6f046e08d404d42098c6a082c10480431f3e08fc76c409b9db2026c7cf461b9f8212a431589830c561b1c7e0841b000e1d843af81e91fc629b430686530cae3facc15861b1dea58e4541c27b1f0d186e30d94691052161ca1a8fda94db3f047f194bf1fce1b1c31584a927f2530c77a848715061b0453654bf8ec2194436750438ec20e5c1c686cf0daa197415a46c79f823eca358c7610eba18c413e86b088d33f047d994bf0c56410c2348fc10952001c0f486c70ea23f6c0c68f9e8d8f04943b0875f0aea1d742c085131fd2532427b86c70d2233faa5fd04308d204947e084a90aea1d742c094ed0c6a144c7f484f7297d53b67e08fdf2086186c7e0800727f2530c77a94692646224cc0e53f99f823e1a821cfc109521d843ae8ffdae6a3f8a234c5750b02))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c6cd478b8dca1884c0d88b70f161a4cc05491f80de51ba398c04527811c0e1b08ab08adf136c2854523837a1434287804b0c66126420a44eda6fa4ae4b1643f783e609a21fac01128210fce93690ab090e49221f8c5531ab90a1611b8284838f4a4c959918a803b0784311803d2a150056276908107e224bc00e8553127600544a597db128a0e94291401d925e0fdc2e783f107e61c0c00e81c707ea15bcbce97bb14c115be1d2839f13f50fd61de83f487ef0fc41f9870314c216e449783b507ee16c43b686832a2615bc2eb858d151115be2dc887910fe221495888a5104a542437083e30e46199cbf945238b725ee449743f7925e0fc453083c70b7215bcbce83a527590fd62d8876d037a589429143f387e61be449783f10e2a1c6c2b7979d2d4a234c438898287e70fc42a6855307e61cc41fa83f715410fce37c83f287ef173c48f43f3925e0fc41f983f70a9a256c4fd8ad115720e7c1b085b9078e0f7c40d92b120e254244b7872327dd256e49785912d4a234c46a8871104a1ac42eb85b30b722afc7b98a22925f0fc4840892f0a9a154c5218a3b14b658c41fa87030b72277452986f9075616449978766923f17340ee43f187e256c452d85b9210224bc2d883bd0e62176443c92b1123e28cc3ba491f94b60f4c4ad85cd148628cc48f86831dbd247e3b693a72f821be451d8a9513b90fc61f885d9110a20941f18365132d0fc61e383f1123e5decb7b491f951e4ac44d443f1878e42044c883f10bb2221441283e1073e247c0d083e30eba4a541b2897b213625f248fc3e306ca247a4c8c9c52ef60f8c1b28990938b0f1c2dc859115950fc62dc85d910f24ac44e2877487cf1b0c14a40258b721764b898878802b009400a83f107ce1c7c0a350818b9e4cea4c1c553130541cea28887a94cf0e7c5335071a56e4ac494c85f92a1126a619289a895070e8c5414a3394b61b04519506f8b72540a836c3d1302d419e2dc85d6916355542e9401d803a22c281fc3d32b9940e62c897de931b021c85a4911a5c62444116898c957f16e42da8abea0070eb414f4ffd87a21b3407987f29ff7001c7a88f4709de3d6a7fcc5d110f64afc28248cb91961da276ec3971db9271636186c113893fa62cb84d70266233a488d1c1046247ea276c4ed12213f960a681bc9fc70f349cf4fd1aed654d27d9c3c52ded3ebe1e183e09dbf551c2ec4edd800e0a32769c36b2a613b3e09681ac8e0716ac3814e09831243c2565c3a527552b0e1cf8ab386c255aa558d7cf2572560217ac29f025a0bd2555c5d3154b212c43f426d8a9a09b4be74a9f8a9a056c81c449189220f7a54ac1332ff52a3e43c85d894f31634bd64a7588e645d2536d7cf02b65bd2533c36107bd292e39194de92232444525836114960f8c40d92b115960c9454a4a5f877a06f24fad5310d222344425848c92c71c54473c3b7062123961d294fa8f630eac3d8944287e30fc41fb85a90a191cc63ae81a10b624ba235cd2ed035d1ac61d2964e8c0f4c7c2ec4601878e57222fcc1510e4614fa2b7ca530ade154c555456f87e60fc41fb871b28f65714288856f128a049494d87c30a9a4ac455c853915a21c8cbdf454ba73a17422a3c3a92e5913b630386010d9e00742f3854714be299c3608fe709d9151e2f3852387e60fc44fa44f58b9214e2276cfe514d90ce619c92068143172429d401d803a10d430085f907e60fc405086730991071e012801507e20fdc0e3814c89971d8c3bd44c9a4a210fc2248445248d11ee21b843d20cd0fd638983e6838f142c2d5814681430fcc1f880a1038e5e9c3a69080838f028435883f3086e110c3a6906e81431ac41fa86070bf20fcc0508517038e10dc2a585471c120f9c53c86a915861a4483841c787e641b405081c7083a11ec7048a8888f710d47d983f509910f9e1f883f72ec1071e84386b109ee0fc41f997a721020284836841d07ea1d1c84485250a462a549d4903f10f9028655280a1157e181c3008a8f0d9e3f42050ca750c022a941f98fb3210e41b476d8edf0d620fd430383f70996121455990890a7214fc2d985cd02a21b3c84296a701422a243608ab081431b94325861f09da13d41f380a111ce1cc435c8a9e81430f9c36086b7275223944b185f110f24adc40b81c7014211ea559caa507e20fccbd38747210129d62fc8aa507e20fccbd390810c0e0fdc704850b0ade16a43549083156629d2552c6b107ea181c2fc83f307e20fdc21b8aa50a8e382428585a90d5229d48384aa587e61ac421b844320de41cc1f883f7154a142c2b78ab38e8e14e2552c6b109de0fd47674547afb22acc2a38aa494eb29d43488ab89d9f155c55246b1886a0fc483286b109a20fd61f883f3306a3b743588ed3086e10fc76783f49ecf110c8374ed39dba1ac41f883f3306a3d9c76983f49ecf3b7435883f107e660d47d783f49dbb0fc41f998351dba3ecc1fac3f507ee3d9a7e8c6c121093ece83a83f307e2492421d925a9dbb0fcc1f88faf1db93e6643895e49ee70fcc1fb94d29ecf178c2efc5df0b111ac635883f307e2418c21b906a8d63111435848af915e5b8200ec4350039132e21a84ca803b007400a80929e7b21ec2ec4f2983ca079c1bf4efd8b3e53bcace4efb81e25682774c6f92cf53a3605e92569c13169c3814cf1afaa21ea677c7c710ba) (ReplayFast.packedGroup 6 0x16042be853d008a24ec0038761070e1d741c994f129b20c344a2936330660a341e4849f1f0d0a3664a8ca1193a324c3978322826b031c1598005019211a409a8743042a3e0c2218f88842b33ac1c68393069633142be85810a7a60dc6734135818e0e341c982b3000a03241a5800708d20e1c2ba875d0b020c3c2858135198a3f347d58f7906363ce209ac0c7000e0acc0028469072e0e1c1c6982d306201bca83984505160adca44800707260e1c18785850afa15d43ae858105ca4d4c6608cbf1926328c4ee8bb28193001c23483870aea0e4c2c091b3061a1cc428680c905ca32d465d982d1e9e25ea064d1b30b0215d4398850d000e0e4c1c3830d072e16143af857d0eba1c84316828d278200fc1e484b126a6324c64d8c99192e2ec41fd81351e1d001615980c701921b443ab91b3042a00147b4818d1e1500163ab91b30da208545118643000a1cc43fb400587260e343ab91b3000e0e1c1868743069a1b4410a8a23031a0c7439886430ebe15d43ae85811e1e14342219415000a1c84706862d0d223c7a18ec31d0e863c8a10ad1b314463e847b88f1b22fa1f6c9678215063a1d0c7fa42159ee2190c1c68393235a50ec10a8fcb00be0a5c7a798291e0d1d5e3ae87571f7a3f6a3abc6d114461d5c79587df03023c323fbcf0d28963e6a3efc04129e23e6c22180930e8601bc44547578eba061c7de8f308da3001c79f86431e8a08d47a886d11e4a46cc784944b0e623d1a368c0070636018ca0a8f4729e205fc78440c98566031c00385850afa15d42c086d101923d147a88f3f046a1d5c17291b31e4a0c6c031941529723d1c21e80571e926114ac38f590db23d5a3abc0071e8a3d443ab81871e491d5e0038f5b1ea20e4c1c3830f0cce16142be85750b0246cc2878f0909e6373421e87551e9e3d22064c0c70566199c06487df23660b943fb87551e9e1d5c7bc84f31e15277636188c48fef15d42c083932366143c1728007070e0c3c3338dcd2f3e27723abc2b30c86031c0648a230da2001c1c98387061e1d5c3ae89dd303237546e9889311221f7496781fd03f200d41d786930002085c10c951d04921b0cae787f693bb1cc4c1647df9446199c4d487551e9e3f2c9b387311f75032606382b30192199c037941d0ea90326063838d07260d2c1598a230da2001c1c3830f0cce0e5c3af857d0aea1d742c0853b1f7a1dec3aa87410be619644fd982d13ba0114a3f84150a1e1214049801900d2051c15f8f05035206cc1618ef504b600d404f93cb0fbe03224fdd8250cda22449678587146628ec4fd985694773e743cf8f2e94673dc44fd8f6c944708ec1188f6893f7529c79849dd935210f44be49a99f420b8c7f9497d9fa60b8c7ce42b381320aca18fc31f1e4d25ee1c9838d069a001c1c3830f1ff625ec4c884ef1f563de44be900693230e4c1c6834d1f423dc44be8ff492f70e4c1c6834d1f363dac4be8fc28f171e2c34986911a351e2e6ee86951a450ace15980c7000e0e1c2ba875d072616044bd8ecd1d823b843a3874d1dda0c3c77582e31306195cad586731dce18a42858ed109de1e2c6f549839dda001c7608ecd071a0e4c762834d12fb08b4ac2497b818e3f047ed818f1f3d22267de8f9e91071d843ae86250d51203e1ae96788f47001c7c08f4305c63e4a172c0070f463d147ad82e51e111e8e9e882e305ce3c32364c6250d550f260038f431de2098c7c7432f8cae5af2193c5e7095d0c8e0038f5d05c23c8a159c0c70f46031c1598fa52782010478e818d1fd90ace0638f351f4a061c7f64299812601040de40c79f8225f4063874f0da1031e4c180c712f625f44cb89911ede0d5c00387570532606444988910fba4b3c25983c90e923d7475a802f03fa220c1659745101e0cbc0c28ff4853325f4063897b1306265c7b782991126606214cc2b3053225f40638f6f0c86078c36488888567031c4bd897d1306265c4c88f6f064e190c1ab875d14ca298c3368a2511220e941ee92cf103612cc958929314b90a660638753056625ec4be8983132e26447b78323064e190c1ab87570eba1b94393866d1d0222443a792cf1d66401471c84b305320e949e383dc8d93031c3a982b312f625f44c189971ede33ac321866d11224b3c25986c91fcd265e0038237047a3cfa4c8c98312fa25ec3a980c70566001c4c88f591eee185c02c82189323260c4be897b000e26a402c899713221d247ae49a9818e3dba4cbc63d000e0164a1d92cf112255844c8874f1eb5264630b82189307026476c497d8ea63f7a4bdc7531fbe02644b74401ae8a2072159cf870e9e1d2404c82b308011b4600386170c263d6a200c4011aea1b5414b8fdf12fa3b62200c0070ec2196c368829712f63f7c4be8eed1d823ae4762863f0c2e017c118840092fb25f430b823d1306224496784b31edd260ec0c866d0c7e3dea4bec0071e7e3d6c7ae823709664f4cab0497b9fbe60c4435896f9db211247ed486b80de21aa063d2c51f0e1d4c063857d0b024d0c3a4853912de3f147f38fdb1fd63c1428d94b092df0aac16248a780da229c15588bc92b75e1c40e40c7818e4d0cc178fde818f4d0c4ad80c71fbd256e02293769297343c58b80f1186925162ba8581272d24ee0038397070e0a2c9798edc925f001c7b28f43045e3b2245bc8b70d8a1b046d448b79d46)) (q (ReplayFast.packedGroup 6 0x1fde287958f0a151e4e3c981108fbf11cc3d8c5d7154a12223d1c3c70f3f0e7c2cf971e8f371a0c06347998f8a4afcb7092e50ecd1d5ea59829e8e1f056cb22402f805e08bc02c92d128750a1e13b828707350056051804700291bae2fe836705a217fc2f982b28da758d4aa646d182560d84b1a81aa8d2f01d4216466d8cee196c103462d8dda4e4c390460f895a469402b460d8b1a17522eec40701a612aa2bec3930eba0e1c003830d0e4114562e485148aeb012c82d84190c661db2053c679014e120a00ac0150f3113c600a91d288d30054bf54441802a59221eec0152f050e5600a966e869300548654333802a332a191c0151ec50c7e00a965a863b0054a4c431b802a0e52172c0152d410ade00a958a85670054af94291802a57b2146c0152add09c600a9336845700549f14219802a1c3a103c0150c19009e00a802683f74d3c2fe848283f301bca19413586ce4e02064d839063e3da2063c5910b72232a04dc047280902562cb88ce800b01142094001802a000409a8095019200140f582b30cce031c3b0875f0afa16040fc87550cc208a4bfe860d0a7607ec317931101363ea436c8fa683f300540f587610ebe15f42c086330e865f2c9eb853903f207ee0038f9d04763d2a0fcc00701363d147d68fa9047a146c7c08ecd1cde229c25c8f028137001c11d823f1eb2026c7a18ec11cde229c25c8efe800300149a18015026a0254064800503d60acc33380c7000e1d842c2875f0afa15d42c080011e92190404d81f903f6198430686eb0c1e0b94a05804f1122161ca5384211e4a014c030822b0692045c77f965b267907ee0038f450eaa53c40c68f0883f3001409a80010b021614003857d0aea3d2404d80c7056602540648667070e0e4c0fc87230a72373cbf0875483f300140008007018e025406481eb0ec20e1c1c98f5d0cc21bac1878cb48137001c28b851b0a3a3d74c2e8f248003031c04a80c9000e0e1c1c9800129e20c3465a8015018e0014064875f0ec207ac04a80010c661834a7885810afa198429c8135013650bc7ce82e11e21026e1918fac8003005415980c7000a02540f586670ec21d7c000862f0da61832000c0c70566185c00281350192199c04d8fa71f9e3ffc320940b05c6224c44887dd0b0e1d540fe94a700023cdc210851730b9026e0038393070e031c18782b30c2e001409a80950192026c4be82e50c82502c027889311221f742c381fb294e07e47798f2b022e52a20fcc2e3031e3ce41388eea8137001c1c98387018e0c3c1598617000a032410381f91a321f7476e88931f2e502c04d420781921d743498dd2826b025406482b3018e001c1c383931ea23e8430b823b026a3f2ca0588930fba45f478d94f1061e26a465a40958192001415980c7012a3eec9a180071ea23e8411d86170ebe1d747e5936728160b7c4d4889326461f7410394e92b5213a4390862d0d2a3fba04ac0c9000a0acc06381350432185c04a8f9b1f6208ec320940b112622443ee858722fa529c0c78f0f1e5a3b44020827180ee024a04ac75d1112185c11d879b012a09c41998fd3051a00f430b875f0eba4c8c3ee820729d256a40fe84e905be1c8431686951f9d09c630b875f0afa1d742c08ed51dd64d9ca0582df11264c8c3ee820729d256a427487210c5a1d0c77385391dda1a5c28d8e7a812b08ec3cd8617012a3f4c138828d912656243a18fd484e313c47888271030e3cba04ac06d047613c43cd861726ce502c16f88932646081c2749489012a1d7c3ae8f211dde1c84a34862d1e3d09c608b8041105508660038fc100ad04d69a180048193001415980c90566001409a93430cce3f2cc1d98230db23fc47cb8f88826b112421e93431daa3f14ac38fcf01363e5c7c240c9a68660b2002c2b3018e001c1cb8399070e0e4c0648005026a25bc14682b704320c747608ee11dd6110c768863329e20a44138830d1d763b9c75b829306350c7600383970b0a0e641c3857d0aea0e4c2c08449088e3d447f98fbb0c6653c41488271061a3c6c7f782931dee0c6e170826319250ade7d084491d990a3676284491ee108660038393070e1be418780c9071a08647608ee105c610f44c18ed51e9e0d2c75e831b196108660038393070e1be418780c9089211047a88fcb005e26a4a7389910fb63d3c967879f1e6504d63ae877b0566031c00380c919d61d7467483870726334409a8cb5061e1c6c37c8ce5042b165cb3341358566031c0648ceb078e1d7467483a50b9e04d4092821504323314165835925123e847b487b107ba184c321881b0cda4ac444a925926ae156210cc2b3018e0324675875d19d20e341c9834d0e7a1c8ca9d8ce6842b1d7406382b30192001c0028ce9074a33ac2cf8bb706c23d147668f690c2e016410c81d52cf230aa09ac2b3018e001c0648ceb0eba33a41c3838d07260c3465a82e50df21d0c1a68cc5079a33441ac88e5277e167c2cd8c97176e590467040c9800e03245118f448193001c11d82351e7d001615980c7000e0e1c1c9800508d2032409a828d042a1d0c18787a319690a36022838d072603241a584690afa16041468743056e4ecc29d42b7800e0e4c1c3830f008a24ec1c6834b08d21d843af85750eba16043a085f328fe1054355850f056e127c1e487a319250ade2c285750bba12ba146c6670eaa) (q (ReplayFast.packedGroup 6 0xe9449992a9128d277e009801b012207ac0f781e91d7e2b1416382c503ae5abc7728ec113b308c476249d596fe0dd4b8749c98b225a924dcd27f07bd1d5e1d18756933716dc54d4977957e077a4a9c3b512a525c62c885d492cf0494bfb495383de07a40a1831492a34ac44a7c5b90ee9252e2c893ac927b02ec0d54937839e51aa498c5530c19249e1da97f8924b16c452f491da30a412411791c091e71aa4149460986c24be22fdc1eb0036008c0f781752da605e2176c1eb03da006c010972502060afc1ea82ed12a513f62d084db25861d1429e44ed92ae23cc52b43c9878a52da17ac1bf03ad0bb650f810914150a163bc82f509fa172414289eb13b227dc26d83a505da25441e289fd2bce52aa176c9d90ef227dc1d285a103aa26a449289d515a20f044449000850b13f417a87790026008c48e839f06c20a140ea89a9028e0f242d092c30df20bb44a38acd26de287a176c5a125861be41b0839f0b9213b44a18a1b02560b2c1768807103a2a0a276c3c709b60d841cf860300361e8c49383df0596207495f96a50ab6166c5d88931266a4d3a1e4caa7126e1e8c5564285923a0d841cf82f50ef20a145538965120a07ac0f69581155a206c2769679138e32d4508428589fa17249c4891d03ae253c26d81a106c2182430181eb003607a40108103269e0a14286850f266a114c22a874f09061eec2c48985129a23bc0788f02850b13f42e493890ef224740eb894f050a5c94301801b269e0d841cf88e907be207c3de84db034204940d981b50792100c2b787430e9a14f4237815100fa06421e4c01b0042040c30485fb03d607b40f486a909060a4c2c4838d057e0b0c7808f651f220f2414d894a850b136c0d085c90c12180c2fd81eb03da006c0f48021127a14340d981b502064d3c9ae8435098e11643548483052616241c69725057e0b0c7648ef11f1a3c047b282851f21253e2e4801b004651dcc088514927b180c00d9364923b13f417a8a3709b616843bc8a4f0026008c52b891d03aa051c495850f02563ba248ec8fb12ae23ce0848a2e89fb1de40f5801b004607bc27e81d502ea23cc48e88fb12ae28fc52b81632d7228044de83d528061d241aa491d8046006c0ba81eb073e0d8447483df10364adc958891d12ce2aeca9a95a12cf256f435a80e3142a1c8c55a9301121213b44e4491d91d20e7c1b083df10364ac40f5870312e25fd42df96b312a654244a7872307aa5d92479c023003605d40f581ef11e627644a889f713de27f41d28ab109da058c4dc89d506ae500a474c3c5078e25c227ec77909fa250c527880987462b349548a9689fb075c0f581ed03de13f4404892b127a0d844a383c70b7e5fd453389272a76206c1eb872325620d543ba96b303921ad415f8922901313f40118013028e0bd4095859f24821f0c3e692b111aa202451b85a1147e23ec0eb81a314ae179c92c967b2b3a280437c86832d665114afb83d70a1e5f0c4de8a2913421604257972704fe4bf2404c59f2e7513f60eb80230026051c17a89eb11e624944ec89ef09fa27544fe872f2a7513f62cf81eb03de0f5c4fe83c72a761c8c1aa834d02a225dc1ab808707c627ecbeb881f13c602b43de8a23032e153c4ef42f58ef217ec0f580130046182c0f784e90e420534537899b03ae13f454783d713520bd42cb8809124a27bc4fe830b0b7e1f0c35c92b106ae550ca8448098026006c37f880911d2024464d891c85eb27dc550894312262ad41d4854905ea021c4c74a8f8ef229bc4cd81d709fa2a3c65d83a50dfe24944ea830b15a255ca65dc77914de266c0eb84fd13ee250c50d859907822eca547ccbb13ee250c5478a1a997732ecb3d8924997732ecb3d892699770d8464ac2cb2e1d13f627489d91256293c64a85990dfe1f1c42e84fd147e26a45008ad1059654624d4c1eb03de0f5c0b7873d06a9266e5378013004613a40a685fb0c161de4390801b03aa266c4d48a4f11f61bfc048897f1937021c81049a9993625ac4898acd0b8e0f141b0839f03d607b453396791352206c50d89cd196b0f54b8c4c9b993625c4651c3c716fd326e1e28b7f96fe510a4cdc1d50026008c274814d0ef2266a537c013004613a40a68779193604cc0ea899b93b225444fb83c50b2e5fc496e88cf13361a44b208a6e90135b743e2881d07520d84404837507b5326e096813312493266b88961a992f44c489691a6992b24acb6e8a36976f1c4c9614bb387525c7a5d8c5390a761c8c0a893ea96ff23544128a6695a30d6c1ae89d89597004c01181ef03d20c3c186871b02912afe0d0875d077a4bf255cc81b0ab64c2a552d03307c52a864fb8361149d29be4f186ff14dd2a56165972e951f0d64ba84a899512409c8a9818921dd2a26544901903064412544c17f02fa415a15bc2bb056e0ad2530c10f2aaa175a52dc07316fd294e23d90608cdb081c336865108c9290e15d91c9063d28eeacd81c294670b44a864a238b42100c994857f0a1927ee2ce80bd2fad27763ac85970f6926a61e296692cfd26463e2830a93075554087497d8a9a175217cc72305f125ee2da860c92df138c0b3853c928b007c00c84f092771534ae848e5817654f4aaf48cf874a53e41f048cb877a16c40a0954e914f0f1c533488b8d064e9a35cc3a30d722a0a444c7c5257e4b6a415c125300d) (ReplayFast.packedGroup 6 0x23dcb8c85812b8a2592305ca2f132513b616388fb14ae0a14517860b03aa13b2495c1eb1d8a25dc11682311d9a1d4c772460b91f624ac3058753010e277a51bc0f10b8a2a92517c2c510e623bc4c7897f14520e9495482ec8bf7008c46785fb25b923de0d083b925f917ee37c868311ee06cc2fd8284945307540114a1f905607545604a178b220f9250ac5c501e24aea4afc32505db0bb4407895e928f0b2c1bf49178d22166c1e388ce91ef07b40f483b9052521ce010894711f61de40ee83d711ee245c1ae83e310364ac44394a118b925372505c3d911e127f60f581e9123927ee2d582712585113ea4397c8844f19ac045844e80bb07a401382530456531c113400b80ba027c00549f785ae543a4f8c6371aed27be26d957893d70ef4bd949e3802200340bc49d1875e5e243b449cd878a5bdc55c97f08eef1ddc27249cb87464eaa4e3c1512d212706883817d20b10c8e1b383228afb1d7c2be4287800e0a1a2eec5af0bb91c0e1cf8702937f068cb57447b887e11ea4dec35b2fe926ee003943e936b16a45db496f8b9a25ba4a2c011128915be2d0856e8e3b16b438e49a58c46602a18dc38b0635029e24d80a6934307acbe549998d3e583a4bbc0071d8125d60038f5492cf001c7a142ff85fe06d40a5495787624b6a43ac1a125210ace1ea82b286470f541914391878646f2169c39105a50e5e1cf887485cb0d9c172431b872e0c6a499c1bf28c9248e16c86f692430ef43d386a701ae5904a2c95ee921b1444979892490b3164466e85910b262eecbd7858d19fe34144868c9f2c0232fc1cf8858921b0e8442cd2a919f5200e1e1855b0abe130c401885906de5822248c4910ba923c63ae973891871b644674035806a3f249e1487380420f64478906f0ef22432200c6d72a6d07661ac82cb049500863bc875d00420eec20081d925f920ce2dc942688031de40ef89b307b20f5c1df883300421de42008967137920ce3bc8a17158e01cc4f88a47073e0d641ed881b2562248a0e8c39f2759008641980130042074406c8abf077e02b44398933118521ce009802103a2036455f83bf12421ea43d792b1104221ccb7b89b49243004c01081d101b22afc1df80ad124221cc47188252dee26943b8899890e71de4439492395224a4c4e5492195361dc44e84833802600840e880d9157e1de441948c392ae4bbc517456181e6230a0e8c9b30ef2248c3bc89770ac226cc0f5801b03d20efc1ec83d7039e0b0c4908925080251e44dd897506ba074456249478ef225da499c7791247291c4d08a57145e26fc9478abf07b226f2490c9470b7226fc4e0892112664a3c49149c18b260e8c9d649bf92562684aad8a2e928f26d44a3955b153526ce3bc81dc935f571c1f149ab875257020e8c75303a1266e1ea83548da30e8c36845618ef2291c563807313e20e7c9548a9088032afc1df85610802605c52b4561877a156c2c68561274e1a0c200942714ad158651b8401877a16c41e1899b0ab615842b1858d0b1e1004837942711c61a0c41293a72f820f841cf89ea88032afc1eb83c3143e26bc5568a7f13fa1c4c1cf82cb0f4e0f8420089b493372afc1eb83c3302e287c4cd89aa935f0f640f58013003607a438a97bd0ea60b140488ac51325259e3bd83d707b20e044e589d11376259c2dc89ab8bae26a6442899f904a4a524b3c58d0b1e271cb9589be92871b0cb484873864a27048378a909057008c560480982560d8c90e47778f8a21ec49d460386ae0f8a011c9431012250c4158023050a07a43bb8603078223a44d48a1e9057008c4a1882b0e9e0a141b3887290571d2441549098df2259a415c35712860e8c14283671436263c1e083df050a008c2e48943103a207c3e287bd1056136c38d97f70a7a04940a88191010e244a439c59f06ae07b40f48873143e1b4c1e089b5119e5f5c1d986832d3921ce1ab83c7135e2a0c3ab83b305fe2074bfb92bf10e626aa415c30b154d180e0f487770c05182e1d9860a8da75e2443945fb83de07a4a474023850a008c1ab8acb07661b4c4158ab5136616fc1ae8a1b0bf61c8c1e38f7d0ee520ae369828500460d5c4a181e90eef167cb33979b0df2207441583128da70a14011835715960ecc4a18acd136a1ddcadd87cd11aa21ca301c59f2fe2180c305c1ef03d20c3c416830c8c070ecc4da4023850a250c30181eb0c1607bc48487230e820d9c56583810696008c3698acc8eef02ec48b46d38b3e0a1456583b30da626d2011c023003605d41428acb0766250c0f4899f156a16fc4d981e912860a144cf83c715960ecc1c081eb002607b401089e301b2427caee81c91036424495887770d6a0a6c15f89cc93c702ec489499f878e0e8c2cf89e292130a14011801b0bf605e44a181eb002607a448483b3133e286c55a8acd131e1cbc0b09135228608bc048902c933f0a144d7899f157526be1e389ae933f287c4c98161133e48740438916933f07bc0f48125025a0c5438d8aac92130a14011801b0bf605e44a189090026006c04889ef133e286c4c791cb1225267e1e383a30b3e0f7c40d92b124b2267c95188f693df2b3450f89b5122e0f04b5195fc935f0e8c0f781e90b3e26e4b1e86b892130a142fd8943156a28544d7859f07824a8c48449e3937250a435c45fb83d60d9c2fd83508da71b4c48b49439286)))) (q (q (ReplayFast.packedGroup 6 0x1de40018a5114b2256451888450b861d641f483ef07da066c2cf8817108e277445c8a2a93bb167c1f783ed0eb2066c40b87c3090a0ec42cf95bb035e02b4092812d154127362e1890b87d60fb436084bc920f0fa41f68a56917302f4245484583aa24b23f9c3e907da5a5c2ce8e8c8fa70fac1f685c5269607123dcc1a903ad17be36087f28bdb0fac1f6890311fa0c9436092d289fb211424540038ef2000a09bc3ef07d61cbc296400380062b3c09b87d711c254d43608a98826f000c56783d31532586c48a400394be000c17a84fd078a0e9409b9669152104de2f0819d0eb217bc4ef859b07da0fbc4ee92bf078a05440ad85ed1536206c95b81372c362464485976d120d04de9588a87074a284409b8a8c8bdb061c0c185e70bda1ee422a90748f730fa492445ef878a0e94b4145ed87d6496a27eca95125a29641e98759033a0fbc1f684fd257e27744ef8a390b36050c51589db075604dc52095cd0fae2384a828a30826f100c2b786f903661d94341940c80072a543ac819d07de0fb40018a5907a604dc3da84fd8fa228c477d88fc826f24b42d2859b0b2e28ac51c8a8f2bc22324baa8a408007000c0df84fd026e075a27ec3c50eb206741f783ed102e1ed440d87d1153613f40e141378006166c2cb813714e259044d689cd09fa2a6c552881a826f166c2d283c5000604dc3eb81c32b9a054427e8a9b10364ac450895e11216586c54644fd87d20fac0c381832222443c22a901a826f0f141d2882307c100264ff8fb71441000e54a8759033a17bc004800307de17b41f6812509fa2a443e887d3256e1f5c95f89dd13be1e3c40d88e10b362a3c1d283c50d6228ec533818d026e291c3dc88b90e6654244a48aaf13fe58c455e4a8f925a28e45508a2b098e100c99a80d70a2215fc4d186f92c3a0ebcb3244fd952a06040be817f151e056c0ac8151024a2a5c5538a03148213f451c813306ce276a27ec5c909f92a9e3ac819d07de0fb41d2958110362074958881713ba162c2cd8aa514220fa41f595e108064cd449f924520ca137c06680d300de009a552d2b7154d2a5e0bf815b02a204943ac819d07de0fb454b89dd13be166c55083a52b02206c95b92b1154a2a9e5578a871df6241a552ca2314232a045398a112a112a8651c8a2314552a5e0bf815b02a2049446d881d153629645208a972b7a17240998723284228e254dc3a52b012a5e496892713b52a563ac819d07de0fb42cf83b1102e1ed43e1881b11921f44b70829f0ece049437c8a9102b605fcac08a392fee2902548d6d503860f1452c4a8f87d20fac912922108aa416253fc51f2a7527d654083b107d2246405e89f494df166c34887b694bf17142e38a9c94b71a44ace4a578d223bf2527c6f91b45219e3ac83ef07da15b4412979a848307cc12047d9948e219c3ec903e948f0fbc1f5815b0a5128fe2e69476945f021c1b181989453197c0fc4a1f83665d3c0a64a1b81e60f0c2db8803275a0f941b7952310f1281e261855f0ba5280614281d293fb5b2c38f963e867b0cec19e87ce921b1c4c4f595f91219239e16888e693f726142af8ffc93c74904b628a94933f267c47149df87da0fbc3da4993873e04aca5981aa931f169cb3d90c7024a234cb6193a093131a6c04b45658aa6510c04a88d30aca21c449840db808e036c0a44023807a008a4c2c3d10d9a4e7a303d5df0aa6181a4bfc58f20cd25ae1d097ba92cb278c9e0495f8a3e146c8a8495394b637424a6c18d202924ae02697089227093415f490587124bfa47dc82310e216e42c885d690634ac419241ed8d2207b2375d15122b6146c8aa446985ce11a2336c6e5292111a69ee81fc8027004c4fd4015802600521eec0130cd90e5600986ea8693004cb8b414580260512199c01308d10c8e00983dc863f004c1ca42e580260d22159c01330a90a460098332851b004c191428580260c7a138c01305c9086600982b2840f004c14841ef80260a320f5c01304e107a60098218812f004c10340278026009a031c2870415008eadc8623106100860319440803701444664013812e00840f481eb0046004c00d80910ea62b1204bc91303d607bc142834d120a025a142c02303d600840f489110e9a5ef4142809728c6241204bc02303d600840f489110e9a244c009801b13fa47e48c291c12402025c230845b23fe10d48f988fb2b72019ca1694349227008c0f5802103d21d1c488490580420d941af8a0091f7008401181eb03d246248e1822d23e923de0c0818d228923be0c0818b204523b61cf97ba91d31724998485987a24b32010c993004223a44bf8a29131221644c783a52f7523a64748021804223ba474c98f129a25fc47783c5074a0f8440d92b72c362612439d18310e647bc117908a90e708f4118904690574ed495c9294806b027c01a460b8b3e233a2fdc3c12fe107b62cd88ce8047008c2e781ec89db0e941e4c59105db1a4c9604023804607b6439877a804721cc0118a4f1056287c4b581a1058e21cc0118acd149e244c14282c50026006c3058091010e0d9449583e32136206cb6b8a1a804721cc14284ed004628a447482c70bf6165c0f68aad0e36254a0f6c8730bf6165c2cd83a507c2206c958802314520a1416281ed07aa23b41e482ed101e281a176d60105da2412476c3a512be23b20f6c1eb03da) (ReplayFast.packedGroup 6 0x2466bbd8a6686e7000c56483c50b7616341bd83732759243e00185d9159112261de800307d20fb4564858f12322abc9d38683121e122248cc58f07d20fbc1f6890f09121a0c4f5841f8df213e420f85d8921f212479e444d8b761132481c3eb07da16dc25f48f98006149c551859514ed149e2c6858f14e111360ce83ed07de1d642c887b510f625c2152c2c705490dee1f783ed033a528a004c0090483000c0ef414f87de0fb42ea837b10f20dcc1b88816826f16441d2837a8013053c09b824102c205442da87d9089a002451c88fd1456149c52887590b220fa41f783eb07da1754a51887f10865dcc51284031f69149e51c83bd274e1a0c52c8edf0d8228c2004c15102c21134293859100122abc47aca73150d00260b08009143a3edc4fc860386c25eda004c161077a4e9c00488f912323edc47a839f2552240a004c6030d4e5edc0c183610bb221fc44287af104a044400480ad2c322672301ca091f6e5edc1b089e48a4f16d429383e907d61754409887f1086180cbb988f91f6e23d2301c6031f6e2824ab88a048c07204c1f483ef07da27944f084030c0624267da94a28c070fa47dc45278b6a284c1eb881313da16d41f783eb0baa21e44428861104a149c3918602889b16d41f783eb0b1e175443c888510c220942938723089a28e4509881307ae27b4301c60329bd11362c785d510fa1ef422689090b1e204c05696190baa221441283e306ca25e2484c0ad2c3216ac47e89db017e268c1dc81bd024a28bc4c04813873e0d841bd47d980060772306c6f90f4d0dee1f783ed09220de41bd94a2889b0fa41f6858f0899090612081368a5321f42ec444badee26b2004d6f707c64a541e38361001109062da83eb07de14a43c7887d2b9504de0a7800312822a8c56480030b7e04dc3ec8968826f000c2df85ab07de0fac2258a49121e27cc1e3813714ce286440d83d725622184a8485290e4605441e38a67103e1ef441087f50f5e0d84001898b010e28bc0928111015a06f41c183b906aa26c41088240826f16fc1e6872f02c204dc1ad82cb102515d61de85b10aea24940279481083218bc4f5414f8c1a053c42ac003149221065398a928c1b053c1f4860d1f6a053c306858d0b7e13a428b83eb10aa3f1c42089091db521560a7860d0b1a16fc1f58855121317541f483ef07d621e443d8861082e14a40be84fa90ab3f1c22a8eda90a70114a7e484180de5f142a0478d86ce239a306c58d0b7e1d6c1f783ed29451136555848a8897000c039890e829f0fa41f783eb029e16d42c6878d09f629643068879110a2184412852902fe0f8a0a7cac90007113452c844b10a6113400183ef07d62894520892d0b7e07544ac83d302b6153c0a795cc8897214c2268a410b7e000c512819b0eb60fbc1f6877914a2167c3da88410a9e112c47e4853889a296422688fd146211342e189cd0d8222e442a810910a61e44501836b12b21f1446f816f03aa1dbc4968723053e5d5c51c490788fa025a45cc3cd10a920fe95f87c52dc2242486347f38b925082335c71f0f4d053e0a785288bdb00042c4444d889a240c5398918889b11340eb81a10bda241c4c88a73117220ac4b045ed80062a444c883c714e6258404496b9138625547d98a67134e09c44f4444d8006075422685ed078e29cc52e8935141a02241d183e110421ebc421810f0896038c2a7902f151917b654e81d50b96000c532894914420f5c41f8abd02de1cf4bab85ec889b1fcc0018a6506ba0f041f483eb011225241d183db1042210c226866b13291fce1e087f314e629ac49a85a306ba4a543ab881b103a2a1c95887c5257e496454689570ef22a624aac3e907d62084421844d0cd6261a483c955120e283241fc5bd107d2a464ae890714b920fe1f783eb07da153c225883f264a218425f91fd0a512a3e215842d0be6003420a4a6f882a15ba52fc079269d27d62ce8bb29173171c45c49df92da1f4c54c499192e62a74483c3c50fa50c5e32f831690cf104c208800d29951f4e07887d288970fa41f5844a8fe7219c3f985c7033a26443bc890693230fbc1f68a6e920f219c3f983c510aa2a62433ca4713e9211637c89ea8fe71fcc54781d512921fcc54781d514bd1fce48387790fe624522f6caaf0aaa2642001c0031232240c2e185ec8007000c43384c7108a277c53587f303aa24d24efc003108a29cc4ef81d51291277e4228867098e277a1cbc161072d000e0018a9112c1291e1d2859b148d2a46001884514e625ca433c8450006219c547c97312c229ce1e3885490cf219c42281d51292297e1e388551269295e205956c93bf0e8c3f98a81255229aa433c86713be27d63bc8ace93bf211443383a30ef24aa454c499187d20fbc4c7c599025a33bc1854867931e219c4ef884513220e949548a8693235e6c4c8881c93bf263c4338845000625cc557972113fe277c18585490f8a2af440e86b107c628841ab888985a25aaa433c98f10ce1b1c4fa48678b422114363859f03360e9448388672f3616fc40e888914e52156a5b88551399263e4c78949108a0e949548934948f0fa41f6869129de54c24c7c845074a000c0ea897325522582363c403131e1be4b2185730d061b1c9db4845908a23f2508c6f90ed21a0cb2149df8b3e0fa41f7812d19de577a4eed4c1053d22e62e18960908b)) (q (ReplayFast.packedGroup 6 0x5e6cb35881b10623a124cacc09122e3072005c77b116e1b5400549919d324aa4755400b8bce0b1490840038006002a00ec00300391df6001877c8be3000c2f8486d800621b23bfc0030efd1e1e00187868f03000c3c0498b849e0a424c3cd631df6354a4c0d7cd28dd15a62b495391df6386a2b4ce270ad23a8a4bcc691091d25a6a228e92922b0f640e946e78fb224545fa8e49147a1b9c05695bb2d1a1f0c3e487cd0d161a1495887af114a23548638e5d0d8225e498146e78ef624545fa8e5d0fb239244b48e3f0d82168c1d8859f147a4b04341868b0d0a179c25784710afe1b9c092812b025a3704728871b29391b9e00185c30b3e066c3ac96e12cf61f0c9589325102e4e8c981864b0dce582c3994979800625cc37281110dbe021c31f92ad2ac125ce044811092e3131c363496da53e56ea4b4c59f2dc602f434887c91096545472448478d22166ca8a884710964ac44688ed3296d2586232865f2c4524563fd87d918ce39240848e5c8ff707543bd45058d8a03cc3cb44ed85ae0a1213ac3e5122902de2c897f106f613b4282869306ee0d941b088d111a61fec45288712dfe09d437085d9016e185c0fe863d0aae4daa4aec5b7275925661ae97b68d970f0c6d4464b8d961dbc32584bc92ab3e2c1da82d106ce5404af58945063e0a14b284949acc61c6cb0c8511015a0fe424549418d8a286a49fce2710a2386a49cce5d20da360a49ac3c317650f261d783c8925316dcc0a491b88e2130a48cd5f7183924562eb85b91d45242e1ae962a920728443b348b985a25172420c1091d411f6645c8ba10ef21f62409c3c7254e540a3ecc81315fa22e45d087d917462dc45d283b1108122e645c8903164e2e945b885cf172221442c6858f17322e24484d4390f4d23e61a0811d11f1240e5d28b710742210247ec3c707424a9c94948b9974a22e45d148fb87864eb247cc07702f123d636697b090a31b04bd84813974a204c59e81c71721204e5d2885107a62d3c5b8839f07c2204c40d48eb82764cd2428cba512662e844288779174521462e38b712f360e94407881b16c20f541688851224922e65b8885591f65e6a428c36716c220ac5b84841a5522e42409d2b1064a2e423ecc1d515c91f4e1c091248f63101cab142418746593a001c0030352090237fc6330821149e38d8da289f30b64ac9444d8e721cd404b444b8d461db21f7c12512490fb61b089d487d316fc963437186c20f1464c40098b9a07bc0e94003800600245248841159104de97581d8801304dc4a4813711d604dc49a81370012153449f85531272136c1b8891b2af222e44944371826e0f4c3e98934826f002409b83710aa623d41f442a5adee0a9440d43e98aa628e21b8c1370012154c5574359877a13e4aa8844d1249053e06680d3004d04de09b8009029e2b3c1de8713274e1a0c2ab854d14ca2af46d18a81153a16dc1ac414f826e00240a783ee86b30fa41f6858f0f61053e2a68557029e0ef49d387130eba16ac0d0844b09b658c428583590946100c2e6895c86b30dc45188a2b0d82163c1ac43718b721d6c53989e906e229aa225ca4114e62a321b8c58f06e2579220fc57309550fbe1f683ef12da245452883c70aae15345318ab72c6227e4533881b10464ac499288712f7e25fc54c872314f63ff44819757139e038cb2883ea87df0f4c0df88f887d716ac0b681ef03d6295a1bdc69313a10dc61f783ed10f2221440b882506f2299a1acc3e510a20d620a7c1bf0fb104de3b180030ef5002609b86ff00121d6c2c885b907d20fbc1f583ed2946175443f8843138a23f4bb98a251f6a3f1c2288fd6801300240a786ff026e16e42ec8879264a242c546414f826e1bfc2dc875b0482107c528837114f6163c1bd8813029e25b44fc835706ba222450e4371878e16e43ad83711552112c0a1891913f1112e2d783e907d6578453185d910fe210cbb9891486e30fbc1f6858d1262528c44283712c11107e09b86ff0482107c225852706e6176443c888525622094453832513d1149e2ec812510f6105c293887925620c94543452787d20fbc2c684fa89f3013ca7894fd13d5112e09b844b0dfd107e09b86ff083e112e2ec8879264a2734518441f84821bfc09b80030a4e112ca1c841e889759041e389250b721d6c1f483ef07da21542ea94a310f6221420b8825121227ac37c84f9089524261f484a71f69149e09b86ff048216e43ad83e907de0fb44da85270aea242242ac58d10a923e64ef891490ab23e4b2089ad07420f1cbbd83e08dff215409b4489814e27aa226d05b13d5107e2d892c286e716c426d871f0286143a1acc3eb07da16dc25e4137801209041b98acf026e2a045238a58826f002455e824106e62b3c20f963113fe136c0018ac914b211344b9957914420d6409b85b71539107e557841f0dfe27fc52c8f8b00062b2422689730912243e271816702724ec2244c003159211344b98489104621c450b8a9c89134df435889d314420a14817441f955e000c564859107d20fbc27c841710f6243a1b9c1a100060fa41f785b1077a122452c8ac915022af41b989730b9a24b4557858d083e000c564858d07d20fbc4f587a70d0626dc487887b110a1fe420b882509f6049449280ad2dee0ddcb7f492d8eba136c389971b274d0dce0018ac9078a0dcc557963113fe) (q (ReplayFast.packedGroup 6 0x73c1dc81a10e122754007800d01a20414492824d11d626be47882ab01be26bca3e49d18b9a03f44e8828493ab27543a1896f050927a624188f10b12138406f49e581a227860208924935f0d5c4d749df829a009c065892493b721044f548bd917a05324eac3b90e861dac29f896f00ea04149f980cb259624924e9c4e10ded274627191ae933739142e7899b1c7107de06581f6933b16344ce49cf85ae23c24e6c81b10f2299c4bf8dd6936f25fc4988e82935b38ec4c28d7c935316e44bf85d50aa638f24d3c58d0b1e31e24cec58f1d1d266e2698551226d2646212853a92930d6c64a493f8d9a4b249494939803200340a648eb8342093450f811911e1239e2a98eaa916f4e6c517471d843e266a365d63506151a36263840308cd1a1e1de87a701ae1a9c2f395528ad303c42e28efb0d824d22125c00b0ef2092a13ac553275507de068802683eb07d40fb856884971a1c0ef81dd0fb2002c12588e711d60ef449c83a10d960f6445b88cb28724e9c38e86830d3609d4346855b078e4aa446b96f70d6a206c41088232562229443897bf0dc2176439186670aae2434737813b08060a14bff96510af213740f581d3012e01dc03c86648d1b0ef49d3868311960f643468df106c20f8cbdb88210aae22944868e7d0dc204ec2018667050a5ffcb28857903d6074c03c806b08d51a36ab88fb71cfa389c2ab895884eb09d47db868c916f26442c697bb04ea1c5475585532f6e0d841ae8df112aa389a365c00b12720e841de86cb2dee208441188a510e217642a988b71322222c36e4939877a358c6a988512a2616344458d5a91d723ac1d087fd1d264aa474248eb9a96358c4bf8885104a0f8c1b28c9c909f137c47547fd8742163c05f8695127e57942b3848f109e20943fe8938927f0e8443d88850ff2209449cc93f06ee5bda473c1dd0fb2002c1258d3b2aca3974aac8bf512720f644738dc1129237fc4ce8e3f134e1764bc78557121a232ca1c813b1c660a1420196512ffe0a44b3a49a7877a21fc43e88a50f7a392436086dd0d064e9cbc78e51026628bc66c499d8b1e1a54bd68e4892930ef41e689490bb25e3c9d386831339268e0998194929321e4958894891cf002c69d87d92ab22fd42d883bd0eba1c54be0868313460d9cb0382d111ce57ac129831e934737fc1e6899da9ee392249cce5d1b0624e4419858d0d063944a1c89ea927f02fc34a826a8dd3164c2c78c088497077c12586879cb21f640398def073e3abc9548e9e8497002c12589210d0e16c40d086e9127e09d613a8885104a0f8c1b08de310a237c249fc58f1d26376cbad8e848dd309c4be089b70d061a342c78e9329ee3a12346c275135224fa343ce3f1cba55942c785d710f24c94958875b147a252472494b708e64c0cbd6864b06f2205c34686870dd226724cac08706c6065a4a4d3a31c912106351869d012d092e00583bb0fb20b144208e591b4e01cc6f783c306c2299c40d881d10421ffc40388a504963a4475786c30dba1a0c4f593a70e9e15d475491f30266121c87d81b3214121060ee8841001625246d489a30e2a1e9c6ca897f110a20941f18365195125263ec8995001616c40d083bb0e2a5f043d3868310663a4c4a48e2707ae0d9c1688287061d25262c7835d252a5edc40e88230aa621244388eab2bca159c4a4484190821f624d1cd9b2eb635ba4cac9411d46378c2dc8987873e204a4b4c58f20d921066c18e5d13f63922125c3c304963a7c1be80f32a4d092e3d396410df2049412548318b6e03cc362945486630cc446e47338bee4b8237ec6e50ad11b9e1d8859f0d2259b4a9846cb878e1b2a2b4c7870be109e62f584b084df09bc13c839a8017002c3ec85690dce32322b4c00b0ef6396c750856925523ac22b4c3a30ad11b9e4208eb08ad3075460d4327878a07b2005c00b0dce1f6441883270fb2268cb7b881b139e4adc40e87c52bfa25a44e692bf256226b4a828693130e1adc35e85690b8e20acade8a8b278a3edc3728de30e661bf44ca43279ac65e6c40d92b7064d2466263964290631dec00586e70fb220c40ea89191036207495887c52bfa269a48cd79b1231261e1d28693132225c62cb974c9063358c1e3979b10364ac4a5b8d52864f261c61f42439a5a203c61f400b8fb21dec373800b1062090c193897103ad273e95b92b1139a1dd4a9a85c319052736647961b1d4525c60d18243074a27342cf973b12e20f1c1388df092e3167cb9d83a507c220743e2830b074a26444b880012136378c9548df0939b30749548c10864f1b9c3bd800b106226dc1d287d907c220743e2881b2562090c4d3830b064d270e2e192c6864f26dc1d283e1103a4afcace8683218e1be43e296e1024a167c93280ad0b462644be18326936f0f1c1e08e2693631864382c705116621b24d3cc1d064a3042461c75f270d090e0ea89a3074a0f8441087f510364ac495b89b107aa590412689ad2c36269c7518cf72e3254d4043821105560874b2881eb06ca090c74c8597118526c60ea89a3074a0f8440d8569a5624adc2b489ad991e0c946414969975e586c60848318dce20c44b487d8934f4adcb0d85691d460f549a6496992d2268e1e383c5191d2676399899590de21b24b4c3a507c2206c40e92b7257e54c4742961b18f520c63bd81d50dce1f644ca8969078e) (ReplayFast.packedGroup 6 0x187c372846886e741dc83d86d920f100be0b88169004d004e1dc8013005e56c42d88373171a163c2ba84db0e264e9c2858b970d060fe42db87de8aeb004c1b989f328ca004c1b985d9110a20945bb857516aa0d841f1457591124a545b34373802600bcad88a010aea0dcc2dc86a30b1e2d245c2839f0d820d849634575802600bcad88a01141215d434e97970d4716e450289db1f32208a34ec5b12f825b7c351869d16fa2104226866f084611ac29f89e521e9283616e85ff288d28265048a01002600bcbcb95d7110a20944edc3c710a2276a504ca01002600bcbcb85cf03ba2224aeb8885104a5e041f14a0590a22e12500c013005e2dac2c78a0115ea57a45b64a01802600bc5b585b92bca21e4958932514022d5c81780e316da1b04a2a4a0396ae28069d18b6c91130d9c44449ff9682071c5ca49f994ce2d124f9c553173d27b65338b5293d316dc5cb49db94ce2d2a4d7c6a50d3e025a4d6c9ad004d00be2e789af005d09e6a4a8278936f11fc0f549afab621c1e38a87a68aa313440fcc4ab2b8612ba0ddce4f01e63622009c5cf03ba004c48785510196034401381f903761decb6f97c10d461a74420844d0e0d260e4c185d893531d0c3a48310926f001cb634551802607e42e781dd0ef616c4be0869d0d461134b6f8841124a04fc38a875d121e17340d085510f9e10a432a831f04561d5449b80aa8e130f1c4d441f98b9e004c0ee8709121e05b40e581c903f126a61e897e683f307e43bd4709819626a20fcc5b12f821a74351844d2dbe210438a875d0342249409f831f045602aca3594730caa1d52009c5cf03ba26bc00980d72c8207e4384877a83f3004c2e781f90ef526be4db8012933715c42718fe491d719bc3388096917b0f6450046f386ba0d846db456582661592009c0132b611a0626d94a0891317aca67850a81c31764aaa81108027173c0ee8013077216c40de80cb01a207bc2e689b513d2277c2a88075091203840e945518a7e5d2c3a1873913b5122606580d103de16c43ae85cd034210a403a81d3071615443a1848928b515463e781cf108227ac340871127c104163a3853e80271bcc0d980130b9e07742e683b90342041449c857513d2277c45e800f009a0f6412688eb13da0a4c0e9948311861a8c34e82ab012e51f42118357133626741f189af104616dc4388e9d1cea15442ec49e98b621d742e681a1003e138c4b785890e86120c34e89ea917b173c0ee85cd0de60ee408288bd03a60e2c1628a1e9337266c72b4105aeae04149d346f38366173c0ee85cd02de059c0b681cb0de6277c007804d13da09344f449ed8b621d741dc81a111e20a4c16e869d09c246ba4f4c5cf03ba059c0b686f313be27940e484cf058a02723a2c1fb0b111bce2e781dd0392072c0b6816702de16c43ae85cd0772068426d95e3045623c437986ef0e8927567228d9712823a2a017c02f2b6122f649c97331179004e2e78013005e1dea4dbc1a10b9e07742e685af09b6274406b95e32c8204ec4db89d3aeae28fc32f89cc93a355d44cc49cd89b60b94226840d2ffd26de0b681c903de26b6115932a805f590406b81dd005e07e4384c7a70d4e17343a1896f0a7a4dfcb4741f9ac82077401789390f4e1a9c06b85af077206840b7816703960bec4ef937f2d162794aa5957f0e121c4423581e98846025a017c7a70eba59042d785cd0342136caf1858908fe11f40f781eb03d210a451f40138b9e07744d680130b1e164401785b90b9e07740fc8ddd1c860e7c1b083c707be206c95887730e465d5a0fcc02f09b6173c0ee85cd077207e2009c5cf03ba004c4d6c16702de068401795e302da08ac0e583b9039207bc06580ab0b0a0e6c37785cd0de616ac26d87458a72142c291d4d706d21d52009c5cf03ba173400981d307b20efc01784db0b7214f4391877311c24ac4438897f07ca27344d641f9a74e14f4082c6a30d3a1132009c5cf03ba00bc2e689b7002628fc2d584db0772068403a81050152162400394a127e5004eaf185ab09b617341dc81a101fe03f414281eb02460e4c2c489d10bfa004c51f853d0a1a148c3a281f908a22a224dbc5cf03ba00bc2d584db0b9a0ee40d0875d0b1202a4241869d274d00be017858d0b1e5e846ec83c714ce206c95883251d0526a606881ee839f138429e402f805e56c2053c5b907ca26da017c5b10eba173c0ee85cd07720684267802f205e029c0b3816d0396277c00780d113ca249404e804d058a57bc126869d13d1029e01785cf03ba17341dc81d307160f6416280a70022034450f8924814f073c4f586a30d3a173c0ee85cd005e074c1c4844d13a6025c1ec82c5071616c43ae83b90342083414580a70b12138c4ef8707885214fa0e7c5cf03ba173401781d307b20b141c583b90ed61c1a017c5cf099e15d42d8875d0b7207742e683b90342096c07181cf039226bc4d4887f0f5e27544f589f30d461a74007800d01a227942418105124a162412688eb009a138447882ab00ae025c06f810f0c760c64a3e875308de5fa4924927123c2187c01749d583920ee44ea800f001a03440828925049a5164b4d49af8392073c2d8875d0b9a0ee40d089ed13d61a744f9800f001a03442418105124a162412688eb09c226ba4f9c9eb0d461a7422685b10eba06844e8973313be01d429f49ed8392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a0a2ddca5d18fe385c2dd890a992b0d8464a4a5d878e0f1463f42058e7a0f540d083b506ce0e5416896df176229747af809702d20a34b6d8205004e0c3c129830699531b04b484c5798ae54147084c9dae1a0afa63cc3a1073e346a530c3c5121516aebc687df28ca29846fc85ab1c8a0f3463c97a11fc6326e3608e3a98f30ef49d38e3b0d0653da2d5c7df002631e2291c5cd09b616acb1892c30a72142c0a0852294c32dac817816f0e7a38ec0718cd30b6e021c53097572f4132669208dba97332fbc7228d351c7a16e45cc4c9586ba36c263cce431a6a24a471d4c0b810e0d7c0cb4ab798764ed469449a386b6268a55ac69517411f7e3ef9465181631e455b87fd18f22adc1d0858f16ce0f0455a4ab78026163c55b882310e20f946ac4c798b1e31e43fe8b970b6e5794647c885104a3236afa8b1498f340bc0718013165a35642db8c7914c1302e3ef858f0b720f1c2eb8885104a5bdc60587df0b1e16e42eb8885104a4a540098c8390a234aa605c7df28ca163c47a896b02de0c642c785b90bae2214412887925625e2c39183c700260c946054c7b89aa205a501c3a1073e2c623efd4650b1e31ec3ef80bf14061a546418c670bad320e43d88492ad2393a501d46518f61f7c05f897f10f621fc42487af2baa1a54ab48cd48fbf163c5bb85b90bae21e49589325140640bc3ef8b6c98f7004c6a0897f10f24ac49928c7b183b30746934c7ba05e1f7c69b4c79810e3282633c5b70b72393a60ed3a31a6d2e861d0976f06ee2e82608c3c72ded302e69b8d2b14ce57d45d88c928fbf1b043ef4c09aa362dd25fac3d527b52eee1928c84976f5ca44924bb186ce53325d7c35d18950f2636283c8974b1c4401349499922322c629894918b9152e2dc854b0edd2e8e2db8d58974355f4061953c9163155c4588972973324c498f90029723155c740462d8c5a1d5233fc67f09052e26348869518812dfe2a98e9c8cff19fc1cd4b7d87420e946a6476d809e1db252cc22b14b127f60d2974892f3166c4bc499386c2264a49bc3b713f9018e3188062860f0c1c49b497b8a8a25ea5b8c5491fd10d061a0933e87530e7c1d44639878a18e25b0c013049513e639b84f8969f01a4a38439587aa0e525a2c3cd176118b6319862c93730e8c4dc43dd8cee0f7251dc3c51475290e2a697fa91cb0f6452145c1875a2392136c5c104d900ee221803a967b0f0c1e38b4295fb154c2c68afc964f0e941d18c0a96430f0c1e38d9695fb0d841cf849095cb108ca414ad18d225d32567d6f71a1d2b2e089800291eb23d4a324ac18112260a55cc12d1a7127566fa88891c5523ee2db88fa91eb2b0400988f513aa364c6cb93711a1927564ea8ab90b72351c1d08812957323f44fd8b2093ab27545c648f580262b042c788f51572343c4b58da0957323d42c780131582214468a87fd168523d62c78013158223d455c85b90bae22144128acd15952ae655c8b9691eb0f0c2c785b711ea175c442882514ce2b346928889156d2b361e196f6959741b46ac4ac9864a2f42563c6e50e092b065608d7d1c76004c69a8e45251e2daa560c58f0026173c36a84cf158e2b046bf4ac785862b1c6c486c124212b1e16186c524212b068368e4e957f04b46df47df81c61f7a55ec6911acd2aee59c86c3172d2ae64ea87fd1ab12ade94a8d30956b4eb4bdd89e884af5b7c38c8096841f120412b4049841e0134024892493c300fc4f04aaf8e9214fa556c7490a79071e59781c716952aae555805694af011420c422394ae088a545c1f70366543a531c24d051209345318a8a95574714118920c933714fc29c941309b6266a554c18d20312a9e0798c2e954b060c8b24aa389b6143455180928edb4c24a78876c8a1b0114020850c954701ac03794769537138454d4a9995323a3a550d343237e0d4254ec1f7036627de0b489f695371cfc4914a999bbe159474b4a978e86143a540c0ef1501286e50d9216952b015c54a9057045e473a54ac23930092a4e02297d29523015c548823b045a478a548d22f0462473a546d4eb0a712a2e45a828a95135b7c475494daefe5ddc0c7894c950f17cc8d546f58b061bd2540c0f11b3d29ee0d2935894ef43fc8fc817f22950946128802709022962539d11320ea05f48b24a71881211aa535c42911d65f4429f4a65986641b46114a63851251c252ec21d02e251f237ac5810dea0e6a52cc02703ee02aa52bd4d50cae597ca4143a987560ea45fc48b78266154c45b85d294a3112422190628f2b154c09985d305d21e544424a4989b651ea523d4451cc528e6678893092c71c5451c896294831194022846c947b0b4439e83d506ce537c1888a39add24ee2518c5712c0528ae0b881691359194e32f865308d9289609e93349443136c29c8079284118e61e383c118b9080e10187190ce218e250ecdc702123132416cda3105a58ba4e6c7391399286e87f84f72405282e1268a0a943339146e389ab17f5284e1d283a3183d28465a38b6f15ba5c845ba4a05940a2e7a504c045261128165748b552e422eaa44dc3a507462b9a34cc89b0d311c460d28d2e88970eec388844a8027004cbc649ad935a033c0134a01a92e2b8c0958b4c93cb11b423386290831276e39087548fbf16dca2a46a380e24cf234ed0af20fe042c8704575a4f649e488a924b09ee) (ReplayFast.packedGroup 6 0x4e9c291c6832f5a38ea1e7c023079e148c0318933134e0fbc44288252bea30b2291c0230a46313c0ad96910d82375a291c5b900461c0c1cf8361258e1b0463b43cf98c2056c64d9690850f029c12542018b661534ad8875d004608040d183d7079e0edc168960706ce01741438b992c52258c5258600879f16e401183cf0b262fbc5ea839f06c24b1c3608c04879f0fbc43c887b110a4ac43e288250b1e229c1e394b71bad08062a38201024a0f3c2c9893317590f3e29183cf07de41cc63045478a8e164c5d68bef0e062f522a3c523079e31842a38c4e8b67008c0538e3f0dd221447424287ad961c7c33d830f050e4d1a2d5c6f9025114ae92c81610a55163e64c8bee8ad70d9c45c4523981a0f3c5d6431f863e06f2247c107218112360b0815b18a911de0b0872f25cd04a61d981a307ae0d9c16895012dd20c3cb459689060e081c094447582c2278a1f7c5b512f909b6afa8c9e84d30eccb0341fd8786299a031c2d1028624dcb0c403d8ea640da011c0a7004600f4031824b04da09a40fe835d0ffa34c214ec6f307c5059694a816484d309b401180a70496572c44288252bea15342da978d007a173c13481dd053a1f7a167c25317e909a6136802300c600f413483610ffa349214ec5b10eba0ed413a426d8046029c12595cb110a2094afa854d007a09b4bdb835d199d09b601180a70496572c44288252bea1534bc681a1007a09b41388603198109b601180a70496572c44288252bea00f42e7826d03ba32bc9be805d1a0909b601180a700c6092cae58879264a00f413483611ae220c46f442698046029c12581fd8a9a5eda0b2cd31159a35e2031c03d0046029c3ec858f0b6a153464785d480bb0b441eb81a311e2093c1d9968b0b6500f6011858f014e00f4125978b12d61cbcbc680631906029c011803d2f1a018c4bf8885104a57d443d92bf0496163c4b582d112d201742d883670e2a5be202ec2d1076a06842c7978b0e4609b41b38c2107ae52b49c0816502d601742c7826880c725fc44288252bea163c125978b0e5e018c4288cc880c70ed40d0897f110a2094125858f04da0b4414e875d0b62426c1b387152f824b640fe830f07ae018a14ec97f110a2094afa829d034209c4bcd8cac853b25fc442882510f21ffc2c7978b0e460f1c2e78faf06de0f8c1ab81dd05a24b641da83d7295a4e040b2816b042208ac14e960701c6161452c405d9ebe0a3418795012dd2017418342758e2a2204be0426995a2344a0fec58f2bea2992094c98b295900f601180a7049625fc4428825114e163c2a697b706ca214465c40238b1e029c12595650a9a148c5bb8a550ba621ec43f87f910921ebc45283ef05be5e3413a8d41017e575434a848f091a1b8476f8269022222c498e856b08ea11dc31e8023007a07f403f87db0efe1df409482cf0b5509d60d0858f04961534ab28b770ba621f43de82751c0a1ab466f427584e2174413a43ef814e092cab285232b62163c2a68b770ba621ec3e28a191b8e163c125854d2aca2ddc2e9887d0f7a21fc3d783ef19bd17460c98cde8b57055c3c24523814e092cab2858f0ba2148cad8897f10f221ec958932524b25e342d5871513d60edc3ae94651103581c1b3867b268e59722e8c58f014e092c1e795652f1a25fc43c887b25624c9492c85230b560ee40d0836705a209c496c96890ba20f5cb4582072702537c03b816503ee08acb0388f1000e23ca2e8d06d1889148e053824b2aca15342c7978d0ba225fc43e87bd10fe1ebc43c9325256221ecad8852311020fbe0438a2f2c2e0fba291c5231b7917462c785d110f221ec95893250a462db247aca7b029922062918cd48f1b1b045b642018e2a1e320c9c3d706ce0b44b4483b303465a2c10394df02ca05ac0a89381010e064c0929501061a1c6c2be820100ba581a3efcd0511023282356c161181516ee0998a428a571cbc29543f7874e0d8c0f983f704ce02b41be8bb68b670d9c38a96892dd2081c14894de8b5737ec291c75b08e61b0498194b7097a14841bc87b4892337a45b88e9c879f0f4c54f43998e561c1213acc6b1b1239741e78a9e84bb09c41cc96c0814f004c2d5978d0fbe124417580a704ba16cc1d082751d1e148c70b45b3802634a46a4852386ba257213ac5b9275a16349548e8284bb0ef42d8875d05d6068426d96310e2626d49d38c790a1655ec35686790a0e16cc2e6890b0b75029e3ef80130b562df4248825d2f0a0bac0538e8b1d1e16dc13a40a7814e0d744b58d2884bb51943ef85ab09220974175c3c70782385a12ec7df0b561244bc69631192a004c5be83df104621c412e8e97142e3a2a12ec5ab0fbe5e34b188c9500262df41ef882310e220843d7881d257e201c40d92b10eb65efc39185230df2272470a8b8b1a9a377474482cb03b20f9417585d90ac6062c1bf825d0221124600985ab2f1a1f7c47a85cf040a2a640ee902f01fa03fc52e8ab709220f1c747895d8aa65eda248cc7909223a2c4ce895c956f07ac4da4a99956e1f7c2d5801311ea5e341028c792f0a2a641e38a5d014f0f7c4118871014d2ade2e784db2af20772485d631192a0f7c40d92b725622adc62b880f26e231da248c5b918f2242c1b084910b1a35249b88e829217346c9b88dd689230f7c24888230aa621c44854a5d86ca0d8465b490b87ca)) (q (ReplayFast.packedGroup 6 0x82c0f3965d056d00262e782df02ca092c00481de90234594292925a8e134cb438482b88fd72c1c92c8b148e3f1b0476f4709856a4c4c988865b063516b63f5821a80130f644878f8b050a594400444b18bee17cc3a042599c1240a2011c4850045089e07a80ef1729064e68a98151b590596a3280c7844e05946b48d8900ba16e459982590496153410085d91ae621ec1b380c71796557468587071022361a063cb3304b2092c2a685d910fa1ef443d92bf082e08046b985af1f6e36042c68193018e5f0434197ad1afd064e0c98ca484b316e400988891a161c24c0a8d870b5a5f0434195111afd031e1b382d107ae361c2c885b90346342cbb8955d2072031c5e586f90d060ed42d78fb72a0209642588d808ca71a0c3294227844e05945a38dbd13f6371a34cc6c51dbd194e23897308c0f038c00444c38ca61d021dbc87110ae281a113c22702ca56c41db8bfb00ba16b4be086830986092c2a68edf0b831b1472744c3ac62395c2c684c31c9d0ede1db95b08ac321e4958906e898716b4be086830d8a5eaa12cc58504b1089e0b2822700ba164c261898516ed130e261856113f61c1c6a044c380ba130c5bb929311c221c42c983e48987164c1f2887f114a1ebc43d92bf0f8a21e499289fb01e6158424285b70b9e17045b0854d0d8a58ccb5b9557098a130c76f86df015a11c423c86830c22502cb988893136a1a622e0c5931ace0ec451c896d2dc21da43b396b71aba02b409286830df2351420196ac8723587414193b6844f01742c9906d172e089c75385ad0c0e356412483910b81181e5b087a70df21c7c74e812d1485089e5cb83b12bee181c6ac8e9d16c216d42a6893b1ea6219443d887f0d061be43e288432b765b8405681252d5a0fe42018cfd044e39d24e4c71b025126d6c048e56934f093c995499d89be04f4a4e44b1824a06cc26b84b092b316e44f448338b722e8a2c5cc1f142e30521f3c73723410ede83688330b160e4634197c082cb0174ad8816507222cbc3838b1716860e849548b3887230594ad8805d07860e441db8b6107761a9c2a693a7169a2d542c683e6876f0f0c50183e110364ac48378b5487230f0c02e85ad0e0e5f0434183b7049616d42a6899d12b22cb457483a107224eac056858d2c322e7a4acc54d0b6a0f0c36182011026269c14a83a115aa3edc58d43b780ba16b438383b703461734444892d134e2d9c4f98958934f16e4a81881311c20e84438893116490596ad8805d134e05945b083bb0d4e1e9c38395cb274e1be443d8d6d0f8a0c2c5218bc9024a59020b2c9a72b62059468383a11ae24aa46b5416580ba16b43ae81a3076e1c54be08683136a092c2a695cb2f6e21ec44283570ff220944e48d1502ca0e846ce49c98b5a5f0434183c729ee2b3a4dac05d0b5a5f0434183b703461734444892d2fc626d441188710bb2154c6d294f71b3126d6b7b92951a11269ead8805d1282269c5b087070b6a572c43c92b12a0637a24d3c9412b62269c6f485b920da509c409858d0d060e741d093a71a3d269e1e1894100ba16b4be086831066269c12595cb110a2094b7b8d58934f01742d683b703461734444892d02ca208c4388b7f0bb126762c989ca89635ad4258498b8aae17624bfd2b92f9d183e02b95290c1d25f62cf97f092f31a0cb404907895a4e14206890692d725a483a49638706048a119c963046608d411f9046846747bc119908a92d329442954963a47e417411b91d4928f41dc8c0843d20d524de0278414921701e40ba48f391e6242c0c6818f203d242e8908189210923ce91d910b0316417a477c11727b1218e23b88631f2922e6bbe88ef21d6061480a455da2f21572458c51b0a4a065223bc5bf08ed22b60ad969091031fd412248518b9a24b212ac255262921360e192b710365bda380c8ad0e010bbe42282ee90631524b78481586ba1e62024c3bd0b62547c02447fd871e0ade16a82b68fbf11cc35647db874a204a3ccc3c72eb9079e3b5961e8007067400140c1a01a0c92001c5c707460f1c3ad8a83258e20743608f290b8e0e8c2ce83c715065f5c51d86b91036030408992b7000607120f2c1e503ce20523bec6c11fa11ba623985ee8d5b16f4aa24601874a25e442695308bab168428745d387621e622e8c73705a21c34b2a95012dd25ed22d9c6f92a49030e2ce8695018655f48f895148abb4d7c149452ba49649ac22290768a4709341ea89ce88d35e942648a52879f11bc32a8466850f0eac4a34275904621c4ae540a78c4211a2031c06317aa04cc6034063825604b46ec405d8046029c02e8e930a9a391403189591c2d018e011805d014e3a4cad88e45050e30341e78063133a09d41f743cf80ba008c0538e931c8a15343018dde850f008c02e80a71d26391449d8275910a2094afa8cf280bb56c402e8023014e092c2a682011bf20f1c1438be3079e09d42c68e132d961c7c2ec97b7110a0d5c412964b2dee34a213ac023040209d21e7cc952f6d0a1e011859304eb214470842018a9a16e41e6872f0a561574ae4405dab621d7410085b1077a0a1c1e7852300ba09d2291d5b100460804143854d0a462974bdb458f8a9a180a2a3d2c70d822e12291c54d077a008c29197a1274e1a0c2ec887f114a326c36e4523804636ec1f7887b082e151c71e97470df2148c4f54547877a) (q (ReplayFast.packedGroup 6 0x9440d92b1139d0076012801d28ca031c6bf8bcb0b2613943e2887b07c901fe012801d28ca031c0b28d891b522f446d0859309ca2ecc2db87c52fc621ec0b789310e7a5d5c6d24025832601fc02e94650b9e2d8412582c3032a007436a9465018e07442c6855311da00920c9c01d1b4216dca3280c71b120d8403f8da900ba2d840c997b701d65e4203fc1bb00fe153436a801d28ca031c16185d9110a20944538025804a48520ddc07f00ba173c0fe81bb0ef507f602e801d28ca031c0e8897b0b76221437c88250f4e229c54041d19b025d6c6cc407f8a9a0074a3280c70c063622012c6c11afd007600e807f13f616e4a3280c703a200944c38bf0804b5194063801d0b7201fc4fd8561126207f402e85cf004a15341244025804a00720fec9871c8d07461e884e50f861b0c4a8407f83a200741e885b928ca031c0fe807f09ca40344a741d180ba00741e885b928ca031c03f894f11c2238c4388825114e24c42eb85d903a216442a6827596ea03ac12541fd930e2b720e8c98716dd06ee2e7890880ff1b3455d401da8ca031c02e801d0ec615941d581fd037601fc5b0800b03a209d4272882d0f8a21ec4c58a171ce909d62c8876300ba162c60a887b10fe03cc95f87af2d6e1d9c5278c0283a3281c60c407f8aca1ddc03f8c18837707f4a3280c7003a0eac2c8876303762d841e488fb016e35620ddc1fd003a5194063856504ea0eac2c8876300ba173c2da83ef03a221e472781bb07924c94b8a8f5301ae194a13ace57078602dc6ae93af16c107f600e85910ec651940638b7703fa208c43883ef04cf24a45b08b2c80ff01742e785b50eee153460a85d901e61b1443c95571dbe4c940568683123500762e781df003a0174a3285cf00fe092612581958ef603ae1de833280ff007413a9465018e153403f86031cc501fe2a69465018e180c2a6875d0b6a0174a3281a30b9e393c0dd85c10bb2555c76f83b710f221fc056868311524c943d797310af603aa00ec5cf03be09d4a3280c7003a398c756836112b90076a3280c705be250436a8553003a2d8402482c30bb221fc44287af104a07f46a08e4f0b821a643b8826323250076099805d09ae290c306854d003a16343018e56803b15341f7887b10fe21f444287f9082e22943de882503fa395c6a08133148613ec12483a70df21bec03f89eb0d0602bc13386dd05c61aec35f819502ae007213ad465018e09d456a893484eb256402e946517562ddc1de827506661f6213ad465018e09d40fe493595d224d45bb4959a8ca031c4ac8b77173e0f0c57e41d1878607420b2c1650eee2f42540c1651b0e15946c045a996022c9462442279502089a2a8c8b719b903ae2d485cf0ee21b1407580ad157a100c49284710aa1181e05680d3019a181c0864b39891a092a4c1c3f521e903ae3628771157a1b7405684710d065a3c2c4407f80fe03ac4c1491bae621b1448d4b2581e603bc6424973a75255544b94227844e2d0258bc7c70f7a28ba568c5732e612b3e87090db0a364362566c06b02e92b269358057047a41d2561c4092c452afe55f879d825604cc5f945c18d8617023b6d7231cc5143e2d4850f0eda142a198c72f066115162a2879c957b16dcb30455da6e6157251ec5fd147929ae2cc96ec84df001c1374523834a148a505c1a31415269e06789a68f2b16343ca4a1f943e052a45bc58d116d28f62ff8a6a925b081451e464b8b86192a053c5a7125900e601c80a6956f37b40f98d0085c70b8c1708a42956760546e94a9f83e60b1c8c64137826e2aca54cc6931d2d252e004817b1296348a541c72703e924a65cb8929175529967318e572e42371a52acc7b0ba525b64b696948c1f07cc3074a53a2260b9c9384a518a3e4522525cd350d2234fa51cd149241614749024a25a2de49cc28e926292833a746d289411cad28663608aba940f3574aad8e9c93e70f0c1e38bd093d32fec92c8bde93c749649528ac28a971b042a549a993522fa21e4ce631c9e0f246a049cfa0de2b245e649cb9c5e4e8c6fb49b5983a35024d4cc1b24b2307a4c2c8bb1e9a11aa198c33124b10bb61d782ec8fa71f4c2b546e9879a1ba24b6d2b91f65255655e8d4e9277058c6fe490f8c720f82473d487288e195c236486580e24de2167c1a7059d215ebb382be86130c24a0f48519c46496475648439c8a49646fc479d8b1a25ec26b879c8ffb0d946134009801251923f5c54d11cd1c1e23e88ea8a53137c51244c9a90e5af4330853e88f751cc25544698bb61b3a1c7d7a508d2132423d8f66866716a40d188508013002402e43238ae253ca004c2df02ca173c00481df12aa1c543bd40098b9e0024383877a80130b1c00442b785aa26a20f3ce470d82395a004c2df02ca173cbc685af1f161dec38a97c10e0e1a8419185cf2f1a1dec2d797c10d420adc38387151f16002416f816507b20b7c0b287fd076a02640f3820b06ae0c540d9854d124a433c09285d910f221f495887bd0fd606540cc8161011a2d62191c0fd01fe082c19942b78012145c16f81650b9e0adc07e80ff03925e342d78f8b0ef60c8cbe09625094e51c4ab142b78012153428b82df02ca0f642e7978d076a16bc7c5877b0e2a5f0438386a1056e0d5c3a9820b108601f4b5f838f062a04940cc87bd0a51210e1ec87092cb10ade38a83b503cf) (ReplayFast.packedGroup 6 0x35920b2cc5518c631ac1e6970a818f031c634415da552355a09dc96b12d25ea42954137801234f4bb18dc282630024690412f877208ac0fb828a81fb0e7c09b40eb8b2e5fc2070c7371245031e6308c632c2230e205bc3c70549029e868876680e70024039405d8d262cb2011c0091d49007600486d5099e2ea49ff8daa8027108caff4009af1a007402e946501fa004c0048023016e031c2dc83c701d615342ab8b6104961734053894b01c22aca053c1a1077a029a075c0eb016e031c1e380130012176444288252bea5bdc64940eb816e031c1e3802328ca004c004805d16c2248410080eb10aa36d2075d5e3003a0174b20813b050a03f40f5824d07b2087415f85d90d6a254443c40c78046007402e946501fa004c00480c70a9a155c1258dd50b9a0386b17884f07d6050445e40c78026002406380b78046004c004805d016e16e4070854d0aae2d841258d171b7260546d187131b89038601180b70b725194009800900ba03845b0824b1a2e60540758dc481c302dc10080230b72004c0048daf0bb221fc45280e11a2e60546e283bd1b7a4e9c360932681c3008c05b80090026176443c92b1003a0174a3280fd0b9e248406b96412bc6371409d82911b7a22f4a5b857b06d61e6cb9840238026002401180e10a9a154c5b08ded1a3e4dc46f040e181c2008c1e385d910f24ac444288252dee57d40098009025e0c9468e412f8026002402e8921138a32fa070c02300260024063d7b706ca3302011c0130012008c2a98dbe8047173c3bd80090026519400e8dc70bb221e4958805d004607446d793a31b79008e0638009002601744908d17077a36fc2c689d71b8e16e42ec887f114a16bc011824b1b7a1b042a597ad0dbe1cac39286830d121a3c2f889eb26c21be45218545024a04c47d181bd015a25ca063c01300122d1a05bc0130012371a03fc3d90522087c98084ed06a9004e063893300fe038400988a71036208c9588871025e02dc00e805d01fa01fc2dc88a710364ac4a848723104621c4192898b11da1644bab83eb1ce503f607e9650816f16e42eb85911775004e0708013018e145c499807f025e099c0ae851704ce004c26d839f06c25edc1f1881d1046201c438957902ca164405b88330bad059602e8b911c560b2c057415d988602dc648412f81c2031c02e83bd06665192070c24b0b1e01fa063c07f018e16e4453881b10464ac4438893101c20c9442a8e9a81c3031c2dc807f114e208c4388931025e206c958800900ba00742e781dd03a2038400e805d07b21d8c03f85b906c20e7c96388a710364ac4a848645104621c449888210f5e207440383250d6e3864542860705961c9c492812503b20ba4310877f0e0104be063807f114e208c43895cb049503861928b8e818f01fc0708013018e04bc5cf8565175504be301855307e202dc75640c781c201fc1b08933025e00741ec8013073e017400481d1018e20744108823100e1ebc43885d90aa60fc47128b9f0596181c4928125156e0ba2097c95d1915038603f83610fd65eda063c009053902beb1797431b4501fe2e784cb00fe16e40b280c7015e0384701820106b60b2c12584db1c9a042436093a318d23f8c46f85cd0abe1e4425e841b1689038602e83bd28ca0384199824a81c30ef403f854d137a37ec360888b1dbd02be063816500fe064c5b0824b015e380cbc981bb1fc502be03f875b015e154c6fe8d3903ce391c1e6835b05960e9c7f193a329ee158c46d868306fe1fe440389eb04c2097c2d940af80ba0024a32801d07b2012403f85d910f221fc95887af136a02bc30382c7214902be1d385b90bb221f43de887f114a21ec3fc86dd015e1b8431e81e70d821adc2c68dfb145a0f341ad82cb134657243ca815d02aa2a0a063c16500fe017400e81e9018e092c0708e4d021231a481780e301fe03f40f5962f1c6e155c56040e180ba00742e788cb03ba40bc07f80fd0329031e0f4816500fe16e42a680c7149a176443c887f10fa4ac499287af114a1ef472686c126061cac3928cdd010e28bc4ca963301c204bc093815f0a4a027c76f86df097a1e1c30884790be1031e2a6807f00ba0ef42ec887d0f7a4e9c34181fd018e28ba0fec71f19a907a60b2807f0b72002402e801d28ca064c12581d10aa239520e8d02f01fe05bc2d785cf0e7a55e4a41896f0f9e13840a7892526fe5a3c25586a10d3607a4268419382ca173c3bd854d00fe176443e87bd0326049451781d113d61a0c66b8a7919a9074637c85bb19ad064e02e854d001224840248925032627ac2508a5300ad064e2a686f90b7634e454f8cd682cb064c0b2946504ea01720ddc6c11c9905960b2807f16ae2dbc1e6858d0aa61e3414a41658326002402e801d28ca2dd43ec902f01fe03f40b288cb032b07ac4fb828482cb01745ba892116de2c74024855302c9064e2a6805d00122dd44908b1d0092059654f8b0880ff01fc2b28e57075605945b08d4118ce60520b2c5910012017400e85cf0b6a15347fc8f531a821a0c1dc824d01ae578c14994cf0bd62b4203fcb7700fe398a063c125121901fe1de805d0b9e031c12581dd18ce0ccc03f8e56818f0ef402e89211a8215342ec887b0ff2201c0638e57274e1a0c1fb8cde818f16d403fc8b719bd00960b18b56803b5194063807f003a229c40e87c509ca)))) (q (q (ReplayFast.packedGroup 6 0x39e2dc854d0666148c02484d10ef60eec3b1824d07b2068c1f584cf0b861b0423981e90b62112c039852b007a0a1445e93c90af215ec2b28a59137a15b42d9858d09f208749d387131082128410682bf0d0619441b180570dba479444f88a305ce4ac499287bd0ede22c425e403d8a5616c42dc83bb0eba09344f0826b01a2578c027804d143e12842c695ef06c6021c3b580e720fa415c831846709de226401e41e987d616e420b81e900e626ac29541e983361b042e1875b0f861f34958932527461dbca2a85b303d2038c81785648a470124268877b0eba0f64291967d0b6614ac2a985cd066626f42b2455383be0f6402484d10ef6282c08e81d301c60fac29185b31242153437483328aa3056c0b08c5884ab0ad412a82b8863b06ec18e44d38266152451743fb85de29ba1e8c649295d0e9e53b88f721d6061c87d4375957e1e745e942ef8ade013cbfb42e185c2191c324913b23ba061c8e642e185c2193c8a091d7030e47b2170d26722c6061c91442a5854a0dfc1e88332854b0f1c1e182a484d70ee4ba0410182020272132c0bd017e11e20fac3a112b60f7a08ace3d017a2fca076c6a11311039e2a685b90a96134c04483fb0132418a024c5b907d6077c039852b0ef60ccc36080490b660d6c17787a70ef901261f583330d8216e4039877b0aa2039c07680e30a560e9c2a9902f049601243ca88df296e4c0c3be837706ea1c9439587ab0f5a1e9c3fc826b04ca1a2417081f509b2055c08a40498aa2038c0ef85b90f360dfc085902f0496096c2dc80730ef601241ec852b094204dc163903130061c244f090f50e92325a2a8c5b90aa258cc25042ef8d820d6c9d192b105dd15462a883eb0d820cca2a8c5b907d601cc29587970aa21e9c1b184a08f4f077c3d988ab0b720fac36e868313d61be41de87ab100e1ea495880730a560e9c9d383330b1a52dc09995168f3716e41f5928f06650bbe0568925024a0e9c402889f0dba1a0c13182ee8f2b1ebc3bed5670941194e32995108e4f5284149403387621c9c01940038802000a019c5c70eb6167434883b10efa00ca3bfd15320ae061491642d587660b54386830e8d4b1a94202940c8eef015cbe3975920811dc64a39181089210fc92e476792be48aa39bc3812d311c9e2e39304838b4d7c18a862f0389186e30d836506be37e238fc0792ac51c063488a7514b51bee2cf87590336206c52a881c8d9b0f1c44346bf89b6138c0a646bb8e365fda34dc2912e3a009a248ce371c5a296c5f6426d9d4612447534243878e17ba019c19b0d2200ca0aec2430d361de41368bc502b909b634d87791ac20754620903f256e206c136469b80e61392121c24308f21a6c3b187fa8d37090c23c83a5078e1a6c61f85bf102630d457681ed2a7630ec391872f1f1630dc1b383d5026a0b1c6109377010e0d94824469b84965e6c40d92b7207d090e1d283c70d36090c35f86bb07c11afe1d292a918791aee1b382d110361f4c40e4243874a1aec121469b8d36092c35dc3a52a764aa43978d2a8d370f1c34d94b704965acc2df95090eea1c8c35a8d0f06ce0f5c168834f058e5e6c40e856b070a072415d469b874a0f1c9534399874a0f1c2df83650eae12a496389b9073254ea347c5490d1d1a660958b172dc111e623c8bbf178e1de45e292a917811a3e1b0813314d9194e36e83772df918f61d7965686fb091c1be8c9c8c1b044494e81aa8c0f17cc68842598c0e09640c7818d2025181e8129155031643b2234d34508d1180e66e8cb319ae5c845da459592aa1a5454c430d971230ec3498c7c80470e4c003830c803b0074011456d8666077c03985510a5616542d9854902660ee4303856d01a224941f5804d0d82180c1bf824d052612843418a2f0dba22943df460780e614ac42f87c1145e12822cac9bd066515b62a484d709d21544039852b03be0fac2de860706fe2484291854d099e05342ca84731e263c54250856d0f8228ba303c3eb0aa2077c039852b0666180e07985bd07a217bca13855f0d062114ba345f191fa0f222ecc691115d0716027841880670ec452d88af2d1a232401992b703ca070c56581c48baf2a1cacb45cf88c20114a3f43998cea1b9430c8398801300244a945c180122d8a2ddc009167d16e60048b728b6f00247434559801215622dac0091c1516ce0048e008b270024714459180122e6a2c7c009190d16360048e528b17002473c4565801239622b0c00918e1155e0048afe8aa7002452245518012397a2a6c0091c81152e0048e348a8b00245a8452b8012370a276c0091be513960048b2889a3002469e44cb801232f2250c00919b511e60048bc2882f00245fb43f780122ffa1f8c0091a050fbe0048e1c87d7002472543e5801233e21e4c00917250ede0048ba686ff00246c2436d80123792199c0091cc10c6e0048e9485c700245d442a5801236aa14ec0091ac90a560048e7e851700247384275875a24f2133c5c7078a0d740ac880f276a0db4864425f97f202f47214249a23a43e411890f6845708ac124825f0462455c28e922684c3588c212846484bf473428e9138849348e411891d0845746748959198840314eca0e853c83fb4ee488941eb938e14f20f4c59d08e612f4290856c83b30c6c15d41d18c4a4dea0ddc75f0ec2025a0cad78106be2d5a0c9c0091aaa) (ReplayFast.packedGroup 6 0x4afc3e28009016a36e42a582670b4206fc1fb866b1c6e167cace86830ba656ec2f380ad064502d6004829500120a7c71780b51c66170c0048b69037e0fdc08486c118be5bcc09587c30f8e4ac499287bd26060a84004854b07ae172c45884c501c6074c0a8930719a10a86004836319a10a7e19583cd037e0fdc2cf8009016a38cc397847483cb00240f28295852a38da145c16f205e28fc18b975683cb002405a8e330b7e06fc1fb859f07622da486380a719562324469832b1a664adc95887cb03ca00240df83f703465bcca818db904e235ea05ac2670012152c0df83f709b602d462f9579107e236c4e54267837e0fdc00482951c6e0ec41458e331c620a7c3e1886108ee0cac0df83f7001238c4096828b1c66099c62f8b6916e259ecafb8db90df204a4699428b85160a5600487790a950a2e0df83f7001238dc1d8826718be38c414f87c325625c846dc88891395099e0df82f4816b002405a8b6883cb38bc0048efb18bd06fe0048e391c5e2da42a581d5256903a616794b4816b04247174009801202d46c8828b1d024df441088a50f5e206c3ff8b831cea223c07992970542043c11b8cea81cb0e8c2b04009816a00240728e7512da2e0a004c0b5001231d42d980b505163a040728b830a4658da072c0b51a8a03a407280b518ea07946ea83c5016a06fc53341e5816a039463a824d000203a41d981e507ee06845fa832b052a3a041d2826714c10a5605a80090d0e13e20dfc81b256e06fa0f2c1a901ca075a0dfd6951ce903a605a8b8281cb0a5407281a3016a0fdc074828b1d0103a605a833100020e8c004859f2e76375484d832b07b60d74b278757103a20fc73b40e5816a351205bc3c714ce206c95883610b8e1c0cade85b5147502d614580b5016e0a5496f40b7816a00242d983c707c2206c958881d255239cc05a81a30002167c32e80b704964964b59832b1b1a426cb9d8dca816f1f14004883f2bbe39b205ac0b7001202d42b68b1f01d22e0434383f707460392074c0b5074a03969548b7a816b0a2c05a8c73074a105a05ac0b507ee0a2c35085c702125ae42688e73074a191c95d83650aca4b1c19580e314761b3435a81510e464c049a1853e816b0a2c1d192a918de0f1c1d183e1103a4afc3e2819b0eb6206c0f292b1256e4aa42e3960d038656f4a9a8e7301d2039435e86b72b765b84ace90c7016a044c34586fc816f0f1c2a980b707ee0e8c2bd40b78aa6162c35083c7001257d440d92b7256206fc63685c72d7215940f481c32b7a362c19581510e461fcc7338779016e39a46518dc8837f154c004858b078e06fc3bc844a8aa7162c0048b7915ee0c9c2a9458b878e00242c58b7903da154a2c5c00903aa162c1fb46a1961600246718109255230ac1d185b28d13103c0f7465d878e39cc4be8d428c930e8ca684647874a4aa414a880f18dd0a560ea800885171de4004c009052a0e7c954828a866f0d741e383a50f3e1d5c25489b90d9a0cdc96345b582a21c8c3f9824a8b6707541fb458b878e0e8c0d4857b87c220743e283f72d2e39ac40e87c507ee5a5c1d192a91cc915b69b88b7a8acb0d9412583d32b9a4adc40d83e28aa71de45c043318aa60fdc2b28e811c720a540ea83308acb1de414a4553852a154c3bc8e808aa7154c71c456182c20d7441845538aa62074afa8cea8aa7167cb9d8dd5052a2e0c1d887c5257e0c2cb4b95bb2dc21da473b8e6b015a049434185a12ba6179c191452386ca33aa27cc1bf1cd506560ca8b0889b30d8c1af8dae890f121c1b283630a55121e250836109950fae243910c837f06fc1e281ed1d020f140f685691ce502de0d0820506ce09c405b83ea837f06fc4d944d19b1e311c59a8a151b19112e63981ed18d90fde1fb844b0ef23002225cbed18061d8c96f92a917f90cc61d2833118ea105e9548c6e87d705746a2433184960f141d296692f9d0cae6fb832b1c1a383c1d2844a86571de42da4211867601dc108944683eb0f1c0fa42cd882a607c20942678b8a39d2108c32b059a3d3419d807704220d5cb3986630cc219743b882670b9a14e426a84db066207540e483eb1c7237dc7188e2f17da0f342cc819b0b861d6c36094b711b6498486f84b70f690fae1ed83eb18062ff436b94b687d70f6c1d187571cee4aa473643db87820f1c70743318516152c14a975b0011099e0b9811f0a7217242b082950b6a099c2a5432b813222ec7a68a4126ed0b369968f4d067608440a88357059a0fac2368417290a07541668f4d07d611b419d8077042205441ab84d1066239f45c18c031c720f041d183db1036207440687c5065657041658e6b1baa05e43a7899d106239da198c3310495134670784d10ef23832268c1d517c20ec46fb844ba552381a20bc58b0b6a0cc414a43eb867620da166cf4d067610d44b2877082af024404c806f08c9049e0ab82cd024e13643c243378dca19d439689b084fb0c941e441e98b8e20aa073c59f0e0101268fa851d228900f602484d10ef600f449081de807b0ccc2a681e9009213442dc85230ef6068c03980e7099e00f2073c5b900e6039c02484d10ef6148c1dd8a0b04fa27ac9d386ef02d6277a13ec68301ce072402484d106661dec50583d907d6133c13e816f2db216ca13ec5b900e614ac126856511f226f415a85b304fa0cdc25090f51529)) (q (ReplayFast.packedGroup 6 0x100c0329031231a062c0c790f3230a045c9bf8211098e05aa039c06520624634224840300b2062c259943b011e43cc14b8319022e23bc9bf81b300e6131c0804031807612140329031231a11248c38347047e00c430a93bb26360ffa01dc065206246342248667039a461c235803100f20d1c11f93bb0076512c4498891232a43cc99192cf264213a40db917700b250ec1238319267a50dc0e49099021643120dbc06520624634129807912ce3d0419d952d060a4dd441782fb0b9a0f64a5a814b0a620bfc0db841c847f0194818918d0892199c562823f130a46121a3c66700ca40c48c6844908d618fc2199196839b0194818918d039a52040c590f2839b0194818918d232a184c0e68253831e46120e6c1cd231201e40329031231a11242288667042245dc56280590c865aec4488895259e4d5ca1d818b063243cc0279375267a145c2a584e903924ee4a1b809d03aa04d20e6c06520624634224866712ce3d0402d86410316063c8799185009e094cb5d8891112e4b3c2c39417068e020c21091970a2e0cfc3f2885b2c4e05dc8629177039a017c259919301e6466c047850700560c86a1b909884a7045c56280770676568ca968321004e094c472419f83aa05aa07cc06f28e1019602b80f9231a11648c48065230a0634879819f0a3a4db4894419fa31a03e4231918f00ca461422f91870af6067c8bb818d268243ca2bdc0f9231a118c8c78065230a0634879804108b2462432088910b0e1084030889d218901962f384cf090a03e4231918f08b24624320857b1052161c2c5833f084201940339129067645da19fd18d0a36147419f91968b1703e422c9189231a162c28b851d106e44a22c5c0f908c6463c22c91890c821084032806122521f94862457b81f2118c8c7845f230e18548c683fd104e13a427790f3232a0c14ba940f9aaee46342bd9189087a463c21b918727ca13e402b849312ce3d042b680f9049515b62e4822481f346342bd9189086e461c02280f90ad915eea0d806f231a19548c784432926461a07cc51701f2463219fc33f225115e6010832928a515b69e091288ad306ccb7d4567801a51fa292c6eb0ace4894292923c8acf14743b3415782ae04ea2b2cc650ac3163c3bc8c8919160e949548c808ab3206c8cf4557898e4eda27ec47309f915563c983e28aa70eccaf743bb87762104af74435980a07b460943038b420c0a1a9c3a925f103e628e80f906a64622047c435011d0ff621a83fc8a9f10d4a3643ff886a0ffa2a5c4350ab1108621a8420810710d49ef400981060022222c4450011111e22380088887110c004408b81160022042c0850011020604080088a8b153c004443f887e002221ec43d001110ee21d8008887310e40044437886e0022224c449001114d612d860e8a470d9c2e8430783420c1a287c365260d0f461eb869a84bf097c5ba438783522afa171c73914790a3614682e280bf017c1e84023870e008a27cc6290b9d13963bc816a89a3167c2e944c5801a1ec2260c36506c20d7465843eba22e0fac84a4227844e16a21f9c18d07e5124626285670981120621794eb08ef09f43bf4475a842136c546446f8aaa00220e7c735039d0ce619c851d0a364532225d1470672147c904441d8cfe16221fbd36d022e11b403c85e708de013c013841d277252d42d281d52802105c2e483f70ea910769b6846d00f2045c2f3846f009e009c20e850908961d52236c5e703c9112e00780170d66075420b441da6da4e0c2f3843303c9105e08b81730e7a50021fbc719034e108c2988257037612042c440ef81de2a9c61140ef81de03c465343db961e1b0458a4089811200221e4ca9b0e7e1bb43e7847f005d0bd629885350945096612c82f4860f0ed418381bc876f198c03d88e884b30a3412c43ad92724d3a1c7c4db28e61622198ccd31852337c2b48cd48657286455d86c516850c7e85c8181217d0c5e03591b5116a57ba187c6c318290a5614a8bfa85f3056c65442f584b20b8e4e08181030a405a167d6cd031e060c8a5427d84fa063c552429f94e60a7c0c0818b204d0a869369231031a445a14fd11321de061480c413b827611bc0044295825a395a146c17f030e060c80d427da0ea061c8134267800e206445f84930449091e0188615088e1e8210ac41d0011084e2bc84df2ce10236046800883cb11b43b88008837f0e3c004416b80e604d62dc82e303ca077c0df8fb70b22077409a86f90e2a08541db41358b720b8c1e381350b7607940df81290be2139209ac1e5037e0d9c16881df076a06841ea8f5f051a5ba40f281bf06ce077c1da82d1061e001c7db8591059e24b41ea84f10fb228cc0b5821d0a92135c0a8855705f204d20dfc2e30b7206fc10983b70b721ac42e0421383be16c40f297c105c61a0c2dc9513079107962dc854506c20e7c17183c707be0b8c2dc81bf90364ac413e41b1876a0c7a05ac5a70b3e0ec43e292bf0ba606c4ace857f12f100260048e39001238bc0008009016a36e45b485c30d82042462f81bf1a6607946bd80f310b224fc12382690656084c66841bf80122da436080b51b72099c0df83f7075a02ec4628e372d961a0c32941e580122da40df83f70212317c0d185c3000202d46dc81e50df2099c3ad819b0766426c4e588db257e0a5471684910a1e16742399268852b) (q (ReplayFast.packedGroup 6 0x128a1f7c35b27f60e4c38e43bd8262093406b83ef0b0a0ef21f8c97713b23b921f7c1310772035c14985a507de1d442818157026216940d084950bbd0fbe09885e7083d09e609880d7077216940d08007119a17ac13c857306b5040e12689af0206196415f43e5849a526c97d43bd8aae00021bfc46d02610db6346813086ab04c41dc85a50342172435f84890e4d0ce6037806b155d0cce38d8d5e86371d4c12c43178ea600b448e822d047240f216ec9112e0a471a018d04d2416112401897ef24190a962f5892b02750a7600693ce853302d440e41dd81120442098c13103b907ce03a9354802b028c0818015132102a605480a3265107863178a5683bf1de42c641bd85ee56ea0cfc4d70a92263a0b5c4492099039e61795e719f902ce7ec8fdd08923b5a030c3b12a622344452884b11924c9495886910eb216740cd84732a0a1b042e180e72606192c949945529c2205c36d84bd016610e4290806101ee51d4210413596d62e3409a8b4909ca2e2c1d281bd15f2203c5ad82d106ce067c95b91252b420f540b5419f826a2d242728b8b037a2be41d28558826b04d45c581bd15f22dac1cf819f171a171c2a34135971a0eac0de8af9026a2dac1f680b7170d06f65c681350ef206f20cfcb6b06c2067a0dec13516d6075456f81bd06ca2c320decb8b0b3e1e8c1e383a311fe04d425486b90eae26e430c8125170e1be4bfb800b0b7e0fa436686750c8a2b1a0cfc4e5169106661e2884c832b5beca44419383260d9458a41938eae04d45cf83a507be206c40e92b7107e1f640c997cf0f3e2c0c4e48b5483271b4c59640f596ba03d4598416b970a03d459b415f8c5a04ea09bd46f053104c600e81de824f16fc1e392a72a1100760ea816b003902e61038354803b075400e80b912421dea05cc1d501721dea05fc339089502e616381d5090e00742d783bd2a4200b409b83e310364ac409885c1078e4aa40c983e503e60db200ec19f003900f6bc08194803b0b7400e902f03aa00f444e89e10ef500f60ea801d099e0b740b7803d01631d4c23b403d803a0b7439e896f02de27bc09d937f053d00760ea8487003a14ac1f1881b256213b4192836c803b0754243801d0a9a0f8c40d92b10b6e0c9418d401d862e092c16e81d5090e1dec0ea8135010e0f5c18c81a10b620ef400e8297007a02fc1cf83e30aaa0b1c40e881f015a02c405c824d1416133c40381270f7a06f446182c9024a0ba4287819903e207840af851f07761e1c31d821f0e761fbc10d91e6803b0ef42d88135054a00741bf83330d865acc2df88d711ba1a0c3de84d3274e163200ec2a5026a021c1f196850aaa206c40f80e3015a4ac43de81bd024a143c0cc851f0a321dcc00e40bf83aa04d4043803d07c6155440d881f015a02fc95887bd037a049428781990a3e1464a8484cf053a298c826431783aa0fc216ec36903aa04d424383f1010e0b7412584cf23ee415c2dd883707c6454c40d81612562164c19283ee85bb075409a836907e2021c24381a10b9a133c8fb8f9f20ae0b1c2dd82c521aa0ee4b428555049a0f6407180ad0736074c16e936d062e17dc30289250d510fc625084cb073e0fc425092a907c9130626080728b830a741f881f309d916ee01e82c481d3007c00784db0d7e05241da80e88b73168c81a4217842e50ac04145b5a43e48b422290568b670fd49e045798c9a15e221dc43b2492418c21f9242887716cc222843b24b516ce835843720e916a6a2d9316832f05840cb446388c63a2434a8d568b4f24dc283840d8be6103400b934e86f7165c1bd459188ba4aa22c7c5c90b1714e43a381e48b0f1d1c23a457b99ea0c2c5dc44d98d8e39121a6c433265a0d32241c5f30ce22b0a227c5c9290e113c0504447888e494c2249254888f111c222928288c71a4c3488d4688bf49b493a843d24bd10362fa840d090511761d183a108f1116660b812b083b37ac0968bda832f15140448196834b0694b9b43ff88fa1b221adc24d07aa426c47a43478926141a19fc40305ca0c862d3841e860b07cc016428987aa093414442fb8b92534a129c5e70275091e05a88da847f056471041cd944a204428f851b22c106de0d98258831f26fc0eb41018fca0962062c0d703ad01ce26c8cc306b632ca032c3d90b9659da02dd0ab20161124856403b99aa1b0466f4031a09a10fc902402d80ca40c40169129030a4632016c065206246340c5818f21e64614016803b00e500b60809189005a463c8c6851b006100ee0809189005a463c7a691770c9e0194818805b231a00ec8c38445084220d441c932326ae03142a5919509d20c1449c4073a31a01948188101231200b48c78f4d22ee193c02d803b230e11140db93750a2e01ca0dbc101231200b48c78f4d22ee193c032903100b6463401d9187088a0cfc039c42100e620d2080d18d00ca40c401d9187088a00b48c7845700ad01ce99180c50ea2465201dc02d231e0194818918d007610fca759188807700b48c7845d00ad00c63a59196805b0194818918d0cce112401d8031005a0404562402d806206dc01d81cd1122225c967802d00e5073601881b700ca40c48c6844900765aec3089191093a015a0dbc6430c7e45dc1149196805b0194818918d0892100c016802b064243ca039d417006200ec0329031231a112403991770203) (ReplayFast.packedGroup 6 0x39e09881a103aa0ee400a80730b4a3dfc0fb810105521724073824d0282013414981bf054e23c42c0875f089e14f429c975f067607443aa41bf849a0a4c0738393141a0b641a08335043e520c1dd975f0eaa56ac22b847682070d945b64101877209341f28141143d039e330873d288d01ce00a801909c6045c03994470e7a037e09885c90a7901ce09885c90cc2198c2a14053a8ce0962017d32d037d0056098805300e6037c1dc85a50bce09acb2097f9002a040c0418075005e1304080874d2e125fdc07393730b69039e098874d2fee0ee42d285e7051a096413596412ff2172412681d50ce219bc0dd841908ce14c443a88f3057e0efc54a81310b920ad41f1881b256e039c0e084bb0385040609884c10b4a179c12c826b2c8217240d0813b03ca0b3429b853108461d54be982e5294255d491940df8262020c2e48053005e075406f9413280e1afc2f3858a81bf04c403980530bce11da00ac131010617240398053005e0ee412681d50342040435181cf01be00541cd82af041a046c26d8a1e841b04c42e485a5034202840f98588802b04c401781d500a601cc04181010d46172403a824d0b4a06842c085850ec2001c00080a10a7a0acc00a976727161a9420f814c820704c403a802f03aa08346358c910c72040cb2081ed18fd040e098808303aa01d4106802f1292578c126946702060d52106c131041a01cc0298075005e07542f3813107725fe4056964109820ba419882e104f62532198c639074a0f7c40d881d25624afca5b961518ed0ba65808c691862021c2aa420d826201cc0298075005e0754092820d18d2316c628835d07c60b2c1cf881d100e0ba40f88c310bce2a52106c131020607540398053005e179c15282e10c720832170ca95185108361d292a903da31da081c13103aa519c04185c900a600bc2d281a10bce040c00081f90afe11f42c794070a7a197c4e683ac820704c404185c900a600bc1dc824d03aa1a9415282930d3e11344cd8423084a26bc99e81ce810704c4039805300ea00bc0ea817704960834081808302c212346258c5b18ba0d8453f9058841b056c041820d02c640fc1e992b710360b844fc8b5685c3021c661870319610836081820d010e330438197e4841b2d543818b768207040c1068b0315ea278c578420d810e30a461289e31865040e5798087184d020e260902480e700bc1b4405f8bc21622029c13100ea00bc1dc81d50b4a040c0398f7f001a014c034806f09820da404c824b0a4a4fa4258820d0106017c8a8408382c2056c246855118b6312c62e83ab2551017e17085252272456485f84b9010620f43f8805f0e8e08aa039c131005e040c1dc85a50b9201cc02086bf0a7609e60378f7e80e704c4017810300ea0ee412697f92c8209e4a388283013201bc050857f0dea13841df82b12c0a23ac03942b586622c22039c1310bce0da491980730c360d941b081ed197d0a2601e923284f304c41dc97f903aa40440178103049a0ad41c48a8b00de14fc086c749074d040e09881d52d6101d63bc8130805f04c43bc8131020659041dc97f90196169413583d5049a04342e48a9d005e1cf429f8a21084a01bc03a855d057e133497a813a821b04c41dc81032c825fe4056824d07aa07541258279021a0a2409a834515ea2c0448b8b02868b0d144bf95f4868b2d1c5ba8b772e465c644644289810e04443d487ab0f5e4afc41095f505125c646e3876d1c890a266348c4d2e463182086c66708420d2c08680e3057e1ad419886df113e22841f792bf082e30b213cc13104960ee42d281032c825fe4056826b049a075413c807d21ea0244144806f04f60ef41ea8111068a10863d592bf0f520fbc6168c29082f585461843efa56e5f3cb8c8cde877b04c41dc81032ff21694135827901220a2413d806f21ea092c0ea834506972c24575870316090d1609885e7039a1d245484279826206840ea824d07720f54081834506fe09e4228829f12160b5c1cd8ed91fb6062c78b427982620ee4bfc827900f2179c14f434582060d120dfc46b037d0d1609885a504d6055c17dc5e7026109e61ea83b9049a06840fb82d700020e6a081c131034209341ea83b9118607542d28279028203440268041009e0a4cbaf81030ea6094e129813083a318941a441038262013c020800d07aa040c1fa84170eaa179c0e88a870caa11ea0e8c24d135e0742081c00d001e0f54126835128fa1cec081800d07de07460e8885684f304c41a593fb04f2068412683d50772230c0ea83452e120ef4280883b05f6500403882bf0ca2112ca33841e877b04c43a681a1049a0f541dc88c303aa15bca008071057e194422581d107790d6e3f1854e868b04c49b683b9049a07540d083450eaa1424210434587aa230c1a284171ebe0e6c10c807914e200021a5c13104f2068412683d50772230c0ea835106961cec3a3839306b6112ca3381310bce055c2f58501083f04c41dc85a50342107c149444b8262035c4d785e7120d10c6115823b045a44fa13cc13104f21d4c210c5e702ad0fbe9a88431037d09e60988279077209340ea85eb07de106431783bc87df04c42808279034216941f7841f8bc252821f7c131049a0ee42f581d5077b519c14942798262068412683d50772230c06b8279052626bc39d83ef077a100c28080010bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x10462a588690a9d0eb604e845514710d6e0e881d68653188c1ad89a48623424cb8042bfa47206048ab42b38a92286a14dc1d509a109a607384ae84cf0504283420183ee0802121c59f0b3a3a22119c1d103a5086e574872f15b5040e0818b0e83c739343498d3683b719449a24133883a0b7c0998458836f415c554907482fb2c2458a8243161d044e23e847f012e10a401340f78d821b145e8409f81ce196c2344085858e244c1624081811a2c3a02ac26903ad00e666c815b1851008618883130766423a00dc4050439002600482fb003610fc936400980120bec92f401b85f641e2004c00905f641e4222926c801306dc004808100724d0c10d826723de078c02c8021010a21cc119921b117e006c4f8980f04a2448c859842b21d21a5c96a93170c7645cc873843900aa0ca4089809f083d00869a191ef01ce076c9419275092603dc02a802121d2092c28f9172804319340ed81f70b1214c48b9832900421fb4437817d0cda448ca78928c84cf086c0db80090102076cbf7935b29d60034bca81fb0681086e00492550caa53ac8af97ef0a2e00e49a191db036e039c04081db03f6516c02a86730c56189c8d186e5045e15e20fdc7470f9d06de004808103b606dc266924c836f2a3c0fb849f057e003c006934f03f617cc2089393056502067fb8fbf0c520d2201cc00920d2422c31497ef26b60034039947e8013076c00490691dce420c83c8039211a53c480e81b701ce124c07b8055010207dc2c48531030240aa0dbc6330dfe1054007800d151e07ec1d64039a0f23b9c0ed803900aa14cc07b865f262e127c9a7800d057d03de07384930b5100e684190791dce199c0ed86e50072039c2499343208e020428b81f704ce16244398531043640aa040c24b21d2147c81540399dce199c0ed88192076219c274934310e600e480e8a8f03ee127a004c44708920224040800924da03dc0fb8fef03b64d0c8f5829b093e0afc88f800f001a05f40fd81b726d245c224fc5a70f050a6e0fb8517089249b47f7808d03b6039c249858928b614c402a91710af205f4372911f29e24a1a07bd2a123d6190c8748a8f0d2e4b548b8849f21c64a14858829b013e03da24ac42d085617cc2b344478cce111a21ec43d22251236303941a89131514125448787464b1a12ac3d504a911ee26d97b488db0a749e781e488d712bc23e86ce84371b942bc415583aa29220a9d10d0886445207bc0f702a605542d640f783c61e1c3c087ef0f4a086c0ac80f6881b0b6c54d817287e71a4472243eb87e60fac03a85d687e70fcc17d8099053a04ea1f9c2fb0e9a1d4c1f9842f0b6a53ac13e43f38c4a45e498482b3001a23621f5c2fb026228241bf430387e60faa14ec303053a4d6a181c413151e000426d81f703aa02cc2c4840d082a24dc0068302882744bc2088005082617ccad981e487ef07dc0ea8aa2842b151410a925a82630fdc0984451813210ea227ccfd0e5e3322225ca1d168d10e68f790e705364a2a210ccc7184e330c1938ccc883f1e043f4821a87f707dc2bf867d2b6a14ea1fbc3f707f6492a20bd21f245e110c91643fb886e49721fbc131087a110c92143ef93fe2eaa107d575041d0c0e0ea83030166003c3a241a781ce069c97b43b783ee0eda1f2c3c72a2232121efcc25197e32cc1938cb68687136c1a143bd868a28a415343bba1ba112480743b783aa1a021d6c1f727250eae90f843724450e4e93b926f087a4982098d24924b610e493540a9815204c21aac91902610d3e2dc81308697113c098406580ca04c21a2d80102610286050813086070c0c0984343a87a04c21a0c56d02610cc61db8130816f02dc098431d8d7604c2177c3f702610ba6343813085c3202c09842d9a83204c216bc5d502610b361778130857f0b3409842b387f604c2155c6a502610aa641f8130854f1fcc09842a5924e04c2149ca2302610a3628a813084f715bc0984251afee04c2110d7f90261087e9f88130843b5034098420da65204c20fbc5c9026107562d0813083a3172c09841c1898e04c20dfc5e5026106de2f181308283178409841018b4a04c2073c5a3026101ce09885c90b0d01b609885a30ca211a202fc4f50261014e49d8e56804b00945bb402f826216947bf4015826216940d081d5049a0ee400a807300da3dfc01797f903ee014c1ea88c3043e0b5c18e839b0bce4cb4000867103c9014e1b48177036d00be09885a5077201b47bf8015005e0da409883b9049a068419a821f03aa519c0dd8007034209341ea83b911860a4c4d788830c5e094a017c13103aa01cc03694010b4a0ee47bf8015049a068407384c107aa230c10f802f068629ec0fb81010556014c14985e70549014e09885a50342591c04b867904a20504273805e805f0e4c00381bb069e1d1c01783b90c5e014c14940e782620754039806d28020ee41258015049a068499685250cc2511c1a18f9d1f421474795406d8262039c00a821d09820da4110806d00ee01ec00c807304960ee40ea81a100a6149408087412a561d7c15340e7826200540368077043a0da41dc81d500a65fe2039c131002a0ee40ea85a500e65fe4135937701ce087403b836900a5039e09881f7153a138c227407382620054039800d00f601dc35f80a080e704c40398015049a07dc08082ab01ce05344d6877906a9) (ReplayFast.packedGroup 6 0x48b2097c0bf058e05ac05f8099000e04bc0e883d9045608d40e990f50422063a11ac1c9155d08ae0b58099045622743a98a4084570f640b581d10132074c41b90f50676063e520840700da0212097c12f01ce075c1dc83391efd04be86a8acd02d6092c0038749039902fe0c78045000e04bc0b590d526ee024444e82b900d608d4125822b017d08d615c800701ce07dc29f83fb117a075cac884af01ae5314557891084570954b4f41d9817e092a0c7c16b0132001c232812f82d60374097416b83820262097c12f00da05ac15c832f0cae0f540ec416b969e0b8423e88eb013104be33880988237041412584c3017d03b629f824a80ff02a495e4049805a413c024823920961474811407ba096146c82a40438456010c11d823522fe449c8bd4043808610c411691e90a3a477a021d1b923521474899400782d603b420280430136001c0e080e700f6025c091847d095e19ec4358403058e12240e09595080a06ec03f9487066a0bfc224407f90d608ba03dc07502d6109c331865f0cb603b4203886b0086026c00381c101ce01ec81a8027023608bc3dd818f051e1cdc16281d700fe59f41b4411b845e0ee4af7407b81da21ac0b580430136001c33187bb031e109c20394610806181c03d801d0772088405c8027023603e60a084a28173007c12789a7296a04bca3582af020d01ee303816b0086026c076886b0cc6063c213840728c2108c2fe8403000e02e400f84e700f502e63dd818f080e009c0eb840503a2128c08f811b02421d3ca47836907ae02e2076c16b0086026c00381c101da196c2118663084e2a4410681c1027615dc10e84710afe161407c835700fa1a0c0738091058e0b14a3c824b0a1a09cc35382812c82075c1ec80850736038c164824905be0b441788331067a2e7cb428e56867b4fb45f38dfd141e0e62198cead27da388a178c24b05e20cc41f1881b103a4ac43e2830b13510cc673193ed1c050bc62cb827705e21da4ace836b17f617bc5f842f19192234c95887cb2bbe27a213bc3e3255e25c2124c2770492152417888af1d5a37ac72a8e9b07524aa2178cc0f17b22fcc1a98c1884ef2804b42837481db05ac021821d0136001c07689af041a11f410e81c12c4609dca43833d0e7a594a13bc2c701f30704555409b88a61c1c106407b86b6128a021c16b0382026c003804301f204ec24c84050c6a0b1c24480e7045e0cc4996807b0cc653544d09395006e1c4445e93e72ca2075a117c2c7158903e60e08455007e055a04dc16b08a619542178043000e070407386710692025c23e85db0cf619dcaca82c701f20cc4996807b29aa144c2c482bb0a62026c18d40f9885e0c5a021c16b0382039c02180f90caa26bc2ed88ea81f303e4021816b038204ea0c7c3f1132e25d41178f7481ab109c02ac141088d010e073816b03820354067886b080a114c24c8037000e4cb43bb403783ee59cc21281bb1749001e02194c500aa603c253816b088200dc2f582f113e2101c202800704ee082cb20818f0da909de0e0826f8cb64fd202ac043298a05ac20281c10246108c21380548247039c04b89af30250156021816b088200dc203886b2662513ca3089f1298a59042f582f1080e07040738055064640d4013812303ae072c13793f480ab53144f885eb080e100c0038ecb092e09dc02a801f09ce12a60a081a680ab5904013805501ce22e408f817703a21622021c16b088207040218427116a04ea021c16b0382110402180970c62087424ec2610925010e073804288830704073865508a618ac04b804388fa176c77182e0806f010c003816b0382039c09d8037080a101c2f594c51d86471ca619533064640d4a7f89d1012e109c0d88441031e0b1221cc3a507462fa2105c0971332082a0b5c43902d60264129443985f605aca72843882d720ec17d816b01ce1274254863700a217ac45f94c32c32241c25794ff0cbe12c4216801921d2075c45e82c48963044c4b781d6895321ac9a18776893b21ac9a18ecb0eed05ae43584a9093a05aa254c4a905f64fd2254d34310d612a431b8ac489534e34006801925aa07dc9a1886b125e51fc08982251ec23b1a250d20b14a2484a0b5c16b2419127e0dd84050001124ea38813a89131224016823904764142244c02d2e0e4122231c46f222510ee233843a88b3165423183d32d51023e81384b32279016632180592d764ff40474449917208444a6416b82d6482a223c0e703764cc404b801908fa5b22221c2fb241510f6aec80192a5d10de2a982c685ef09c45e741ad817a0bdc0d64033826a2c4c5698aeb00662c52187c07903c903de07b830f17990eae5ef8dfb1c061b9c6fc40818112020215fd1530a92145c28f851d02b6159400e96fb246e4ccc9114005800a0bec23b400585f60afc4358489014215fc2b8804507ee53f400285450756024c8a984af030215a4881843d22110eae27c83f704950afe2238443086e0eac0c082bf085e45421d5c44708860eac0379489085e4422223d14f03024404a44806f07570bec1d5400587ee001214ec13b053a0792222c5ff14be073a21fc1d706d20724817443985b21144bf794eb03f510ae06b82c6823350c408c948c85672ac415985648853441482b818b24590dc65d58c911d4e359c1b88df4883f1f5cbe7441d8b3e166c606441589de)) (q (ReplayFast.packedGroup 6 0x2e422a806f0e9206fc3e7802928e212aa014c1f7001a02e4557874928421d3c037845500ea145c1ab815728f222d404680290236015c1b38617023204848868415223504860c0916d22ba13cc2084119a4e249248898a5309ee37b46f58dbf065207d46ec408d801a02e4557874f0e9201bc22a83690992055ca389479116a0b7c014805702322aac8f282c70c42096c0ff87e111660234118811ba22a49ac0c09166811b479c8f0808d23b104662ba83110c2e1f7444996bb0c7e190c8f340b983ee003455684e30b0616043a494210e9e0794212813b053e013c0a486bf036a06cc013801d06ce0c0408c80b9058e5de208cc29f06020bcc09d804f08320714988803527e900363a9800d02270bec04c81e4806b10dc1b4400d85f61d4c089813b0232046c24b80b3006a43a4216800d29fa0004133829e823700d41258545022600243a992d524d61b6493741198ea60a74089c03526c5012e702815918d500d617d874f0e9207dc3a98119006a111400340358002026409d811b016607dc222934f271a17cc01a84db044a527420782a7022e044a01ac5f301ce121404c80b3027622fca3f80570096013c02d812f001212bc30e826308e2048401a817c825f0bd414f412181120dca08dc1f701ce02640068079144253f43e784af0ad20a7a08cc75301320a72086c4cd053904166a08d5d0d9611e2081c1d52ba503ee23984bc81d3135c2a484fa81bb056c0cc40d987ea05d410f81a4819f11ec05040678c9e019c10b40c5a3ee45240c3920a817f0b5cb2a800708310236372981a80ef011cbee80d88093516c999403f93ba29aa018c31f031a061c85b402d85f604c2003c03f000e00c40e081e5087618a4337802d00ee022c0eb803f000e00c40e081e5087618a433780e7005a01dc3a98123019e23ac4cc86d5080e0db40d181d107b22744024824b03de0412024c1e511d61d8428b84e7023e0484a18804880ef079421d82c7298a0c5a016c03f000e00c40e081e511d611f43b0843b080e039c3a9802d049607dc08287110b16088c03b80bf004e239c16380e9129900b60038031007e07040f2843b0ea623ac203808d045201dcad389bb017e0b1c827807b005a08e48fb40bf8062070401f807711ce001c0f2866f045210ec3148753080e048c04580cf07a2075a046c007006200fc0e081e508761d4c475808d13321b54156804983ca10ec024811b04ba17aa046c2c7298a0122045c0d70245010e046803f000e00c40e081e50ea647dc0038031007e07040f2843b011a1d4c021808b0d82101c1b68365129a0b3c9dc8151003a5a4457a408d807e001c01881c103ca23ac3b0866f008610ec203862906da0b1416389990246033c158980d04fe565408c808d06ae00f41b28363293e0964148844a811b00c40e0803f000e0794337843b0c520b1c09182c511d62664aca8761056250c4164836d0232035cc0680750116010c0468add16ea2dbca8c87530e9a0c4c5a3408d91364be2045c03f000e00c40e081e506da039c5bb8b9f06ca19bc04581db08d6023416380d70d962ba2046c031038200fc00381e50116076c33780e708d62ddc1b2836d0ea641248fc894d030a50dc8a2408b807e001c01881c103ca19bc4758b7706ca0db45cf843b080e18a44cc820b058e2cb41828b5509ca0dec5d54043972e2db401f800700620db45c781030d962b8400e8afb0b8e57d440d92b725625f3cb6a95090bf2092a018c043006200fc04682fb25ea41ec3a9905702060d943608b76810741fc83a851b20d500c6045803f0062092c2a282fb20e900c6041804325ea00c401f80072b2e195c17d87470a7e0a3421d97a303ae07240e580850139020e01f80430e8e001c17d80bf087500c617d803f000e10ec0f286290e8e19cc041979506b2013cb2082c70c0e02fc0184083807e001c0f2843b0c5219cc32b807300620b141639601010500c601f8030817f0a3402f97a30645010e01f800706fd00fe02181d1013200fc46080c503a60f5cb10838d071605ac86a801d0346001c16286d5017e29042328091080610149ec80dd0946139c29f82e30e92082c48840dda9c6025c0868664817f04143a380be818b05ac04c90f5080e46d4170847d000e23ac2324043808600fc0b5800721aa2b3412582c5147102fe16281d8808705ac003804301ba01960828747236a51cc1704043813200fc1628065000e05ac2328405148243d429f80a10646564402189990899010e003816b148202449bb8465298a010a032c00702d61194520803f28e2519c0eb93772c82531416080438672244201fc16b000e039c05f8099025e010c03281d701f600fc9bb90f50a7e02842bf80c508ca08ac21584ae84573b2cac88743058e0214bde8014818b05ac06e80c505c100fe0208407007e29042ee89e12c820ffc2564065813205ac0fb8065113a07240828a4080cb0f640324043813205ac003804303a20f64115806580ca074c87a840708ca1c1c170422b813205ac5a7889d080e0b8423e88eb02d6026444e8407000e1192021c0bf013205ac02180dd018a12b4163866f135d031606282c68087001c05f812f21aa2b340b5809908ca29049bb8091080a100c073824b058e010c12685eb2b7e530c51981d72c820c1c1588289031e0d941af8c551bf60424702418f857e) (q (ReplayFast.packedGroup 6 0x414a02ec241066e20742df82a90495011e0be832511c62094bcd8ae707464aa2009c07502fa0f1c021803d003a100c02383250d82004c46f88e301c602a44008825054601745a08a6701fe05145a9405d82fa0e949544047972a093c5704013838200f40be80750086100c00e83c7064a4dc446d88e30f8a4afc41280130d060174afc827b1abe0c8402384dd09be051c0ae8403038226bc4d695ff00de0f3a02ec6f90e364f144f64013838200f40be8403008600741aa821d043e28c43a782e50e9a02b499a801305de04943ec826b04360e8c0d5404383ae07640218b971606171402e817d007a17144158fb716cd01765aa814102fa00f453387031036092c95b93b503862d9c0a8873d2841010e01e817d008601741d0937115f602dc5a5405d80ba005419580f506c2071c578405d94062bb405b8b18808705f4b0080432c620572021d37115f607a47db8b5c807b064c01e80dd03ad00f60be803d140603040218b230c122c62021c141032605f4060805d18224dc440d8afb2562579ca9a84e100860f6a06ec03d032603040be80dd0586041c19586d521a61394bba8227078e4aa45c780eb1645037601e817d0182017427282052eea0374360937113860d7458d403d807a064c060805d03ae565400a82712dbe010c57583db20122c1a01ec03d02fa064c060818303ae565406b832b01ea3e2c0ed9009030d060e0c9817d01820cac0c1818783d62bea0c1c17d0b8e42742008487258e2b5c1d282e9044d03d607a85c708024b1c1cf8b2e81eb2bec578839f138500f60be8193018201741b0835d007a0a1c19586d501ea061c0c18af0830f041c0be835d01ea060c57d856515de170c23784e5102643941d2822683070d5cb488151030e060ca418aa121090a1e000817d03ae565400a909b2f0100f60be835d06c20d940c981d72b2a035c14381db002a09c401e42879f162c120edc1410182064c02e832b01ea041c15581c101ce076c1e48ae5024503d657980f52139076e0a88a2b050d064e00e817d01820f1c0c981db03d71b5c19241db971e1d5c570419380ba05f41b0835d03262d744448b4a832701d4060817d064a236c3e2835d06c20d9400e805d0512222458240dd971e2e545ae8b230b2e17ea060c05d173e01d45d5817d07da2d54b6f8043162901763ec817d00ba064c2df81db034207ac0b1828f01822d7406e8b23171e1a3c1388b4a851f0be43ec41eb82fa2bec19288e3104a57d457541db80ba075a0c9c05d0fb22c0c0be97cf256e206c64640c18fb20cac0ed953480bb068c3ec817d003a01d40c980c100ba2b845748ae315ce4dc4360886307da11e40f58ada80bb068c1d18127173e2eac502812d051e09c402e88ae83272cf4195821b0522064c1474291874616fc3ba881311b62d04bea8b3a84372b845748ad715ce16f43ed40c1834603045708ae915c62b9c10d937107da11e40f5c27115b103060f5828f0e5e2d740608288851f2e7c0728b6683d7068c1d181eb29a24aa440e8b952faa2e3a0f5cb9f17562814365812d115e09c41b286931941076e20f88e082fb076c3ec8b7703d605f457a82f916d905f60ed829107ae1f645b6817d042b0bec10a41eb80ea2dd40ed87d916ee0ab459986c32d6607ac46d8af50f8a007456e824f051d0ab6148807516ea0ab40d1801d15ba093c5b78a11025a09c4457869316390ab65bb8af50f1a07ae0ed87d9115a2dda0edc29116ee076c57a8b6d0d8207ac0218b0883b70a4400e8075111227bc508406da4d649bc03981db00da1944bd1825c853b05c4b4941eb8282138439f81ea85232ddc5ab8b6d0b861b041e680750eea2dd446d88e10fae54e457a8291003a2b7405ac2fb01690a465b685c3079a1b043ba88e10fae54e457a88db0f8a2dd45b795df003a2b72147d5df16dd0a2656d8b5f2bbe2d92143caf319522d720c9cae903262eaa140c01d160109fe1da93bc84f30e04110427382821c4452c426b82822452133c3d702f9098e034806b04650976073846a84b7075454b421389b6084a12ac1c11205093e0e086c6849307543fb405989b6016211ec759050d08ee0e0833e84730b7c29a42378382131211ac3e70a4505160ea814484630704ad7422b82020c1a114c1c107210896297843c84471194098421f81ce176a10bc10104d5082e0ea850a83ff0ddc1be41f783aa1bea0fac1d512ad07be073846883b307641e983c516ed076657a83c7160507461f687030ac106b636086912a220dac463417f810e06b2018c03103a242f40bf90d683a705042c0888d0375074601890c2838b1b0488c41bfa6c641d20d8c09d28ce25320d3c361175d0696606881517c5066671d8109026906161d183c7255259ac70840b9849654bc05c418180ea00742b280532f9e4adc3eb881b11c221441d2890e82fb43a434b823282d7040413c412fa6aa1622090d0f503c9046608081b0811f335c3638cd2811b398c26c8e5680b307440d3868880730234163400b827600a403a800b053e1d244f8805902b602e45648039185a30c448b8c3280b304ec14f89f100ae1d24006902722ce45bcbf6823d0c2e18fcb5d88930fba52ecaed402b853e409c8b3916d227a184c11b864328ce5aec84b889100564b3c02c808f02160a5c24740b98a3e061483f408d802a0b12014c00d155e) (ReplayFast.packedGroup 6 0x162a077c0ef000507e613a8002839f05040e741eb828211d20f4c141071d0226044800283c709940014115822a000a0edc699000507663068002838f28dc00141c382825cf20d7d633000506ae0a08aac83531a74001419da14e000a0ccc1410e21064eb4a8002830f05044e84183828222f20bec14113f905c60a081f882cb5bbc00141638dce000a0adc50500050566b358002828f4a8c00141458282129209fc14105a504deb428002826b0504ba5412fa88a000a090d0450005027604e800282235a1c001410fab32000a085d5f7000504260a095e681ff050437640fb82824d4a07ac10f000502ee05d800281e303c400140f381e6000a05ec0bd0005034608880028197042c0014087810e000a063c1410b1103061928c328153050498c812e80770b1c17d90a280470bec82b400983ae002401d80c10152008a060c075018e000a054c01509ca02a201dc00903ae31ac0d0802300760054b0082711852159462a80072dd6012eb6f824a807700246358c630d8201d461c8c6905da05942cb856507ce001c61440238006311408386d50076318a004c0030012008c6c48e4f020e1b5401dc2fb27fd008e00196b9021235fa004c1d700760024011804b0006092c08485c707a601d469b8a2d1c9a078c0ad903f075e235c03387d10faa1f5c35b86bd03824afc45288e10ed21d9437095bd0b2e1be430986e50cce079cb2187050806181c24e80c08013000c0a081090046012c00481cf016f001c66a400980ea0544b6a87d10fae4afc47095bd0e4602dca0980d10012213c0654009828201d40808001001a4f04388847d03c6594c00440d1828205cc51080cb9a6e39340f1863d1c8d02de0a896d50fae2384ade8723040a05c40b4814f016e070469b8dbd018308e466a40b780ea078c068403b83ae008c0258075007635047318693016e1cf40608169019605c40a780d18002003406881b5058e02644a640d1828200340d08101026e088400496530cf20bec0fc40cb818205a41028dc70e7a35040e0829d029e08e466f40c18282073c06040b7849602dc2a48e5707ce03060038cde816f0b1c2214067800602242a282fb20ea16cc8b2403b816e35040018e050796393c07885c50f2e263401d404b8046012c7228d4100ce02de03a8e6280cf000cb088e4e8097008c0018075021238ec357804b058e0bec907404b8d2a292a011c003002a1394011804b00a604240cc86911c99014e1f98e628097000c3418015034209c412683b901ae57bc0f8822b077e012c0298e4f19be021cb54405380060424b4896d519aa37ec36c87d5010e0d7c4404023802a0684138829700460504b008f8b2c82035c17d805300ce05dca0390f5016e5b7c2c5843b0c52048c191866f29f9019e0018f8b077211dc04c889d26ee05ac02591692292430489e91612a6603c403382d5000d014e17d8753016e00a412580530a922ce48b240b7a80e0482011c01509ca068413880b728ce034417d804b018205dc9ea9631004608443a990f5056a055c9af87768047032c06880150202008c150973f2a920a0c432827281bb0fac00682a0818345a41419148816f00540d0827109ca0ee41109619027e04e400182b5010e012c17d80b722d245248139165150e0facb9f95332d7a0784017916b00ae44f4130915d03ce08b43a9874d09de48d205bd6cf280e2794236843a8097000c0258159021237ea054cc6318d231ac0d68c6080c306840604025800659ac0124033948e000a012c1ed183d004e1fc820a8007000c05b8003004a2b740198013026a01845b64025803a565400980a90fb200cc001813515ea07640eb80252b9a056c03a87d112864afc5998c0904e20052054c0130066000c09a8b6d01522bd400e8add00c202de03a8b748153050401985c30d82004c09a84730eb6000c0ce95051952236c46f81510f2203ec20d83450a762dbc26a953e80672ddc001c07500061ee405440038066004c09a80032c2a235441280f52bea2c42019c013026a000cb0a88d5104a2344425859b0d2202dc0198ab5048222bcafa8125002604d438d851107f253845918129160d02de05b8013026a000cb0a88d5104a57d458240b7802604d4001961511a61f2cb798033803a0372001c0f5173a03fc5b28bab00062b9c7db8b5305020e7c05b400381fe2d945d583c701ea2e740098135035227d455a8b5316561c6c0948b0100660d9400140ff81ea2e740098135078203fc44d8ae70b3a27d41208b531036207438d92b10f8a06bc09282510fb249645d540ff803a2c040ac8bab06ba03d45ce85c702c628ec125839f2c622d4a07ac013026a02a418587cd11aa58543e2881d074653445d540a981520376009813515ce585446a88252bea2b4a054c0a901ea0f1c06e40f5803a02a40d08013026a2c045ca83ef2a8232a45958159002a09c45b240a9975602a406ec01303da04d2060d09b002902a600e81d88147108c32a808187ee0432023c67d0d9d010e10e83ff041900f601389ad01460d3a009c0750026010c01e8bab008e00741278ae8808f004c5cb8043007a011c14587d904ce0852023c01300860074574817d175600f45b3824105f60a62009c043003a05f4009800100ea0f1c02181a3007a011c4808b9515c225f459187a3169601745ae909b01320b14040832b0daa)))) (q (q (ReplayFast.packedGroup 6 0x1d4c3a6845b0ce219bc0dd810108ee01e4ab185310152006c0b98061129a06cc04e401b88ee045c0b48945098210a200cc2fb0032006c006848080370bec2284019805a0bec00680750276105c037891f06c2522404982a5042e1e2c06e400f83ae002417d807500860064007813b044601bc48f9489095a5904246400f80320034000800f00ea0bec0d08101003600ac435805b0afe136c112875502be0ed4aa8402b85f60dfc0508345008a15fc429947f04d2117c988946707261b6408d401b80020bec00d93170225006e00680170eaa082424a84ff00b5006600782fb0342040400c801b005600e40188405092e01042138425093e015406380ff0de21d52020c497094e101422a803900ea0684080804100be108c0e7849f012e01240af867b0eaa0a940558309020e0abc16791f680bf007c34181a10202092c998932d266617fc1a8800709ce031c02f8f3b089e0324a898cce8083125c2538405080e115401c80750342040401b811903864ccc3aa4031801e0bec00c802b003601d4080813b00de00c4a3380d70936053c303817d2c4500c609d806f00fa00e403a82e10afe11fc08c804100d60494018962312c217fc2f989da80631a0c03a8423039e037c4d787230e7a05ec487881b103e4ac43de8071256e06440188193021208fa018c56500622522038c6f32b7a069a035c9630441010609d802700825904034c2c7074d00e62018231109e01bc0a782e1136e0a4a015c02b001e0bec0148749049600e4250402b86ae003c17d80290e921d3c00d868300320ed47c583672ae2055c0b5806b054a04e402f85ff2caa521ca528165017200aa02fc3e310364adc1258075000e5f3c0c08c33006309dc1f2401b8032003c03a82fb034200c402f801b0e9e00a41aa80691f16055c202806b069e035408c406b876a0404a3380d70932531409f831480d3092c00383e310364adc03386b50cb6097406b817b07d25f3c619406780724fd202fd31327ea48cc3a7874906aa0b6c2158323043a595437b8407029a0e0c11040318032003c03a82fb034204041ab801b0bee17fc30281cf049600c402f81b928ce560c0bd80670eaa03fc24c962280cf1c8c10381270de5017e10e845504f900c612586050bfe035cb20832304764cc449c870d2caa038439186390062060200dc01900ea0bec00d80d70556022c1a7821d0cbe109c08c840313b5006e00c800f05f6017c2f98405003604ec03f946701a60334037962303de009c9fa950f26ee2414161405f80be196c16393f480bf06840808097043e11f42018455080e09a4066803700a9006600782fb0446101400c81350a7e1ce40458029058e031200cc00f05f601d400b87490e8600643a487230496088c202840303ca290486a889d2a5e082c05982c7040e590431c8181031e00c6387835d0ff9006639182fb0446100c52081e50342519c06b84a700620064034952f058e051482193f48063033406b824b09e205ec09393e704da0dc401880f103a2314a021c00903ae003c3a382fb002e10bc00481d7001e0bec0584017839a03b2007c043014a0bec0078011023e4f041028066801f029400781310e620dfa007c1a1014a017c2bf800f0b660fdc27c806b28de0b82007c74d0342029402f857f0202000421d8071001e005c066979502ea05c41284071814a10ec3a3800103420404978806703d25e8cbca809d00c2504a033c15100ce092a02fc00109524bc4038874700be092c2d9843b028a020a038c07102620dfc0228026814b0034000810100f23d3c052890b029e14c4254811929d64d3c11682fb0eaa17cc03a805b07ee1c82052c0010022047c9e094eb05f6016a021c101038201d402180a5109e045c08e811f2c8203e409d81e5080a03bc0bb80b3040e048c0a040b3834204043b080b282471aac091414183421d542be814504f20d32091c74f01c20b1c137809681df070409d840503ca047c008801f00e201d40b48537084600dc023847d01de025c3a7840c81f3435405240ef8eaa594c12b923302f61bcc487881b0212069a06cc05f03a61134059c47d018d02960e0804300e205d40b9807b014a290487a40a5829e01d40e0886b013e108c10e82e100fe161423e847f04760464ba9802f00c259041c083850e660aec00380ef219901ee0e0807102760794b3984070a62127c254802680e301ac187404383821d4c3a686710cde010c201845308c2101c03d8205026a047c04582c7297a029403881b0814b05cc13f814d129901ee021866f0ce206ec3a6874700f6006416d870701b101ee3378671037605dc030824b0086118422987470ea60704052809d23ee482ca33807b031243f2030c2c500c20b1a021c1c10086260c05940438cde19c40dd874d0e8e01d40e0810101f2048c20689af11d6010c23e8199029d048e212806b087503e63a687470382087c16c88eb28e601e420640b38e3e119a041c083159e05940d480cb0a3642a202dc13b0166050407c814508fa07cc02d81650776032cada8372807b101424f803d024612640cc400382fe000a11ccecf000506c60d88002830b06140014141828217b2116c141088908ae22c8002844f0eac00140d982820362107c141041d086e0a0834684170eb40014197832e000a0dec1bd000507760ee800282bf05040af42058282) (ReplayFast.packedGroup 6 0xe5412595eb266216f410a81c1008230642cb80eb0a92135c1bc925b0f6e12d417640418e3621dc048836c80770e94954803a805b00740168bdd00770fb460c83e70063001c5de402d834609c409489f301ee2f4437c80f310064b72015c009003a006403a81a3005600ec60f802d25520c94018836f11be09c44008121179d00ee00c83a3255200ac004802500ea0bec01d80ad0082010c75686cb06ca3412021c07d00860f8c09b881f01c603cc3de8dad07b209ac131815103220494b8193a5001a00bc049404386c20d746fa89c91c55010617d83a3255201d40219075209a01247568041001a003c022905680931524365804584960d841ae89d4808308c420182290e9a15ca01dc3a3007601f4020403b81a21ebc41095f51a0900ae00c8009003a009403a845d0b22359c60f80bb0da237d401d82fb0056010403e81d9024a04b4b098eac80830bec004801d183e0104021c0871a0901060ec80d120ea06343d7882107c500ae00680891302076409281b6804b002400c8075003a00942c8802b1d2e16546b38ba1183d00ae004801d0b2200ac606810b1a9d00ae23981e30c010096004801900ea00740d18025255200c41b7839f074a0e8c593811105ee2f6a012c0090056092c00e8a1300860104022802502c60f045f540458012007420e85bd034a0bac53e8e172e76233c1f092dd06ba05840728ddf0d061a2c342881b103a2084beb8e8f076621843d787f5015a0a6c0fb95ef09aa33cc0f88087035e091425b86690a5a1ca438240438346010c6068e970b3e5cec6ef812904e21be459092dc808700941e18043183e585446a8bbd104a57d2021c163017a36b436882711be900ae004801d0056222401880410086385c0b18bea80870f041ae929503da207460686cb05523a3a018d2a9064a267c21c402b805627bc018802d07464aa4020ce971c560f040124031874a4aa437983e3103a4afc1549615181900ae0158b2725523a3c6ef83ed1d2d00ae015802d074602f495486d11be900b65ed975b183d00ae0b181ad18320fb45ee4023a6264c44390401ba23649f4031869102650066004801d0032006c60a83c700ea10d200dc01d034630541e3802307ae006c27288891826092c1d2979b0b7e049c40d88130e464ac45e68bb10eea09c40e486b5058e2ee415d8007070a08d200dc01d17ae008c016801d07ce006a011c01d182a2f941ae929510362074958880724b2092c0158bd7059600c4006802280630e7c03a80af18260fb4607402397ae0e7c011802d981e0fb403a8c12804702bc04483f7004500aeb6f801b800e2ee200cc009003a068c1d1801b005601d401680190c9220743e2830b0062387c74d835d0f32092c293831d02aa0fdc000800d043600e602c84768063192440e80b50746534440e87c5061638642bd835d0f32012c0034019803200c43d189e71b660d7402e86cb1bc100c603a80e70746068c70f8de706ba1e6409586cb049603f474d84db0df2061c12489d2805b006403a801b0746534440e87c5061600b401887a31d360f9c0038cfa8063379c05a8de0805b0ecc094856b0e363a6a015c009003600ac1e383a302b25344534881b103a4ac43e2830b1d0601d44f782431d12092c5d996670c1616fc09387250c321a143ba86450e0900ae1e383a302b20614a68835d0f322074365824b0f8a4afc74181f500ea3a2200dc01d003201d400d8ea71bd204bc1d98e8b0056388411a800719f900ae1e086b106ba1d5c40e881f1d3a1ef412782a9032e092a00dd73b0b3e3a9a00cc0190056006c27286d11bd100ae05d8d58803735640858ea680330f1c03a8019003602ec0a396f70b3e1664121881d1042379c74d87c50f5e1c6c0fc95fb03b9006e1e380191aae3474bcd815d103a0aa43e2830b1aa100664c9879f0176355a00ac3f905b1003e2a280890a2e06fc10a400b82ca062cbb480cb2175002617d801903ae003c00480150e921d4c00d800b10d6005a00dc35707c6206c958875300ea084400d804f00a2011410b822f0059006e87a815106ae0f8c40f87bd10421ebc40d92b10e9e01d400d80870059006e1ab819101a2413409280ad054a08841dc82fd00ae1abc83c907d05ce1e2a00ac019001e0054044801b005600be0278045036d00ae9e0846c8037026423b401583ae002400c800f0342040400a86710cde114c2308747003606ec23b81b3009e27940f4824b30b2020a00ac00f0032075c004801b036606d41778477018a0b1c162801502864d7c0f095ee803701d400d836506c20d741ef8421076a3edc9af949e80370f8c91691051042062c3d7802b01a20ee405682208033003c00481d700360bec00c802f044604ec037815728f2085c034402f8032006c1ab874f0052092c111813b00de055ca3c802f042e14441ce82c70565006600d813b00fa088c080807500320544018835707c6208440f87af0f7a064409289830a62108c06880ad054a088407d83b9008e1abc033403180360064177813b00fa088c03a84330eaa00c45668343007205aa015c6af005500e61da83b9057a00ae01582a08063435409d402d805a33ec617832719d900b60e380c0805708ac186401b803219c433781bb00360bec03a843b0e8e1d4c00b96b121ea46d49b68061054a085c8fb86af0606297200dc01908ae)) (q (ReplayFast.packedGroup 6 0x1c04d82d90fce337200cc7530382039c0d181c9039605bc2989487018e021423e91f71512130200ac00b0346000400a83f7068211f44e689d303d60164129401585f6003400e8011013202240db4011832a5bec00888ef27b2138c100401188764d6c09d400b80260074005800d05f601d400a80110826114400c81952df64d6c0864019811206dc889842f02a5005603980808017004c00e82fb001600540a584db003209ec12483bd035611da00cc74f0e861d3417782a6802b01d40d1801509b60edc128834304b61c5c385840b12de00641464015833600445328f15222607142e1973f0046006c00a8e551c86097c2cc84eb09de13f200ac5d91c7a5c846dd4011825a0a5471e8115108e3952005c1a305f60094009801d002200ac9af8021002a0c4c549948b053e06dc31a81c90015005603a8029002a0844acf877680431d34010402b803a004c17d81a3004a00440178021005500c60b384e32761008603a8753002a0c4c04381b7004222d41c482628057004c17d802f111201d409d8223084a00c4014802a8063088c09d80750392072c21987550422124c00a88b515560214b9f8034805f222403a874f0e9a04ec111842500570054a4388b515210046008802711de114c435802908ed0046444802b002225bc3a3815680575bec03a8fe1029204ec026875327222a5400a4027804e5b9c233402791de013c0674025adbe01d41db871b02aa0c741668409027a006414683450e921d1c177401989b607540518425012e083c013401599a6058c66e4013803a2fec0098bef035a0102009c01d00262fcc5fd86c1002a07040158019176a5b9c00381c52dbe0dd200cc1c120f6021c5da4017a622150404f401588de0bec044800d00da49bc83a86670daa0f641318093271a00bc1114013803a2fec36081a300ea136c5fc81ad17de003c00083f701120d0417d907b008e196c102400f802e1d0c6d14003800a002400e824b002a000c0078075002607042018bfb09061b0400c831902c226f45e9871b0a520ccc1aa84dd07ba45ac0e5803b02f100665ef83e70049004e5fc803117dd000e03a80150012092c2de8005003a00640218e4308e6030c69f80131b8a04ac0018cdc8027390c2ce825f0336092c38d8129044e00cc3ad925911b621243da848b09aa004a021c009000a005400c800f09d2121420181c11cc6120c36080431b8a1c6c199835509ba0f74940924f0bd2187c3c483fc8087398c12589bd1c060f9c0038cdc80330064127800e8033058c2cf810b0eb2066c12585bd003a34d400c96e12de604946dd81030e3604a426a822719a6058402188db11ba237c95f87b50f1e1ebcace81af096e14b4397805280871c6c0948843049500660b18a27021634d412587c30f9a4ac446a959d218e1a2c34286f91086014c18c8129260636ec395872510da334c43780870032076a00ac0090496001400e8015008601141d8810b02c634d471e97212bbe00fc6dd87c30df24ac40948842808b01140ef8e54808b066c09685990a9201d4721825f04721f0c3ef8ef901b63c62021cbef0062010603a8bf8806306b45fd40158012092c002801d002a2fcc007854903822fec360926f00574c4c012c007176900560048005003a068c00a824b001e070403a8e631caa1b04b75812d0a92380c889926f02964c4c36a931106ce0b4410c8271072a19dc03b825c802b1214004824b000a007408580152dc20e1c00795df03820a5469c8a35076600946fe8235000e023a012c1c105be167c1d8848527461cbc05388db257e5674047868b0d0a4c3400386690dc61c1200ac7cd11aa431c37c959d0d0a1a2c34187c710ba1f0c958810b0ec61214004824b0b7a001400e800f0382005469c81e7146a02347ca876f1bfa1cac39281290e0a21b41ba814b0c0621bc8898087003319b440440158b3e1d640cd812d0d5a11c400a80e8801f092c17d800e802f368cb1782a70e9e1d3417740058012007400c802500560e9495480170216167cb9d80050382093c01883e30d96041440e8ded0766080c3e292bf2b765b84ace90c7015a049434186f91a02087419195f1000e0adc05f4031849e07041d2836506ba3404096830b2cf622bc3e487c50df21a0c3d7881d07c20efc020807d037a03d405680e3043a08cc1fc8031033e092a020c1c1003a09f40e481c104fa0d74127812d2cf622bc37c86830062092c11b854903f900c60b7816702da34c437995f11359001600b83a52552001417d835d06ca003c125809904fa05bc667402d825a118a002c089037a02b400683e3103a4afcace868305f648b482b84ad0e62001200bc3a5255200740168beb06ba1ac440d8821103e4c943d788a50f7a01041ec803117ba0fb460c8017001a02240ee819701ea02b412582fb01c60fdc0ce401785961ac440e92bf100e206c406932506ba0f041d281c1015e0954201824b0abe156c2b18161072e08f439180170836027c25f80e303fd005e0e0836d106e005a020c0f717a21b7c0798667026e124403e8089083607040f24031803a0e949548beb06ba068c1ec803118321c6c43b899d03060a1401d81790426009c2938001095100ee131816d00f20db410a824a80630dec23c83b3049a0cb4018402d874a4aa400e802d08f21a4c0ad8bd100762f741b3888905a2) (q (ReplayFast.packedGroup 4 0xb2006c00d07ee01cc01c813a8017002c00e824b000e1514727801317e200541f380b6802b37ec92c82fb048d004e5f88e47025a135cb7580751bf6393408580952cf6005469b4007803a2fc4003824b002601d47278e4d0762093c0858e471a6e5bacb90803f1bf600562d58dbc802700740078bf0800f2fc4003800f9c7604bc005c0751c99001e5f8800f00ea391c72697211b7a5b7c05b4003800a002400e80030026002c00a81c1001e005c00d801f00420e1cb6f8031000e008c54480190cee009200fc405080e0704073814b004e0524b6f842308a6007c04b847d006d00860048021115e1a0c012c025004625bc0b3874904b1009620381c101ce19bc3a98453063604d40b6894d007a0b1a011c1c100f600a412c402180ea070480c808719b9006e00480050006002c00a8017080a101c0738013034621ac06c84e300361b5487a81828037002409a8007003a070400780270033335c66f812d0389005e00480050006002c00a8075001e070400980190036088c2128423002e00842fb800728e233742568683135e043c55c88ae804307041118423084a01d4007801d28e20834256857f08fa55e41a5844d012e1f3cb6f81c9039610fc301808505b9006e0e0842f00c9006603a81c1079e10ec09d81ef0ce206ec00c81cf03f6) (ReplayFast.packedGroup 0 0x5001200740018bf1000e0004007800b05f62fc40068e470022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35354 : (runProg 6 (evenMask 217) (s35354,get4 s35354 0) p35354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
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
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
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
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h72 h76 h80 h84 h96 h103 h108 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,Z6682,(R u1 Z3 1)⟩,⟨Z926,(R Z4470 u96 96),(R Z7641 u24 24),Z926⟩,⟨Z1736,Z5155,Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R Z5658 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u12 Z150 12),Z3762,(R Z6863 u108 108),(R u12 Z150 12)⟩,⟨Z1136,(R Z4619 u127 127),(R Z7812 u40 40),Z1136⟩,⟨(R u109 Z1917 109),(R Z5285 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R Z5788 u127 127),Z2731,Z2731⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4017 u72 72) u103 103),Z7238,(R Z347 u72 72)⟩,⟨Z1347,(R Z4782 u72 72),Z1347,Z1347⟩,⟨Z2171,(R (R Z5402 u84 84) u127 127),Z2171,Z2171⟩,⟨(R Z2967 u60 60),(R Z6124 u24 24),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4271 u84 84) u96 96),Z7495,(R u12 Z569 12)⟩,⟨(R u93 Z1484 93),(R Z4866 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z5535 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z6452 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,Z6761,(R u65 Z29 65)⟩,⟨Z981,(R Z4511 u127 127),(R Z7690 u108 108),Z981⟩,⟨Z1789,(R Z5193 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R (R Z5686 u103 103) u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3827,(R Z6971 u24 24),(R u1 Z207 1)⟩,⟨(R Z1171 u24 24),Z4652,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1966,(R (R Z5326 u84 84) u127 127),Z1966,Z1966⟩,⟨Z2777,(R Z5826 u103 103),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z452 65),Z4130,(R Z7274 u108 108),(R u65 Z452 65)⟩,⟨Z1374,(R Z4804 u72 72),Z1374,Z1374⟩,⟨Z2203,Z5438,Z2203,Z2203⟩,⟨Z2997,Z6224,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4326 u96 96),(R Z7523 u40 40),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R Z4889 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R (R Z5565 u103 103) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3373,(R Z6508 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R Z6810 u40 40),(R u65 Z63 65)⟩,⟨(R Z1010 u24 24),(R Z4531 u96 96),Z7725,(R Z1010 u24 24)⟩,⟨Z1828,Z5220,Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R Z5720 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z265,Z3857,(R Z7060 u40 40),Z265⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z4702,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R Z2000 u40 40),(R (R Z5351 u84 84) u127 127),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u56 Z2795 56),Z5976,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z503,Z4171,Z7328,Z503⟩,⟨Z1400,(R Z4824 u72 72),Z1400,Z1400⟩,⟨(R Z2240 u108 108),(R (R Z5463 u96 96) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3051 u127 127),(R Z6354 u24 24),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4390 u103 103),(R Z7567 u24 24),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5094 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R Z5602 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3439,Z6556,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z6839,(R u1 Z101 1)⟩,⟨Z1105,Z4564,(R Z7772 u40 40),Z1105⟩,⟨Z1860,(R Z5259 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R (R Z5746 u96 96) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3885,(R Z7150 u40 40),(R Z299 u72 72)⟩,⟨Z1321,(R (R Z4760 u72 72) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R Z5373 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z6004 u108 108),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4223 u103 103),(R Z7362 u40 40),(R u12 Z522 12)⟩,⟨(R u12 Z1425 12),(R Z4843 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2300 45),Z5497,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6402 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4431,(R (R Z7605 u40 40) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5128,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5625 u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3493,(R Z6610 u40 40),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z6719 u24 24),(R u1 Z16 1)⟩,⟨(R Z931 u84 84),Z4479,(R Z7658 u24 24),(R Z931 u84 84)⟩,⟨Z1752,Z5159,Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z5666,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3767,(R Z6867 u108 108),(R u12 Z159 12)⟩,⟨Z1140,(R Z4624 u103 103),(R Z7825 u108 108),Z1140⟩,⟨(R Z1945 u40 40),Z5296,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2738 56),(R Z5794 u103 103),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4026 u72 72),Z7242,(R (R Z351 u72 72) u103 103)⟩,⟨Z1352,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1352,Z1352⟩,⟨Z2182,Z5419,Z2182,Z2182⟩,⟨(R u124 Z2973 124),Z6180,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4294 u84 84),(R Z7503 u24 24),(R u12 Z579 12)⟩,⟨(R u93 Z1489 93),(R Z4870 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R (R Z5541 u96 96) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,(R (R Z6468 u24 24) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z6772 u108 108),Z35⟩,⟨(R Z986 u84 84),(R Z4518 u96 96),Z7701,(R Z986 u84 84)⟩,⟨Z1811,(R (R Z5197 u84 84) u96 96),Z1811,Z1811⟩,⟨(R u113 Z2551 113),(R Z5701 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R Z7001 u40 40),(R u65 Z233 65)⟩,⟨Z1179,Z4667,Z1179,Z1179⟩,⟨Z1971,(R Z5334 u84 84),Z1971,Z1971⟩,⟨(R Z2781 u120 120),Z5838,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z463 12),Z4143,(R Z7308 u24 24),(R u12 Z463 12)⟩,⟨Z1380,(R Z4808 u72 72),Z1380,Z1380⟩,⟨Z2211,Z5445,Z2211,Z2211⟩,⟨Z3015,(R Z6248 u24 24),Z3015,Z3015⟩⟩,⟨⟨Z671,(R Z4340 u103 103),Z7533,Z671⟩,⟨(R u29 Z1506 29),(R (R Z4897 u72 72) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),(R Z5576 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3392,Z6520,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z6818 u24 24),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R Z4535 u96 96),(R (R Z7741 u40 40) u108 108),(R u29 Z1044 29)⟩,⟨Z1838,Z5233,Z1838,Z1838⟩,⟨(R u49 Z2588 49),(R (R Z5726 u96 96) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z272,Z3873,(R Z7095 u24 24),Z272⟩,⟨Z1254,(R Z4707 u127 127),Z1254,Z1254⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5355 u84 84) u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2802,(R Z5984 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R Z507 u76 76),(R Z4187 u127 127),(R (R Z7335 u24 24) u40 40),(R Z507 u76 76)⟩,⟨Z1406,(R Z4829 u72 72),Z1406,Z1406⟩,⟨(R u12 Z2246 12),Z5474,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6366,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4398,(R Z7574 u24 24),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),Z5102,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z5608,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3455,(R Z6574 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,Z6843,(R u65 Z115 65)⟩,⟨(R Z1118 u24 24),(R Z4589 u103 103),Z7789,(R Z1118 u24 24)⟩,⟨Z1867,(R Z5266 u96 96),Z1867,Z1867⟩,⟨(R u56 Z2635 56),Z5759,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z305,(R Z3978 u72 72),Z7165,Z305⟩,⟨Z1328,(R (R Z4767 u72 72) u127 127),Z1328,Z1328⟩,⟨Z2136,(R Z5380 u84 84),Z2136,Z2136⟩,⟨(R u49 Z2907 49),Z6016,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z554,Z4235,(R Z7372 u40 40),Z554⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R Z4849 u72 72) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u45 Z2305 45),(R Z5510 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3182 u64 64),Z6408,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4439 u103 103),(R Z7612 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z5631 u103 103) u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,(R Z6620 u40 40),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6744,(R u65 Z21 65)⟩,⟨Z936,Z4486,(R (R Z7663 u24 24) u40 40),Z936⟩,⟨Z1759,(R Z5166 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R Z5672 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3793,Z6890,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1145,(R Z4630 u103 103),Z7844,Z1145⟩,⟨(R Z1950 u40 40),(R Z5312 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 Z2748 56),Z5802,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4032 u72 72),(R Z7258 u108 108),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1356,(R (R Z4792 u72 72) u84 84),Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z5426,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2983 124),Z6200,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4308 u84 84),(R Z7507 u24 24),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R Z5550 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3335,(R Z6480 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z6794 u24 24),(R u1 Z39 1)⟩,⟨Z993,(R (R Z4523 u96 96) u103 103),(R Z7707 u40 40),Z993⟩,⟨Z1815,(R Z5206 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R Z5710 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z251,Z3845,(R Z7017 u108 108),Z251⟩,⟨Z1183,(R Z4672 u127 127),Z1183,Z1183⟩,⟨Z1975,(R Z5340 u84 84),Z1975,Z1975⟩,⟨Z2785,(R Z5862 u127 127),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z474 12),Z4154,(R Z7313 u108 108),(R u12 Z474 12)⟩,⟨Z1384,(R Z4814 u72 72),Z1384,Z1384⟩,⟨Z2230,(R Z5453 u127 127),Z2230,Z2230⟩,⟨(R Z3020 u60 60),(R Z6264 u40 40),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4351,(R Z7541 u40 40),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5073 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z5589,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3397,Z6536,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R Z6823 u24 24),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R Z4547 u96 96),(R Z7748 u108 108),(R u93 Z1077 93)⟩,⟨Z1845,Z5245,Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R Z5732 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z3877,(R Z7112 u24 24),Z290⟩,⟨(R u93 Z1281 93),(R Z4732 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5363 u84 84) u96 96),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2835 u120 120) u127 127),Z5992,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z512,Z4202,Z7344,Z512⟩,⟨Z1410,(R Z4833 u72 72),Z1410,Z1410⟩,⟨Z2253,(R Z5481 u103 103),Z2253,Z2253⟩,⟨(R u124 Z3093 124),(R Z6376 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4418 u127 127),(R Z7581 u108 108),(R u80 Z759 80)⟩,⟨(R u29 Z1568 29),(R Z5114 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5612,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3462,Z6588,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,Z6851,(R u65 Z125 65)⟩,⟨Z1124,Z4595,(R (R Z7800 u40 40) u108 108),Z1124⟩,⟨Z1871,Z5272,Z1871,Z1871⟩,⟨(R u124 Z2668 124),(R Z5763 u103 103),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z309,(R Z3994 u72 72),(R Z7181 u108 108),Z309⟩,⟨Z1335,(R Z4771 u72 72),Z1335,Z1335⟩,⟨Z2151,(R Z5388 u84 84),Z2151,Z2151⟩,⟨(R u113 Z2933 113),(R Z6056 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,(R Z4250 u127 127),(R Z7378 u108 108),Z558⟩,⟨(R u29 Z1471 29),(R (R Z4853 u72 72) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R Z5520 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R Z6424 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z883,Z4450,Z7625,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5140 u96 96) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5642 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R Z6640 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z6756 u40 40),(R u65 Z25 65)⟩,⟨Z960,Z4495,(R (R Z7671 u24 24) u108 108),Z960⟩,⟨Z1763,(R Z5177 u127 127),Z1763,Z1763⟩,⟨(R u49 Z2527 49),(R Z5680 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3800,(R Z6947 u24 24),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1161,(R Z4643 u103 103),Z1161,Z1161⟩,⟨Z1957,(R Z5318 u84 84),Z1957,Z1957⟩,⟨Z2759,(R Z5817 u103 103),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4047 u72 72) u127 127),(R Z7268 u40 40),(R u65 Z440 65)⟩,⟨Z1360,(R Z4800 u72 72),Z1360,Z1360⟩,⟨Z2196,Z5433,Z2196,Z2196⟩,⟨(R u124 Z2987 124),(R Z6207 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4314,Z7513,(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1498 93),(R Z4883 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),(R Z5559 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,(R Z6488 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z6800,(R u1 Z43 1)⟩,⟨Z1003,(R Z4527 u96 96),(R Z7712 u108 108),Z1003⟩,⟨Z1821,(R Z5211 u96 96),Z1821,Z1821⟩,⟨Z2574,(R (R Z5716 u96 96) u127 127),Z2574,Z2574⟩⟩,⟨⟨Z260,Z3850,Z7042,Z260⟩,⟨Z1197,Z4688,Z1197,Z1197⟩,⟨Z1996,(R (R Z5344 u84 84) u103 103),Z1996,Z1996⟩,⟨(R u56 Z2790 56),Z5960,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z491,Z4163,Z7321,Z491⟩,⟨Z1391,(R (R Z4818 u72 72) u103 103),Z1391,Z1391⟩,⟨(R Z2236 u108 108),(R Z5457 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3033 124),Z6284,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4370,(R Z7546 u108 108),(R u80 Z711 80)⟩,⟨(R u93 Z1534 93),(R (R Z5080 u84 84) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),(R Z5598 u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3412,(R Z6543 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R Z6832 u108 108),(R u1 Z91 1)⟩,⟨Z1091,(R (R Z4551 u96 96) u127 127),Z7761,Z1091⟩,⟨Z1851,(R Z5250 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2612 113),(R Z5738 u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3881,(R Z7137 u40 40),(R Z294 u72 72)⟩,⟨(R u93 Z1293 93),(R Z4755 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2096 45),(R (R Z5367 u84 84) u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u56 Z2841 56),(R Z6000 u40 40),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4211 u96 96),Z7349,(R u12 Z518 12)⟩,⟨Z1414,(R Z4839 u72 72),Z1414,Z1414⟩,⟨(R Z2263 u60 60),(R (R Z5487 u103 103) u127 127),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6388,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4426 u96 96),(R Z7589 u40 40),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z5120,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5618,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3467,(R (R Z6602 u40 40) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z6858 u40 40),(R u65 Z129 65)⟩,⟨Z1132,Z4604,(R Z7805 u40 40),Z1132⟩,⟨(R u45 Z1885 45),Z5278,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2713 113),Z5774,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z323,(R Z4003 u72 72),(R Z7220 u108 108),Z323⟩,⟨Z1342,(R Z4775 u72 72),Z1342,Z1342⟩,⟨Z2157,(R (R Z5392 u84 84) u103 103),Z2157,Z2157⟩,⟨Z2946,(R Z6075 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z562 u76 76),(R Z4263 u84 84),Z7490,(R Z562 u76 76)⟩,⟨(R u29 Z1475 29),(R Z4859 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),(R Z5531 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6440,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z905,Z4463,(R (R Z7636 u24 24) u108 108),Z905⟩,⟨Z1712,(R Z5146 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z5654 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,Z6660,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3543,Z6684,(R u1 Z7 1)⟩,⟨Z927,(R Z4471 u96 96),(R (R Z7645 u24 24) u108 108),Z927⟩,⟨Z1749,(R Z5156 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R Z5661 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u12 Z156 12),Z3763,(R Z6864 u108 108),(R u12 Z156 12)⟩,⟨Z1137,(R Z4620 u127 127),(R Z7818 u108 108),Z1137⟩,⟨(R Z1920 u103 103),(R Z5286 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R Z5789 u103 103),Z2734,Z2734⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4019 u72 72) u103 103),Z7239,(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,(R (R Z4783 u72 72) u127 127),Z1348,Z1348⟩,⟨Z2172,(R (R Z5411 u84 84) u127 127),Z2172,Z2172⟩,⟨(R Z2969 u60 60),Z6128,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4280 u84 84),Z7496,(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),(R (R Z4867 u72 72) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R Z5536 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,(R Z6456 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R Z6767 u24 24),(R u65 Z31 65)⟩,⟨(R Z983 u84 84),(R Z4512 u127 127),(R Z7697 u40 40),(R Z983 u84 84)⟩,⟨Z1799,(R Z5194 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z5691,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R (R Z6974 u24 24) u40 40),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),Z4655,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,(R Z5327 u84 84),Z1967,Z1967⟩,⟨Z2778,(R (R Z5827 u103 103) u127 127),Z2778,Z2778⟩⟩,⟨⟨Z455,Z4134,Z7278,Z455⟩,⟨Z1375,(R (R Z4805 u72 72) u103 103),Z1375,Z1375⟩,⟨Z2206,Z5441,Z2206,Z2206⟩,⟨Z2999,Z6228,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4327 u96 96),Z7526,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),(R Z4892 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z5567,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,Z6510,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R Z6811 u108 108),(R u65 Z64 65)⟩,⟨(R Z1014 u24 24),(R Z4532 u96 96),(R Z7733 u40 40),(R Z1014 u24 24)⟩,⟨Z1832,(R Z5221 u127 127),Z1832,Z1832⟩,⟨(R u49 Z2579 49),(R Z5723 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3861,(R Z7061 u108 108),Z267⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z4704,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R Z2001 u40 40),(R (R Z5352 u84 84) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u56 Z2796 56),Z5978,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z504,Z4182,Z7330,Z504⟩,⟨Z1401,(R (R Z4825 u72 72) u127 127),Z1401,Z1401⟩,⟨Z2241,(R Z5465 u103 103),Z2241,Z2241⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6356 u24 24),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4391 u103 103),(R Z7569 u24 24),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),Z5097,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2396 45),(R Z5603 u96 96),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3451,Z6564,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R Z6840 u40 40),(R u1 Z102 1)⟩,⟨Z1114,Z4583,(R Z7774 u40 40),Z1114⟩,⟨Z1863,(R (R Z5260 u96 96) u103 103),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R (R Z5752 u96 96) u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3886,(R Z7153 u108 108),Z300⟩,⟨Z1322,(R Z4761 u72 72),Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R (R Z5374 u84 84) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,Z6006,Z2893,Z2893⟩⟩,⟨⟨Z531,(R Z4224 u103 103),Z7366,Z531⟩,⟨(R u12 Z1427 12),(R Z4844 u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2301 45),(R Z5498 u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R Z6403 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4434,(R Z7606 u40 40),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5129,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2476 80),(R Z5626 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3495,(R Z6612 u40 40),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R Z6723 u40 40),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R Z4482 u103 103),(R (R (R Z7660 u24 24) u40 40) u108 108),(R Z932 u84 84)⟩,⟨Z1753,Z5163,Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z5667,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z160,Z3771,Z6869,Z160⟩,⟨Z1142,(R Z4625 u103 103),Z7833,Z1142⟩,⟨(R Z1946 u40 40),(R Z5297 u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2745 56),(R (R Z5795 u103 103) u127 127),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z354,(R Z4027 u72 72),Z7244,Z354⟩,⟨Z1353,(R (R Z4789 u72 72) u84 84),Z1353,Z1353⟩,⟨(R Z2183 u108 108),(R Z5420 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2975 124),Z6184,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4295 u84 84),(R (R Z7504 u24 24) u40 40),(R u12 Z580 12)⟩,⟨(R u93 Z1490 93),(R Z4874 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5542,Z2329,Z2329⟩,⟨Z3328,(R Z6470 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z6774,(R u1 Z36 1)⟩,⟨Z988,(R Z4519 u96 96),Z7703,Z988⟩,⟨(R Z1812 u103 103),(R Z5198 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R Z5707 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3832,(R (R Z7009 u40 40) u108 108),Z244⟩,⟨Z1180,Z4668,Z1180,Z1180⟩,⟨Z1972,(R Z5335 u84 84),Z1972,Z1972⟩,⟨(R Z2782 u120 120),(R Z5842 u127 127),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4146 u96 96),Z7309,(R u12 Z471 12)⟩,⟨Z1381,(R Z4811 u72 72),Z1381,Z1381⟩,⟨Z2212,(R Z5446 u103 103),Z2212,Z2212⟩,⟨Z3016,Z6252,Z3016,Z3016⟩⟩,⟨⟨(R Z692 u16 16),Z4342,Z7537,(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4903 u72 72) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),(R Z5580 u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3393,Z6524,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z6820 u24 24),(R u65 Z68 65)⟩,⟨(R u29 Z1050 29),(R Z4536 u96 96),(R Z7742 u40 40),(R u29 Z1050 29)⟩,⟨(R Z1840 u40 40),Z5235,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2589 49),(R (R Z5727 u96 96) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z3874,(R Z7107 u24 24),Z281⟩,⟨(R u29 Z1255 29),(R Z4708 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5358 u84 84),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2804,Z5986,Z2804,Z2804⟩⟩,⟨⟨(R Z508 u76 76),(R Z4188 u127 127),(R (R Z7336 u24 24) u108 108),(R Z508 u76 76)⟩,⟨Z1407,(R (R Z4830 u72 72) u103 103),Z1407,Z1407⟩,⟨Z2247,Z5475,Z2247,Z2247⟩,⟨(R u124 Z3087 124),Z6368,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4402,(R Z7576 u24 24),(R u80 Z756 80)⟩,⟨(R u29 Z1565 29),(R Z5104 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R Z5609 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,(R Z6576 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R Z6848 u40 40),(R u65 Z116 65)⟩,⟨(R Z1119 u24 24),(R Z4591 u103 103),(R (R Z7797 u40 40) u108 108),(R Z1119 u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z5267 u96 96) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2647 56),(R Z5760 u127 127),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z306,(R Z3979 u72 72),(R Z7176 u24 24),Z306⟩,⟨Z1329,(R (R Z4768 u72 72) u84 84),Z1329,Z1329⟩,⟨Z2139,(R (R Z5381 u84 84) u127 127),Z2139,Z2139⟩,⟨(R u113 Z2921 113),Z6020,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4246,(R Z7373 u40 40),Z555⟩,⟨(R u29 Z1468 29),(R (R Z4850 u72 72) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),(R Z5513 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3195 128),Z6412,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4442,(R Z7613 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5137 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2493 49),Z5636,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3501,(R Z6624 u40 40),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z6748,(R u65 Z22 65)⟩,⟨Z941,Z4487,(R (R Z7665 u24 24) u40 40),Z941⟩,⟨Z1760,(R Z5170 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z5673,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3794,Z6907,(R (R Z189 u72 72) u76 76)⟩,⟨Z1146,(R Z4631 u103 103),Z7846,Z1146⟩,⟨Z1951,(R Z5314 u84 84),Z1951,Z1951⟩,⟨(R u56 Z2749 56),(R Z5806 u127 127),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4042 u72 72),(R (R Z7265 u40 40) u108 108),(R u1 Z408 1)⟩,⟨Z1357,(R (R Z4797 u72 72) u84 84),Z1357,Z1357⟩,⟨Z2187,Z5429,Z2187,Z2187⟩,⟨(R u124 Z2984 124),(R Z6201 u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4310 u84 84) u127 127),(R Z7508 u24 24),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z4878 u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z5551 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,(R Z6484 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z6795,(R u1 Z40 1)⟩,⟨Z997,(R (R Z4524 u96 96) u103 103),(R Z7708 u40 40),Z997⟩,⟨(R Z1817 u103 103),(R (R Z5207 u84 84) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R Z5711 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,Z3847,Z7022,Z256⟩,⟨Z1184,Z4676,Z1184,Z1184⟩,⟨Z1976,(R (R Z5341 u84 84) u96 96),Z1976,Z1976⟩,⟨(R Z2786 u120 120),Z5942,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4158 u103 103),Z7314,(R u12 Z475 12)⟩,⟨Z1385,(R (R Z4815 u72 72) u96 96),Z1385,Z1385⟩,⟨Z2232,(R Z5454 u96 96),Z2232,Z2232⟩,⟨(R Z3023 u60 60),(R Z6268 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4362,(R Z7542 u40 40),(R u80 Z708 80)⟩,⟨(R u93 Z1531 93),(R Z5075 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R Z5590 u103 103),Z2382,Z2382⟩,⟨Z3399,(R Z6540 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R Z6825 u24 24),Z88⟩,⟨(R u93 Z1082 93),(R Z4548 u96 96),(R Z7749 u108 108),(R u93 Z1082 93)⟩,⟨Z1847,(R Z5246 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z5733 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z291,Z3878,(R Z7114 u24 24),Z291⟩,⟨(R u93 Z1286 93),(R (R Z4752 u72 72) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5364 u84 84) u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),Z5994,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z513 12),Z4206,(R Z7345 u40 40),(R u12 Z513 12)⟩,⟨Z1411,(R Z4836 u72 72),Z1411,Z1411⟩,⟨(R u12 Z2255 12),(R Z5482 u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6378,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z776,(R Z4419 u127 127),Z7582,Z776⟩,⟨(R u29 Z1569 29),(R Z5116 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5615,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3463,Z6592,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z6853,(R u65 Z126 65)⟩,⟨Z1125,Z4599,(R (R Z7801 u40 40) u108 108),Z1125⟩,⟨(R u45 Z1873 45),Z5275,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z5766 u103 103),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z310,(R Z3998 u72 72),(R Z7203 u24 24),Z310⟩,⟨Z1336,(R Z4772 u72 72),Z1336,Z1336⟩,⟨Z2152,(R (R Z5389 u84 84) u127 127),Z2152,Z2152⟩,⟨(R u113 Z2934 113),Z6060,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4251 u127 127),Z7383,(R Z559 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z4854 u72 72) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),(R Z5521 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),Z6426,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z894,Z4451,(R Z7633 u24 24),Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5141 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5646 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3510,(R Z6644 u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z6757 u108 108),(R u65 Z26 65)⟩,⟨Z962,Z4506,(R Z7673 u24 24),Z962⟩,⟨Z1765,Z5181,Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R Z5681 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3811,(R Z6951 u40 40),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1167,(R (R Z4646 u103 103) u127 127),Z1167,Z1167⟩,⟨Z1960,(R Z5320 u84 84),Z1960,Z1960⟩,⟨Z2768,(R Z5821 u103 103),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z4123,(R Z7269 u40 40),(R u65 Z441 65)⟩,⟨Z1368,(R Z4801 u72 72),Z1368,Z1368⟩,⟨Z2197,Z5434,Z2197,Z2197⟩,⟨(R u124 Z2988 124),(R Z6208 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4318,(R Z7514 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R Z4884 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R Z5560 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,Z6496,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z6801,(R u1 Z44 1)⟩,⟨Z1004,(R Z4528 u96 96),(R Z7714 u108 108),Z1004⟩,⟨Z1822,Z5213,Z1822,Z1822⟩,⟨Z2575,(R (R Z5717 u96 96) u103 103),Z2575,Z2575⟩⟩,⟨⟨Z261,Z3852,(R Z7045 u40 40),Z261⟩,⟨Z1198,(R Z4690 u127 127),Z1198,Z1198⟩,⟨Z1997,(R Z5345 u84 84),Z1997,Z1997⟩,⟨(R u56 Z2791 56),Z5964,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z492,Z4164,Z7323,Z492⟩,⟨Z1394,(R Z4819 u72 72),Z1394,Z1394⟩,⟨(R Z2237 u108 108),(R Z5458 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3034 124),Z6288,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4374,(R Z7550 u108 108),(R u80 Z712 80)⟩,⟨(R u93 Z1535 93),(R Z5086 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R Z5599 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3433,(R Z6544 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z6833,(R u1 Z92 1)⟩,⟨Z1095,(R (R Z4552 u96 96) u127 127),(R (R Z7769 u40 40) u108 108),Z1095⟩,⟨Z1854,Z5256,Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R Z5741 u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3882,(R (R Z7145 u40 40) u108 108),(R Z295 u72 72)⟩,⟨(R u93 Z1299 93),(R Z4756 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),(R (R Z5368 u84 84) u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z6001 u108 108),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4212 u96 96),Z7351,(R u12 Z519 12)⟩,⟨(R u12 Z1416 12),(R Z4840 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2297 45),Z5488,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6392,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4427 u96 96),Z7592,(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5125,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5619,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3488,(R (R Z6604 u40 40) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z6859 u40 40),(R u65 Z130 65)⟩,⟨Z1133,Z4615,(R Z7806 u40 40),Z1133⟩,⟨Z1894,Z5279,Z1894,Z1894⟩,⟨(R u113 Z2714 113),Z5777,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z325,(R (R Z4006 u72 72) u96 96),(R Z7227 u24 24),Z325⟩,⟨Z1343,(R (R Z4776 u72 72) u103 103),Z1343,Z1343⟩,⟨Z2158,(R (R Z5395 u84 84) u103 103),Z2158,Z2158⟩,⟨Z2956,(R Z6076 u108 108),Z2956,Z2956⟩⟩,⟨⟨(R Z563 u76 76),(R Z4264 u84 84),Z7492,(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4860 u72 72) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),(R Z5532 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128),Z6444,(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128),(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128)⟩⟩,⟨⟨Z906,Z4464,(R Z7637 u24 24),Z906⟩,⟨Z1723,(R (R Z5147 u96 96) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R (R Z5655 u96 96) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3531,Z6664,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3563,Z6692,(R u1 Z11 1)⟩,⟨Z929,Z4475,(R (R Z7652 u24 24) u40 40),Z929⟩,⟨Z1750,(R Z5157 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2515 113),(R (R Z5662 u96 96) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z157,Z3764,(R Z6865 u108 108),Z157⟩,⟨Z1138,(R Z4621 u103 103),(R Z7823 u108 108),Z1138⟩,⟨Z1924,(R Z5290 u103 103),Z1924,Z1924⟩,⟨(R u56 Z2736 56),(R Z5790 u103 103),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4022 u72 72),(R Z7240 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R (R Z4786 u72 72) u84 84),Z1349,Z1349⟩,⟨Z2179,(R (R Z5417 u84 84) u127 127),Z2179,Z2179⟩,⟨(R Z2970 u60 60),(R Z6140 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4282 u84 84) u103 103),(R Z7501 u24 24),(R u12 Z574 12)⟩,⟨(R u93 Z1486 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z5537 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3321,(R Z6460 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z6768,(R u65 Z32 65)⟩,⟨(R Z984 u84 84),(R Z4515 u96 96),(R Z7698 u108 108),(R Z984 u84 84)⟩,⟨Z1800,(R Z5195 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2549 113),(R Z5692 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R (R Z6975 u24 24) u108 108),(R u65 Z226 65)⟩,⟨(R Z1173 u24 24),Z4656,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1968,(R (R Z5329 u84 84) u96 96),Z1968,Z1968⟩,⟨Z2779,(R (R Z5831 u103 103) u127 127),Z2779,Z2779⟩⟩,⟨⟨Z459,Z4138,Z7285,Z459⟩,⟨Z1376,(R Z4806 u72 72),Z1376,Z1376⟩,⟨Z2209,(R Z5442 u127 127),Z2209,Z2209⟩,⟨Z3011,Z6240,Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4338 u103 103),(R Z7531 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z4893 u72 72) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),(R Z5571 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3384,Z6512,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,Z6812,(R u65 Z65 65)⟩,⟨(R Z1015 u24 24),(R Z4533 u96 96),(R Z7734 u108 108),(R Z1015 u24 24)⟩,⟨Z1833,(R Z5224 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R (R Z5724 u96 96) u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z268,Z3866,(R Z7083 u24 24),Z268⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R Z4705 u127 127),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R Z2002 u40 40),(R Z5353 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u56 Z2797 56),Z5980,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z505,Z4184,(R Z7332 u24 24),Z505⟩,⟨Z1402,(R Z4826 u72 72),Z1402,Z1402⟩,⟨Z2243,(R Z5472 u127 127),Z2243,Z2243⟩,⟨(R u124 Z3082 124),Z6360,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4392 u103 103),(R (R Z7570 u24 24) u40 40),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),Z5100,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),(R Z5606 u96 96),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3452,(R Z6572 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R Z6841 u108 108),(R u1 Z103 1)⟩,⟨(R Z1116 u24 24),(R Z4587 u127 127),(R Z7776 u108 108),(R Z1116 u24 24)⟩,⟨(R Z1865 u108 108),(R Z5261 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2626,(R Z5753 u103 103),Z2626,Z2626⟩⟩,⟨⟨Z302,(R Z3942 u103 103),(R Z7154 u108 108),Z302⟩,⟨Z1323,(R Z4762 u72 72),Z1323,Z1323⟩,⟨(R u109 Z2128 109),(R Z5375 u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z6008,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,Z4226,(R (R Z7370 u40 40) u108 108),Z550⟩,⟨(R u12 Z1430 12),(R Z4847 u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2302 45),(R Z5502 u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3180 u64 64),(R Z6404 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4435,(R Z7609 u40 40),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5130 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5627 u103 103),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3496,(R Z6614 u40 40),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z6736 u24 24),(R u65 Z19 65)⟩,⟨(R Z933 u84 84),(R Z4483 u103 103),(R (R Z7661 u24 24) u40 40),(R Z933 u84 84)⟩,⟨Z1755,(R Z5164 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z5670,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3773,Z6875,(R u12 Z161 12)⟩,⟨Z1143,(R Z4627 u103 103),Z7834,Z1143⟩,⟨(R Z1947 u40 40),Z5301,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 Z2746 56),Z5800,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4030 u72 72),(R Z7249 u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1354,(R (R Z4790 u72 72) u84 84),Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z5422,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2976 124),Z6192,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4296 u84 84),(R (R Z7505 u24 24) u108 108),(R u12 Z581 12)⟩,⟨(R u93 Z1492 93),(R (R Z4875 u72 72) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R Z5543 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3331,(R Z6472 u24 24),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z6777,(R u1 Z37 1)⟩,⟨Z991,(R (R Z4521 u96 96) u103 103),(R (R Z7705 u40 40) u108 108),Z991⟩,⟨(R Z1813 u103 103),(R Z5199 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),(R Z5708 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3842,(R Z7010 u40 40),Z247⟩,⟨Z1181,(R Z4670 u127 127),Z1181,Z1181⟩,⟨Z1973,(R Z5338 u84 84),Z1973,Z1973⟩,⟨(R Z2783 u120 120),(R Z5852 u127 127),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4147 u96 96),Z7311,(R u12 Z472 12)⟩,⟨Z1382,(R (R Z4812 u72 72) u127 127),Z1382,Z1382⟩,⟨Z2215,Z5448,Z2215,Z2215⟩,⟨Z3017,Z6256,Z3017,Z3017⟩⟩,⟨⟨(R Z693 u16 16),Z4343,(R (R Z7539 u40 40) u108 108),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),Z5064,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),(R Z5586 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3394,Z6528,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R (R Z6821 u24 24) u40 40),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R Z4545 u96 96),(R Z7743 u40 40),(R u93 Z1070 93)⟩,⟨(R Z1841 u40 40),(R Z5236 u96 96),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u49 Z2590 49),(R (R Z5730 u96 96) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,Z3875,(R (R Z7110 u24 24) u40 40),Z282⟩,⟨(R u29 Z1260 29),(R Z4730 u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5361 u84 84),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2807,Z5988,Z2807,Z2807⟩⟩,⟨⟨(R Z509 u76 76),(R Z4190 u84 84),(R Z7341 u24 24),(R Z509 u76 76)⟩,⟨Z1408,(R Z4831 u72 72),Z1408,Z1408⟩,⟨(R u12 Z2249 12),Z5479,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6370 u40 40),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4414,Z7579,(R u80 Z757 80)⟩,⟨(R u29 Z1566 29),(R Z5107 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z5610,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3458,Z6580,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z6849 u108 108),(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),(R Z4592 u103 103),(R (R Z7798 u40 40) u108 108),(R Z1121 u24 24)⟩,⟨(R Z1869 u108 108),Z5268,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2652 u60 60),(R Z5761 u103 103),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z307,(R Z3982 u72 72),Z7177,Z307⟩,⟨Z1330,(R Z4769 u72 72),Z1330,Z1330⟩,⟨Z2144,(R (R Z5382 u84 84) u103 103),Z2144,Z2144⟩,⟨(R u113 Z2927 113),Z6024,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4247,(R Z7374 u40 40),Z556⟩,⟨(R u29 Z1469 29),(R (R (R Z4851 u72 72) u96 96) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z5514,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,Z6416,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4443,(R Z7614 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5138 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),(R Z5637 u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3503,(R Z6632 u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z6752 u24 24),(R u65 Z23 65)⟩,⟨Z958,Z4490,(R (R Z7669 u24 24) u108 108),Z958⟩,⟨Z1761,(R (R Z5171 u103 103) u127 127),Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z5678,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3797,(R Z6909 u40 40),(R (R Z190 u72 72) u84 84)⟩,⟨Z1147,(R Z4632 u103 103),Z1147,Z1147⟩,⟨Z1953,(R Z5315 u84 84),Z1953,Z1953⟩,⟨(R u56 Z2750 56),(R Z5810 u127 127),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z429,(R Z4043 u72 72),(R Z7266 u40 40),Z429⟩,⟨Z1358,(R (R (R Z4798 u72 72) u84 84) u127 127),Z1358,Z1358⟩,⟨(R Z2188 u108 108),(R Z5430 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2985 124),(R Z6203 u40 40),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4311 u84 84) u127 127),(R Z7509 u24 24),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z5553,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,(R Z6485 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R Z6798 u40 40),(R u1 Z41 1)⟩,⟨Z998,(R Z4525 u96 96),(R Z7709 u40 40),Z998⟩,⟨Z1818,Z5208,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z5712 u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z258,Z3848,Z7029,Z258⟩,⟨Z1195,Z4686,Z1195,Z1195⟩,⟨Z1989,(R Z5342 u84 84),Z1989,Z1989⟩,⟨Z2787,Z5946,Z2787,Z2787⟩⟩,⟨⟨Z478,(R Z4159 u103 103),Z7318,Z478⟩,⟨Z1388,(R Z4816 u72 72),Z1388,Z1388⟩,⟨Z2233,(R Z5455 u96 96),Z2233,Z2233⟩,⟨(R u124 Z3028 124),Z6272,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4366 u127 127),(R Z7543 u40 40),(R u80 Z709 80)⟩,⟨(R u93 Z1532 93),(R (R Z5077 u84 84) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z5596,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3403,(R Z6541 u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z6827 u24 24),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R (R Z4549 u96 96) u127 127),Z7754,(R u93 Z1083 93)⟩,⟨Z1848,(R Z5247 u96 96),Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R Z5736 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z3879,(R Z7120 u40 40),Z292⟩,⟨(R u93 Z1287 93),(R Z4753 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R (R (R Z5365 u84 84) u96 96) u103 103),Z2083,Z2083⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z5996,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z515 12),Z4207,(R Z7346 u108 108),(R u12 Z515 12)⟩,⟨Z1412,(R (R Z4837 u72 72) u127 127),Z1412,Z1412⟩,⟨(R u12 Z2257 12),(R Z5483 u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6380,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4422,Z7583,(R u80 Z807 80)⟩,⟨(R u93 Z1590 93),Z5118,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5616 u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3464,Z6596,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R (R Z6856 u40 40) u108 108),(R u65 Z127 65)⟩,⟨Z1127,Z4600,(R Z7803 u40 40),Z1127⟩,⟨(R u45 Z1879 45),(R Z5276 u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),(R (R Z5767 u103 103) u127 127),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z320,(R Z3999 u72 72),(R Z7207 u40 40),Z320⟩,⟨Z1337,(R (R Z4773 u72 72) u96 96),Z1337,Z1337⟩,⟨Z2153,(R (R Z5390 u84 84) u103 103),Z2153,Z2153⟩,⟨(R u113 Z2939 113),(R Z6072 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4258 u84 84),Z7390,(R Z560 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z5524 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),Z6428,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z900,Z4452,(R Z7634 u24 24),Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5142 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5652 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3512,(R Z6648 u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z6759,(R u65 Z27 65)⟩,⟨Z979,Z4507,(R Z7680 u24 24),Z979⟩,⟨Z1770,(R Z5182 u127 127),Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R Z5682 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3823,(R Z6959 u24 24),Z194⟩,⟨(R Z1169 u24 24),(R (R Z4647 u103 103) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1962,(R Z5321 u84 84),Z1962,Z1962⟩,⟨Z2769,(R (R Z5822 u103 103) u127 127),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),(R Z4126 u84 84),(R Z7272 u108 108),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z4802 u72 72) u96 96),Z1369,Z1369⟩,⟨Z2198,(R Z5435 u103 103),Z2198,Z2198⟩,⟨Z2989,Z6212,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4319,(R Z7515 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R Z4887 u72 72),Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R Z5561 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,Z6500,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R Z6806 u24 24),(R u1 Z45 1)⟩,⟨Z1005,(R Z4529 u96 96),(R Z7716 u108 108),Z1005⟩,⟨Z1826,(R Z5214 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2576 49),(R Z5718 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z262,Z3854,(R Z7046 u108 108),Z262⟩,⟨Z1199,(R Z4691 u127 127),Z1199,Z1199⟩,⟨(R Z1998 u40 40),(R Z5347 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 Z2792 56),Z5968,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z495,Z4166,(R Z7324 u40 40),Z495⟩,⟨Z1395,(R Z4820 u72 72),Z1395,Z1395⟩,⟨(R Z2238 u108 108),(R Z5459 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3035 124),Z6350,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z722,(R Z4378 u96 96),Z7552,Z722⟩,⟨(R u93 Z1536 93),(R (R Z5087 u84 84) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2393 45),(R (R Z5600 u96 96) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3434,Z6548,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,Z6834,(R u1 Z99 1)⟩,⟨Z1101,(R Z4559 u103 103),(R Z7770 u40 40),Z1101⟩,⟨Z1856,(R Z5257 u127 127),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R Z5742 u96 96) u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3883,(R Z7146 u40 40),(R Z296 u72 72)⟩,⟨Z1304,(R (R Z4757 u72 72) u96 96),Z1304,Z1304⟩,⟨(R u109 Z2115 109),(R (R Z5371 u84 84) u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z6002 u108 108),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u12 Z520 12),Z4215,(R Z7354 u40 40),(R u12 Z520 12)⟩,⟨(R u12 Z1419 12),(R (R Z4841 u72 72) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2298 45),(R Z5493 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6396,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4428 u96 96),(R Z7598 u108 108),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5126 u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u128 Z2469 128),Z5623,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3489,(R Z6606 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z6860 u40 40),Z141⟩,⟨Z1134,(R Z4617 u127 127),(R Z7809 u40 40),Z1134⟩,⟨(R u109 Z1905 109),Z5283,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z5778 u127 127),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,(R (R Z4007 u72 72) u96 96),(R (R Z7230 u24 24) u40 40),Z340⟩,⟨Z1344,(R Z4778 u72 72),Z1344,Z1344⟩,⟨Z2159,(R (R (R Z5396 u84 84) u103 103) u127 127),Z2159,Z2159⟩,⟨Z2964,Z6080,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z567 12),(R Z4268 u84 84),(R Z7493 u40 40),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R Z4861 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),(R Z5533 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R Z6449 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z907,(R Z4466 u127 127),(R Z7639 u24 24),Z907⟩,⟨Z1733,(R Z5149 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2511 113),(R Z5656 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3534,Z6668,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3564,Z6704,(R u1 Z14 1)⟩,⟨(R Z930 u84 84),Z4478,(R (R Z7653 u24 24) u108 108),(R Z930 u84 84)⟩,⟨Z1751,Z5158,Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R Z5664 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3765,(R Z6866 u108 108),(R u12 Z158 12)⟩,⟨Z1139,(R Z4623 u103 103),(R Z7824 u108 108),Z1139⟩,⟨Z1943,Z5293,Z1943,Z1943⟩,⟨(R u56 Z2737 56),(R Z5791 u103 103),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4023 u72 72),(R Z7241 u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,(R (R Z4787 u72 72) u84 84),Z1350,Z1350⟩,⟨Z2180,Z5418,Z2180,Z2180⟩,⟨(R Z2972 u60 60),(R Z6144 u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4283 u84 84) u103 103),(R Z7502 u24 24),(R u12 Z575 12)⟩,⟨(R u93 Z1488 93),(R Z4869 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z5540 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R (R Z6464 u24 24) u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z6771 u40 40),(R u65 Z34 65)⟩,⟨(R Z985 u84 84),(R Z4517 u96 96),Z7699,(R Z985 u84 84)⟩,⟨Z1801,(R Z5196 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2550 113),(R Z5697 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R Z6984 u40 40),(R u65 Z227 65)⟩,⟨Z1175,Z4666,Z1175,Z1175⟩,⟨Z1969,(R (R Z5332 u84 84) u103 103),Z1969,Z1969⟩,⟨Z2780,(R (R Z5837 u103 103) u127 127),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z462 12),Z4142,Z7307,(R u12 Z462 12)⟩,⟨Z1378,(R Z4807 u72 72),Z1378,Z1378⟩,⟨Z2210,(R Z5443 u96 96),Z2210,Z2210⟩,⟨Z3012,Z6244,Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4339 u103 103),(R Z7532 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R Z4896 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z5572,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,Z6516,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,Z6813,(R u65 Z66 65)⟩,⟨Z1042,(R Z4534 u96 96),Z7735,Z1042⟩,⟨Z1834,Z5225,Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R (R Z5725 u96 96) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,Z3868,(R Z7087 u40 40),Z270⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z4706 u127 127),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2067,(R Z5354 u84 84),Z2067,Z2067⟩,⟨Z2801,(R Z5982 u24 24),Z2801,Z2801⟩⟩,⟨⟨(R Z506 u76 76),(R Z4186 u127 127),(R Z7334 u24 24),(R Z506 u76 76)⟩,⟨Z1404,(R (R Z4827 u72 72) u96 96),Z1404,Z1404⟩,⟨Z2244,(R Z5473 u103 103),Z2244,Z2244⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6364,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z750,Z4394,(R Z7572 u24 24),Z750⟩,⟨(R u29 Z1557 29),(R Z5101 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R (R Z5607 u96 96) u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3454,(R Z6573 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,Z6842,(R u1 Z104 1)⟩,⟨(R Z1117 u24 24),(R Z4588 u127 127),(R Z7778 u108 108),(R Z1117 u24 24)⟩,⟨(R Z1866 u108 108),(R Z5262 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2628,Z5754,Z2628,Z2628⟩⟩,⟨⟨Z304,(R Z3970 u127 127),Z7158,Z304⟩,⟨Z1327,(R Z4766 u72 72),Z1327,Z1327⟩,⟨Z2133,(R Z5376 u84 84),Z2133,Z2133⟩,⟨(R u49 Z2901 49),Z6012,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z551,Z4230,(R Z7371 u40 40),Z551⟩,⟨(R u124 Z1443 124),(R (R Z4848 u72 72) u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),(R Z5508 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3181 u64 64),Z6406,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4437 u103 103),(R Z7610 u40 40),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,Z5131,Z1659,Z1659⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5630 u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3498,(R Z6616 u40 40),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z6740 u40 40),(R u65 Z20 65)⟩,⟨Z934,Z4485,(R (R Z7662 u24 24) u40 40),Z934⟩,⟨Z1756,(R Z5165 u103 103),Z1756,Z1756⟩,⟨Z2522,(R Z5671 u127 127),Z2522,Z2522⟩⟩,⟨⟨Z164,Z3774,Z6876,Z164⟩,⟨Z1144,(R Z4628 u103 103),Z7835,Z1144⟩,⟨(R Z1948 u40 40),(R Z5302 u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2747 56),(R Z5801 u127 127),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4031 u72 72),(R Z7250 u108 108),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1355,(R (R (R Z4791 u72 72) u84 84) u103 103),Z1355,Z1355⟩,⟨(R Z2185 u108 108),(R Z5423 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2978,Z6196,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z585 12),(R Z4306 u84 84),(R Z7506 u24 24),(R u12 Z585 12)⟩,⟨(R u93 Z1493 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z5549,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3333,(R Z6476 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z6793,(R u1 Z38 1)⟩,⟨Z992,(R (R Z4522 u96 96) u103 103),(R Z7706 u40 40),Z992⟩,⟨(R Z1814 u103 103),(R (R Z5200 u84 84) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z5709 u96 96) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z250,Z3843,(R Z7014 u40 40),Z250⟩,⟨Z1182,(R Z4671 u127 127),Z1182,Z1182⟩,⟨Z1974,(R (R Z5339 u84 84) u127 127),Z1974,Z1974⟩,⟨(R Z2784 u120 120),(R Z5856 u127 127),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4148 u96 96),(R Z7312 u40 40),(R u12 Z473 12)⟩,⟨Z1383,(R Z4813 u72 72),Z1383,Z1383⟩,⟨Z2229,Z5449,Z2229,Z2229⟩,⟨Z3018,Z6260,Z3018,Z3018⟩⟩,⟨⟨(R Z694 u16 16),Z4346,(R Z7540 u40 40),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5067,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R Z5587 u96 96),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3395,Z6534,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R (R Z6822 u24 24) u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R Z4546 u96 96),(R Z7744 u40 40),(R u93 Z1076 93)⟩,⟨(R Z1844 u40 40),Z5238,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2591 49),(R (R (R Z5731 u96 96) u103 103) u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,Z3876,(R (R Z7111 u24 24) u108 108),Z283⟩,⟨(R u29 Z1273 29),(R Z4731 u127 127),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5362 u84 84) u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z5990,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z511 u76 76),Z4198,Z7343,(R Z511 u76 76)⟩,⟨Z1409,(R Z4832 u72 72),Z1409,Z1409⟩,⟨(R u12 Z2251 12),(R Z5480 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z6372 u40 40),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4415,(R Z7580 u40 40),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),Z5113,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z5611,Z2435,Z2435⟩,⟨Z3460,Z6584,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z6850,(R u65 Z118 65)⟩,⟨Z1122,Z4594,(R (R Z7799 u40 40) u108 108),Z1122⟩,⟨(R Z1870 u108 108),(R Z5269 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2662 124),(R Z5762 u103 103),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z308,(R (R Z3986 u72 72) u84 84),(R Z7180 u40 40),Z308⟩,⟨Z1333,(R Z4770 u72 72),Z1333,Z1333⟩,⟨Z2150,(R Z5383 u84 84),Z2150,Z2150⟩,⟨(R u113 Z2928 113),Z6036,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4248,(R Z7375 u40 40),Z557⟩,⟨(R u29 Z1470 29),(R (R Z4852 u72 72) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z5515,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R Z6420 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4446,Z7618,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5139 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),Z5638,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3505,(R Z6636 u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z6753,(R u65 Z24 65)⟩,⟨Z959,Z4494,(R (R Z7670 u24 24) u108 108),Z959⟩,⟨Z1762,Z5176,Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R Z5679 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3799,(R Z6924 u40 40),(R (R Z191 u76 76) u84 84)⟩,⟨Z1148,(R Z4642 u103 103),Z1148,Z1148⟩,⟨Z1956,(R Z5317 u84 84),Z1956,Z1956⟩,⟨Z2754,(R Z5816 u127 127),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4046 u72 72) u127 127),(R Z7267 u40 40),(R u65 Z434 65)⟩,⟨Z1359,(R Z4799 u72 72),Z1359,Z1359⟩,⟨Z2189,(R Z5432 u96 96),Z2189,Z2189⟩,⟨(R u124 Z2986 124),(R Z6204 u40 40),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4312 u84 84) u127 127),(R Z7510 u24 24),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z4882 u72 72) u103 103) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R Z5558 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3341,(R Z6487 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R Z6799 u108 108),(R u1 Z42 1)⟩,⟨Z999,(R Z4526 u96 96),(R Z7710 u40 40),Z999⟩,⟨Z1820,Z5210,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R Z5715 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z259,Z3849,Z7037,Z259⟩,⟨Z1196,Z4687,Z1196,Z1196⟩,⟨Z1990,(R Z5343 u84 84),Z1990,Z1990⟩,⟨(R u56 Z2789 56),Z5956,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z484,Z4162,(R Z7320 u24 24),Z484⟩,⟨Z1389,(R Z4817 u72 72),Z1389,Z1389⟩,⟨Z2235,(R (R Z5456 u96 96) u103 103),Z2235,Z2235⟩,⟨(R u124 Z3029 124),Z6276,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4367 u127 127),(R Z7544 u40 40),(R u80 Z710 80)⟩,⟨(R u93 Z1533 93),(R Z5078 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),(R Z5597 u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3405,(R Z6542 u108 108),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,(R Z6831 u40 40),(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),(R (R Z4550 u96 96) u127 127),Z7760,(R u93 Z1088 93)⟩,⟨Z1850,Z5249,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R (R Z5737 u96 96) u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,Z3880,(R Z7121 u108 108),Z293⟩,⟨(R u93 Z1292 93),(R Z4754 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R (R Z5366 u84 84) u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z5998 u40 40),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4210 u96 96),Z7347,(R u12 Z516 12)⟩,⟨Z1413,(R (R Z4838 u72 72) u96 96),Z1413,Z1413⟩,⟨(R u12 Z2260 12),(R Z5486 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3105,Z6384,Z3105,Z3105⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R Z4425 u96 96),Z7584,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1591 93),(R Z5119 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5617 u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3465,(R (R Z6601 u40 40) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z6857 u40 40),(R u65 Z128 65)⟩,⟨Z1128,Z4603,(R Z7804 u40 40),Z1128⟩,⟨(R u45 Z1880 45),(R Z5277 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2708 113),(R Z5773 u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z321,(R Z4002 u72 72),(R Z7208 u108 108),Z321⟩,⟨Z1341,(R Z4774 u72 72),Z1341,Z1341⟩,⟨Z2156,(R (R Z5391 u84 84) u103 103),Z2156,Z2156⟩,⟨Z2942,(R Z6074 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z561 u76 76),(R Z4262 u84 84),(R Z7489 u24 24),(R Z561 u76 76)⟩,⟨(R u29 Z1474 29),(R (R (R Z4858 u72 72) u96 96) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z5526,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z6436,Z3237,Z3237⟩⟩,⟨⟨Z901,Z4462,(R (R Z7635 u24 24) u40 40),Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5143 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5653 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3527,Z6656,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z6760,(R u65 Z28 65)⟩,⟨Z980,(R Z4510 u127 127),(R Z7689 u40 40),Z980⟩,⟨Z1788,(R Z5192 u127 127),Z1788,Z1788⟩,⟨(R u49 Z2530 49),(R Z5685 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,Z6960,(R u1 Z195 1)⟩,⟨(R Z1170 u24 24),(R (R Z4648 u103 103) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1963,(R Z5325 u84 84),Z1963,Z1963⟩,⟨Z2770,(R Z5823 u103 103),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),(R Z4128 u84 84),(R Z7273 u108 108),(R u65 Z447 65)⟩,⟨Z1370,(R Z4803 u72 72),Z1370,Z1370⟩,⟨Z2199,Z5436,Z2199,Z2199⟩,⟨Z2991,Z6216,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4322,Z7516,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z4888 u72 72) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R Z5564 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3359,(R Z6504 u40 40),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,Z6807,(R u65 Z62 65)⟩,⟨Z1009,(R Z4530 u96 96),Z7718,Z1009⟩,⟨Z1827,Z5216,Z1827,Z1827⟩,⟨(R u49 Z2577 49),(R Z5719 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,Z3855,Z7057,Z263⟩,⟨Z1200,(R Z4692 u127 127),Z1200,Z1200⟩,⟨(R Z1999 u40 40),(R Z5350 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u56 Z2794 56),Z5974,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z502,Z4167,Z7326,Z502⟩,⟨Z1396,(R Z4821 u72 72),Z1396,Z1396⟩,⟨(R Z2239 u108 108),(R Z5462 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3041,Z6352,Z3041,Z3041⟩⟩,⟨⟨Z724,Z4386,Z7559,Z724⟩,⟨Z1553,(R Z5091 u96 96),Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R Z5601 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3436,Z6552,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,Z6835,(R u1 Z100 1)⟩,⟨Z1102,(R Z4560 u103 103),(R Z7771 u40 40),Z1102⟩,⟨Z1857,(R Z5258 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R Z5745 u96 96),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3884,(R Z7148 u40 40),(R Z297 u72 72)⟩,⟨Z1307,(R Z4759 u72 72),Z1307,Z1307⟩,⟨(R u109 Z2116 109),(R (R (R Z5372 u84 84) u96 96) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z6003 u108 108),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4222 u103 103),Z7357,(R u12 Z521 12)⟩,⟨(R u12 Z1421 12),(R Z4842 u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2299 45),Z5494,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6401 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4430,Z7599,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5127 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2470 80),(R Z5624 u127 127),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3491,(R Z6608 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3761,(R Z6861 u40 40),(R u12 Z146 12)⟩,⟨Z1135,(R Z4618 u127 127),(R Z7810 u40 40),Z1135⟩,⟨(R u109 Z1906 109),(R Z5284 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2726 113),(R Z5782 u127 127),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z343,(R Z4013 u72 72),(R (R Z7231 u24 24) u108 108),Z343⟩,⟨Z1345,(R Z4779 u72 72),Z1345,Z1345⟩,⟨Z2170,(R Z5401 u84 84),Z2170,Z2170⟩,⟨Z2965,Z6116,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4270 u84 84) u96 96),(R Z7494 u108 108),(R u12 Z568 12)⟩,⟨(R u29 Z1483 29),(R Z4863 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R (R Z5534 u96 96) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,(R Z6451 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z908,(R Z4467 u127 127),(R Z7640 u24 24),Z908⟩,⟨Z1735,Z5152,Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R Z5657 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3536,Z6680,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35354 ok35354)
