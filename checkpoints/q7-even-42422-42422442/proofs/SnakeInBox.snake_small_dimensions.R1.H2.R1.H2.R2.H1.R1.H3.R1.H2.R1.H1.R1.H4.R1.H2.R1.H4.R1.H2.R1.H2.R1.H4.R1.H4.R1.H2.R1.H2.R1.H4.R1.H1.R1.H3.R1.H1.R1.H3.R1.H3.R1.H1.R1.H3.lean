import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 8855401011470265925660) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 747687708499165220) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 7231952430489609371686) (lf 1990851) (lf 1990851))) (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532865973856059404) (lf 117659019165736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262142083443769540) (lf 1130533264412213352) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1925227)) (node (node (lf 11745222791) (lf 1135014319756378152) (lf 11745222791) (lf 11745222791)) (node (lf 99517816152213) (lf 1008906378532094006) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226405969936) (lf 6125057699778824273932) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1657386792662171728)) (node (node (lf 153933104447496) (lf 900806791724777488) (lf 153933104447496) (lf 153933104447496)) (node (lf 101717107974313) (lf 1130484879457419272) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827027) (lf 7674584207470803320854) (lf 1827027) (lf 1827027)) (lf 7986815033))) (node (node (node (lf 1335435) (lf 3391797) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 86867056263198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878649893058) (lf 1130511269750145062) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241445) (lf 972886383511781432) (lf 15638241445) (lf 15638241445))) (node (node (lf 109962438189190) (lf 3211631) (lf 109962438189190) (lf 109962438189190)) (node (lf 61027123585063) (lf 112161729380396) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162573) (lf 972855593964519432) (lf 59928820162573) (lf 59928820162573)) (lf 62129722662989)) (node (node (lf 14161191059) (lf 1008913531129298998) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1135019264605519936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1089988771729391762) (lf 972885281047347212) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16175145169)) (node (node (lf 10537312397) (lf 11677319184) (lf 10537312397) (lf 10537312397)) (node (lf 1548459) (lf 1130534357481406472) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1098997066401480726) (lf 6241820701) (lf 6241820701)) (lf 16980549869))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 6715398561528040243240) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 1130534360702631992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 1044953873959944260) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 109962840309806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 8560036922513145774088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057823917)) (node (node (lf 99516339626117) (lf 13422362691) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 112163608428616) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 972867688995258382) (lf 135804250415303) (lf 135804250415303)) (lf 68727329415253)) (node (node (lf 105014031999119) (lf 1135017065582231568) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389140541) (lf 1130537656284774412) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 972878685588095012) (lf 15101321375) (lf 15101321375)) (lf 3326211))) (node (node (node (lf 1543626759) (lf 3490125) (lf 1543626759) (lf 1543626759)) (node (lf 8560118005452542083208) (lf 7527172394363048755240) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 1130537660177088582) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 1062977069904658536) (lf 7584161865) (lf 7584161865))) (node (node (lf 918828892453707914) (lf 810737553593761820) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308936883) (lf 7527172400960118521908) (lf 16308936883) (lf 16308936883)) (node (lf 1071971074081079438) (lf 972891877848776712) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 13503521126143666995246)) (node (node (lf 118209782145171) (lf 15033983072) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 1008923970718318676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 6789140490831622602772) (lf 123159866687688) (lf 123159866687688)) (lf 7986896951)) (node (node (lf 88253503491431971867082756) (lf 7895990175650529263644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 1130531059751780372) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 9076689887159191650340) (lf 843877) (lf 843877)) (lf 3490065)))) (node (node (node (node (lf 155659) (lf 3309861) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 6420223629252828135454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 1130512369127571492) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 8707691956389057855526) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140924421) (lf 3195235) (lf 1140924421) (lf 1140924421)) (node (lf 12684992677) (lf 7895990184446622285868) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769480) (lf 1130534364192292972) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040960235)) (node (node (lf 44531361898509) (lf 1008900885470511148) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 109963377180726) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206729) (lf 7674584201973245181964) (lf 15101206729) (lf 15101206729)) (lf 16175194349)) (node (node (lf 237595) (lf 92363272028176) (lf 237595) (lf 237595)) (node (lf 12416630952) (lf 747682759421771784) (lf 12416630952) (lf 12416630952)) (node (lf 1728715) (lf 9002749780780306956310) (lf 1728715) (lf 1728715)) (lf 206715971502136))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 7896125284738862252062) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878448541828) (lf 1044926383417786406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 1044953873154637880) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 11745452199) (lf 117659287601196) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114897932) (lf 6789077433839769534472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 59930162339885)) (node (node (lf 1220629) (lf 5637693504) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 688192) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879316) (lf 1044953870201847820) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1990771)) (node (node (lf 14832345229) (lf 12080021520) (lf 14832345229) (lf 14832345229)) (node (lf 2056383) (lf 1130493675819008012) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 6789149506826970382372) (lf 15101305037) (lf 15101305037)) (lf 16980517089))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 7379508369780556333096) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 1130517868833275972) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 972891882009526342) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174653609) (lf 11677630510) (lf 16174653609) (lf 16174653609)) (node (lf 16040730823) (lf 972878683709046792) (lf 16040730823) (lf 16040730823)) (lf 139104127590605)) (node (node (lf 98966046916740) (lf 13691543628) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 9002749776382260445198) (lf 118211661586583) (lf 118211661586583)) (lf 7852433461)) (node (node (lf 15033680028) (lf 688144) (lf 15033680028) (lf 15033680028)) (node (lf 4094009373) (lf 1130517865209397262) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 7305793448880598712356) (lf 1843297) (lf 1843297)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3391829) (lf 4764917767) (lf 4764917767)) (node (lf 7181033515) (lf 9298059825442386935848) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 138003206504528) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 1108019663248212084) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25839664226315) (lf 1080953531236483100) (lf 25839664226315) (lf 25839664226315)) (node (lf 8929043885775664726162) (lf 7896125296833490157620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1062968268442927112) (lf 1712209) (lf 1712209)) (lf 132507192090799)) (node (node (lf 118209782145159) (lf 16912449603) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 16107044948) (lf 3825655861) (lf 3825655861)) (node (lf 15034163400) (lf 8560027921910960783380) (lf 15034163400) (lf 15034163400)) (lf 65428660084791)) (node (node (lf 99517413531813) (lf 100066027552796) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 1130494776001740822) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 8781587017975575740452) (lf 1892581) (lf 1892581)) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 9297933719155262193694) (lf 100616656707719) (lf 100616656707719)) (node (lf 55531042086981) (lf 1044925283906158628) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1044953871946678310) (lf 7315693637) (lf 7315693637))) (node (node (lf 4899282953) (lf 3178857) (lf 4899282953) (lf 4899282953)) (node (lf 15906218125) (lf 98967589650476) (lf 15906218125) (lf 15906218125)) (node (lf 15772262603) (lf 1108015258960576620) (lf 15772262603) (lf 15772262603)) (lf 16040943787)) (node (node (lf 10035389073414974177288) (lf 1008901984982138926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025301) (lf 9298167919530025418806) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 8781388846397831544844) (lf 132505178579145) (lf 132505178579145)) (lf 16175194345)) (node (node (lf 1269907) (lf 11274616848) (lf 1269907) (lf 1269907)) (node (lf 499755) (lf 1130512367248523272) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 972878684648570902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072827))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 10603888670) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 1130537658029604902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 1108004267937939512) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 98967723868206) (lf 11745419407) (lf 11745419407)) (node (lf 121510062301381) (lf 6125057697579801018376) (lf 121510062301381) (lf 121510062301381)) (lf 110016382146554406048989228)) (node (node (lf 46732801122323) (lf 138546787147840) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424633258023) (lf 1135030259721961536) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 1108004264985149452) (lf 65426780905495) (lf 65426780905495)) (lf 16443662515)) (node (node (lf 10551960965571011592206) (lf 5637668880) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1400987) (lf 1130504670935449612) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 972868789983297572) (lf 14832738461) (lf 14832738461)) (lf 16913400032))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 15637749925) (lf 7379517376979811090472) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874309) (lf 1130534361507938372) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1062968272603676742) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 10939269136) (lf 112711552835723) (lf 112711552835723)) (node (lf 16107552940) (lf 138550143057966) (lf 16107552940) (lf 16107552940)) (node (lf 16040681671) (lf 7305793433487435923464) (lf 16040681671) (lf 16040681671)) (lf 9298240007368016167116)) (node (node (lf 5838659603) (lf 1335380) (lf 5838659603) (lf 5838659603)) (node (lf 105015642742935) (lf 1135019264605585484) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 972878684111699982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 138554908754148)) (node (node (lf 1835164) (lf 16107044880) (lf 1835164) (lf 1835164)) (node (lf 12685058205) (lf 1130538755930636302) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 8781532974780047196196) (lf 193520556818512) (lf 193520556818512)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 8265060171711282511912) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013061) (lf 1130537660848177232) (lf 119311039013061) (lf 119311039013061)) (lf 128108474212521)) (node (node (lf 9961376916589078724614) (lf 86865915412510) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864357) (lf 117659824472116) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 9076861008551869251592) (lf 62128917192781) (lf 62128917192781)) (lf 16040943791)) (node (node (lf 963870385950048390) (lf 85766202163216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543157) (lf 131955757547606) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 8707800032884510294036) (lf 761883) (lf 761883)) (lf 135805928259798)) (node (node (lf 125906229502117) (lf 10469507100) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 1130511268676403222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1062968270321975332) (lf 1876131) (lf 1876131)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 810734798640676894) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 1130534359360454692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 972885284000137272) (lf 6778560549) (lf 6778560549))) (node (node (lf 92368171745412) (lf 3359083) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433647) (lf 7527172396562072010796) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1130538762775740532) (lf 1679437) (lf 1679437)) (lf 62129722712141)) (node (node (lf 1204243) (lf 98966985932852) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 918844280247222336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 7231952416195958210572) (lf 5839167571) (lf 5839167571)) (lf 16175177961)) (node (node (lf 10478164980977407000588) (lf 11543085072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 417835) (lf 138003205914632) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 8707800033984021921814) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675347548))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 131951999451166) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 1130517868027969592) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 8560181070686570725444) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740152582155) (lf 3539321) (lf 24740152582155) (lf 24740152582155)) (node (lf 16040452239) (lf 1008901980485582894) (lf 16040452239) (lf 16040452239)) (node (lf 130305886822541) (lf 8560027915313891016712) (lf 130305886822541) (lf 130305886822541)) (lf 139104127639725)) (node (node (lf 29139004465157) (lf 1597504) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 918844280784126024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 6789140487533087719438) (lf 119311441748119) (lf 119311441748119)) (lf 2007157)) (node (node (lf 12819095703) (lf 918844280247222288) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 118757658820620) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 9076545771971115532324) (lf 6510338079) (lf 6510338079)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 12416524425) (lf 92364614402088) (lf 12416524425) (lf 12416524425)) (node (lf 12101532530700077023300) (lf 138003206422598) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 1071975472529522768) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 1335312) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 98961684168756) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 8707745983091911983112) (lf 14966907023) (lf 14966907023)) (lf 9298240007367613317292)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9298167931624653324364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 9076861011850404134926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1135041812513980596)) (node (node (lf 1368227) (lf 7895963154052764991516) (lf 1368227) (lf 1368227)) (node (lf 16980091037) (lf 1130511268542185492) (lf 16980091037) (lf 16980091037)) (node (lf 15101272273) (lf 8560181053094384680996) (lf 15101272273) (lf 15101272273)) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 1008898681950863400) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 138004548747372) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048)) (node (node (lf 10671480971) (lf 918841537642201128) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593222676) (lf 138550545711156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843385361) (lf 7231790286609372577804) (lf 62127843385361) (lf 62127843385361)) (lf 62129856946281)) (node (node (lf 3825393685) (lf 10469212176) (lf 3825393685) (lf 3825393685)) (node (lf 4362543145) (lf 137997836312584) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 6125057705276382412822) (lf 1827037) (lf 1827037)) (lf 135805122822326)) (node (node (lf 8412490009117514285188) (lf 7896125283639350624284) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028280) (lf 1130533258909286422) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 8707908128071660404772) (lf 1892515) (lf 1892515)) (lf 3522845))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 30239724199943) (lf 117658213859356) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 1130494776941264932) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 7674674288259443916838) (lf 1990819) (lf 1990819))) (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (node (lf 7969930299079227113608) (lf 1130534363923857512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976939)) (node (node (lf 11745353871) (lf 819749701120606252) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573477) (lf 12214337590) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 6789140486433576091660) (lf 14027432137) (lf 14027432137)) (lf 1657386792662138960)) (node (node (lf 153935386165268) (lf 1134993975837704208) (lf 153935386165268) (lf 153935386165268)) (node (lf 101717040857256) (lf 1130485978969063432) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827019) (lf 972867689532129302) (lf 1827019) (lf 1827019)) (lf 7852597305))) (node (node (node (lf 1597579) (lf 3424565) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 10603724830) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 1130512369261789222) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443613413) (lf 972891881070002232) (lf 16443613413) (lf 16443613413))) (node (node (lf 109962438189188) (lf 3244399) (lf 109962438189188) (lf 109962438189188)) (node (lf 61026049777679) (lf 963864884029325356) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 7674512142180183867400) (lf 59928551661581) (lf 59928551661581)) (lf 68727060930637)) (node (node (lf 14161207443) (lf 12215148598) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 13690830912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 972886380558991372) (lf 64327135043605) (lf 64327135043605)) (lf 1974505)) (node (node (lf 12684861589) (lf 900818886352863248) (lf 12684861589) (lf 12684861589)) (node (lf 2056381) (lf 1130537656016338952) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 1108004265656238102) (lf 8389369933) (lf 8389369933)) (lf 16980549853))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 12416524455) (lf 7379481348182792060968) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 1130537659237564472) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1062968272469459012) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745468585) (lf 7896125293534955274286) (lf 11745468585) (lf 11745468585)) (node (lf 8707854107422429315212) (lf 7231952413996934955016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091597)) (node (node (lf 810733704834072708) (lf 13423370312) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 1008916274136907848) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 8560027918612425900046) (lf 119311441649815) (lf 119311441649815)) (lf 8389566549)) (node (node (lf 8191210140077751713934) (lf 13422362640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 1130494775464869902) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 8560118002699601379364) (lf 1827031) (lf 1827031)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3178833) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 900812290088566824) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1130538759688732742) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161833) (lf 1099005866923688040) (lf 7584161833) (lf 7584161833))) (node (node (lf 7527046286980775231620) (lf 89620667170844) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 8265042163909842763828) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 8560226073697495678984) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 13503521126143666995246)) (node (node (lf 100615985488007) (lf 16107044931) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 1080981565829988436) (lf 1515577) (lf 1515577)) (node (lf 15034163414) (lf 7305649324896429572116) (lf 15034163414) (lf 15034163414)) (lf 7986798679)) (node (node (lf 88255274378863047984037892) (lf 95667980976156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 1130533258775068692) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 972891879727824932) (lf 876645) (lf 876645)) (lf 3522833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 756691603112132638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 936838892849070116) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 9076626837863919976486) (lf 7852597349) (lf 7852597349))) (node (node (lf 2751602697) (lf 3228003) (lf 2751602697) (lf 2751602697)) (node (lf 11611185293) (lf 95669054717996) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443753096) (lf 1130537662727225452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091)) (node (node (lf 44531361898505) (lf 11544059948) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859493557) (lf 8265060179407863906358) (lf 134702859493557) (lf 134702859493557)) (node (lf 16174948553) (lf 972867688861040652) (lf 16174948553) (lf 16174948553)) (lf 16175194349)) (node (node (lf 253979) (lf 900812289282998288) (lf 253979) (lf 253979)) (node (lf 12416614568) (lf 1130494775062216712) (lf 12416614568) (lf 12416614568)) (node (lf 2056403) (lf 9076536757075279380502) (lf 2056403) (lf 2056403)) (lf 2056315))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 9298077834343338311710) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 1130531060959739942) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1062968271664152632) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3441009) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 123156845821996) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 7305586267904576503816) (lf 114912724082885) (lf 114912724082885)) (lf 68726792233005)) (node (node (lf 1946329107) (lf 123156241842240) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508519) (lf 1008923970718318656) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308434414017740820) (lf 1062968268711362572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7986913395)) (node (node (lf 8117414155484147122316) (lf 900819985864507408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 1130494775330652172) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 7231871364596804927524) (lf 16980386013) (lf 16980386013)) (lf 16913400032))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160359) (lf 7527082322370501181480) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 138003206406212) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 8560226107782356140102) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11678351528) (lf 8855401021365870575662) (lf 11678351528) (lf 11678351528)) (node (lf 14027382927) (lf 8560117987306438590472) (lf 14027382927) (lf 14027382927)) (lf 139104127590573)) (node (node (lf 98966516703364) (lf 13690830915) (lf 98966516703364) (lf 98966516703364)) (node (lf 135802102669463) (lf 131954818023496) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 9076536752677232869390) (lf 135804116164759) (lf 135804116164759)) (lf 68727329169461)) (node (node (lf 15033680028) (lf 14362001424) (lf 15033680028) (lf 15033680028)) (node (lf 8389107757) (lf 1130531059349127182) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 7674728330355460833316) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3424597) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 109962437656616) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 1130531063778312272) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 9076861061328427384936) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603766799) (lf 10940022812) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 1071975467697684488) (lf 53331750395977) (lf 53331750395977)) (lf 16175194343)) (node (node (lf 819742003734659206) (lf 16913031292) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543159) (lf 16912449620) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 7674674278363839266836) (lf 778333) (lf 778333)) (lf 13798700558169410289718)) (node (node (lf 99517145063557) (lf 918820090991345692) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 828744798566572054) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 9002947946860493013028) (lf 1925349) (lf 1925349)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 94568603549726) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412128261) (lf 1130531060825522212) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 9076861025044543668262) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 819749694476828716) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1130538762238869612) (lf 13758980235) (lf 13758980235)) (lf 15772246187)) (node (node (lf 1225023080250851340) (lf 1135002774548742190) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103915996881045) (lf 123157516910646) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353741) (lf 9076536751577721241612) (lf 132506252353741) (lf 132506252353741)) (lf 16175194321)) (node (node (lf 1269899) (lf 783720896249823248) (lf 1269899) (lf 1269899)) (node (lf 499739) (lf 936833943771676680) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 9076626829067826954262) (lf 1810525) (lf 1810525)) (lf 2056435))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 8855401012569777553438) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430052551) (lf 1130538757541249062) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 9076861034940148318264) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624500363) (lf 3277175) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 8264961095818015064110) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 6789140484234552836104) (lf 130306155323589) (lf 130306155323589)) (lf 132507057873101)) (node (node (lf 3557007381) (lf 524323) (lf 3557007381) (lf 3557007381)) (node (lf 65425170161703) (lf 15033172032) (lf 65425170161703) (lf 65425170161703)) (node (lf 12617996332616565440534) (lf 9076861010750892507148) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16577880275)) (node (node (lf 10551960982613777399830) (lf 123151745286160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056363) (lf 1130511268005314572) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 8560036937906308562980) (lf 16980353181) (lf 16980353181)) (lf 1966304))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 7527091329569755938856) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 1130537660042870852) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 9076861042636729712710) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 4496818192) (lf 95118293049477) (lf 95118293049477)) (node (lf 16107552936) (lf 819754092523339828) (lf 16107552936) (lf 16107552936)) (node (lf 13624729743) (lf 7674728314962298044424) (lf 13624729743) (lf 13624729743)) (lf 9298240007368016167084)) (node (node (lf 3691241495) (lf 688195) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 13690896460) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 972886380693209102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1135041812513980596)) (node (node (lf 303139) (lf 16912449552) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 1130493676355878932) (lf 16980091061) (lf 16980091061)) (node (lf 193520556802128) (lf 9076680879959936892964) (lf 193520556802128) (lf 193520556802128)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 8855355982071061905448) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 1130538760359821392) (lf 128107132035269) (lf 128107132035269)) (lf 132506789159081)) (node (node (lf 9961448974183116652550) (lf 10940039198) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864341) (lf 9298167918430513791028) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 6051171644292049518604) (lf 53331750395921) (lf 53331750395921)) (lf 16040911023)) (node (node (lf 963870386419851398) (lf 900805692213133328) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543157) (lf 138552827412566) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 1044953870738718740) (lf 778323) (lf 778323)) (lf 135805928259766)) (node (node (lf 125906229436549) (lf 7527172387765978988572) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 1130512368188047382) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1071975469576732708) (lf 1925351) (lf 1925351)) (lf 3440925)))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 1335431) (lf 1335431)) (node (lf 127005875298439) (lf 9297969747952281223198) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 1130537657895387172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 8560172056890246201400) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960357789828) (lf 3195245) (lf 109960357789828) (lf 109960357789828)) (node (lf 25841409253391) (lf 109962706092076) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 6789032397843495747592) (lf 59928551710789) (lf 59928551710789)) (lf 68726792478797)) (node (node (lf 1543675923) (lf 1008905283517022260) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1008916274136809536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 7674674273965792755724) (lf 16309215443) (lf 16309215443)) (lf 16175177961)) (node (node (lf 10478164998020038606868) (lf 918829986595848208) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 1044920334828765192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 1044953870872936470) (lf 6510321693) (lf 6510321693)) (lf 14020088513050675216444))) (node (node (node (lf 2483200005) (lf 3473729) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 138549069316126) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 138003206307896) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 972891881875308612) (lf 7449927751) (lf 7449927751))) (node (node (lf 42332338626571) (lf 3187075) (lf 42332338626571) (lf 42332338626571)) (node (lf 96218744414351) (lf 11677466670) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 6789149491433807593480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307900154029)) (node (node (lf 46732801187861) (lf 918844280247222307) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 8265060189303468556360) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 7231862345302922264590) (lf 122610110881991) (lf 122610110881991)) (lf 8389566579)) (node (node (lf 14966579351) (lf 109956800512016) (lf 14966579351) (lf 14966579351)) (node (lf 4362575925) (lf 138003205947404) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 7231952429390097743908) (lf 6376054815) (lf 6376054815)) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3457353) (lf 1543577607) (lf 1543577607)) (node (lf 15637881001) (lf 1008898681950699560) (lf 15637881001) (lf 15637881001)) (node (lf 12101532530700077006856) (lf 1130531063107223622) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 1098997070293794896) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 548880) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7717953587) (lf 1008905279020466228) (lf 7717953587) (lf 7717953587)) (node (lf 16040648847) (lf 7674737322161552801800) (lf 16040648847) (lf 16040648847)) (lf 1957999)) (node (node (lf 84023517546408279781031942) (lf 1135030262339436640) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 123158993305676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 7674521155976508391444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 138554908639412)) (node (node (lf 1400995) (lf 92369446043676) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 1130512368053829652) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 8707755005684329529380) (lf 15101272273) (lf 15101272273)) (lf 3244303))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 1080956277062533160) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 138004682965102) (lf 128107668971721) (lf 128107668971721)) (lf 1049465172316979368)) (node (node (lf 11745222795) (lf 107213658685480) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740197) (lf 900819985864589366) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192721) (lf 972858892767887372) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946257)) (node (node (lf 3825393673) (lf 756691601501437968) (lf 3825393673) (lf 3825393673)) (node (lf 4362543145) (lf 138004682096667) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 6789140491931134230550) (lf 1810643) (lf 1810643)) (lf 1112522164304265398)) (node (node (lf 8412526037914533249156) (lf 112160655638556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223011896) (lf 1130534358420930582) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990891) (lf 8781695104366632828964) (lf 1990891) (lf 1990891)) (lf 3359007))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 131951865233436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 1130504672546062372) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 972878685722312742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140924423) (lf 3539297) (lf 1140924423) (lf 1140924423)) (node (lf 11611234445) (lf 9298239969427482083368) (lf 11611234445) (lf 11611234445)) (node (lf 8560226109437932765320) (lf 1130537662458789992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960491)) (node (node (lf 783713206178758790) (lf 94568939257900) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 7527172402059630149686) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206733) (lf 7231862344203410636812) (lf 15101206733) (lf 15101206733)) (lf 1657386792527921232)) (node (node (lf 153935386165256) (lf 10603446288) (lf 153935386165256) (lf 153935386165256)) (node (lf 12416630964) (lf 738675560167014408) (lf 12416630964) (lf 12416630964)) (node (lf 2056415) (lf 8560027923010472411158) (lf 2056415) (lf 2056415)) (lf 206716105818168))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 7896107270340352737310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1130517866820010022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 8560226100085774745656) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 11142112669538808283150) (lf 11543412780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827885064449117683724) (lf 972858892499451912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 68727060930605)) (node (node (lf 14161436819) (lf 112161125400640) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 123151745450048) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 972891878117212172) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16175145169)) (node (node (lf 14832345237) (lf 98961684070416) (lf 14832345237) (lf 14832345237)) (node (lf 1564851) (lf 1130538755527983112) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 8707908120375079010326) (lf 6241755165) (lf 6241755165)) (lf 16980484285))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 6715425583125804515368) (lf 11342766217) (lf 11342766217)) (node (lf 44535120453701) (lf 1130538758749208632) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1098997069488488516) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174669997) (lf 112161863598126) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898083468) (lf 7305739390291907379208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104396091565)) (node (node (lf 85771907383428) (lf 112155823800355) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505339063) (lf 13422461000) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 8707601871202370748430) (lf 135804250415255) (lf 135804250415255)) (lf 8389566517)) (node (node (lf 15100797085) (lf 13690830864) (lf 15100797085) (lf 15100797085)) (node (lf 4094074909) (lf 1130504671069667342) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 8707691955289546227748) (lf 14967038111) (lf 14967038111)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 3244369) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 8265042157312772997160) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013063) (lf 118761215713360) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047028777) (lf 1108013066178445416) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828892453707908) (lf 85766403784732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308953267) (lf 109963242962996) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065127054) (lf 8707800026287440527368) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1648378493627318318)) (node (node (lf 118208171532423) (lf 16107724912) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 14362001492) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564376776) (lf 7674584206371291693076) (lf 14564376776) (lf 14564376776)) (lf 7986798647)) (node (node (lf 88255274414891845003001860) (lf 810733699129049116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 1130534358286712852) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 8560226089090658467876) (lf 827459) (lf 827459)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 9297915704756752678942) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 1130517866685792292) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 7674737338654227218470) (lf 7047258181) (lf 7047258181))) (node (node (lf 4899086345) (lf 3309923) (lf 4899086345) (lf 4899086345)) (node (lf 15906218149) (lf 810742495222071340) (lf 15906218149) (lf 15906218149)) (node (lf 7181279307) (lf 1108015258624950299) (lf 7181279307) (lf 7181279307)) (lf 15906726059)) (node (node (lf 44531361882121) (lf 95668450885678) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 12214501430) (lf 101716973625493) (lf 101716973625493)) (node (lf 16175079633) (lf 8560027917512914272268) (lf 16175079633) (lf 16175079633)) (lf 16175194345)) (node (node (lf 1286299) (lf 918826688060915728) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 1130504670667014152) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 7305658333195195957270) (lf 2056395) (lf 2056395)) (lf 1024123))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 112160789856286) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858498) (lf 1130533259983028262) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 1071975470918910008) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 131952938975276) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 7674521149379438624776) (lf 130305886871749) (lf 130305886871749)) (lf 110016824881924623630630988)) (node (node (lf 5704425491) (lf 131952334995520) (lf 5704425491) (lf 5704425491)) (node (lf 65424767508503) (lf 14362001472) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509764628) (lf 1071975467966119948) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16577896691)) (node (node (lf 1302559) (lf 12214255632) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 828739301008433164) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 7305658340891777351716) (lf 15101304989) (lf 15101304989)) (lf 2064624))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 12416524453) (lf 8264952085320225423400) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453641) (lf 1130531062973005892) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 8707800060372300988486) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3383707) (lf 95118293049483) (lf 95118293049483)) (node (lf 131953073684648) (lf 117659421818926) (lf 131953073684648) (lf 131953073684648)) (node (lf 16040845521) (lf 8707691939896383438856) (lf 16040845521) (lf 16040845521)) (lf 130307497500845)) (node (node (lf 1237015) (lf 13691805772) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 138551887888456) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 972868788506902542) (lf 122609976533143) (lf 122609976533143)) (lf 139104664576181)) (node (node (lf 15033680028) (lf 1135030259721961488) (lf 15033680028) (lf 15033680028)) (node (lf 8389107741) (lf 1130533258372415502) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 972885282657959972) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 918826688598081576) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 1130533262801600592) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 9076870070726705397868) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750411) (lf 10469531676) (lf 25840603750411) (lf 25840603750411)) (node (lf 29140480991253) (lf 12080283700) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 1108004264716713992) (lf 62127843418185) (lf 62127843418185)) (lf 132507192058031)) (node (node (lf 963857191810515078) (lf 756690501989793808) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655849) (lf 9298167937122211463254) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 972878684514353172) (lf 761939) (lf 761939)) (lf 135805995245751)) (node (node (lf 125906229469349) (lf 85767544635420) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 828744803063103510) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 9076734923155465437220) (lf 1990885) (lf 1990885)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 127004935774343) (lf 7895990176750040891422) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926090784102505085681668) (lf 1130533259848810532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 7305793459875714990136) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111943) (lf 3309929) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739076749) (lf 918828887084367916) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 1130537662861443182) (lf 1925323) (lf 1925323)) (lf 9224444023324234301610)) (node (node (lf 1225023080250851336) (lf 11678277678) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702859460773) (lf 131953610063926) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080987069898653896) (lf 6789149493632830849036) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1974511)) (node (node (lf 1286173) (lf 94562295316496) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 1130517864806744072) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 972885281718435862) (lf 6510321749) (lf 6510321749)) (lf 2056427))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 117658348077086) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 1130511270958104632) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 7674737355146901635140) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819226767) (lf 100067235512366) (lf 12819226767) (lf 12819226767)) (node (lf 114912724033677) (lf 7674584199774221926408) (lf 114912724033677) (lf 114912724033677)) (lf 132507057873069)) (node (node (lf 5704491029) (lf 1335360) (lf 5704491029) (lf 5704491029)) (node (lf 65424633159703) (lf 16107044928) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 6051207674188580175886) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16309182643)) (node (node (lf 10551960982613777399822) (lf 138546787123216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056347) (lf 1130512367516958732) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 8781397866791225835556) (lf 1826911) (lf 1826911)) (lf 16913400032))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 8264961092519480180776) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 1130538759554515012) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1044953874765250640) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 123156241842192) (lf 112710479093893) (lf 112710479093893)) (node (lf 16107536552) (lf 8264961099116549947444) (lf 16107536552) (lf 16107536552)) (node (lf 16040681615) (lf 972885280778911752) (lf 16040681615) (lf 16040681615)) (lf 9298240007368015970476)) (node (node (lf 5838725143) (lf 14362001443) (lf 5838725143) (lf 5838725143)) (node (lf 135801968320663) (lf 8855401037858544992332) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 972891878251429902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 138554908754100)) (node (node (lf 319523) (lf 7895918118056491204636) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 1130494775867523092) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 7674737337554715590692) (lf 1843423) (lf 1843423)) (lf 3195149))) (node (node (node (lf 10134610055) (lf 3359067) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 9298077839840896450600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 127557845606504) (lf 128107668906181) (lf 128107668906181)) (lf 1080992019110461640)) (node (node (lf 9961448981879765196806) (lf 10603749406) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64324987297813) (lf 123157382692916) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 6789041407241773760524) (lf 62127843418129) (lf 62127843418129)) (lf 1080995317913796782)) (node (node (lf 7896026205551422750854) (lf 85767544340496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 131956428636256) (lf 3825639465) (lf 3825639465)) (node (lf 778315) (lf 8707908119275567382548) (lf 778315) (lf 778315)) (lf 135805928128694)) (node (node (lf 6641602578041397330052) (lf 109961632350236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 138003206029334) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 1098997067341004836) (lf 1990887) (lf 1990887)) (lf 3473693)))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 98966650126366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840344261) (lf 1130538757407031332) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 8707746009480191049784) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 3244397) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049810471) (lf 918828887621337132) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 972854494452875272) (lf 59928820162629) (lf 59928820162629)) (lf 68726792478765)) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 13422362688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 972878683977482252) (lf 14430134419) (lf 14430134419)) (lf 1974509)) (node (node (lf 10478164998020038606860) (lf 95663149137936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564861) (lf 1130531058946473992) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1062968269382451222) (lf 6241820749) (lf 6241820749)) (lf 14020088513050138345532))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 10920724715757726105608) (lf 6641602578033813061672) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14430036103) (lf 1130531062167699512) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 8560226106682844512324) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932939) (lf 3219847) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384938639) (lf 7527172397661583638574) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 7305658325498614562824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104396091621)) (node (node (lf 83418980840616371454885892) (lf 13422362659) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 8855355999663247949896) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653084887) (lf 7305649321597894688782) (lf 135804653084887) (lf 135804653084887)) (lf 7852679253)) (node (node (lf 12819095695) (lf 963880277192015888) (lf 12819095695) (lf 12819095695)) (node (lf 4362575917) (lf 1130531059214909452) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 7305739405685070168100) (lf 15101321431) (lf 15101321431)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 3539273) (lf 2617319431) (lf 2617319431)) (node (lf 15637749897) (lf 1134999473396121640) (lf 15637749897) (lf 15637749897)) (node (lf 114912455614661) (lf 1130533262130511942) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161895) (lf 1108004269548552272) (lf 7584161895) (lf 7584161895))) (node (node (lf 918820095354028164) (lf 1597456) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282405043) (lf 1135006070465888308) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159878) (lf 972886380290555912) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 62129856929839)) (node (node (lf 100615985488019) (lf 15033720928) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 131955086458956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 972859992816402452) (lf 123709622509769) (lf 123709622509769)) (lf 2023543)) (node (node (lf 1466531) (lf 774704902110019612) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 1130517865612050452) (lf 4362592311) (lf 4362592311)) (node (lf 1843417) (lf 8781541981979301953572) (lf 1843417) (lf 1843417)) (lf 3408145))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 1134999473396285480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013001) (lf 138005085618292) (lf 119311039013001) (lf 119311039013001)) (lf 1080992019110232232)) (node (node (lf 96217938911367) (lf 1080956277062172707) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 918834384642506806) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078755400) (lf 6789077436038792790028) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 62129856913489)) (node (node (lf 3825377289) (lf 819741997224149008) (lf 3825377289) (lf 3825377289)) (node (lf 532537) (lf 1130480481410842632) (lf 532537) (lf 532537)) (node (lf 1810635) (lf 7231862349700968775702) (lf 1810635) (lf 1810635)) (lf 7986913385)) (node (node (lf 8412526040113556504708) (lf 963856087936303132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 1130537656955863062) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9076843009546522525732) (lf 1925315) (lf 1925315)) (lf 3408159))))) (node (node (node (node (node (lf 286727) (lf 3260709) (lf 286727) (lf 286727)) (node (lf 88859811120685952419553314) (lf 138548935098396) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 891802896575283236) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 8560118003799113007142) (lf 1876069) (lf 1876069))) (node (node (lf 2751537159) (lf 3162467) (lf 2751537159) (lf 2751537159)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 1130538761970434152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 109412288176133265261412394)) (node (node (lf 9346855575561) (lf 94562496806956) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447589) (lf 8265042165009354391606) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948557) (lf 7305649320498383061004) (lf 16174948557) (lf 16174948557)) (lf 132507192107241)) (node (node (lf 153935386148872) (lf 810740295393411088) (lf 153935386148872) (lf 153935386148872)) (node (lf 101717040857256) (lf 1130493675550572552) (lf 101717040857256) (lf 101717040857256)) (node (lf 1826971) (lf 8781388851895389683734) (lf 1826971) (lf 1826971)) (lf 206716105719864))) (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 109961766567966) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 138003206160422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 8707800052675719594040) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3309935) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 8855401020266358947884) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 6124994647185017716744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722466349)) (node (node (lf 7748434236364146507923) (lf 112155286855744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 138546787287104) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 8707800028486463782924) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1974481)) (node (node (lf 12684861581) (lf 1135006070465789968) (lf 12684861581) (lf 12684861581)) (node (lf 1564843) (lf 1130484879725854732) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 9076861016248450646038) (lf 8389369885) (lf 8389369885)) (lf 9335178535360133824700))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 15637749927) (lf 810740296198815784) (lf 15637749927) (lf 15637749927)) (node (lf 57729259987013) (lf 1130512371275055172) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 9076861041537218084932) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174669993) (lf 963865983540953134) (lf 16174669993) (lf 16174669993)) (node (lf 14027415695) (lf 7674674271766769500168) (lf 14027415695) (lf 14027415695)) (lf 132507057627309)) (node (node (lf 98966516703378) (lf 1080976073842098252) (lf 98966516703378) (lf 98966516703378)) (node (lf 101717107859607) (lf 117661166649416) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 8781388847497343172622) (lf 135804116164807) (lf 135804116164807)) (lf 7852564533)) (node (node (lf 1294492) (lf 138546787287056) (lf 1294492) (lf 1294492)) (node (lf 8389107765) (lf 1130511268139532302) (lf 8389107765) (lf 8389107765)) (node (lf 1826975) (lf 9076626836764408348708) (lf 1826975) (lf 1826975)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 3375445) (lf 2617434119) (lf 2617434119)) (node (lf 7181017131) (lf 8855337967672552390696) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 118761215451216) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 1108015265201700972) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 89620667334684) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 918833285667848244) (lf 16308920467) (lf 16308920467)) (node (lf 1071978770662473870) (lf 1044953869933412360) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16175194347)) (node (node (lf 118209782210711) (lf 16912769148) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 15033172052) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687688) (lf 972867689397911572) (lf 123159866687688) (lf 123159866687688)) (lf 7986667575)) (node (node (lf 88255274414894044026257412) (lf 98966515908636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 1130537656821645332) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 8707800041680603316260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 92369580261406) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 138003206144036) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 972891879862042662) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684992653) (lf 9297969755648862617644) (lf 12684992653) (lf 12684992653)) (node (lf 1679563) (lf 1108015261108060268) (lf 1679563) (lf 1679563)) (lf 16040943819)) (node (node (lf 1224988445433233416) (lf 918829992434565166) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025317) (lf 117659958689846) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 8707601870102859120652) (lf 123709085556937) (lf 123709085556937)) (lf 132507192074449)) (node (node (lf 1302683) (lf 92364614205456) (lf 1302683) (lf 1302683)) (node (lf 499763) (lf 1130511267736879112) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 7674674279463350894614) (lf 1663131) (lf 1663131)) (lf 1007723))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 963857187447930910) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 1130534359494672422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 1098997068683182136) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 12819226791) (lf 138550008840236) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 972859992011096072) (lf 112713566560397) (lf 112713566560397)) (lf 110016824881924623630630956)) (node (node (lf 29139004465171) (lf 138549404860480) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 1080987063388209216) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1098997065730392076) (lf 1761367) (lf 1761367)) (lf 16443662547)) (node (node (lf 10551816850382935736334) (lf 109955995140112) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056371) (lf 828739305504964620) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 7674593222366639472676) (lf 16980353229) (lf 16980353229)) (lf 2064608))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 11342749833) (lf 819747495453573160) (lf 11342749833) (lf 11342749833)) (node (lf 57729259986953) (lf 1130533261996294212) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1044953874094161990) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 107213658325027) (lf 112710479093899) (lf 112710479093899)) (node (lf 131953073684648) (lf 123156980039726) (lf 131953073684648) (lf 131953073684648)) (node (lf 16040730767) (lf 9076626821371245559816) (lf 16040730767) (lf 16040730767)) (lf 139104127393965)) (node (node (lf 2080563219) (lf 123156241842260) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418983) (lf 963882476215369804) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 7674674275065304383502) (lf 135804116066455) (lf 135804116066455)) (lf 139104664461493)) (node (node (lf 1835166) (lf 15033171984) (lf 1835166) (lf 1835166)) (node (lf 12685058221) (lf 1130537656418992142) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818524) (lf 8560172045895129923620) (lf 193520556818524) (lf 193520556818524)) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 7896125290236420390952) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 1130534362313244752) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 9076897092324469669996) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 25840603750407) (lf 13087506460) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638464533) (lf 8265105214304626065460) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 8707908112678497615880) (lf 44535388905489) (lf 44535388905489)) (lf 16175194287)) (node (node (lf 963870386419851410) (lf 783712100156669968) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 466999) (lf 123159664394326) (lf 466999) (lf 466999)) (node (lf 761931) (lf 972891878654083092) (lf 761931) (lf 761931)) (lf 135805189939383)) (node (node (lf 99517413499013) (lf 1134992876326354972) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015575691422) (lf 1130504671606538262) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876163) (lf 1044953871812460580) (lf 1876163) (lf 1876163)) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 95668115193886) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 1071946881670430756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 7674728341350577111096) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111941) (lf 3342697) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 11543248940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1130538762373087342) (lf 1663115) (lf 1663115)) (lf 1941613)) (node (node (lf 1225023080250834952) (lf 98966985769012) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322458773) (lf 138550679928886) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 972868788372684812) (lf 1728595) (lf 1728595)) (lf 16175194321)) (node (node (lf 10478020865789331144716) (lf 900814488306286608) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516139) (lf 118757658787848) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 972891878788300822) (lf 6510321741) (lf 6510321741)) (lf 2072701))) (node (node (node (lf 2483134469) (lf 3408193) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 9298167906335885885470) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 1130512370469748792) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 972886384317087812) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 95663149285422) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 972867688592605192) (lf 121509793800333) (lf 121509793800333)) (lf 139104127639757)) (node (node (lf 5704687637) (lf 548928) (lf 5704687637) (lf 5704687637)) (node (lf 93694038668630720082395158) (lf 16912449600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 6125057700878335901710) (lf 119311441748167) (lf 119311441748167)) (lf 9224480056519836713138)) (node (node (lf 10671546511) (lf 524304) (lf 10671546511) (lf 10671546511)) (node (lf 9224227824150015983770) (lf 1130517865075179532) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 9002758795676143108132) (lf 6510338135) (lf 6510338135)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 1130517868967493702) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1062968273274765392) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 286736) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 16040845511) (lf 8560172030501967134728) (lf 16040845511) (lf 16040845511)) (lf 9298226494919463764140)) (node (node (lf 5838921751) (lf 14362632278) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 117661435084876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1044953870336065550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 134706416615604)) (node (node (lf 1351843) (lf 7527028272577902870556) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 1130504671472320532) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 972886382169604132) (lf 1843421) (lf 1843421)) (lf 3244301))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 112161460944936) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 138004280311912) (lf 119310502109321) (lf 119310502109321)) (lf 1080992019110461608)) (node (node (lf 96217938911371) (lf 918826693899681832) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 131953475846196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 972855594232954892) (lf 53331750363153) (lf 53331750363153)) (lf 1974385)) (node (node (lf 1543675913) (lf 1134992876326060048) (lf 1543675913) (lf 1543675913)) (node (lf 466997) (lf 138554572243056) (lf 466997) (lf 466997)) (node (lf 104576584825608356753915930) (lf 9076861015148939018260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1112522164304265398)) (node (node (lf 8412526040113757855906) (lf 918820091528314908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028284) (lf 1130531059885998102) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 1108004266595762212) (lf 1892547) (lf 1892547)) (lf 3490077)))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 100066161770526) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713432342661) (lf 1130504672680280102) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 7674737348549831868472) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 3162479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637770711055) (lf 7896125292435443646508) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 6789041405042750504968) (lf 44535388872717) (lf 44535388872717)) (lf 59930564993069)) (node (node (lf 12013707411) (lf 1008906383028650038) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1008918473160097856) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 8707691942095406694412) (lf 16309182611) (lf 16309182611)) (lf 16175177937)) (node (node (lf 85837127663780156267462668) (lf 1135002771930857488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 1130533257969762312) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1071975468637208598) (lf 8389369941) (lf 8389369941)) (lf 114852565098911132447113276))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786378424328) (lf 7379472340983537303592) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15503777927) (lf 1130533261190987832) (lf 15503777927) (lf 15503777927)) (node (lf 7986798663) (lf 8707800059272789360708) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458745999) (lf 7896107279136445759534) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 972868788104249352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057823949)) (node (node (lf 99516339626131) (lf 13423108168) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 9298077857433082495048) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881943) (lf 7674584203072756809742) (lf 122610110881943) (lf 122610110881943)) (lf 7852679221)) (node (node (lf 14966841503) (lf 1008916274136809488) (lf 14966841503) (lf 14966841503)) (node (lf 4362575901) (lf 1130533258238197772) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 7674674287159932289060) (lf 1843423) (lf 1843423)) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160329) (lf 11274813480) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125765) (lf 1130534361642156102) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161893) (lf 9076861048134287851600) (lf 7584161893) (lf 7584161893))) (node (node (lf 918828891447050372) (lf 774708756574732316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 12080119860) (lf 12148170899) (lf 12148170899)) (node (lf 999913480043151502) (lf 8560181037701221892104) (lf 999913480043151502) (lf 999913480043151502)) (lf 62129856897071)) (node (node (lf 118208171532435) (lf 15033172035) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 138552156323916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 6125057704176870785044) (lf 123159866687688) (lf 123159866687688)) (lf 7986896983)) (node (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 138003206012948) (lf 4362592303) (lf 4362592303)) (node (lf 1843409) (lf 9002902910864219226148) (lf 1843409) (lf 1843409)) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 11274977320) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906121) (lf 138005219836022) (lf 128107668906121) (lf 128107668906121)) (lf 1080992018976014504)) (node (node (lf 10671480967) (lf 1080956277062393896) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025331) (lf 100061195796534) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632368042000) (lf 972859992279531532) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 62129722695761)) (node (node (lf 1261038683465875464) (lf 86865713807376) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 466985) (lf 1130481580922486792) (lf 466985) (lf 466985)) (node (lf 2056413) (lf 7305649325995941199894) (lf 2056413) (lf 2056413)) (lf 7986913337)) (node (node (lf 1368103) (lf 10469670940) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 1130538756467507222) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9076861023945032040484) (lf 1925283) (lf 1925283)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p28890 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dae00680191f3538366e580731baa111c0388daf00de36047068de700ae3dac11382311b7e3ebc7d28d089f6321dc4094faf87fa128c7d6c4171f573d444214fa580e6196c0508481181a302c1c5838905ba3e947d4c3eb1f4f17740e74fa580e60284240806d00de003400b85dd03a2073c0d481a703860edc2c182850976037a7b5c4471ed6075422383fd0cce1bdc37c8de91f4a203c40a88bd106622244228859082e10c47c586990a5e37b42f3864d0e521dc27d2c1d504160c8c10483251bda0a6432688ad1f4717ec37a453f852212e406f45398a7e14e42c84fa191521b8a7cfcf391f3b3c4c4484f9b834205127ccc6d31f2f17ec3a84f1d9066216479c4559880e118c78e45578aae16042ac4f958e5a18a43024f938ad210cc2b14f918c523c7a73fc4051cfd3e3e02481a11e850c8e19a83229f1b00c40168d089f1718fc29884309f1321dc3e84f8780de027a1afc65300e611021aec35d074a0d7a7c2c0411e953e0e03080a700153c1e0e98f06864707541914f818b5215a27bfc04500e6027a7bec1710022026a7bdc8111ef322c43ed4f778a8611027bac011001a05aa7b9c00d02d90c8e31b806704150c7e191839f063d3dc62e184330aa13ad603f8eb49edf11cc30f8674951f0f041dd83bd151d05ce0208099002e037a0b7c173003205ba3adc1d7009607d23aac48f09bd1b663ad85ed0ea91b5636c85eb0da9231e3c685a301863c043558281118e2076457881c964f1d143a48b269edb139426e80b102093dae4488f699176213c79d4f6784ca0a9a7b2c62d03f93d8e05480da9ec30c841c24f5f868a0cfc1db4d278d4e13d40618d269ebb0fa41ab4f5b8c0600a27a7cf4f1ca93d6608e816c9a5f34bc68e4f578bd23d562f586f49ea720cc44b4d2f9a5e1e0c6944f519176213c79c4e0d8c6a18dc70641e383a600dc13d81e29e9f396c3c18e229e9b02a40824f4b8152037a3bcc7910f5d1dd63ba85f50ef13d2620285a9085120c61cd8841106120ae45b882a9e8f101431684289e8b1dcc3b883550aa53d0e05480dc9e83076c13680289e4f017c7934f3f8656082a79ec01b0c093cee3218f3987fe10ba79bc2b70de939a673487831c613cd61ff806b08613cce16e83b69e631dfc7144f2f80a20512796c83f0f99269e2df84de934b3cb44d3874313493cb63a28749138d3cae45e87ce9e5320fc44848639e26218a793c3ff085e024c42788bb0f993c9622b844b17213c8e62182ef17cd3c8629288c510d722dc4354f1f880a11dc78ec047084d3c6e30287930e66164278cc4750ce93ac6322867695f70dbc1be8afa83cf074c75881e69e2f0f7c1f948b58f0a1f163e288b49e2b0ff420b4cf9806e00fc67c4f139176213a788c32b14a13c3e0e981e29e1b01bc04d47998f1a1e62784c7931e113c2e1fe860d08a2105a784c72f0b213c1e177860f00760792782c26b015e0412072c11d02890386070800f01c915be2b785ce9e07062c1f2815303653b7e1ef8ede9e030f2c355879c8adf0fdc254c881110620f2252c4a50ade12a20a3c53510e61ffa004c1470022052a002c009000a127c06440a383ae0114315830f04a607ea050c0a3001a028277fc05108451ef600587bd0f753bf645b87ec9dcb176c2a18ee49df7187c2104ef983b20d1c12582229def183c0f14ef583b23bd2763c4071d8d3bd6121834704453bce39382d29de31c94233867c9ddf15042204eed83b2192c12382209dd70d547654ee98c3a19da773c1cf0b5a071a772c4650acd3b8e17283b69dc30b741ac4ed9836e3b640824edf87820fda76ec05102913b6e7118e550f02397276cc01f02d93b0e0c68ec29daf04740b84ed58bbe073a768c4051da13b4e20281d700a600a2768c4290a06109a44fc8bb113d3b3e31680530849212e43b884a9d9b06dc0b5801f0209200e45e88029d971cb43bb4ec985d60e12763c54308ca1102762c11f076d202e027831702911f0e3e1880a816b064c05a42a9855e0aa41db4ec38b220e8c0d54ebd8b52123c28284bc8ff73af43fd4ec18caa088a112c1d904493afe08e816a9d7b233443c4ebb83b2195c11247d791621f5a3f2c8a50fc92276458889c9d731cb43a84eb7917a211275ac65704453ace44e88b1108d21c646688709037230c40d48738f8a21ca758c84b10ee2022757c5af09853ab641188b70fe53aae42288bd11253aa641188b711893a9e32386748cff17a43b9467d8cfa17a433f47dd8fba2322456c64d0ee51f1e3e388ac9d230f247484e9d878a3a72752c1db03ba0eda751c80d1176210a750c4930b213a7e3c883d70d9e1e9a740c78d1d013a763c685a70e8a1e6a741c3dd1d053a6e41b87f191861fc274cce8707e51f8641e81130f931f243f04e97906e208646188209d2b102420585909d2714642944e918b4e1a943ce4e8f85ba3a3613583cf076d3a2e0c485a703353a2609481829d0f230441b4e858a421642741c2d906713a062d3879a9cff18a42134887900220fe45d880c8f971f2c41f47b98f72221c2f3481f919a207a73ec1eb04c1230646188c09cf7062c1f083f7036a39e641a8e77919a1fea73ac5e7112222ec44347f787be0efc0c483f7017e20f40ce87dd8f921fda2e9c7f111861f721fdc3fb071a0fe22e8c5d30ad61742739c36b07ba0fe2738c49509b9) (q (ReplayFast.packedGroup 6 0xb5440a82990dee1c444198fa11bd1229e045817b02fa36046b2811d1f9e34240838eef1a7e36bc0db88a702da15146f6500f86120e2a806c2990dc5402e31c81a1038e0e2c1c483eb20130c2417e83b6a00f123c2714f3f83aa3cfa453c05d0656229c7f44fdb82f63f6a802c6830d61229e40a883310b2229a801c1a101b9400639182d2867f0cfc1a28fc486a7022c1a98dd520023f6e7ed8d80a00305ec6f18dbf1ffb11ac7f9c25b01e93f6e77c8de29eef06840e34ef98c92101c2358f769ddf041c69f863f85623bb21a9ceef1bda017c1a9863e914f017c79d4353914e186c3258352914f379c7778ded00be229c31fcdaf1f6236040ea863f1df234240838d3f1e76215c43b88131fd2082419282991d993ec61ff83351f163fa47c0cfb110ad3be602f8fdb1b7e096c1c483251fa23fa2453ceef1bda18fc02f842b0106192c77682471f960a647c08de910ae1a0c43b88a70dc61bdc33b867d0c3e1ecc2ee84829ddf191c777861b0e363fcc33b4eef9df237547778de29fcb187c7fe4ef99df2378a7f0c5c30b213be67f08daf1bce3fcc3238fe51b7e3be41c44ff39bc6096c6df8fe582f605f46c08d650a8a3f6c7ac8d09036e041c69f4fdb82f605f46c08fcf1ac93f467e888149fa7148c6f54eef880e191c2358eee9ed73dac6df4f819f9637a47b4c63b1e71092e0d0804901b9038e6f2824b01c5179633d86771b961c6c3088de68497092c11385e51ed217d46f182270bca1c6c33e860708ea372c30a8fd31bd53c7678e8814850f0aac14380af04e917966f386111b96378c23a80f48acb0174195820b101a22ec3e68ff30125092e303824b0aca17946f14353848e3f9a1a7c34f06a60eda2f2c64908d63f6a2b2cdd51bc617847f2424b8c0e379c3088dcb0496378c2308405084e3bec026848f1f021302125cdd51bce18446e585e50bc2378c02f8fdd08ea024c3e9883310b210c4297856481c7379412580e31bc61c6c7d34ff9917a22242f34fa78bba1eca7b4c61b044e3f9a44dc1d90445038e0718de28fb70d2c1c4467b8c92118430f867a81c7038c11386af88d603d6391867c81c7375402f8de7044e03d46df80e31b5e1f6c1c48de70c8a37a434186471bda17a42fa864303aa0ffc1928f3b10a2215c45e88771136222440985e7041a1cac14c8deb0ea21e5c16982cb0dee09dc35747db844e378c1c48de71fba038c6d7805f1df23fac2f785f10bd6187c30e8dcb0fb637b46f5872b1b5e190c0ea83ff1bce105c20c84a30a4634246b28fa70bce3da44444fa79bce303460586831bd21c440248f3707160b741848361076e047405580289ed322f478cc8511e753be67ee805f07fe3034605834b067e0d146c081771aca0e2c18483b70c7234247f5861f1b96128c20b87db9ed2210a31cc049034202ac14280da81c7017c1ff81d90c963be411182211b020d241a08ded1f16214445e88451bc60ffc7ee81771aca038c6e5814b8c3e3c62071cc0d1816105c24c84a31a1201240d0814b028a3a3c00f80e281eb375402f83ff044e020c1178daf03b2192c1108fcb05620a646f48d3f0d0618ec217885710a621dc45888a70fb61b8c07a86f7035a19dc33e861f1f4e120a125cde50c723fe41254fff83aa017479fc6411e7d3ff623086749ff70d241114ff99bc619242358ff78c363f6a7fac52f1fe30c940b84fdb8e3219d2125cde5049618e278cc4051fb5092e6ea8f191b7e092c6d78ff11fe73f746f14ff18c863c9a125c61b0c96092c7f3c7190ced3c6602f8de31fba024c3e9883310b23f9c02f8de31fba024c3e788bd108a192c7ee83ff0c361c6478c8dcb082e12647f88ded0efe37ac3d08f979f2e1b427f8cff102f605f46c08d651daf151476b4ff186aa3daa7f7c72d1fa71e843a846399bca379c7e986391bc53f7e13983b69e573cac42246398c92101c23584410a8615046c08ded00b63f7c3e987d1106621dc45488130c7236bc0ea8641066a082a31cc649080e11ac22085411bda150c6c081d902f636fc12582210cfa0a6437b86ef1bd21a0c31c86e29fa737546f18fd31bc93f6e0288fda9fdb192c1238feb8e4619da7f4c1d50c86082a7f3cf3b1b5d3f8e3258ef89fa73f747e98ded0c7e3c9a7e9cfd31b5e3f867f18d811fc20d240bd8dbe9fcb3f747934fe18c9607647f04fe38c9607641aa8fe1848e088a7e9c05f1fba3f4c0494fdf81263f7601580331b96101430f8fdb88ea109a7ecc02f1e4d3f5e32181d507fe22b43ba85fb0a5e1bd421882991fab215c7d882089fa71f4c7e8c83310b23cea7e7c1a1009203927e5c2b31dd93ece12c80a09c1b38347d98fcb19693d861f58f609f9b0c941c44fcb9bc63e4423b8deb01421e0c12c8dbe9f7305dc6b24fb39f66378c7dc8d6502ee36042ee856302ca073a7dccc0d1f723ebc0d281a30f4e17743d74fb39f6636fa7e1c5451ed53ee60068019028938367068cb51f8601f403c8fb91b013f262ee81d09f8f17742b14fc5851e0a141db4fc38cb638342428fc19bc63efe2ee85689f7b15147ddc5dd0acd3b2e7658dea9f7334fc0838d0902ee378c6b285dd1f6f06840e84fb5890a15a27d9c00d1f6634fc0838d0902f605f46c08d65034203927d9c0751ed705ec6c04e0d9b96383401e80391aca3dac6844faf801a00647d2c3110291) (ReplayFast.packedGroup 6 0x20544198859112e10c4333852f0df240ec6f4420b87f2068c071863500de04742a2820b207622ec6f4889120650d563c08ded0caa15141aa8eca909f08c4777480d87da073a105c1d507fe2034427820b1fea10c2827c1a300e2010c824504d8e16379a825c0390186105a824c24501310fe60d180e30c0e18341fc5047820a0b2c7a682d3015e411638e8296a087096404c5041891e130281fc047207b01b404d4ef583463034605849909463bd4684503b8c9a1dc2394cf290ccd1a066f386810c461e8439487509f0f011c23b8f86a0731a24738502783463e760b8801101313bd67e281729d8307641aa8ec09d0b3e7c3334cb59f3a199a12fc5890ab5068e65a80e304be08ec6df8c0b181a089c1198daf1d0a01fc32b8223203236040bb81a29d0b32d4071825f047636fc7428d65046636bc11390391bda32d4071825f047636fc11390269d0b32d4071825f046636bc0ec823b1b7e089c7428ef51b0140e61a48388a06f053c0784ffb8b8e3dae24784dc84470764111822106760aa2742c1771969109e0ec8ffa84bf32d4071825f08aa372c2028de3089e37542218c0d18163dac0288eff084e17b42f486291bd63a142a0877d1bd93a1674285609ed732d4071825f1bc6113c6ea84431ed640d62a18fba9ed73dac65a4869918621a2819c6f90ccd139620284e4a063090c80c502d9d360fc212fc25f1bc53e3678485910246148275ac5c70399097e0718cb51f8e097c2a08ded0a8636040bd8dbf181a302c3be8deb1d6a36bc191880f117a21140bb8d650bba0c442b486d90012117c3d081a11b96379c6848f8d07fa183425184169d6b076403f865704863ad4110833b05520c2c1c54ffd83aa0a8c104468181c60ff430684170bce199c24c86810dee1a646f386231ff93ee61fe8418834735940d1830900113e9e0ea820a9ddf075431b8eee84bf32d46ea805f04be038c31a83ff1f8e14bc218884f11761f3442b8877102630346058fa70a8a37b43be8deb1f8636bc0ea820b04120c9414c838506160bfc2ee81cf036e06e469f83b7054640c41428de90e2a0b427d3ccb51baa017c12f80e31b023e9c6f6877d1f6237ac6d7824307160c447dc4fa79b0232d46ea805f04be038c31a83ff1f8e14bc218885710ee2254409902d1b5e0754105832502ee35941c283111bd6182c33386f71f4d0a1e3468286a05b076412183490caa088c10f8077056613827eac3d3076d3bd61a3807b1dea087432882b109c13f0e12187d3868e0e22217c1d51ed20a8c7ea425f81c636fc12f8daf085e36048168fc6885f32d402f80e30c6a0ffc8108815106610ba12fcdbf01c61f4c65a825f1f8636fa816c5450fa71e046f6425f9b7e32d402f825f00f640b441987d302fa35947ac81b71a7e3f3c818cd091f1a40be0838092885f21642174ecb81c61e0c7654fef8c463fba816c85901c640ae31a8f388bc7178c333501983b24062814c0fb00513a162d484410032123c2df8e84a04f038c3be8deb204b0c441c55019868e3ad2800c6351f3d3fee32a8ffa9f7b3ef46f64ffd8f421b427a9c7d31ea6199a77cc07d1df13f9626c85909fbb101c03e854f08811396028842689c313842c184e49fa706b40b647d991761f62451c8b111453dae6b281771b01038e0718de29e3f110c04d4de58dc6205441988a8915706dc0b6482d808e026a071c0e308863efa2b2c8cd105a0e6a12fcd811b7e05ec65a40e39bca038c12f85651ffa378a2b2c073196a01f47b542ab8c923f9212fc0e31bca159412f82aa87f33c7c6e542ab9bc6379465a8fdd01c6159480c8daf1baa190c155825b00ea34fc0a681d506c6015c6068c0b07160e2416e832506863f4c094830903060edc3f688b7115620e443e83f9041a205441988591ed237a438882ad05a50fe66f2829f054637a438885dd0e060fe42e88b2e9fa7190c0ea83ff1aca4004106880f102a22f4419884510b23da46f486450e2219dc303861f1b963f4c20c500185320a8c6f486450e2219dc166861d05fb0f3c19042aba04a32d46c0856502ee359480c80811baa36bc32181d507fe015c1c5838905fa0c94155843110ae21dc409820d05324002155c56507120e2c6ea8c0d181614c46f683450555409612d8564867f0754192833f041a0a6416542aba00203f415581c707a20eda811c72d0ee13f4e30f861d1fa6372a80cccb52032378a809d0131ed1406603d8d810aca003400c81771aca3ebc6068145034a068c2ee87b30f5e1c643d34565a03215923e8c227014115966ea8cb51bc636fc02b800d1ed601ec03a8daf1a7e05f46b28565020e3f3c68445658c8608bc0ea8fdd012615943e88ded10ee15144098fe901ca158c19281c502dd40861948fe8a03f076475a501d8086026a80bcf7b01e53f460358fd11e7d038e0718cb52032379212fd01704be028280dc405084d406612e80a1202f11fc6f1501580860262809c0f31ef2214a7edc6470ced3e862c485830aa13c6642288bd00d63c62453c04101311796321806b1e390d4e020809a81c7379407188a71fb636fc32483530c0e096c2f24eef8652082a453cdd51bc6229c6df825b0116017c1a985e10bc60e241928fa11a123bbc808cdaf1e3a3fa27d0c25b07160e2416e832500be3034605900b1aca05dc6c08347068636bc7e28fe90596))) (q (q (ReplayFast.packedGroup 6 0x3aee2208d810c5e3aec0318fa710223de40784ed99a1a11446824ed79d9a183401e88931d6e3ee2767c49709c53b3630686669d8f193c2204ec19a86114469d4ebb9b6611446d54e9f908a3a467c088889d07127c7854e81889611146e74de39bc62112706c625084937b62c0858909bd37ae30f901a9bd30a8c0798f7b0411379e6eb844b1bdd378e42c8ecb041137561598dcb8ca208826dfcdd7088a373269fc5791a7d36be2df87549b03195c2204d658c92110269fc57d09bd34263268fd6919b3a547c648c78caa3d12111c2430445230e03a8f7c850f012414348bd87fa412a217c63b085d22ee1e588c6916f014c7a348b380ea3b32458c0751db1038e20280e2915f010482148a580da410a44cc4051f29223e0358fb0911b01ac810488b8efa3cc2441c7151e6d22060e98ef683371e3478041898312066a0d7c18b035d06d60c581b48f3f1e343cf41e183a607820f2c1d303c906760c4819c833f06240cf41978312065a0ccc189033110561fe841488370ff420d487786ca3a0a0d9c18b036506c60c581b0841b0754106420583aa0812218c3ff086108260ea8208840f075410348418f1a3a423cdc78d0f351e763c6879c8ff321043fc47e390821f8a436c88311012186441886c9067220c43047ef91061fba3e0c8330f811efe43b87be90af21dc42b485b915e216a40bc8af102d1f7e45787de904722dc411439b91860e6a42fc8c310bd1a1e46686868aef23342bb4827919a209a43ac8a51165219645888648fab22f43ea400b9176002a343c8990d0d179e44785e6905f22342f347b79116179a2bbc8750aed0e6e417839a80171edc00547bf8f7e002a3e0c7c1001533e63d086231f3130362fd86d2981701947b4489780de229a444c06b1fd10d7e203835e90ab075c7b241e38c26078a422c06b1e75205601d8cf88fcf08dc78347d3880a3bfa3d3c4051df51cde03e8ec6824f064409346958f261cda13ac1db04e908860ec8220843f076410f41ab831a06aa0fec1d703f907ee0eb81fa83ef075c0fb41f983ae07e210ec1d90439108e20284228853101421445218f2a1a52220c40708810ba60ee82e88817102c29041f583ae07d20e1c18f03851a063c887a68c7f0f347404425880a1092210c405084114f603d8ec0885b194c7ee441980f63f8a20bc0770c7d0cfe03f8eba8417101476741a38b5e3a7a0adc06500d634da071c4b50849001e20c833f1baa056c0358daf0346082c0378007044e019469f8099001e0ac40ec821d02ce0412003c1a3041601bc29e809901c63f04221833f1baa0ffc31a84190a5e10b442b8877112a056c0358daf0346082c037853d1d8237b43be8deb10a222f442288890002001c02380411b963424306841709461a0229ec33f1baa056c0358daf048a068a20cc33f1baa056c0328d3f0346082c037853d036e106404c453d867e37540ad806b1b5e019469f81a3041601bc0db8ed9041e05ba20cc01102d90cfe0d1820b1bc611b481a42498fb2210a105c1a31b020cfc03882491b7e05e46b2820b20390fe617581950011082e6c08de3034611b410580691ba90d5603881d9048a0ac4110434b8afa138a124c1a3067e09246f183550696056a1aac1a31bc60cfc1248d8100d237541a5c46d01410cfe6c08daf00ce082c6f1430b808e118c04f42878342050c00f80da8417068c0ad846d1f7d056e0d180e31baa056c1058443088e378c6e58f911bd61df47de420b9bc6082c6df80e302b60d546f6877d1bd6068c12c838b06160e2419e8343067e36bc0ea834b1aca3e1c6e5803d07f201bc6ea83ff181a302c04c8fa5050e010438a8d3f1a1237a47b480a710a222f420c4355834609643ed43458d121b4219fc15b041636fc0d182490fa5082e0ad80e31baa18d41bf836f2022038c1aa8de282b7038c6ea81a3181636041058d6502f236fc6f1815b0886111c6e580471f2237ac3be8ded0bba159c29e809b039e01b40e183a5073a3d820adcd81041635946f181791b7e068c12c838907160b740ad833f1f520d8219fcd81041635940bc8dbf1bc61f9c0d18fb308ee372c01e825907160e2416e83f9068a0cfc1438d3e8fcf068c12c838b07a23f22143c0e31baa18d41ff8c0d18160edc75282871bce3bd47d6433f981630346c0820b1aca05e46df81a304b20e2c1c482dd068a3e940ad8daf03aa378c7d984771b9600f41fc811b01c6375431a83ff0fce20cc3e088151f060cfc68447e79baa0ffc42c884d1ed2105c6f48ef52099056e6c0820b1aca05e46df81a304b20e241928de30236375476b842710aa37b445285310fce056c2ee87ed835a073a105cdd50346038c6f1820b088e372c7c88deb0f061df43f6420b9b0237548278daf041636fc44b87ed9bda068c6df825907f2010c094808301c63034605818701320e241c587ed05ba0d1445b8fa5107221f42e883fb0bba1c7470689b28f7701c48244419807a21143dd8419025a002a7d2c2d31d1a0b527c5c2d305aa3a3e1f48e8e9ddf011c04c4ed78346109c6f6824900e2038c6ea863507fe10c47c5852f1b020d1c813442780e209242134ecb9066205244bc0e30efa3ec46f5822720490d2e0d1804301c601bc08e8fa51bd61df46f6834b1dad082e1fc80e30c6a0ffc3c18781046237ac6f6872d1fde379c1058d811dde) (ReplayFast.packedGroup 6 0x29c6af80390232210a6dbc2911b8904663ec800b01e204647e9400584ba0012095c4771b9100164c0822708860964002812b1b66370c7b48db59bb211b46f7412b800a09641138981088604ac69b8d3906523a7c55fc5e31a7904ae0028981000e04ac55f86351afb35f46d64abf84b236a455f8dab0c1a018411384430f021e0c6d88db91b6e11b43968dad207636d465acf390dfa32d26bec46d1b612afe23b8db08257096411384431afa04ac55f8dbd111e3a7c6e383250ee92afe2368dc0825718dc03082270886213c1948813107e215c4488845025611b46e48ecd0f021bf46f08783157e3772095c12b1b9935f612c844308c611dc6e08061109e204c42b88451bad001612c8981044e110c00380051a6e350c69c86370bc634f40ad8d7d19e61e0474f83251e3a3e7c1048e8305323c1a6bec5e31a7a110c6be8d3b1b0b3c646af4d7d88ee35026bcc8911a133c4c42245e388da3502002c259044e26042218007000a36146bc8d7b00c618dc6e98d7f108a3a7c2f18f13064a3aec4488de71a1235f26f3c4771b05374e2368d828a7f1ccc205400584b2260404a8097044e110c0028df50a7e374c6098c111bb236cc6e18065108a10bc6f38e9f10b237ec192832b1d9605c40b78dfd0412007c091864d1d45374e11380071ba636b46d48dab00ca18d479c8f1311223b3437e87810f0636d46dc8a251b6d374e11380071bce374c6de8dbb108a183474f88511e260c9475b889102e23b3400f811d0dfe35846e2803d05223b026e9c063044e001c6ef8fa704123cfc19282991ba53b0678a849901bd374e76088451e2622447838ecd0eea374a783c0070dee1bfc3ba8dff1dff0a441684ec18eea37826efc813107e215c44888451b923b343c086ff1bc21e0c6ed8fef1bbd14fe6fa8005130211dc29f8dee9d470a6469f85c70eaa164406f868f05921bd229fc4771b6211dc04a8097044e110c0038de71bae211474f8f13064a22440b8801f0a7e37c46fbc6090dfe199a6fac2591302110c23684631b82089c0038def1b62018c6e6836f0255344e2d484ba9a07126424e80df052237c2095c7811bee18dc7d38783107e37d4448872d1d9a40ec37e8df2800b09644c08095044e110c00380051d46340c7838d13025636b477f8daa825707540958ec107fa3722689cd071a0234140328635108a10bc74f8f131a221e0419288911a26342676686f71a113b0605380631bce04ac6e480391d813c1e221822708ee3c1a681cdbd1b5204ac6814f079bae36c40958d0a9d4737646d98d0d0257018c0538109108a3a7c42983251ef205bc01ac1ad01e100164c08095044e001c23684631b9a001408e8171064a36c46858def00c618dc6af8ea31f4d00161fe8db11ace342c6f781d500c600d408480a71abe210c423800b0fae04ac0024ec19abe210c41f800b1f4e04647f849bb814e00e44dd4e838cce3b343058d3b1a923e446a04981930202826dfcdc31a063c1c6dd4981848a26026afc0391d052afe6ef8a258e5a40ea4dec6151f7126067c3898093573e9c7c084309347055c21849819302350c4d18dbf014234d469b89ab1a7a089c12c8f691a7126ae1af8d4b0f023ecc69c4981814226ac6df89a3137a09646df89a3000e260476080410136005c4c08061044e138455f8a250b8e070c3aa84df07da037406f868f03420b2437a8fb10c5e193479c88591d96357c446888f1b8d28961138a2502ae071c0d08fb11d3e357e6af8da89f633ec46de4abf835a05540758fbd157d3b0608482271d82341c7b48d029f7b0b0c0e78daf01bd26f612c82271afe35e46bd836f1d3d26ae0508dbf1346001c12c80731d8e110431782270bc60d7c1ae8353135604246868d130f02340a4d5c9bd02ae26aa4c0c9bd02ae05544d589811f77171c1f581c28bc736146bc8d8700c60a8c37e8209102220fc45188910bc61b8a7d8c1791ac53eb61ce83609abf05e46af4f99808e3e5630f84249f1b1bbc2704dbf9f7636fa6f3c6370c8637626dfc0071b7e379c7c3c25d014136fe6df8f83808e3df6039809a9ed30ca474f4f6589c6123c7b0c0ad01b93d1e16f81269e8b1c3433a4f3b80e2027279bc64720453cc61718126937726ec7414f29891e12f2783c0391d0618d47d54f01848a01c46ea4eff8c6a019401c8fab1d053bee01c8e8309fe3bde43288469b7f36fc0398d651b9a11446f74ef58c4a410276cc49301693aee194832b1b15268e4d180a09d03127c78a49a384ba268c05049bb8016210a124c24901e1268e7868041008e00ac008806f000e089c0b88325134626ec6a18d3d19e634ec7418843107e22241228d369377268c003806f1e1a011c0208227002205b40d68171064a3a0402189bb1d3e3b042e387551d753b0608482451a013aee113806f064a3a0474f89b9048a351e680849f1b5526ee0158dd91a0e37246b18109014e127c74188470fae032409a89ba9347001c0378f0d008e0104113801102da06b40b883251d020fac0158441085a360476385c70c5e138c24789a31a8633cc6a38d3b0dfa3a0c4d7ceab1d99268e0378227064a3a044d181091a1a34046888d0500c63e9c37e8f291d99268e0378227064a3a044dc89a304b236ec24f8d0293470d8c1ac82dd13460dc44d74e819d823b6408480a71d763a046ec84511b91)) (q (ReplayFast.packedGroup 6 0x216476588030c1a010c04c88af044e093c71988891bfe0da401f81e48fa3200c0f247c380da1f0c11387d11dde391a3e8c06d135e38cc821884d1c261f443e180451bfe08b4735847f1ccd301e78c8fb8909b26bc71987d108861f0c113806d082e0d541588e6b0c5e195c10e884d1ca60d1c6998da700d23ce44288eb705a6357c2858e5e935f1f0c4d78dff00da1f0c1138abf808a02623e8c7d10f8526be11b82291cd6105c70947c39a0609747358abf1c8e1f0c22884471a0d1f0e55f8e471a06093c6ff825d1cd6301c12c8e33048a384c4d787c30086397c6bb87e7100234246804abf957e40fa683cd011cbd340e0368e671a06391c02384770139340e7338d030142110c236847f08fa394c7358e5f0c6a1f0a681c06d013a110c4d74cf380da3bba603c62f0c6e0d5470949af80da026404d825d048a39ac709884d1a66399c23e846d1cbe3614729484d8082340c72f89af1a0e2134122824f1c2637fc31b8c071c8e11446794c0780da3c7c307863700da199c4488d091ca6118c04d484d808201b404e8c071a1637fc0368041013a110c6838d031cbe26bc4268cf31c2618bc1aa4d0b80da010404e84431a0e340c72f80a90516037c0fc85e9083a0d54723884d1c25341e68180a9008201b41138d07013a37fc14580df03f2036c20e85b11ba5341e0368041046e410c7194d0380da01044dd809a9a03132c7294cf3807e183c33388931d6e200c78a8f0f093209dc7c24c17896a14524d7c04100da1bf473682b9182e26bc04d4c17844e36aa4d7c9af180f391c55fc4771ccd26be03686fd1cda3c0470984db1ca6112c42689af1cbe26ee23e8e66935f183437e8e6d04b2093c7198dff09b600fc7298e9f1a120da440081e4909b18dc04c87c3808a010c0208dff1aee34cc6af8875109a1bf43e18e6d0fce0ae471982591b5520a6221845f08ca391c72f86fd1d99131631b823304110bb63e787cd100620fc0f28f0f04123e9c1e182ed04ca0f8c1cd8829067112fe25f857d09890af615e8dca930300a40ae810490eb26bc6af412b87d60d6a002c9810256001455f484985d60022124c6551dd5072643a884882b712e4214412b82560016215800500e209146ea84e0825726040e4846d049204ac0028443000e01c41228dd5114e377468386fd0212056a44bc2730c091c6e2c0858909c507260028071048a001c0e481090e35072600289810392001a38dc8a71a15072609582490392375a2c3c5870b1e137a2f1c5c7038513f60558274849309246ec847f1bad0926236846f1bdd0726038844308da09146ea88a71be6342c37e815b9abe127c6e440f18b92073a01ac6450c361c1c33b4005800a26042218007006a34dc2f18d3d02b6190c6a0847f08ee350c69d80f11a72072469a84fd093e092467941c98c86225c679849f039103c607884e089fb21140e488591a723b2c42741c9908a216460b8ecb0391092624c849d02e60a446a241c98cc63f347d340f18f021e0c6a58a251a9100d64c0803508fe36c44c0803508f211bc23f80050886001c0318dd71b9a211442888530faa3de443280f11a16010445380170032340c0e48f9b1acd072675b803d1e2a18446f8871b05220b52074c3891f160e2a01ac00501d200d47e38db0806b019400389810886211442888531d6e1f547bc8865006a37bc23b8dcf01e2343402088a7003207246fc829102e612642b185c909fa1bdc16a40358886001c42288591d96190c032842b006a0e241c5832505ba083414c82a30596092424089bb1b56301a60bc85310ca13f42e48562980f305c60c8fa91f8926ee032884510b23b2c3218389064a083414c82a310a621947bc88510faa26ec0788de6937736ac6e84249864a083414c84771b5637ca01ac443006a211442c8ecb10a23adc0328249109e370423b8dbf1b760104453801913763c2c01e8f9b1ac126ee24c849d1b6e05ca124c0651af61e041188783085e092201ac84510b23b2c42988651ef2190c0ea806500de225c6c4801102e20c9474f820d0cc60a6415182d3006a04246f340359b12011c44b806f006a04642808d11093a1c2c68742499a8e362a074c0071302001422180e91b6636b403984631a0103a60038981000a35f46da812b081a110c6fa846d180e30246bf8ddf1b7a3f340748d632016092468340e98c6e0ff403181d5023600f44dd8d071b8a3c2c4218847107e002c4328fa7041a198c07485009bbf18dc03182311bbe213a6facd831bae01cc4538d0b049304241244d7d912e35f40848d0b08da341a6f3cdab1a21378603980989bb712747854dc99dee14026becd7d025601bc0ea80631bb611b46e48dd89bb7018c0ea8def0232342a095cddb08da04aa6edcdd708c63732431c84510c613fa078c10901e134163888eb0806b01bc44b8d891a0a0044053803502d9374e24784ba9ad33a3c1c441c9893a184478a803d1ad103c60538039093e03c406484ff035a06542e481c88493018c124814f1375372608c8d069b8b126424e81730522376a6d5c71505a526ee1fe806303aa26ea124c0a70492357a25bc4b70851362603780989ad33e6c6b44d8790720fea6a3cd87144a3622680cdab114e34046a38109014e357c01c8dc5108e17243eb80c91b8f06540e84dc59b5634046a38efa9b73019c427411987fa) (ReplayFast.packedGroup 6 0x17402c8e13082e35620ffc33d1b1607fa19ec0871cda00ec678825b048e38cc709805d02f605f41848da71cce35dc6ac8ef90092394c57d842e83ff00ec6788e5f03fe096c7198d471cda07fc1238e13007633c41288dff0062096c7198e5f010e1f0c6ac8309807633c40bd817d1b4e35dc0db8f7683ff397c01d8cf1061238cc0ff8e13082e3564085833d1cce00ec67884171ab201640438e6d1b56391c01980930f9a3c4c60586af1ca536ae01d8cf1029605f46bb41ff9c66021c736803b19e2017431e81ff1ab2042c151820910223de407980030f86351e229885382fa391c733814b1aed07fe736863d1c66021c054833d03fe214c729846b1ccd35160db8da690a739b431e803b19e201740438f391ed221646d38ecb036e01d41048299020907fe054803b19e201740ff81b710a601d40828e530532378a0ffc1ff1c66369c1ae8d438652294219ec03b19e2110c2298e47009a37aa184c3091a8e384a184c03b19e2397c1848d43051637fc01880871cda324c64787c31ab202a46a28da7036e01d41c4838b020a0d0c19e8e8c9a9300ec678802b006207e46ff422380fe088a69ec61f1c8d1f0e31e805d0216105615180931e5a0822043ce6d007633c411380870f8639ac69e84151a66012c6ff822b046a352269ec227061110563e18e6b00560034113803b19e234f4709822b045e37fc7198053009e391c6bb8d7b1ca6362c72f849f108a214475b84150716148c1878e6e9b171c947338d8588f619f26bfc8571e7135f62658d589af700ec678817710a6369a69ec03b19e2105c7768d590532016405381072026394c325803b19e2324c64788531b4e05ec0bb8e331aee403c11148539df2399a3e1c00d044e00ec6788233047608e47098e331bfe014c027804b1c8e35dc69984550f86394c02f88531b4e0d1c10e82990562356405381072025214e01d817719e11f0e01d8cf1047638cc1198e13044e406420cc1771b4d021e7368d3d1a6610640434309888600ec678867d06121c94729844d1cbd106601d809119e10c2601d8cf10cf63bc472384531cbd031e01d8cf1089a112472f8e470e4a3dba043c03b19e200b41138c93191e021c04580c71cd61f0c6ff81d3045608d47098e330c96105c20c8d591b4e029c0bb8d771cce052c723838b07fa0c24111807f1ca6302c42888530f7a3de481b47c3844e00ec6788c93191e18840fd81f9079e35e46d387c31c2608bc71982831af51f0e03d87c29af735e46d38c93191e0bec1db8343071135e601d8cf102f605dc719830d1aed031e01d8cf1011600b41138c93191e08cc11d82391c2638cc6ff8d79003201fc03d80771ca6369c6ac8177014e302c6bb8851061a1f540fa814304ee06540634d799ace088c2f481fb03f20bec14182a9076e0d0410e4d6785120c1c0fa4d638cae08826b0c1fb03f20c1c6a5c283076d34f6113803b19e234f46ff8239045608d47358d499c2638cc6a3c4191b4e351601d8cf11926323c0bb900b1aed2bee01d8cf1088611342248afa9a871c8c16a4d3d844e00ec6788d451c6634f470982331a853516113803b19e208ec6a1ce6b0516341a69ec2271926323c149c293051607e43ad85e90bd60bec11182a9002e087c13a8341076d34ee0bb8d7685270c1c1494d39896a108a69acd351b4d34de2ed85669a6b05e46bb4d119a12384a687c03d05de0792686c62b03f5342e2f481f89a0f18840fc4d039af2199a149c29303e9340625a8e5e95f7397c723861f01c526ee0368352905b19147a247c38c96188444d822103f63a3c0fc41318c5a07ea01dc131088600ec70987bb848a0282098c03b1c263c0473680710f8635640988e5300ca302c42888531d6e3de44168d33014e26ec72f810901e60a647768e6b1abe391c02387ba937700ec70982451cce213623e80a0905b00ec709824500e2010404e89bb0076384c3e18f010262138223fc62d03f104c601d8e13048a02842368e66814b0a2c0fc403b9cce00ec3e18d5900c607544268d77105a11dc236847d08fe391c7298e5f1cd60ff401e860d108a214475b88031e16357c7dc84991a66010442780df014a1ef40988173044e093c457c1e51bfd213e13b828b1bfe08b4440482d81423ecc71987c31ab2018c4268d77044e09741278e6b1bfe18dc3f38801107e0dbc7d3403b8f863564031884d1aee110c4578e5f1cce3ecc719803b1c8e00f44168dff0c3208a417781e5100220fc050825d1cd618dc42784470412369c72982a30e6e193c736482d888620b201dc443007637fc416c24f014100ee4268d770886399c7d98e331f2239bc17987c31ab2018c01d861704520794400883f105a3e1c735482d905a213c0378da6935f170c80348af88860284221825d1cd6112c2288e531f06391a426c84d1ca601cc733846d2039213602187bb1c26213480e80a11f6601bc113825d049e38cc1ae8da71cd637fc446860f101e200c57d844b088e397c7238e7f1cde108c17884b503ca00dc699484d9cce11dc723847f1cd611f472f87c31ab2019431a84431e72214475b8d5f1a6621647658043109a02540378da7109e38cc457822d1bfe0a2c18681f4915f019431a8f3910b23b2c104842f053236ac736484d9cce11dc723847f1cd611f472f87c31ab2019431a84431e72214475b8d5f1a66)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf472f8e670c5a15322b0ce670fb23e2444a8415000634cc73680f51cd618c4043803b19e23b3433385611c8e181c72f8053180e185c72947d98172369c20a80031a6639b407a8e6b0c62021c01d8cf10fb2015c02e805900be384c6ac88099ca6132c72f86fd10ea391c733854308be36023ecc0b91b4e105401d8cf1000634cc0168087012604340838e5f1ab218e60db8ed4817300ec67880b91bfe05ec6bc8e33049a0e2a30bc829203514ee316853a8ac3105473680f51cd618c404386671d9a181c723854d88e214ee029901a89631f340a8cf1301e7105473680f51cd618c42658f391ca502e607a8e6b1cda021c20a860f0c6200ec67880031a66016c1808e5f01e6394c05c86670dee399c2ed87b281730ffc0e9805b005a224c448889510063c4c7c488810862024c0a880b90f790c060168631021a1bf47a9809281e700ec67880031a660c0407a8e6b0c1e00ec678805b082a000c699802d1cda18c404380930f9e1f347c488030fb22254440866704ee1bdc2658d59014e03cc255c29905a1105620a84ab1b4d10560018d3301ea39ac01d8cf108ae397c2278e531cce105473687370cae132c7098d5900ba0a8c053901708b912ae22180f51cd600ec67884571cbe113c7298e6708aa391c6498c8f02ee35dc2ed87d30ac212ac258847b8a7614dc2c84415807633c4180c1071af9000e07a8e6b007633c4001844308ae115472f8e47009a34e2001c0f51cd60c046ff860f000639b43188087007633c423d84150f9e1f347c48803107e225444081e50cce09dc17586f706ee38cc1688617071511ee01d8cf100ae016c02e80591b4e384c6ac81b705623d3220ac003010e00ec678809301ea39ac1808dff0c1e000c20a8e531cda18c4043803b19e2153472f86fd0216199c6ac8893112201e4401883f1102079413b82eb050e35dc0bb817d096e369c7198f4d206211ea2a6c4151ca6119c6d38ee51ccd119e01d8cf102ee35dc73381a10627176c0e84301800610547298087007633c402583011aee0c4c6ac805908ce024c0bb817d1cce042c6d38e331cbe093439b828b1a15119e18984671ab112de01d8cf102ee3512189c04b082a394c20381d700f202a401483011aee00ec6788c93191e0a2c7a58f630b620c9c09184188603324c647828b034218e41438313060235e41db8da70372071a233c03b19e2016402580f51cd639b43e6883f0a9a384c22ec2a30989000e20a8e5301ea39ac736803b19e2324c64780010056000c0188033005e37fc7238d770c5a117472f8467096e35641458d490482384c15180f31ef6131225bc62d015201e47698121096e0c9a233c03b19e2042c2338d5888bb11740714415807633c402f8e6d01ea39ac3188087082a00ac026804b0092391c6ff8d770c1a3a1473680f51cd600ec678805f0c6235fc07a8e6b0dee1834043803b19e2204c4048d0f110238cc13b82d505a2185e121847b853213147094415807633c402f8e6d01ea39ac3188087082a35642178c0b1c26214442b8803112a11ec2a68dff0c1e22040f2866704ee0ddc37b8e330b27090c16a454d81ea39ac6498c8f051609040fc82930c5638cc272c7831cdd11ee21584e1007633c401880331bfe391c31684b50851105601d8cf1082a00c40178dff1aee119e0d0828b1ec5105620a8e4708f6397c2338e6688f700ec678805f1cda03d4735808708c2181c3078dff051607e412683091c65119e2388d3888c318c465a4415807633c402f8e6d01ea39ac3188fab015203d4735860d1e2a12648018d7701ea39ac306803b19e2017c7368631010e05dc6d38f9f036e199c37e8ed51cbd0cf60288e7e81c70134071432789a63f92150c2550c4207fe18681fa83c30bc423340f5810e39b401d8cf1067a07fc69980f504b6091c7198e130c7a07841508d59014e041c6f442a1807633c41508e530996397c2298e471cce052c77c8d34854300ec678844910a5078673680f5048e384c31e825b1c6609446ff803b19e207fc699802d067a021c0f08e5f0e4a09e46ac84cb1ca63d44421817d1cce35dc23d85db029614547238499053b186478a42798c7a00b4083841483c339b407a82471c2618f412d8e3304a237fc01d8cf103fe34cc016833d010e32346498c8f1922043423087c3180e024c0bd8d591ca61f3c3e68da700f23adc401883f1aca11cc1048fa70a9a15242698e47053a0a8419385910c3e164c2728d7705de07840f282790c2e20c4465879f0f4e16bc4e044678c2e079207ac0f515f637fc23084671cbd1186221803b19e207fc699802d067a021c736810d01261f3c75b847308c2391a239c6191d01119e2218afb1bfe00ec67881ff1a6600b419e80871cda11cc2338e471ca6186431d8db51ea2200442188bd1e1d2bee01d8cf103fe34cc0438afb1a8e18bc3248e53180e362c72f4d478c42351c72f87250ced36d6736863b007633c40ff8d33005a021c7934d479a8e391c01d8cf103fe34cc04384e91b57043424f84bf1319351e57d862103fe34cc0438e6d007633c46a38dab1cbe04344c5846188c2394c6d6c63b180d36ae39284730cf1351e310805315f607fc6998087007633c431786491ca6301c72f84732035301e016810d1e4d2bee22180f48923124429046158c2a148c60346af9afa394a19ec03b19e2) (ReplayFast.packedGroup 6 0x8160438e13007633c46ac805902960464723803302a2024c3e6883f01ca3e9c19280c90f9e200c06384d704b637fc1c3861905d60792072c0c9029600ec6788d5900b20464723803302a2024c3e78803018e021c70985e10c6e39ac26b8dff03ca0bac072825b070d039601d8cf10232391c019814b1ab201640a880930f9e200c06480871c2618dc735862f0f9a20fc0018325040a0a64388825b055219da064ce3301ca052c01d8cf11ab2016408c8e470066054404987cd1e261f3c3ea80c7010e384c0ca81a11a66029c064849f1cbe000c264856081cb052c01d8cf11ab2016408c8e470066054404987cf1006031c072804f1bfe186442481e481cb00ec67880c702f603946d341519cce356401d8cf1020e34cc06381a102160c4c72f414b8232391c001803b19e2114c22481508233031c0438e13007633c46ac8059191a324402882791a660a24733814b1cd60d346ff803105360464049844308ae34043e94119800600ec678810b1cbe176c38b81188537183c018863700b21f3c3e68803107e22040f284c51f4e0b641e1829b053e0fe62b2881905010d360438e13018e014473382791a6600ec6788d590c5a22dc1a6901b093212d472984431cbe042c43185c91f6d0a2606380871c2600ec678822b045e08cc6ff8e33054239aa13cc5151cd6031c02882891cfe39bc30580871c2600ec67882331ab2041c053802d00b2000c80d84230c5a12646ff83f90f9e09e404943f9807633c401687d5100603241fc81e48513021c709803b19e2145473582331ab2110c14487cd1e26399c22f85608a2b031c0a58e66818f00ec6788d77018e0c52255c04b03f1031e6bb80c71ccd03ce76481e4818f031c735803b19e200bc0438e131ab2016400180f3020e042c6998e5f0bb61c5c08c8e4708aa183428a84651ca62114428885910063b2c42784ab0989145600185150992126472982ed9e323c5208cc471182d03ce01d8cf102ee35640638e6b007633c40178059010e384c11980f301261f3441f81d506c618dc7d38fd91ca6153472f8003064a1f3c4018eb7191a32446d3807d0a8605c4763801108be391c08c860d1f7234cc1768523109e37fc737862b049a07e22a6c4c9000509562ed81ce818f00ec6788e671af6394c0438e1304aa37fc11580030c8a00bc6ac805904b61c44063854d1b0a024c0858e5e8c2f1c3c72f454d80061c442a684430cf9153600187110f9a3c4c0438e130a9a15864228e528a9b399c235867c84ab000c31082551a09135e02782a089630edc39882e888cf01ec1a3889a81e700ec678844f01e6394a20ac04f0c560c5c0fd4351809a108a1a6c45f20350d06314842881e7000c01d80f319e10b367c9848a817309d41db40878006194401d8cf11926323c1598087044e088410f8017001a02e43888e6b047608e47198dff06820cec6b383b705061a4413a40b980060acc3288f5500060acc32882270442003410f803b19e2324c64780b91cd608ec11c8e331bfe0d0419d8d608173089c7588002810f000c15986511ab2021c7358fcb048e1c4403f8e53052602e43e788031d620aa60018711007633c430386211bfe00c4787827705990a4e01d8cf10886112469e8678810f000c6ac803b19e2021c05c827988ae113c0a8ce5f0992394a05cc0030566194401d8cf100b2324c64782891a6602e46ff80310126042c72f871708ce369c03d822506a20d347e282d08173000c1598651007633c46498c8f0482012c110829300f638cc0bd8da6810f000c1598651007633c46ac80590f9a3c4c0438dff048202e2079c4570992397a043c003007633c46ac80590c1e00c43e7880303ca0bac0798e3303c239bc3f38d77010e394c6498c8f09ae134473386d90f46164423d8f090242102a043c7cd1e2600ec0438cf081eb17ec2f5875681e700ec67887cd1e26000c1598651048602e6110807f1ca6021e227902a800709e4709800305523562001c4b11cda021c07a8e6b082a03cc6ff80030c1e18c433386fd1cbe00ec678805900be1aba001c0b91b4e10540018d331cda03d47358631010e00ec67888951f120a246ac807502a2017402f88091c25054601d8cf1010e000c6998415112a3e241448d59112239b407a8e6b01e637fc307830102a2397a13cc03b19e239b4043805d082a000c69982791ab212c601d8cf11cda021c07a8e6b000634cc20a80f31bfe183c1808e5f017218e46d342a981ea39ac0798dff0c1e02e46d38415000634cc7368087007633c402c828906021f3472f8f131816394c32b87371ccd0a260168059205d03ce05c8da7082a00ec67880031a6600b407a8e6b1926323c3ec87cf1d6e1534723860d1f7212c4709807b048203cc0278d770a4639bc315856103ee1d5c14485f50e620aa41104561809e35dc01d8cf1061e0c560be8e3281e7185c737862b0c2e39bc2588e13048202e46d3807b1926323c079831506060aa410e81f906a2352a258ce6d01ea39ac2b086fd1cbe1f6420a80031a66021c01d8cf100ba09e42588d5881e700ec67880031a6610543ec80f51cd639b42b086fd1cbe1f34789808703f60904709805d04f203cc6ac461781ea39ac2a68e470c1a105401d8cf1000634cc01687d90f9e3adc7dc80b91b4e148c3c18d771c66047418681488a9b39b407a8e6b0ac2)) (q (ReplayFast.packedGroup 6 0xc72394c7290411300628187549737110c33a4b8980da137a217c06b085d2e1600e8f3c95f71864687415b8c4a01340ad49c18c1a3c524dec6890e121bd214ac04b052926e63d087ac9357014c20c49979356265c5cd49ab935630a41158c10935708cc11c8c00932f2e241168b84852b189c14a81f888330a3420c4973910e3c3a45ec6090466199a45cc5a7079a1e72457ce7907e922ae03f8d62912b06340c781c690df11346d64863880e137242cc9b912e603144cb41cb831a063c0e541fd809e07f2300c191032618047ad48538c4a11c4259842490a3186c7f3484f86562912424c4a308aa3c52422c5df0f6920ce3258220906315041ad4829880e139a40cc193031e0412404c3e107e906c60aa81b083ef0c3c0fb47fb818a0672359c6b30d7e18123f3c50b0866040c7c647e387ea20ac41c468f8f2a1a3c2c847d982be059401447d58ad2155a0fec31703f91cf63a6874f0c091aa63b0873d0f091a7e04581168b971aa434f85ca8f9b16dc596479f8bea17a43ab4731891e1abc25d47178ba2044c387c7e311091ad60d5833d097d1abe314833d20361a4606a81aa8b0716242c185548cf306d431cc7fb0b9d097e2e1825f09cd185e28390068c2b0f2405f819c8bcb38f467184491c95178622284531989172e73a86668ac311ec26f454d877a0ce20fec62b03f9145636184ba89cb102c399835c86e73c24205427986e609e210fc655043d133e13288ba896f147409344b580ee0872183c307118911d624b80b48833189c0fc44178bea3e8a1e3c5a30f390c563538b40833f0c543ee819e870f207c153434d8b2a172a19cc26505010c5635585a30f3d066e2d1819a862710340948526861310fc270430790d614a217dc6c10d6a18120a5c8cb02950bb61e3874b0f350b3e0f48318857f0b7418e42bd8b061302154c62520350a8674c879a842308441ab40c78b3e1e14063879a853f3a1c3ce4175878e05d43cd429b8ff221ba149c7cb11710a1e0f4831a84f31d243c24205887618120e0c133031105d675482f682a3167c3a1879a82971d0c31f411982ae0ce2063c7c51189021e41988c880d31f143c4405b809e07d201dc62103ed00be017803b00d601a4653403b805e32f40338caa805f016c02e805f1b19009e310804503f1000e063802f007633c4001802b006200cc6ff8e470c42406a001c003010e136c729803b19e2133c72f844d004d031e0178119018d03963ab875105ba3f52063c443007633c47238033004f00bc013825b1c66021c20b8e13018e000c01d8cf1099e136c72f8e530c863c9c08683091a6500be0438003005e00ec6788e6b089e03946ff8027010e00ec678824d048238cc709817b02fa369c6bb807504f1039601380870076077c072807704c2000c04382b900ea369c01d8cf102ee35dc7338faf0e2a177416881d10f6a0f540d2868081cb00ec6788e6b01ca394c227863500be183c01880c7010e000c2678f271e72397c428810d100634cc44081e501520ae413b82eb020a0a1c25b8d7681cb021c26d8002804f021c00184db007633c40138dff0062000c04380c71ca603940a588011e1e09dc15c82ca8297054472940e581ca009c6ff86190c1e391c735811988ea399a072c003023239ac38681191cd6052c72f80030c8a021c0648e130c86039401d8cf1004e37fc01880c70cf2299c303861f1c8e3c9c27a82ec8233009c6ff860f007633c401880c7010e000c08c815110023c3c13b82b9059d054607282048233009c6ff860f0006021c0648e130c86039406386f71a0503960438003007633c426d8e53089e39ac0018645007633c422686170525009e0438003007633c4013844309b6394c227844d1cd6397c32286210e1e19e2013c003010e009c017c4db1ca5009e0728003010e0324709803b19e2324c64781511cd6188408c8d77005e0a6c013829f1b4e0a8417d830f060e39bc15481f902ea0a2472384051e820edc0e0834302d505d601d8cf10c8601740638087108620fc789888908620c9429784b702e90aa601d8cf1005e014c30a8e4685430544735862103f6014c0258d331c8e000c32280c7007633c433b870f1b56397a14fc03b19e2046469d4027853600ec67881191aee054473586210006191404380e503ae324c647801103f60bec18783070832009c00f81230d2a181434883b7057e0704082429b807633c408c83151aed0a2629189bc82330544735800301ca021c0648e13009e0a8408c8279823a190c01d8cf100ba031c04381b711563afc2978325135508160018087019234420a8c03b19e20544719817d1aee105427241518006021c0648e130c8600ec678805d018e0e2c6bc8da702a222241048325053222ca0a8c003010e03242f28e1281cb00ec678808700f201d47298da701ca39ac22781191af20e2a0a5c003099e021a08cc003010e03247098da7018e3da471940e5810e01d46d3800d0c4235e40fd40c7810e000c01d8cf1044e0324709822b018e37fa064c0770579031e1138003007633c41198e6b0c423412043c03b19e2021c70980c7019208ac144804f1bfd0326064814b007633c46ac80590232391c019815101261f3441f80871c2603947d38325040a39ac30683850192052c01d8cf11ab2016408c8e470066054404987cf1006031c175830d115d) (ReplayFast.packedGroup 6 0x52e09a814a9c130dfc0c24e0192ba25847008b5a9c0717140b381c29c03171c6a486169b7f194c3b94cc187c62c4a555c21b155532ee05f8f26816316340588495017132c665d8cb1046e330264fc10d193d086e3d982c9043535a628c81478b76051a2e9c5d3022d08f62d0823c9507229c0208ef48437086c3d78791039635a43d781d10b66073c0e5821b0f220f3c16986c50d020e2418882ff12430fac7e281aa86071b143d9426d8b420efc11ec1350311086e10d821d858a1eca10dc7af0f220f3c0e5823d1d4a07442d981cf05a61b14340874d0e9e087416e80e51f1a394c785826d027e086c00e85f71d2a08840dd8f6e84371cf4014821b02c63dba10ec7af079e07442d982d30d8a1a047798791039608f475281cf043a3b041fd88391dfa2a0c52a8921011606140c385c7029a04a40e18f8d035603fc1818dc495072a0c1fd88390f8a3bf441d87df0e72022c3c28185030e1d9c0a6812916de06ac2e280b71b7e070a10ec1d114b62c0455c821d06fe022c1008f071c12380c70280a108ee3b4c700849d163d08f60e783eb16262a0c1e781cf07da0fac1d28b331d820fec41c8efd1076205c5678201011608f40c381df1e793e6e18b81aa9f330df41bf8a5a9dd7362477580989f2f04d47494f91829a305a7c6c3cf076e0a0c18c46518ca21bd27c5c0c103313e2606680b49f030f346474e8b879a3a2a0bfc12902fd3dee21a84e085f70bec6e486049ef30b843b94f7582060b0266dc44719b53dbe16e83569ed302340c24f5d9bae178a7adc5790afa139a7aac7210e1a13827a9c48f09cd3d4621984b58b86137210ec21d00f612d42f181ce9b6f170c6db4f4580da3cb404c4f3d82520c620a5c3cd1d161fe40a54f2d801e0412793ccc50ba6043a78fc29b1d253c766eb82df076d3c2e1e781ef02820c62783c20106da32ea6e2c0d31b8901be03781709df73a4c43487ea9df301bc7ce4ef7802205c26e2c3cf034203346e283189deb005c06e4ef182520c82108c16304211fa641387e89b0336044654eef9eea3622776c08d030d3bae03685e29dcb19943918ce69dab168c250879c9da703642d890409d9337b42a9421f843e0cfc10e807b0aad2996045808d14c935161ee8d449d830de41b58a549d7f0f043cd4ebb906a0fea735c50b0915384e709827c8a9b15341de881b1cd53ace21a848286131bcc0148dff06113aa6340873d04e709cc6e44db79b6e154a751c43309053a366f38c8e9d07013406d47a38f463a5439e4e8183d60c6273fc3bf191d39d621984e09cdf138480f82c09cd3171c3778e689cdb15ec2c484c29cd720dc1fb4e698206185a733c1dd1b89397e2518e16857b15e415e4e538f2a09bc1db4e4b8b86185a723c7c902290276036809c9b7b03646de4dd781fe375a71ec3e7036938ce460879c9bff040481440fd8b4e0f346ff818881ef03f407b40c78e86031a348c1410d21384e0ef83189b1703ac1f38d8a9bff1f7431f4dfd8a9a1b0640e87f483e30f3c36081f1052d37ee3a8831c9bf33acc3584df5827e05040144de99cf206ba6f3ce9b07ed378e73c83f6915f0f841be88af1a01377e73c81b49bbb148c76b4dd9881616426ebc0f9005137460ab818287630eac1d083b1112d03de07b8028905310244144dcf85c21a526e6c1831b971fbc41e4dc9892a14826e2c2df005136fe073810e994f0f2c2d38ca71ac536f62d881aa9b773bf40c247c98f9220f23bbc7330eed36de2c484dc9b6b013424548979d4a225c1db4ab387be2aca6d6ce9b07f52ace1ee8ab29b570b841db4d599ab20c82402c89d1009218e20488629b4f007c0b84887910e07926c6c7330c0902be05782749acf140c6b3449184de12426c5c5bb03693616281904091770f040cd88bb11960e5c6c0c7cb07ed35fe1f583b6814b012c0524d7d82b216ec0d94d7b919635e63e58bba878f1a8c1e34d779ad20b4a6b3c0b72081358e2d38614908321042d387dd0c2935861bc83fa9ab30eac14b47418e823fe26a5c29704d60b4a6a4c6e70dd61812095c2dd0255351e2e184e28d3f030c34f46ed8866155a374c6e90dda18126a2c36b07e11ad62d886b48603115c1804c0b8896302a4dcc71d137122f631b88bc9a0b165429442238cae088a230c44b08c121d622888748d5f18a4357478f891e34120d8c5bb036107061e281c0850f0f3c143445d80ba1172239c03708e51a1e3c786868ff70f243fd4d358b7e34d2662c3cd198932f62d48cbc853b00fc14e49bd8c9a26f20fbc62b03ed0bb62cf82ec851300f41444d3d80de3d62124c5450491343e734877d0f0238ba60bc5c71a1d11fe3148c1684af014c23f402784ae009a23cc4791f3134ee03f8d8090ab014c42a47fb8b4a1fea69cc20f1eb934d6247850509c534ce1de83f08b971a9c2e546af884216c43574d118b421852647c5a5191d343e1f681030385342e32985470881341677a84bc97770df41fd4bb997762ee42c84d0382ce3eea0a3c147036534062dd8155036533c61e08150998b169c0ce4cbd891e14142604cb5991a1302089c4f5022532ae0a981ae994f1fe4465879c991b32342714c9380a20aa2648c5072081323e060819c991b3d3403c84dc985301c4122809c898b01742624c1780a210a2608c6231f2d17662ec87aa981701ac2304c07849a))) (q (q (ReplayFast.packedGroup 6 0x113c6704777864e194c2a387769b5318942104cb9874a0e7419046398b7218e40d94cb387c2377a658ccb91b5232cc1168239196136a665c823b046232c2659ccb3046636a265cccb91b6608a411a8cb09b67381c1158cca9973370c6d9822f1971263627b84eb131937be6f78e11045a08e465f4e11996e08cc6d84def9bde339c1158e108507063c1e78ea5050607bc78e506d8c521d42835c3cf009a01446ac506983ae09044c08f6e9d7739dc75d5067888217d420545478a8e0c9a832c5c903a1277606089dc9d7f166475f506389ee2cfa830c5f50bd21d4282fc6c70a0e3b4a82ec57d09b936061e08d811d7d3a6667883c11d312af627b84f31579416e2798a608e2f030c38b5059835600a42bd81268cf316e41f08678a0af16242735055863a1cb46fd48b587f622d441c40c78782031a723ce4707f537ee7db8dfaa0a7354466481071a39414627987169b4f005c6d34e5389da394a74dc7fb1d363f32827c1551f923402381c7490e051d4e1b781848dbf18ac3a940238dbe008c3024f2d80da3cb404d504d88863a7a3f1c3dd0fc53d0e0208f42a097007c00c81049b1b3a546c6859080472e1401181049e2f0f041b282ed1d0e3c5a6dec3d51b79174e06085d3191d412621d8556a033406480a503f8086406281bc103039d0bde1dd82f6a06b059c60b503382ca10f4040503187760fda817c3c10f3940a628d8590a04f04dc17b50259fca0d4a78dc6531e35408627781169d2704dc749439b84ca0f0c1cd50198032052209cc13905ed405e06981aa8ae315c43ce41c186e236b40e0501387ae0eda808c1230b211f8e1b287e2a01f18a43ab4e6f8c4e1b42381c3c51cde062236fc0210036041232ec6df0cba1c0a805c7670f091f761e687dca0071cd428e82e89feb0b941ac434b8af20d2a7f8c51f0d293f2e00f801101b905d63a5859f026e05d27ccc3bf07ed3e0621984889d1b0efc7464e6f827639ba7a9c04101b93c9e2f486f48fc31f841fd4f07891e0acc7a98fcb09c51d1e39687728e7f1cfc3a385e69def19243024e9d8b5e1b0c6484e7b8b5e1b0c2478f269c671d2429448258e5a1e7c3b947f99dbe39ec41b856b1c651fbe15c82d08f831fe477b41398fde2092097c12f02721f0243bc62103f51fe63fc88cb1d391f8e3f188769def169c0e04189878a168409d81888fbb3e043ee83c69afb0f946be4ee58bd21d4a098c05302613ab61e08f0707e139be75682f69b9b004400c80989a1b012c6864d4f8042004c06e4c0796261d9c5b74a659a36331c0838d4e8d53301c190421b9b9a0fea058c0b10f6505767f28ef701bd02c60ae82c7016105763d987af03a216cc1e98bed03a206343d787910b66073c2e38e950162305c0a686ef1cd2040c7cc821b07a60fb4752874d0e9e1e847548e6f01ca340c0b1815d04e2158c01481410e4e06ac7bd81730d520fec41c8efd14ca0612354c6a914b63b9458d4e6f871239bc1d582711f7a06ac0a0813f0e4e0c22737c6ef02060fb43938e6e9fdf0ef41404fe99aaa34940838ce09fcf0c74027831a9f7b06847de4fe5802e003406f44a58a1619a421a8484810f1294043819a9fc71bbc30b4fdf81be06aa7eec26305813f662198ec98b863b227ebcefd0ffd3f5613884749c2718a42614e0186323edc0fc4dab8c4e1b4a660c7951fbd2fae37886f30c092b3e0b1815d00512aae3c98daa8d53022c52d454d914e010400b80da8163086c058854d07020b2a034c069107115363d987af03a216cc1e98bed15562b3c66080b106c61ebc0e886a9166634cc41c87c5106e206c1de86f704ca0e2411385b307a60bac39c8311035602dc2a6827d0c2600c40f288031126023458987890f0a1d9433346a995562b3c66087af03a216cc1e980b106c62ccc69988391dfa1aa4340869717d61532354caab159e330405883630f5e07440e78b331a6620e43e2883b0fbe20dc40d83bd0f6609941c482270b660f4c39c874d0e9e0c440d580b70a9a09f408b810f03a6039c4af8b1316ce380427787850d521e243b285ca97d702dc5f581aa9c071cec3dc46918b620f4434842a5a02a229c0d541198e5a19fc3a840b38ece0462058c7b303a21ebc2d983d117da07440c683d10f5e1e440e782a505ba2b3c2d9821b1556099459983df077a3f3441b881b1c2606ac0a0813f059608441f58ea5076e171c74a802901623d7405988cc8163171c1f58ea51c0602c46eb8fd38a3a1642740c3d102823a02152c1d107a21ebc2d987b3054a2fb638e868097d704a40c342a5959e33043d781cf15562ccc7e688390f8a20d440f883706fa0ef413287b30e721d343a7895d12c22c4c3c2876716de17143938715040a039c0db82a506620cd45f58bed07353f361de83f69f97140c69d4fc98ffe3bf40c14fc79e121d427e0c73902523a4a102c4e309c212541024fbd9f6e12ac18c4fb7863218ac18e41bb837623327d8c5c709c213740de80b09f5f01f40b84e1387a202dc0d08e129f5718ac3a8421187d608426bfc2dd1afd09fe18d83b703be098c13f4fa9879605427d1c12102893e7e2d786c30d013e7600f81448d831b041404e6b8ce639aa0b5c07502d53e361bf808b030d3cf603680989e4f410425d8f0b809a3d8a783ce870c7d3bd624e829c9de713e408b4ec19dfa0602729c6610e09) (ReplayFast.packedGroup 6 0x110c1278b9d20f3111c29d8b8e911f307c5f78c37111e311283bcb9918b21124625507398961144634506b89923122834c4430a75416e29d8c46978b22cc5e250578f0230ea461c46d0a86230a7f8c7950f26075c202862d0c093ee662d8c4d08922e7279cc60d0c16314a79ac445093a184479c80011e29356637d868304f61ac2686c30d0eb51ca631b87288f3700cc3088fb883cf18640f34799861e34323c6c28b04ad106e3218f3483cf079c20d449b8b5a06aa1c9c3cf03d235621a6c7430b461e3428c85b7069a21e443d8869118214943cd87990726126c2bb4fdf87821a9414f8fcc860f0bb43a58306906701dc41945518aa213827eac7cb07f53e2e2d28f8a9f6b03ec7ea42e785ce3fc2139c6f104e515862e18560930301d44c04faf9f263ed2754c3bf1d5124862a18920956b0f7c1ee8ab49f3717dc2fc8df49e3b33542288ce69d5340b40ce41a58b9206940e74e7d8b0a137a2dcc5b9130939ee1f08d009c7b03ac71e4e118b0a37be2c684e29487170c2a9498b8b02415a490c07d088120a600b800d01b51dde32b86048afb013421245519a8e110229ec37d13110bee29e8550834b1c540d242cd9d52108a111c60504de0bea0d2c5c9059a15a40d2822310510bfe73387a2844706942e38617059a0bfc3bb82230b921ebc36287230e4e0b2416284e3098a15f470081d1124232c44c58e591caa35546708e0f1c760a8c22a8a4292430f3c1458f9a90531c9c27047a399aa39ec67342ff8e4e088c2e385c90ef21ebc0d284e30d8a15f470082c905fe0c441e7818f071224840e842cd8b92069411185c70c2e142c7bd84e109c615f424a850b0f5e1b1470090770e9e10a439182cc8abf17a422042238e3a06942e387150e4e138c24a858d0afa20a43918223031e17243d783d31c021d3c3a68def1c221e8c1028f7b0abd38460c78e111d4a0fb41654def834a171c38a861704461c8c39385c91bde0742700c3d30d0137be2e384e3092e12542c6857d09c220a40c783d10f5e1a043a7874d1bde380460b83ed085a01f47528df5040a06ac69d8ee102b938061e882cb098a098473e83171fbd37be2458f7b20ee10a26bfc3a5073a0c6a262c33f1a0634ea111d06507a2171c0c781a505d617243d787790b661a0474a874f0e9a0c4418781ab016e1c5439187270c2e138c2709051092a125c7c9822301be004c0159077009a08147bd86531bde131416383811f5e380478e89c309d635fc72a4f1da0b6042c78e505b99c233ac65f82a3157941662e8888789520fea262cdef0596262c14c80071caa383c72b8ce1098a184c4435051803e004406f41a58e2a069281bc5b30d013f1e3148fc69b8b16142c684dc9aff338435ec4551c750b7e0c78d7e8507013480d41a58b92073c16f87270b921ebc3628779079e063c2e380ff037a218c1418ea503a2069414286bd1b89399e7338e410892393a7d8cce11e3b365c0bb8d6e9d6b399c66a8e7b888e3372733c44f08aa38da6d1c3d11bea399c82c498d99c2365c0bd8e228e6313dc2798b408d7b0f4c3c8818d0b660edc17f868085bf0b7c2e486bd0e3a1c9c3d7877907a61cc42e481d107a617242b480e7031a073c2e380f901fe06f44318ea51bea069405b8da31e391cc62d78e7b0e623e7a4c5c98d20b6262a0d2c3d30f2207440e785b301f206940d54777841610843e98629063d06960d28e951be91af62e482df0d7a089c1c087af0ef21c743918727058e090c12683d30b9215a407382eb039607440e781b70b66171c07c80ff037a3a543408ea51bea1cc417f81ab1f6202dc7a58777005638066d18e0f000e39746cb8e550646183c4434da39b4613ae4e184eb1389368e82884f716811af62e48e0089b30f041de8a1083d707ac028831e85bf172435e87af07a61c7428582df0af21a043a78673091212142b18f51091e41cc214437393e22c8c06089b685bf17247c986bd0a1619cc245840d086610d403c84d909a6101c163871d0b921ebc1e988b103a2073c1b98e5f0b6603e40de801105be04fc28b851f0d021dc439c906b063241a481b8da29c0b364471883351c09368e75a8da30a4a21a443d85cf06fa1f32835c36307023ad481bc5951b472c345b281570ece368a75aceb50b9e16dc3e68b6510c30fec292886110793ad643d888510d21f2c29283fb16513aa6029906a9c0340dc16546bd8d7a0f3c83c850b1d5215e42e487af0d8a1a043a78723090a10a42478ed31d6a137235ed06520f2142c75485c921021214285840507a215e43d786bd0d020b2c83e907f020203ec70050818e3241e42858ea907a215e42e487af0d0241f40d58f4b091e13742e381cea0fb0f440c6830520f941fe1e8818d05fe41f60e781031f6141ee0a58b52a0f317247549073a0e6074283bc013002a41d61e9873d0d0141ce285857907a205040d5804d20bb1c8c24245798af24172754cea920c938067338e009d530f4438e8433086a136426984070b9241bc2d983730d02009439e8ea90a4209bc16550718b5e12ea6ecc2df1bb11af635e86c3085137661d782e11bb141be2e487ae86e706343d78e5f0b660dcc3404f1d99c235bc0be8e229cbf06343d787790b661642708c1d703b20982703c3e107ed003e007800d02092c662798b189bbf397c7134dc387120c7a6d9ce491caa)) (q (ReplayFast.packedGroup 6 0x1e442ec4c45805e027a12ac02f148209545ce84431efd29060eb862108bd09562298443005e31ac63b8c4504aa2fdc3bf8c87203e30ac19a83b3075213242658c8305822f2c1518091148109563bf802f07520ebc1b088ab182e0952622c5431a6d20c680f88311a752f3e2658bce97fb204c61e4bf3987a30d46218bd70dfe3772447c0331bb51dde3ca8793080e1dda017c241005d15162a28793049b19543b8402f849a00ba3bfc7930e151d663c98dbe8e17194c2a087708dbf31843be8c62885f115462441fd8f261e440fe4317861e1d620fec30f0dbd07b63858bfc805f09440fe81ed005e1e543c981d7085e0c5c20386050c5632143bf854f0ee11dfe3bf8c86862f09440fe842f1fe230ac127822718b63ee418b84618f261dc43b9852f064a223a217c46103fa0944615802f044e17dc2f483170ca6193462d8c83178a1dd4192842f177a21bc6358e9f088634dc63b4bef888641fa217cc8318b6093c1138bef179610bc221844d1f72038c6354bef8516012c0eb80a9159e037c6e28505039d2f162a28c76862f07f4128846103da321c3c987910efe321436f8317144b05f45f049a38f221eb2447ce91083511860fe824f04a22e7222fc7950f26101c77b41fd83da00bc127845f08c22e2c0fe8b8e8c83012c1458f4a83fb093c4478b911732150c320879303f9223e31b824f044e111c3c08ba5111e3b343c18b9917fe2e8c2a28a251741223e223806b20011c7e38f8bfc90ab18ac424446188be07b401782270f261e443c087831f561182429c7950b1a0ed42c2857f18aa311c2038f1a8c8717743bc44618f261e4479c8c7d193230c42a2903b00ba1dc464a865318c2118463884b98e4e176222fc1ed0c86117c25c877b8f0631f225cc62d0f261e443ac831702fa2f7a22fc62d03da1e4c3c8845f0f061d44618445f8c86117c7f8862d03da1e4c3c8877b0c9a1d44113862d00a610a429d847109721e0c63844b9889e34244488783192a1bf443788bd178212e4645477b88be190c0f6877b17e618b4424c7930f221d423bdc44f044e3f42321c45f0c5a093c0f687930f222e2c32187511fe2093c1138ba30c1614ec2388781172a2e94605864d1741190e1278b9888bf18b4202824f03da1e542c683b50b0a15fc0eb845f17223c6c320c7811749117e22f86410c863172320c45f03da18b420287950b1a0ed42c2857f03ae3c6c32187810005117e0f6864108be161431681d7080a15fc3ca858d076a3c6c3c08c7e8c83089c0f686411fe218bc0178c2300ba1e04631877b112220fc7d3832518b215143ba477ba0d222f2320cff10dee2ff43208c5d0df2317c326878118c519067f8862d080a1e542c683b50b0a15fc0eb8f1b0c9e1e0464b86f9000507b6017824f044e0ea41d78b8d183e07b461a8ff10c8230dc3bd86490c9e0d6461e8c4110aa3fc43278c410c9230f4317805d1092214a22fc45f0a75214e7f88649187a41a442946418c82094461e464183da30d47f8824f171a307c02e844f0c824004429402d805a04340494853917a30fc321c71d17f9190637b8bfd187e1be437f8c411872193462287910bb2415a0f6cc1f03da30dc1288c3d0c1a093c5c684490c8601741138e8518761e4437b8bfd187e1bfc2ec8c3883db1e543c981d7080e07b461e86211ded07b660f802f049e2e343bd8c450c820ebc1d48359080e089c22a81ed0c9e31044298ecd10ab1bdc37c8bfd187d214e02e8849912220fc104845d05322f120f6c7950f26075c30281ed111d1dee3c9854f03fb194c3b8402f849e089c3c983a9075e0d5c128802f171a307c61e8bef0c6e21246228df703fa30d442a8853186e194c3bd8541187521563c98ecd0dee2ff44569081187d214e31b805d112220fc78989a3111107f61278b8d04a230f46fb805d0f2a16341da85850afe075c202862d1e3630dc8008ff10c9a31042c281d7080a15fc3ca858d076a18b478d8c3700a6093c5c68251187a37dc11387930f22214c62181fd03d21b7a429c6370c16302c3338c3b18721be44298c3e83fb21541d18791075e07f482a4df788aa113c61a8c370ca63fc2424c24f005e2e345f78251187a21243be8c4303fa05dc5eb484984a200bc61e8c1f044e2fbc191883f112218dc1278b8d051a212461f84571bed223e3c987910efa1b7c621484984a200bc61e8c1f044e2fbc191880f1d6e093c5c6828d051630fc5d88849186a41a43048c1f17de0c8c41f88910eba18dc447866720d6420637c8c40909300b430488489b57128c78a402f84a200bc6d588130f0200ba83ec715185d2ff63ca879117f941ae3278ff120d536ae128824f0f022e725ffc7950f221bdc37c8b9f17fb0a346d5443189922e82017c251075e0ea41ab824f0f2600bc2188dbf174910c65f4865308612fa620387950f26075c302862b10262fcc3bd854117d12fce3c18c9897d31e4c2c2858b0ee61552409c17b17ed00be1d783a906ae093c017881290af113c22a8c4690271e4c40987731749204e0bd87930ee62ffa017c24f005e2e2c0bd8be8805f093c017864d174a10c60bd8bfe805f093c0178251075e0ea41ab865908620ca45fb85e90f261e443c1875117f910c63178251049e089c7d3881310ae1dd4297843117e605ec5c84431849e10c4221907d089e41fe29d8fb8a0fb) (ReplayFast.packedGroup 6 0x1c2443741f3935600f4624878d00fa00bc3c881f314d2298435584a1147e0a2c5d941f3807a07b4626863500fa26ac624842b090212140f985e90c56083462a842708c23082213c129084e15145f9817917e1083601e81ed189a182431a807d1356312437f866711221e34215802f0b1a16143c8820d10de30840ffc0c909bd07ce0f6803d189a07fc0f98c54841b3c4c41f83ff03aa222420d87690f722a1c34d8a7683ff00f40f68c4d0c1226ac62487950f26075c0ff86050caa19346108c0b18a107fe4d581ed007a3134304863500fa312437f866711221e341ff802f0f261e4448088cf11f21a6c3dc873b0ea2314a0f6c02f135600f43108c490f1a29dc25080a5176505ce215870d1b8900f64d5878d005e07b43a5803d0c4207b40b989ab0f1a01f401781d710921e543c9879118e229d429188fd14fa23ec35186050cd229ea01ec1ed02e600f44d5878d00fa00bc3c881ff0c56215c31a820d18e2148c53e8a6d0d463b5a106cddb1d56083242bcc6b190a12742918a6c83ff07b44d5878d005e07fc635874b893a29da0ffc1ff03da26ac3c6802f0e96127437f8a728e9707b44d5878d005e02945db84a314ed07fe0f6861102e600f44d5807d0f261e4437b874b0c6a199c76b88930a463adc6ed81fe8e971bdc0f6861102e600f44d5878d085601f4017879303ae31ac24e8a6111f23c542428847008a22740fc8277200a352464141ed82e626ac3c6807d0f2a1e4c3c881ed18da189c36886f70e3231ac31a8ed70a4607fe3a88c7083db05cc4d5878d00fa00bc42a81ed0e9607fc2918a6311f6275c42b8c8093af00bc3ca87930f22075c14a8627177a181433486d08e9704a401783a30afe02dc24f81ab14da04d44eb41ed93561e3442a8173005e18d43a5849f10ea29b437e8523192a07b4645474b82e626ac3c688550c6a01f401781ff0a4629b476b84f5131d083631a86ff1d9907fe0178c8b052a2f020b9c02f0e96013c4d5878d085601f40ff8173041a2edc525848514c2128c20c8c6c949700bc20a8c710f222e9c5258c6c974f18843ca87910e321b42106c02f13560a541068c6c94eb1e445318a538e8629a2106c9ab0f1a10ac03e802f0f2202941458621090a29a453086ab147d05ce0ff89ab0f1a00bc1068bb7051605ca106c1ff13561e343a5820d18da00bc20a8c710f22292e25188fd94ea1d0c53644d7807236aa106c02f009e10620ffc74b09ae127424f820d03fd215e310802f014a2efa106c04f005e1884052802f08322efa0ffc49f093a00bc20a81ff11fa083442b802f052a30fc5cf817b1f9e2fe247ec49d03fe00bc02789ab0856121447e8dcd028923f624f802f082a068442bcbb117821e0c5de41ff805e10544d5842b00fa1e440ff830d0c4e322c47e8bfe89af1d2c4d5878d085601f40178a6114da215c26b88fd97de121242bc9ab0f1a00bc3c88a750e861d2c01789ab0f1a1e4403e84150f2a215c642863511fa322c14a86270da22f0437b887491fb183431a86ff0cce224c4488eb71e263cd2437c42b1b89215e621802f11f21e543c983a9075e075c31086050c96191c1ac8c3119320cac529474b93561e340178bdd10ae1d2c536802f0f2229d40fe874317cd215e017849d093e2f8c14a8ba68e9726ac3c68bdd0e961e4c3c8875113562f74215807d005e1e543c983a30f220ebc0eb8be7063a2ffc0fd8015008a012c3028b81090a2e9c437864517c91d2e01783a30f220ebc313862b1f6e2f8c5f3849d14da29d43a58a4a8e8323f43a08a7a909b00bc42644b9805e16342c2857f0b161c7c25c4249805e08ec1188d37005e105442b8ba5170209240bc8b8290af00bc42b4d37909a2e2a684c7930caa0d243b94bff94d2298c3a58a4897df01141869018897331e405284b893571c9c2f348a98efa176445442b38f2a0acc32841ff809e07fa454c1fd18f9215e022847d1e751eae1178ffe8bcf1e4442244b989462ee203ec44300fa12e42f387ab041641dc42b870b115211342248c4891532e542228b8e90af12e422187ab041601f42f390771722311c229870b18ad1eae2f384b900fa110c29d90770f1a1c2e2ed87910e151e36017858d0afe12f414a84ba8e171c843d545e78bce12e403e8bee8d63215c5c88447171d179e03e84b90886179c83c8b908bcf01f42218455089e416a2a0cf25172a113c62b44b98886083601780a080fb01f45208443041a14ec6264335805e16342bf89ab0f1a130212ac7910971083603e84430a7608263c98c4b03e61c2c62a41f38f021df461a81fd18a504be34186f90d6101f60eb87930f2a101c03e86050c9e18bc2c2857f0b1a0ed478d877704aa114422a860d07fa110c0978b9517162e945d084cb16fe0a8c03181d517fe1c7c5cf86830dc622844548ff91d961cac1048ba3046207f45c6412f805e3dfa03ec25508a21154221802f00ae3dfc5ca40578c56189c30683fd099604bc02b807d00fe01cc5c18b8b17322e7c5d18b7f0c6e13245d08683054607cc3bf8ba483e7075439583350bce3b2c106412f8bd2132c31586270c1a0ff4206858d074615fc22084c91a120114027804b03e62e645cf8ba316fe2e845c081ab16fa130c49085410c621a0c29184a3014e2e0c5d289f715ce2514030872b025e179a684cc451732176428685688bb3))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec802403b8072311c02b805b18ba1274013803300fa184478a8843107e18841fe802f0f2a1e4c0eb803b1a0e005430286470c96029c6318c2318c21eac1878c36813f1e543c9809e80b7015c274878d174d009e02d803914822e440138277188e188402b84e90f1a01f401787950b1a16140eb81ed014a31745da8611093a135c423889d02e61bdc37d854518bd05ce3ca8793200a317c04fc6450e22251c302405b807200bc02d8b91008a026402b84e90b1a16145c4405b80ae13a43c6805b02e6027c0f68b9e813f027c42a84070f2a16341da85850afe075c63c8c7d0c4e1df478d8c7e813f01cc022802f013d05ce02d805709d21e3404ec1ed1901016e017805b013904be6ea80cb8562384204fc46d013d027604e84070f2a1e4c0eb8b9d1742193c302862b01472e8c3be8ba50efe2e6204ec05700fa00bc34186fb013a2e745c786090c6212740518b7d10ea357c4218847113a219435680cb16fe04bc5c582b1115504be5c783fd03aa08c43dc8b8d0e7607f45d140cb8df607ca051c0570db613a43c686411c210276017805b808a378202bc05700b600e404e80a318b5029e31786450c8e192c62f8c6318461a0c39581d50f71028e01c870b18b1027602b8a4100b6095463b40578072015c04e8c4720d6314204ec05700b60274051812f0861028e01c8b91109a316204ec05700b600e404e8c5f18b21c4c2ec409d80ae016c053807d005e02740fe84c9192a028c37b85e681471e440518c2f046622f44498c7b1d6e1194529879a8147407c1a4877d192d027602b805b01461324232865b00fa00bc1d483af188208ec04e873710620d5c5fd8a51065a2fa2051c05700b6132463d409d8ca61e0464b405780b6032c0fb809d0c62029c37c807d005e015c0fc8eb7041a092423281730476028a124c0a70c1200e403e81d7187608ec3338891107e0924629862b0eee214c3d58c20849301f401989c118fa18ac25c420d80b6029c0fb80cb0df218c404e805703f21a0c017820d187618243c8823b04921c9c54242498e4e23fc3a0420d84aa016a0b9c0a70c1201f401783a3075e30d401984d7138205cc5d841f98c621be4341860900fa00bc44988a10cce22f411d8295183d015e053860900fa2e3402b88930cce1e0c3c08ba304922e6202bcb8f014e182403e802f1d6e135c5be80570149032e0fb809d0c62029c37c86830c1201f401781f91126224475b883f113e07f418b80cb171e2e8c26b828916fa08345c04317805e0a5680688aa819707f475b80a70c1201f401780cb08ba308461884d705122eac5ea820d85163432065c0a703fa18c40178bcf01960754119805d1f4e0c9431886f90d061d64304820d0e563fe439388fe841b132c5e841f9880e029c03e87950b1a0ed42c2857f03ae08340fc8f1b0efe342461388bd00ae0822106c727115107e612a8c7e83ef027405386f90c1200e403e8c47172207dc0fc8eb7112622f46118d0903fa1b7a0fcc07d005e135c5da828b0f321d6c630830d05122f6a0fbc0330c621be4304807d005e0e8c1d78c3704763b344498eb709ae27045da817389320a2c0708fbd0eb5027601c812f013a11f462c409d808a1b6c017858d0b0a0274273412f808a01cc2348c4480af2e6423280568197132c5e140a78e3e095463c40a38e4e299a02dc03918ae2904635803d0072315c5208c6b080e1e542c68793076a16142bf879103ae18ac78d831718e61e0461c403d98e21df4639877f18d100e64d5878d041a00e45db842b0b1a16143b4403993561e3401e8173041a0a54635842b014631c40f6803918da18d41ff807d005e029c02d830d0f0630e2053c60d09ae212c2518c710f222f742918a9d128a2d4434e873b105d00e613b81731356083414a8c6b0c1a01f4636803918de1a0c37c828b176e128c6fc84d680cb01c404c4039841a26ac01c828b176d00e610689ab18da09dc0b9829518d6183401e842b00fa00bc2c68585075200e425184d7108e07fc3eb8c25046608c45ca8c39008a01945e480a7019606546c481c3038d028e306807d005e16342c2862b03da02946368bb70946135c423889d03ee09dc0978c6f03fe30941198231014507de315802f03f207dc0228c3904762e52051cb95014630e214ac9ab085637144d5842b0e1a1e54322858d0b0a1182106c9ab08561e542c6858508320834322870d08c1083620c8173041a127424f871513561e34215858d0b0a1a6c3b48bbe841b10640b989ab0f1a212414a869b1902184403e82b318560834320874b17790a5642489ab0f1a10ac03e802f10ae2cf424280451e7a0a5242bc41910920acc4d5878d0d3600f4215858d0b0a1bfc616823304622e7c61f806509bd212638a84188ed3012c1458f4b09bd1d2e78c84d68d371e543c88e6e8a8b1914230c6f5084f0ae426f4419885626ac6e2429593560836215858d1cf907ce25081090a0107b63ca87910c4e0a3436b41738c86312a032c045114900f64d5878d00fa00bc01e8c4903e62f6420a8173189a18d479c81ed17660a5462786ff0cce224478980651f1e2f1a032c065205507b601e8173189a00bc0f98bd9009e26ac624878d0856106462784a10dfe29cc38a8dc482e700f44d5878d0f2a1e4431081ed189e05cc36841f3935600f43c687950f2207cc62786270da2) (q (ReplayFast.packedGroup 6 0xc407940378c6e1e4401b426781460acc01e80010466081c31b879104ce224c01bc0370ccd099e198832301460acc103863703aa099c7fc4331807a2502191c2b30146000411987610405099e15984a9007a028c00082330406081c198833306c61e2c3c88b4d14d62c741e083f3106a20dc460826715360b0c1648ac1169609a436e8b7b0ac9099e133869d0ae21592119c003046608e460142038002028c01e82b30952000c3c88203183230bc31b805d1f4e20fc3d688910dee00e2101c001014600f400187910c620c8c02e8fa7040620fc00388910dfa22f43d6871d18290c8e15982078c86309a101c6311f4e20fc4488791007200de37b87ac800300547d980a3007a0acc25480030f162e545c58ba1170e2de431b86fd0c1e08b401c8c0b112622445c88eb7100620fc44f842f16fe01e401b80b701520c8c000806703ca22045c18277085a2e94101820716120a647a682d102ce1c742208b9f0bf23bd44c0804d171d080e1e1820306660b6437086850d060fe2191c003170e08b431b80391126200c01b8079112220fc30787291f4e0a6419287591e9a2e9419181b7170500de0018b870f2a16342bf879116fa00dc0f18881173e09dc38e84090da510be15180630e51028e7f980a2807b3fcc01e80a38c8631da01ecfb3007a12cc051845708a22e3a051c42f172900f62a080a308ae00f2259c7930f2241b21cdc39b106d12a63c887150f5911b6001860f0c16306a234cb9908ae31a2159c4690e2a0aca234cdc50486032a232c54118d62e742268c5a8197032c4554443a07a1d52218c07306a5109e1d483af0eba0d6478844199bce06721e6c3710495066609a8198833f0f34062819e87430eac1d0831888131b5431284bc880f0ddc1be8a46880b056c8078680876b00447b943358e5a3fd204ec09d066a349424e8d20866b12842518e3a813b395c695849f1c85005604e8015127102962e487b2802b0cd447780a512d60df42cc88870029079e1a485d0814b23740f385b50692173c2e8859709d213ec4b280a512990d266bc8884802b005420384090b9e17442da84e909b90cd62e48dc6865b1c3c2e643178896115c66842cf86fa3aa204ec9610bba02720fcc5b303f1005638a801483ef0f847e6401583ee16fc2e18563002907de2fb85fd0dea07dc2048407084d07de00a85db002a07dc4a18503059d0c3e09a8f8a859f258426684e90db6174443f87c7059e079c0e842cf89d225ac4b2894d0d461c02150c6b11f71005604e81d1013a005426681e70f6100562fb85ef080e101400a84830902097433b429587c23e62144c17d1ab909561e083c6849739ec73c88088493113c669423b82aa18e2106c4a907e902962d780a48413062414d852883ff061c77e883907e907f673d81551f9107e60a481aa83ef110c2b441f587b206aa0f9c3c1115d07b63a183c10541079e3c8818d0b663a52097c3c11a8904460a681770386039c08840a58812101428a409d825e0294392812f014a1c3404e412f825e142404e85bf080e102426f85fd0bee175c37a81030f5a1e4474a818d038d04be05285f70bde19d2053c3bd115d02962038405002a027e2848480802b00544a1401d8b7a154a00ac0150886007404d809f080a101c0538e670e42101420380a7014a399a053c09f014e1c840974173807e079a097c407080a1e8a053c405080e3ad467380a58bde17dc5cd409f880e101404f8cd519ba1114670409f880e101404f844d08a638da04fc407080a38ec2248e48813b16fc431409388aa336a03ec2dd079e0b3a02dc7f310d6149a02bc739025203f2029c0411b69012e7ce80da80773e7412540398c1e199a019c4b30c461082013c6891e4e1b42001c0270006014c3168ed0805f415c63f402780060cd445b4003805e015c2748039000622ac03f812e8007000c01c8a41004e015c03e803b189a00cc308849d1e2a211c432804b0f2213fc28085c90dee1ec2025c0391482009c02b84e90f1a042c0868bcb0c822ef201dc03b041200e201dc05700061bfc01c802700fa223c75b8893117a00ec11d8c1f03fa30c43be8c270efe30ca01dc07d004e000c02b86ff111e3adc44988bd093a13a43c6802f14e63b34318907c800700e45208407004e015c274878d00fa00bc3ca879303ae000c01d8c4f190200cc24f8bbf0096016c644864f0c0a18ac645809d185a08cc02e864105162f340fa810b01261f3c75b82890f062f8c1868c3e813b00ec01c805b191200bc03f8dd480b700ec02b803900b630b401788ab0db613a4065405b8076015c0018c4f093e2efc01c8a411902009c01984e90f1a01f411987c30c822f3201dc05709d21e340f640038072290402b84e90f1a027401380830072290402b84e90076122c3c6802f14ee00e4013805709d21e3411d81ed187e07f43bf8c8b0efa000a01dc0391482009c02b84e90f1a01f4017858d14c207b46408233185a22ac32b807f1baa0ac42a8403980ae13a43c68039007607b462e403b8072311c01d8c5b0c1a015c2748027010612141fe878d00fa00bc2c685850f2212744478b3f12762984421823b046630dc61181fd03fe318462f86830c62380a01dc0270072311c019805709d21e3403e802f03ae188402d8c5d0c22127478a8847113a00ec13b80a518be027c37b8eb0814b) (ReplayFast.packedGroup 6 0x23cc0a98d7d035e255c0738f69127e157428482f388660bca1f7c0dd038a24d425c873906fa0fbc3ae88b487df24d406e846106fa0fec41c8efd07de12e41ec85f103b2180c0ee81d707f20d740a687571d120c621fcc0dd08c20fe426484b981ba11841ec85ab0026009434082d1052207140d584b907f2052225cc013004a07740eb831b029111a61e982de87730f7c48a40dd838e063c2ef87a90f22004c01280dd08d212e475283b907ae0f4c3d2814309fe23a469388de89ff323c3f88837177624b4482891709ea1a9c0998d7089730f6c4758e8d126903760c787910bfe17e400981db03ba008406d80dd07ae0edc44181bd1a6911a60e38949031e1ea43c885ff0bf2076c0ee8cbd0f4a0edc1f681bd0dea34d2159c3bf056510b60ec81db08590fe61f7838105a505161e7831880af23ac4b3805706fa140207ec96701fa23aa02bc96711d603f44b3814500ae23aa0a2c96711d603f44b3836311d617c400980250c0605143a882fd09fe0fe202bc3cf00ad03f625c846901f90bf60ee81d705f9109e1c0842680af07740eb831b00ae0c62280c90b09ff169c17888d882eb11941ca817489f70f74104c3bf0411135e05f819688db0f4424d446988d211b20fac5b303e913361fa82930f0d07e6009802503f113262f886030ead12e63a2874312310d961b283fa896720dc11ac7f1118208d2254c195038d11ce1f088f288cb1194176446d91ce04cc48c4469826a04dc470446591961f2c8184461831a1e441ec8ea4889f32cc1fd442f873a0d5a216c3e90581109e1078ee08837030c06089de82fb106c6568d8f02fa356a20dc41b194605ec6b5441b82f205dc6634409816226fa1fccaaf154a052c4ef4017802e003406e43f38b8610cc60043b187be3a6a199c3e11bc638f2198c70f02290a7e1e0829f07ed0ca624783d90b661b3c0d180d91b0a1abc75743238866290a184c7c9022d0c1e1df837d041340b411e413b8b4204ec104405d82aa35a2018c031045601744b98fa685e737b47b842f19b5a1852159c13306e236b40cb42a18d12193c01942678782381a122c5950b9d08de20f80d5097908d666288b9016e08ce34b8cbc825f0f040a88e87025d088e026815b085218a43404015802a088a118c01520e908b600a8da2840f00546fa4205802a2b3a101c01517d5078600a820481ef00546a440f3802a3d72071c0151bfd032e00a8dd681470054184406f802a03da035c015112d019e00a83b080bf0054374403f802a1f6201ec0150d6500e600a873c806f00547a04033802a1812014c015005100067df8000805f167c183402d808e108a000c033005a000461d8039005e10b45fa817b006d00e63c985850b16231c017403797321e4401b803c806700b432d8001000601bc01c8261007e11a46138c3b00be2e6400183b30b1a0e8c2c2857f075e162c22a8c0f18fa312c314833d0066038c18c8bdf18f20a5c5dc82ef04f628f202fc0030cb609845cc8003075e0e8c39c831b00de113c6078c59006201ac0f08067100210b441f8db917e900fe016865b0002000c01c826100de00fc4d1871d0e4e30ec63c858d0afe1dec19e8c69189612ec02f403f805a196c00080030072098403783a3075e0c6401f8a48807300b4001858d0b0a15fc3c8858b0106268c38e872701420b2407980cb01ce01b480e89bb1d86130401c8ba9000e30542508859167e2a6465d89f28073268c0658001005a03cc036901d1376309c31b86f700de183c01c8893100615fc2c687270e3a130400183af07460c64101802b03ca00fe051803e8407000c1d783a306321e44211881503ca1b6401f40cb8196268a079c72720e6011c81e80cb8b0a1c9c38a8dee80df000c065806f1809032e00182370462300a051c7910db101be11b822d183d01ae61d82f118f9019e1d783a906b230ec6138c7f0452213a016c02d0e46268a02fc49d14c100fe001803f180a306c1798bd2807f3c8c17882f517ad00b60018c13000230f41d483af007e2e7411a802d04c230ac02f806700d6321c1ac832b14ad01ae61e842d1025017e000803f005a30ac0018261187a304c5ce823507520ebc2138c8700be10b45fb83571a85017e0008c3d007e00b4615800318262e7411a8261084e321c3c880370f2a16342c28dc50e2a1934230402d973a2ff40168d3b0a8631da016cc3d173a017c01640678f2200dc232405f80060e8c1d7805f00ce0cf418d8edc80cf289461e405f987a0474512402d973a316c02f8c4d054205f45f0802d1f9e2ef2016c003182608d43c8802d006e31aa016c4731e5600b201fc001007e1eec0018c13187a30ac1148f0d0022010c0238be1189a2bec400883f00ce01bc5e28c871e7e01ac0318c5b1796230c63b4067987a000c6098c2b04520ea41d7832506b222242168c5a807f000c6098001187a0e8c1d483af17ee028c175831b06320cf40218c4d1852186401f8357185608a403381e5100220fc79f888d190e1d6462d40a38006304c0008c3d01460bbc5f08043207e026a051c0010f762fdc61e83a9075e0d5c615832915ad00f61228f01019500de3938844800326ac00180a30002183c304846d13723052000c001056600f405182330406081c192800304ce00dc449889110063c4c19180f318390c8e00187590eea14bc20d8c0901e7))) (q (q (ReplayFast.packedGroup 6 0x257a1ffc13707fd067e3a1819e8aef0d4c80e81f48a5710f404d445981d6044a0c5c18b126d0ffe3a4852a8317062c4a083ff0f5225a40acc15912a50ffe4b188db0cc20ff41ff84f908b115c600085908acb1f4c1a8849a8abf108c210800d0abd11661be84591faa217226fcbbb1b963da2227c13703fd07e60ab81f8833b096c12c848a831706740c5413b8e9204ea0cec19d12a60ff420185a1026a016c136418b831623d40e288ec8803352c331808b03be08fa187c37d09660fea0cec19d11a50a6e14d823c833b0674498818b11e207142c988e4833b062c478819d061e1fcc435892907fa100c2d08570861f24a4200830f124d10062d58d11120e06643678d66833b0714472418b926e16d42ee81ad0a121ea40c5856512b210cc0e3896311b615944ac83e107fa100c1ff837d07f6113c41a88370ad639dc43481af029a3b246db89531c92149c27a81290fde36f44a5418b8b6a17743d4896311b616fc28483fd07fe039c0c588ed06fa15941fd8959107610cc1f982f30f8e137c270894b092a1b6c32684f51c6a1c0407e8697068d062e46d80e70bba0f84284818b080610041df82951d1a20d441b894b0fe20fcc4ac85bb12a616842bb819d0212319a2dac5b512d115962dd8e7b0ffe21cc2b245b5926e0f841be8e9912a5164e0a589288b0b0df474c415987fa100c3a1859f1e4233c20a3c76707ca05640a34571826a149a2b2c40307fe055429945459b1203ca296c08b06ea061a295c52b0ada14b2037c06f0385150605889b28a2b02c44e6421185ba0e047408211005112ae16e82bf06420e042554501a0c62d62267c79d0b4611ce2cf8b5288bf0dfc203442d93f641ec5af440988560ee62828dae85fb1adc019402f85da00bc464857310da091215ac5ab0d0100ee024803a845f14143aa422b88122b8a114c229199208ac6e04229845208bc65b42a1809e21da118c26b0581006e351801a845b16fc2828f6a840f093c55f401380260a82102c01308bd005600980148407004c11841e1802608b20eec0131b19076e009820683b3004c10241d78026080a0dac01303c103de00980f681e7004c07940e38026038a065c013019501be009806e80bf004c02f403f802600fa01ec013007900e6009803881fb004c44c4033802600ca014c013005101ae7818e791ce500860628dfd0ff5006e2d1829e802724d401080fd0dde01ac23988d900360f0416283f7106a20dc73b87f103ae23cc4858d6311d6004c4ab85bb1afa06d449180e70859004e07e8507091e00843778013056a351a0ebc90b11762522035c1d903b60fb47ba40138b62063424785f90be2004c30181dd1ea2000403581a720363ca200dc01b12cd03f600d87ac8043006c01087ac80af39cc0a98de88043008400d8935122a259c1dc8edf106e1fc446080fd00ae25242d18d81053e1ce434b81d703420bf42a240fd91d63a2c31f81290e720bf407e405781b21b1c0eb40238e4632c2010c51501e2236416885150026008438a890b00ae037c4ae86030be217fc2fc80231a69015e16887270e3a1c5428a801b0a02015c30185f10bfe17e401185ad0baa133c48689131176401c48744cf92ce133c648894880af015c49a4515802600842a085650a2a0b444688905121a24ac26781c5124a238c06d85a90a26329c34b90408acb006c49745418a2a15022a2c91d05da25422a0c01b0a8a150446a891101623b7c48d883711820bb44a74545838a015a2a0c057038a256a28ac5c90a03006c3d744ff8e8a36020f6c37b03d9132677e8d8683af076c0eb83d5052d12de2cc829e8037006c46c449187da009217dd01f05f5018608d80610015118612185931aee0e2a20ac7a118210fe617184b6810f1aac043434787b240da19dc3470676049a0f1c4a10c26078c4028d58879b35b40bb8cc8846f16c411b43b387760f320ccc5a10331067e2d2819e8127114404943ad80863622033c3a700cd0c4635d849082bb369c0ae41e18b860782166cda90599005607b8014841b0eb46ec41f987761f8a0dfc2b11e0d02ce1b780b283530dbc6e840a38bf2028a0bec0ff2065019e1d9806682870b9434a410587b2068c36780d91b7a10546a540dd841a173a012c7912025006e06e8791004a0f5c00d81cb1d49006e0a183eb037206f40df81f9035200941eb81d90026076c00d81d70d8a0a5c16487150e4e1c8c1888105034202641c48cb111ee13cc0be4311a00e353a0d4c0dd12b904161eb81db03ae1b3c06c8296804b07e40098021004a037c06d81a708c206a400d871506220ad40de810486231b0c2838dd301ba17c430184e10ab210140d280b0804b00940fcc0dd0f65009674e8025028703740e74025828600940ec81d707f211841ec81f507da0b44391826107360c440fc439b87b216cc5f6432f8b361fda0a1c0dd03a20b2c06e880d08c1009606e81d90026006c0128083208613244a484ff0162242448d8143018611841ed892b039e0dc41f581b907da33f468a8baf175a34cc48f8911065e0e6a27fc0dd09e613fc08b87df1076074406e846107b6073c1f585011f9a24d2280c9051ce6240a27fc0c3121513260fa83f981ba07421f7c3c5191d03763d4893501ba11841f783ed07d20df41ed83fb106a20e473b8efd07f112e62ae86ec87f3180c2fc87731246) (ReplayFast.packedGroup 6 0x8fe0e28b5709ea0df41fd883b0fbe216c3e382cf168e14241978af116ca0df41fd88390f8a3bf441d8817106e20843a481370a4e22d411f82f903060b5c3ae8a8107d205341078360865f0df41fd8837103613d41ec81c5031a1e4417c83e91d1e0b7455483b7077a098c31f42f9946a2c3c0b781530bba365a167c4f50cc2394c04682450946116a089cb7116ae272c59681130c723a345014113965a035c31c8acd139604540e28a3501d625540c684f50f220df402b83fb1c8e20d441d8085011a022c0448e770fbe1f1c5a381af02261974284814f01760f1c40785dd1f4e388c2308e0e839b3c2480740d796de0b3c0e682cf01ae0be459687b3139639a45668a03065e2aa2167c1150f660be40e782798d860d1c1ec818d0b5e141c648848f0b8e374c784862901ee156420240d78f66045417c8b2d13960b1431c83290d8616bc64880d7016e0b3c2cd8278859f0b3c4f0863513a90c4618880328c6b03ac33c4633822e020c0d242f9965a272c31a8b5685b73ed4014429d81a600a213cc59513f907261b885270e9204dc13c83ff05b60b6417c87891dda18cc14e81c90ed519063a481371a0918fe06186a7050114b63998123081508fe1bb808b0cc614b411f82f50f11166636586b90065149e3a4813705ed144e32f86a10e09140e2f68c0c82eb140c320405787c2015a0acc1591cfd04565b98b2d022a05d455482331f9a20dc46083c102a22d920bac175022a2cb44e58aa9038a2eec41b87f11ac6280a259c59f205d0c3e37188a30d2905663f886b0822b272c0ba8b2d022a056418781c7061e305c161814d096608d441b863f07f512ce4ec808b06f20fec6dd8838880310746e943338f263b8a187c1c504660f041fb8837118214147698697205e167c5b241fb809e07ea0accb2d02b22d5c11985a308023602119c3e11469056608a82c502ea272c0e28598822b2cb40ba8115061e08cc0ac8acc854f0df417841598b7e056428985a9155209944e58edf106a207c24783df0666323436d82a701d6199a199c3df0782324434b8333053d08ce1878115165a05d4259852704662b2c5448fdf0b3e2b1a119c9cb0c86272c76f8835103e39dc24785050b7e149c5538a3304ca03ac71e82a70ad61b6c14f8c8d0465190e293864306fa3a6455146439fbe1a942cf869b145d12ce18789cb02ea1a8c5658a891082190a0acc3df096607140ac439387260b4a187c175022a2cb4356830f0a4e1a12187c1c5061e2782358c83717751ab63518175022a2cb44e581c71dbe20dc460850507823b4c34b902f066715ac2cf8333145d1a8e596811502ea1a8c259c4b31dbd1a8e0ba81c5165a0f7c0acc37d1d3227f2030c15900c11a760ac873e8b9705642e5400b82b2002a34ac1590f6d19060ac882e8a0705643df43c782b21ef208ac175165a0f1c08a89cb16ae22ec5544115822a272c2818ac307be0df474c8b4e8a07140c56641158c82149c08a868586fa3a6456341158c822d5c08a89ca8ccf0df474c8a2e822b3b7c41d87df106e23041e08a3501d6045404582c91501190634285a30cce36040e2874313f9045608a8ed5021d10063a18b64878f2cb44e58175078e10043208ac3153e1a9434d88410d2a28a234dc3c101d61fe234ac6850c83168c35188bb053e0f7c544440196aa22ec55343c788021a5429383c706fa3a645b143c78a4e0f041fb883711820f1c0a88b4e8a4f0f841ef8a148803272c32085a71396149c3ee8edf03820f7c41b883b15d2360414f837d0fe2205c1e787390d2e3aa474580b702520e4c2008a6e8d2b1a540e28a008d2b199c1e083f7106e23041e38685838a27e2333c3df0c8707144f0464196aa140c565462b997a0aa475e459994062dc43ee8b568a4f2b2c3ee8ac285db02348104245811a3bca117c5090915037e21b822e80a7014c06f8f4b1d9d05d612289cb16da2cac0588aef06e205d45b0424596e607440e789cb165a1ed40f384f3048a39a45ab42459396190427485c70c56190c41b883d103621a4460886d159a16c42cc902f0d2e374c2068c91016e3afc39c848f0782099413e81df0b6216645b282ed048a149c57846439dbe2b32315c62b13951906315905f1551149e2b983d1041a3bc4293463f86f22a0231cc3df159915667fd8559034918de24b8f888c6b13cc0f3462b89e62d5a311cacd06662cb2010c6ab004118662d781a3091e1b3c2c8872f1cda41043148ed10022102a30ac1371c65035e36285c7031e068c2d78e9d091e141c8388f090c52035c07b8015203610d47fd4105858604122f3c4410032102a0acc159032a179a308c6290841183628d8dce89f70df427d450387be3a3225ac433091e140c25a460b8b8a0634281848f07e6164411b851d019518161b881748c07171401f81c28b07160c6a345ff8c8e164e2fc867688070f642c986af080607d22fec0cf01aa00a22fcc61d0c360d1a2c9c051067a0aa41a3440382b60d1a0c5c3270ab505662c981590b2a254a0acc15912d224dc0c588ec87fb13c482c418b86fa0ff4201818b12c6236c2fc873910c2254a2fcc3d91f3e252c2fbc4f320b1062e0c585f18dee1eca0acc159126d17be28e815f027e3d1a2f3c18b03a117667aa848488ff0f642d9822303ea014423f84290c4a0d1a2dac3bb026e0dc40ff45938316)) (q (ReplayFast.packedGroup 6 0x187c75843f98bda19fa1f7c51b0ee50cf6706833d0d01050e28d8142875710cc69f43a7853a06840b0c16107f1050e3b68142874b101c2ab439389021224023834086af064476243318d16351a197c01706a50c1634786f485f3162c80183b685ef16347a88000816b00a414e80b485d30c8c2958a42856f1ce417b42978902011c244425f81a2038a114c4331b6d08961ee8a1e843f0ddc813421d84d6124210ac48f0a0e1372108cb2315be0fbc4f841f1808e38320f7c0cb00dd03460c88fd2802b0054832406f80de034401441e18912120c30f842880ab01546de417d81fa0e1471741418b62182a08ccded0ab501562d880d9091e015207ec37d06de0ddc56940f7964e2b743a18ad8805f0dbc527402786ae26a200ac5c9039e009c4e4802f138a165c4db906f0b920df400a89a9043a0eec4d083df2062037441b857310d2190200ac9b706fa172415b874d0e9e00541fe89d0802b17bc2e185c9034a005407b832f0876032c6818229036a142c07e40df85d217d444d40d39f22060a066c2dd06c1020636686bb006501be2028028805f0ca42e48460804f0f542e481cf0b8a00bc2f7802701b236f43488419019a070c1d38ed903b6020421e806e81031b3c0d1880b052d01be0138dbd005e036406685c9039e17142f786910832070c1d38ed903b6340c03783d501a607a406f85690142087c04040df804e03341f940d3839e17140e183a7052e1b1c36686bb05a6034c04080951f661f5475c8d7e81a708541218b851afe146c396855a819b00bc01386910b92073c2f780ca80ab12f464984c0804f17240e7802f0bde17141ea80df004e068406680d300de00a406580f3087a340c1d28055056e1d343a780fd0f66142c07b84e081fb15a43ea8553115a262a02acd03087a171407e838903d20c8402a81190fa903f66fd90550a36156a02acd03087a1714190831902320e2412f855b012a146c6f6817d0ea2142c2f58650804f037c2e481cf005e17bc2e283d5028207d40d5857b044a009c07381bd019603e40f781e10ad23e4c182855b0af2193417c86e703e20eac19080fd00aa020c10884f3098e2c8c166c3df1589084619885d083e30f540c68aab03e200520f0c1ef07aa06ac2bd85ef0b8a154c2aa832308760b3402a80a104223de40f040278b8a17bc11283d5035615ec0fa8d0303860e941d3847503c215a47c98d3f1eb6156c285802702320e4a0f0c3d5035615ec0fa85530aaa10f408c81e103de0c82112c3d5035615fc0fa818d058a01bc1618e8f03de08946a5414181be17240e7802f0bde17140a0806f08e215a407983a708fa1eba263cb2316be16145a9447d8bde0504065847503b60f5415b880b0e9a0a5c362859905a6025410a817c88e317240e7802f0bde050406585c9039e171406f802f1a06070c1d3847503b610f42ab85531316101e28d88ac878f10e43358480859b0f5435782cc860b11f423880548493179404982491c6908966088dc281bf00bc2e481cf0bde037c0b281b9044a1eba17cc6f5004e09ba153c165007e00dc05a4225831a07d40a082b7006e0c1401240df819a0f1a017c5c908ca17240e780df044a0be40178c17054e079c2798aeb06af0dc41fd42a7906e20f4460886d0ab217441ef84f315d60a9c5a942f99f26073c2e2818d0f2216cc23f82b706ae16442ad88250eda340c1f5875705f2131c2fc8faf065e3baa1abc2b70b661e442b4818d0b12146c28e87570bf21ecc28585611f5e0cbc06542258b921ebc2e481cf01be305c1ea818d0f2216cc15b879f044a340c1f580ff0b2a0be4069838b044206ac1ab804f075641143d942258b920adc2e28385104a15542ab851b08661d5c39885f90f661c9c76d40df8b92059c0b281b70452037c3d781b7045215a42a1847f065e1ecc28585d881bf17243d780d3070a087415b832f03ea1e7c829804f044a037c17c8406845305940af82288b2b032c28e8327148515665648cf115a101be1f6806e805f2b7c5948b37026e00ba232c32908c3417c3d8441982ca06dc01f8405806e3b621e3c0d3007d0cde27b8b18865f034c189c04303e90c0e2cc834684df09bc14b42f985921eca082c2c502090a76066829c84db165413642cf85c6009215bc303068d0a9e818883d10da11942e884f316bd09b62cb8b528403080419b4229807e00dc31b411f803200340a440b9803e047c05c40df845232fc68b81071a99035e08a80d70f52037a122cf0b1ba5037e06f8b70847f20d45dd423386fa044e6d6826c81bf037c0e38b2d1396045406b811301be08cc5548a0316ca16841534233891e16fc2d58791031e068c30c80b7119a305c31c8a0316ca0efc2d0841883931d243c4415987b2068c06c86cf0bbe1ad206fc0d702262cb408a8329038a28d455481f710721f1477e883b0fbe20dc4348821103620d440f83bd0466123c2df83d9031a272c24c85ab0f222d940e48af10d22083411f824501be02dc15b83b71982098c7f7869702b10ade51a83e9161e015c07382b71a69037e34885bf03ea3ed409f81db01c6037a122cb470c5602dc122423f822a0ca45548a35031a035c2df85ab0f22123c2c885170a0a272c566862301d615ac7b386db191a07d41898ebc82b3080c21a86f30459044e5b88b571396045406b8b2d022608fc4e581591405) (ReplayFast.packedGroup 6 0x139a295ce7903ed097e1f985c3091e097a293c003063513ce45b84f28a03113472744f799da32bc2988cdc89e7014419044f18cd619c401941bb831e06ea14bc2971e790fbe1f7855285130a24657419b8ff6066a275c48f0a0e170c10a8c8d0876137e01e8c90849b03ac7b340f1849a3dba00ac01501e1131e2fa8ee4896f055c3b3853484f31d9c4d640a582962ca200ad06f002a419413c80a488230f0420844918412272203bc8ab044201dc270439f873e3eb2246cf1d19c111f60bb8d7088c304d42d08f1e885f0e7c21743c3949a0b6452a43b18bf23ac21d0c74d0c190d361be81fc84db09b4380434988c219f2134c48d0dba1a6413486868277146409d42878002142470840878186021a0edc4e309c2125c21b81da842714242ae8ea280730a1c1098038865b0f5c365861d0d010bb67d18590859f09ac1f482ce83b30b641ee836503b220d2136c6db1fb9009e8288fe502d90056013801516ae2c8c13682ec82231fa408840c58d560f2c06241ab83b606aa176c5b70692173a15fc3811edd09c61c082be84cb022c704420182ae05544be40dd87c60802021c7491d25009e021837d008617dc0218015004e0372108c3bd07762a4206ec5970422035c4d685b706d6173c06e8879071e076641380b2804f41940218597002a099401383d1065a272c2db85cf10f221ec4428e7711821f2c73d898507621e4416f827103b20bb2196c2650b2e272c2db85cf110a1f2c4cc83a11341009e00a80430b2e272c2db85cf110a1f2c01342658b2e0f544e585b70b9e21ec44288690f9609944e4828105db35844c8428185ba0e040f483191f820a1a132c9cb0b2e16dc2e788850f9609946b082c3132109964e585970b6e173c44287cb13521354818421187ba26b2021c0a5136e165c00a87cd09e617340218211152e030c43f87df0c6508460218a9715be0f0c4db84f30b2e005406b87cd0b9a21fc3ef869f14be0d341bb82c709e6165c2e6887f0fbe2a5c34f80c310f61fc4196887d0f8a206c4998abb04ca0bb41408697068e1ce43c287890ec61d7c2e54043869a1e442cb801501ae1f344db84f30b9a21f43e2887b10d21fc436282111652146423e818d068e1ce40d28529160604a416e8e8f03ea010c1f58fc488fb27c41b9819884231b142cb87cd09e6173443d88690fe2084456f83470e723a4c594434d802a035c4db84f3166e0d3459441d985ba0e0474081d91a7111c61ab814884030db410043ed81662c5a11dc4a11939066e0cd897683cf055c0aa8a1e8087288c55d8b2d07ce08ea00ac5c90f6600540f3837d01e2010c60b87e7029a271426f8b4083cf0054591411181160db40c240d38d4e11f200ac01509e611c4069801583ce029400a80d389e603c402187e709d50056248801501e2010c54b8b03136e0dbc2e8887d1dfa034c581836f0ba221f477e887f0fbe030c2e283ed02223da43f38b1c892303c481a804288fb0ef474d83970189109e1f48f3288230ef4557432d892227c2062c7fb018a1b02176c32d05d90ec64e9819b133105860b3816101e50cf620d8979018a2662021c3b10822010c16684c6816b014419e4037806e02d220bc37d0a4d0ec624c83b082fb105c0be422587c2089219ac4631f0501b603688a685f30fa421341a586de402a021c4b70762010c39889c4808703c4052906508fe0f642d981a5002a10cc3c885c3096e13a402183eb1a060be425284850ce619b43868719071620cc7388681066a00ca182ce75060a193417943b188220ec42098597096e13cc00a85b90ade0ef44cc441387be0f8450b43b1896e13cc20883b1002a135423e89d28763104c25b84f308220ec426ac3df13410ec6208837d002a165c25b84f3134226641fd83bd076220dc2b7897910d215cc0d289a90c2a27220d2c0150f22010c0d283eb05f2340a209c4b709e611c208cc5c3023110462088b2283930ddc0e44411896e13cc4db4175882610440ba44bd8e120d1a25bc4b701e111f623e8998896f079c00a80431a062c8c0738a970e2e26da258c0c5132912463fd8a9688fb1aac25b43a187be3f3219bc13515b10c4e0e58f7c85f316cc1ec818f0b86072c7c280cb03ea034424a80b883970104189417d9eae004a021c5c3002a172416882cb0e3a1c54393847d02fa06943d78f85049e01b412c80431ce215e426e8203092e07447cd81f4808710cc21d809b00860c7c1d08dc9007105f62e1801505a21c9c38a817d09ba163c2c4847d0af20bdc2e481d11166062c8378825073505f623e84d3002a0b442e185c9039607440e781bd02fa0e6c1ec8e5f01ea02bc17c417d8b92005416887271f2610cc39186d9066e26940be43378db20e1419b8f4e88fb005416887270e2a172438d84e108fa10ec2e181d1039e06e43d7839b0e8e3e4c2aa447d802a0b4438a872709c210ec2e184e3092a0d2c38e85c908fa080c3d7447d802a170c16887150e4e138c24a849704ea17240e785c30e2a1c9c271858f05ee070c0e8815f0f5e0e6c1ec84b0866f172427984f7066e2af42808ae116723c5c58243ab9a1e398a182c4330b860eac73a8ded060911d62fc8674860b161c182447193a213c44e243ef87de155a230c4050ced106634486450e0e1bd2203c5c309aa097a153c5e302be180c24b82a6880b10e4323855687fb)))) (q (q (q (ReplayFast.packedGroup 6 0x2d12061c0c3169a18145a2412f8266289c135800113860f3c0e089f5031a109c58480c3169a04bc5a240c38b6e05643d480c2838306540e3813384222a6c4fa818f062a2d3410e82d706da2b940e0813306e216941fd8b41106e068c41082b686db00047478500862b00042d381c115ca3a3c58484cb06d608245a2428d8f5216da136c505048a41042a08d34842307142db41fd838a27d20d7c00b1385041e08389f5163a053e1198b44820f2c745a38107169a16dc0f981c5144d041e5a385b7038a289c1f0837d069a39ec0948e77106a270c6998a9b0f5236f4061cb4b0017002c5a040bb883627dc05f8a9c816b25ec4c7898703fa2622044c37506da2b4a042c08506f20dd430540858bc60dc42f7400b8dee1eb41f086f71d1a27d43d9837d07f620d473b84f510761f1c28983d90b6624f41088227020e039c72387e1035e022404280b70176030c0a7800b03ea2a6c40080b50bbe1774787809d051a001a083c6f70f660df4108810704d9084637b867d014229ac04584a6820f0fec41c8efd10761f1c41b885f103620d473b83e11d1a27d427a8211020e0b0c18a426d86fa0fec41d87df09ea2b042db80eb08b2391c05b80830bbe17747f4421182a62c240a684f507d20b0c10782bf15360c54108826d0c7d129e27a85df19c6198c5354107836606bc2ba856b094e02dc083817f82fe07d2280cb09163a27d427d8b4489970f7458441f981320284039848080df038c03741d99cd20b2a058c5b903b2171c0fc80b10bed07e60e785890c7200fc06b858d03f107663f686410c3a172c28a860303b200fc31144c78be2183218bcdb3062e140466e44bd898e408a1cdc5a9091e163a1adc27706b6148219bc63d1ff908ae20d857f017e27aa0c5c3370af227920b0c9711362052c4da41419b0637040bd8cb68233385c70f8449198d032e01f85df007e13840db85dd0bbe36da05cc3d5202d00fe0a081d10f661ebc23f822b0172132c285843303a216cc3c8818f036e14e424b803f0396176205cc1d10f6608ac285843302821ebc23f905d023207443d987af04561f9c2d983d90f2219fc2e2818f0396032c79e851d01a2062c24a839b104a0fac0b082c9017104660e887b30456142c21987af0cfe340c08c8e75104a12f2265c50b086607442d983d91d4612040e58673054a3cf40b28fd8845707443d787b3073615a40e881410f5e11fc1aa85b90cfe1e843cf822b1c3238ac26588250b6205942db808d0aee33222d8c1d106aa16e42e28c1707de0c4c19f8cc91c0a023432344cb83a216cc3c8814106aa16e468181670aae36440e58cc9079a02340d085b109463472115c67f01ea15a40e881410f5e11fc2d983d90f221ecc1aa818f070a0e2c1f590351a06059c2ab82c9039602bc19980e5076e3d7c2fc82d70faa132c246822b0c2a18dc283c3fb1d2e105a0a0c1d10a0e1de40a04507891e07443d985070f5e1b0c20190708cff02c42dc42fd8d920bf203ec38100f919b61ef866c8cef0f8475d8d008ccf19dc759867c8a03112c673431788ae1402017c37d005d09262d5832c8127199c1248093062d19e63b38a56893f3874713849f1a3d19b61f08a0887cf2adc1f38a2083db167c0f646678492199c229844519bd199e66b844d1c7109be1eb86b904dd197e1bb904e85030f3c140423f9cee08fa2e9c1ad095115ee2bd8b2c833f04d40cf40698cc601a46b041fd86e204dc0fe4535870214d22e0c4f50ba505f624785050b7e0ee40be84e2848b14142d48245197915064148ec707710f0e2d48dd285130a246c8435b867a02fc4fd435586fa0ddc2a0860a85bf195c1aa42218f220f4c16f83eb0b82063c2d582dd0bf617cc34686930ee238042c888cd08160d6c06680190702088200ac015078508ae00a822a8cbb00545594651802a2b52326c0151615191e00a8b068c8700545804641802a2c4231cc015162518de00a8b428c6b00545924633802a2d9a311c01516d9187600a8b308c33005458f4615802a2c6a306c015165d182e00a8ada8c07005457945f7802a2bd22f7c0151499179600a8a548bc7005452d45d1802a29e22e7c01514e1173600a8ab88b97005451b45c9802a2cca2e3c01516e9170e00a8b5a8b7300544e745b7802a2d222d8c0151675135e1e484d68b5f27bc0608b208b37040c0e345978fa6014431545958f261e5401943ab87561ce44458d0f1cc90c5618a8a9a891b12342ca8e5508a639022cac4570d790d9600a8adb0e922c921acc59f1fbd0a4e1ac829306c9163e2df85908a2b005428a40b1802a02c22a0c0150a81163600a8c068b1300543d48b3289bf123c7f042f7831a1bbc2e18e4b0202085428385b1091e0bdc068843b0b2217f428d84de8b0f04dc09989fe89d7123c2e182f7205213aa2bfc9dd152915be2b78a02822320a41a940dd8222037219bc579066d15ee3b38b028af304cc09b89ec8adf1d9c4f443e395760f8c58145598b423e5a0b0c3eb02c1149e1f08526859f0644167421d831e08722abc18f0b29062e2e1818a8173064405c45558f22186216dc5fd05b5149e1f38aba85eb35bc17a8e5a8a430cf44e243598e920d621b4c3df13c50d661b4900a80cf019c290427f8a4e09fa120c24106b1154e0708fb48a870b7482a82f88a6b0b7469c44e7891e038c21d85c303ae) (ReplayFast.packedGroup 6 0x3fc08181b708b2007426d8cbd048a01340f7401d8a3a00720cdc999033627120bdc17b09dd06be3b7904882ff19f42518ea682bb130c5cb415385fa0aea07ac3e10a5606ca071c0e31ece2682079c3e5195503760a98752807f00fc3d9400b8a46002a01fc67f0bee07440e780dd01ea18d40e786190b3a00fc07a867f06ca0d5431a813701ae3bec07940f583a20dc41fd88391dfa073c3198137007e03ce0e780150b72158c0c387af0106023407a8e6a815f09d40578ece81631224251882c810b13cc2144015802a02c404240dd81e61eba058c1c508ca0052042c1d905a900562268295038a16e404280b101160e2c06e80150142159c66440dd838a170a00ac15d038a1ecc28587af038a0214058838b0f6616e404580f5002a0c2438e8dde802b071404280b107161ecc07a85b9011600541f580dd19861c7424e8ccc82bb07142e440dd9b9a072c2a240b1838a02142f180d707f620dc43485cf0bde06bc0e285d0802b071400a86f7016203742f185ef0b9e17941ee826481bb071401f81c5002a035c2dc8383010a0374393815c81bb16e41f8817f0c16190c2e682d901b90fc637b80b1029a055c60b86430ca2193432e82658b4613fa0aec2c5182e040c77c815d025d05fe37b80b10f2e021432e83f110723bf41324015838a16e42e3801509ea170a00ac1c5010a00542dc808b098e0b4c1fd8309182e20e405b814d0f623bf40bf4295838a00fa00ac0850bc6179400a83fb106a209c2f183dd007e02cc06b4089852a0222273c37906f62d72251c4e90946139c30d85df0bba395a251c6711f7e13a42ef84a30cde1eb2251c61b0c3e13a41e1862109ce001c2fc824901c238ec2518d2489d319bc3d944a38946122e13d8aa088fb11f4245435b9c7633841ad8e4889cf139c337867109d213be5ae837b13a113a630d861f09d219bc27383c30b8d13b61ba85dd19d1139e33883790b7219c40bd837909d2271430f861b0785136e28283c289970c5c6b981771b35130e632831718e90f361e684c306ea0db466543cd9c2e331c1e68e248987330c18b8e1a897717740dd44b999d20dac72842fb8b7a407c17d801c894f390c1e68e60893f0dd4721448d87020c7a0d7c59d0085041e24f81af020d122e72b8e4d1242366211dcce1047633a2244c70d0cf91216094807c88e302340c241918322404222dc26b07d23a3c2384459891e14147a889bd09710fc681883f10782180a22bc1a102f1075e071839b03ae08b21b3ca590e862972044c089149e0d9c52344559aaa354c1b08d5688a716fc2298ec71ec9114e2df87551ec2269a228c6491fed018e0e9863d00c61a0c4078ecb0d3a1f42151c68300c618f41518de4889f0684797444d838a19fa225c073114d11261dd844e888f364471085311c61067e0cf899e888b06ec028817883f307e40dd419f933a25bc4cd819f13250c7618e8fa31b9d109e353842683fb07f43b682fc884f05ec1888704881316ec0aa8e7710e206c429980e70811106e18889d0881f0efc2e0430986120fea1f1c02505a90f3e1eb85991a95002e22d800a879b1154005408f811e002a1bdc4ef00150de627c800a86eb114c005436d88a2002a1b5c44d00150d86225800a86b71124005433d888e002a19bc44500150c5e22b800a862b199400543118cc2002a10ec33d04390886110867e80d30dec03442ff8b5e26d2031c063066d080e55a83e28313062410142bd8a9614b215dc1891c010ade03183371022228c151863d0d061b920eec59503b90a561bc837106d62912146c1250126157421042898bbe0492046c08d0015075e28f81d683fb0e8417e417982f207f211ac51f09b60c420bcc179051108761ad8aa0825f29940978c9f19e9079e0f38ca88233002c22f838b01420462108c37d030907f61e6828883eb199c0dd41c18cae192c04941bb891a122c005417b89da002a0bcc17902f632920d7c4a11bbd06ae2c389e6831316ac33f416387c207fa0acc7430e8a2bb20a7c279139504ce35f803d0b2a40a2017c37f005d04be08581091935046608c85e11986113470a40918122002a092c489062e002a083c49f1a32127468d40f588fe03ce3cb86f701620fac07a8019001a058c0794093890a024c00540f5891e1b0c1ec8f9f0b66063c33f879101ea17140688f090bfa384c3ab40f58cfe0f647cf80f50f3e1e5c37b80b120460f647cf83eb0b66063c3c881bb020e070c2c88f090816048409281f51b7a0edc1b082bb09f9041e2c081070bfa068479841078d8616cc15e84c30a22100a06ac2ff0015030e207800a80370f440d5400b963a030c56083df0b6e03540058b4d1dbe006c41b8b41046a14144fa8055168a0d6454d400b81862b041ef89c301aa16dc005837d07f620dc40d85b70b56141424781070976100c097400b9682002c74681fd144d041e34b89c301862b042db86cf15360ef419c80b7017e3af420189f481ab16dc5a587a901862b045a68b4507be1612061c133018603540d78b4a81ab053c1468b4c818716dc2828b45138616dc0a78b4d0b561e4408385bd02660f840618fcd106e123c3f880d11a2227d40c684030b22374c75e851b0d92035427382fc829f04cc1f08585168904ce2db8a27038a04be0a789f481872a6c4e18133144e04bc57280c313ea0a5441b87f10312)) (q (ReplayFast.packedGroup 6 0x6642d0805a838b10640e2417f9fce0c720bbc2d504620b4a0b9c4ad1b5104f61bf853c81230244046899080c31284245404d809a050409e836b03b2395a026c04d02820184726413d809a0504672806183b212e2026c141009a076403040cd809e02646e9404d912a03340b9813d01320714171804d02ee37ac730417781320b8c247804f08f6046a0b9cc81189e187c102413d828204f40b98e3f03b2127a0b9c55f027a033421d817312421f4c3d38d7502ee36920b9c7a71cc104f60668cd919de187c210861f05060712066c0cd03b233a2066c317019a05cc0bf855f112a04f20bfc3170856225429b817f052a31b4152417f8fa610842f4829508f905ce18b81411cad04f614a8c6d02370714152804d203617b42f485e6819b0c5c32d84a7052a38fa05ec1411cb9026e1c580cd0711018616c8e56808b35046f98db1054637c2003c1d90282001c0bf87a7069d001e38e84150e3a09ec2f481d908a2050431281bb00e6110417d86270c0e0224000817b0142026c1a9901d000e07c469282270056011436a82771e1e200440387e50a9e074c6328e3b1b2e35bc17a85470a4605cc08d813d1aaa02f403042e99a420db4694427b8e3a11440a081d904f636a40dd427b82f605040398089000209ec1af80a1008a1b54195854705862062022c35f03b2153c0398d0b05d2011480e807b011205040008313038e063c2a38d03038632e407e83851c450cae3688345066109ee228814103b20cd40f8c2fb1cba1df472a417f8282076401f81f1036500c60a081d902fe0274018802d036505fe0bf8f8704f605fc0a081d9007e011c2128629028207647d98f4e84f705fc4e2814103b209ec01f80470656042481e84548657348c1b08d2882ff05040ec812502fe09ee391817a82ff27140a081d9011a3382018c61f08f2082c058814103b208ec1aa8e491a4a001c72c8e5704f6184c31d87231fda05fc33e8e0f1cba096c018832b1c450d5625c836b0942348a1a7c3371f0e00fa19fc0c31c750cf619b8041066e40f4132433786b60cf466a833719b90cf61ad836b06ea38da033c3a51485017e019805f00cd0cee1f187ac866702744e243098586154a0c9c04f03263a8217dce5b1cc60db472242e584c20b1c19f403f807e38ec71b83611c8100fe01f8e49067a395201fc33706da393a00ec01d007d0b8e1e1803e8493092401f42d989da00fa167c409007d0b06229803e83af075c01f426d84da00fa15acd13007d0abe4d3803e854b0e6c01f4245848a00fa0bec17d007d0a862cb803e850f0a1c01f4213842600fa146c62b007d09e62b2803e84eb0ad401f422d845a00fa132c3b9007d08be236803e842f126c01f41ef9a6a00fa0e2ccbd007d07067a4803e8293157401f411f8f5200fa08ec1c5007d0466287803e81bf143401f40998a0a00fa044c5d7007d01ee2ea803e80e316b401f40658b5600fa027c5a9007d009601f85050b521b242004019807e16b40c681c504d60f5404c82c30032013c1528025093636f405c829d00ca0fa417183b70b160cec22f803f0bba30ea032c03f11360e0c0b785e908ae176c21481c0804b00fc00c82c3013207141c581d9004a407c04481fa804b00fc1ea826b004a0fa41ab804f053a0b140c68099069e086419981d905860e2c0e280191eb216b415280d700ca117c2234065807e34ec28487ad01fe0f3a012c18d075e0ea4012404f823e00fc04c807100f60b0c10b838304c9006601f82c301320f540e285ad0032126c6de80b900ca013c06f821700f60e0c117855d0bb6108c08c40df807e013c14e83a70a3a226c17d85e90c96176c146404fa03e01fc1d34019823e063404c82c300320a7416282af004a037c17282190292013c1e787ac804b09ac01281ee80330b0c04c80190a3a047413a889b059e07ba13ac03f0b7a195432b855a845f3ddc0bc409f807e10cc04f41d18a1200fa04cc2c501321eb20a0c5df007d04164d483b3136d03566ca8da10a46357204cc03f01aa071413a810502820b0c01f85bd0396028477780990aba01cc1f7840508fe07420a0c03f03960e1407e81c50586026403985dd03f503560ec8141020a0b0c06a41fb81ae05bc3ba844681ab00fc3d485ad01aa0cb415040d588fe03520a0c10508fe00fc1608275070a03f40e28277045e18bc2f486490ca610e416180d702de17740bc81fb1c5232c40a086790c1e364c6678e0b02ae00c2117c03f0f5208bc1618592840309e41008d92845f00fc0ec822f058300fc13a838501fa04143d4847f058211d41e685db1c52106c0468cc8858300fc23f838501fa19242ef83cc852b176c01f42898de6196213ac2c3007e07bc16783e904d604143d483d50b5a09d414a849b01720a746c4807505820ec41444295807e07bc13a81050f5216b41d68295065a1774150c47f0bbe07d214ac275075a07bc0828289807e11fc2ef84ba84eb00fc1c581ef0f520d742ff82750396177c2ee844484eb07bc1ea8791031a116c01f81ef0f520e2c1ae85ff020a0b3c1ea849b053a09d4050807305220d1c2ef85dd072509d601f826587aa126c2ee845683df0b143d641d98bba00fa0bdc4e702f6271206ac48701a907462ef81f8839f3af401f41b3807e1774144803e826319f4251867481ff04c415081ba803b07142ae843307e6) (ReplayFast.packedGroup 6 0x8c0dd80030dde01ec00d805306a1006e0018fb500461c8c00b8037086610f4025801b038d012e06f838b08be38a466483171c4500de0018fb501be1c8c01181bb04ae047c01b810100b2006c22f804a80b3166c001401b80e2006a025c0d701be0e2c0c18e291992370468e8239021a02d201bc0df0e46008c0dd8257023e000c37781c700960e2c22f80371aa1012e03d80df045e076c09f80dc806f037c1c581831c5233246e08e2d1a3a183c11c80590601008e0508723002e118c03988a70866035c38e81cf01be0274011401780061bbc06f80168023000c377807b01be00443348649014208543d383148023000c37780df0022194c00bc12509c20a5c05040118022000c377807b01be005c14484dd04323e841c4802f03f5005e00885e90bea01ec06f811f00061bbc32b8435087610fc05080010376005c269804b20da0eac01b8388802f01ec06f900705d100462f985e90bea037c08f80030dde39a416281030dae38442708f7b036a195c32480a1009a005c04780910021000e053800314be08cc53f4003814e01b403b8003002a358441b87f11cfe047c019842c80ef029c001806d002a01dc59440a7814e000c00a8369023e0322053c003002a27c203bc13502963e343f587f10332047c01982fe80db04f4001801500ee1354036896d0412263a03bc11f02c101b60018015023e1354036897703da25d2036c4d5027a124200bc0df014204940dd80150122003406f89c5000e005c11d400d831e00341524023945a2c8c0538aa0801f076467040038596000c82f81c680071c5408f80f1001e076408d81150226000c1c4802f0eea05bc0f3808b0401000e07882cb001e037c036807703b2047c08d81150226071c011800302a5008e1ea80df0716008c14580ff042d000e06f807b023610dc00184e3092e0a1c38d82cb038e225477381db05ba006c14e812701ea0d0c7e240f585ba0a2c0a240038596071c1ea88951dce037c078904b1e0a22c47a6904501ea000c07f830d09ca0c9a0a9c0df05ea138208dc07b01be10cc1148e751eda05a4459411394be104c089823f1a01003e39181d9059603c406f81bb0846037c028800f06960572036c0f101be1bac0a9811b00da10ec0ec82e882bb02e40e341538dd617a407880df1ef61294007842882371924270800f1f2a0c72089ca31141a282c336858481e3076407840f5842e08bc1c5842e81e303c419a80a1086e405406f846f03f2071c77380b9059503c67a280df0e2a1382071c1491fb100466508cbf056e33aa006c00d0b160aa408d400d8022003483340dd889e0a8204ac097012a00a2067ca97154a044c4ef40a3823e01943c883bd01ba25e44e8818d06fa04741fd8985106a20dc41d883907c2207c40d87c70f8a038c2018311084e13343c481c9138a1d7439c89a9054a02641718f290742054c348851d0d2e02dc06780a306722682071c18d0f2209dc0e8812b07e612d4152848f01ce1b6c28e823701c5037608f827701e203d406e812b07e61fbc25a412b83a2052423f8ea3013e097416a40dd823e0ef4201808d001628e41be83e103ee058c224883b107204a457b87df1dfa08bc06e8471016e05040ec8b15029a045c0d7817b03fa0b8a005c37d00160fea07ac277023e03c40e3400b907620e442d8efd0f8a002a078c11d140a0df41fd883b1072216c77e87c5001605240e8801d01c208744fd84f51a49002e04683790622061c00587888193281c4ed81ed13fd02a63c9851f0549026e09082a48127055407a404b876a05b40e08190809301240254081881a073a03fc29b0ab101e61f580f1025501be7c3814103b200fa018c007006101b60ec812480bf0764711403787d2026a019c06d012600cc0068437203601b4049803300f207bc11381bf0cf6003421b803700be10fc064843d00fe18b44cb811a80bf189400940378bda406a019c22700f601b4049867b091e013c01b8435083a107c02f82d305aa00cc2fd860103ba3c24173806e806700cc040827280bf024c03682270cf600dc21a80c90132013c20f841d091e1c7438a904103de02a444a8029054a147c11a805f059500de0008099044e01b404981bf00fe07640ae82a50a7632c401b811b20ce004415440379a160004247807b009e03442a4838901360e2c1f5839f07d2071c82382cb0d2200da0dfc0730615024e0368099009e089c794844b0126026417d4093844e0334036864910a101b6113822d0126033401a806c81270764132822719e602641168227024a1c341fe406d84ca02640278f2900da024a03fc22700fd03262ca841d000101fe06488ab00fe026403d81bf1baa0ac44d740c984ca0324116432d823e2d7c5a9860516450cae1be8676863b076418ac483066d0bee0ec81ba85eb003c0f042e98376157c09241318c9204c20c1cedb097a3d3a09cc183072a04e2090c1211f463cbc02481ce85b328b43558a128547019419682d4820f2a841518106858319140988eb10c3e084a0f9c07b0b21067e0f98e99146100864d889c51332067c4e3802112e90a8e1be836f15250a562d385a313f50a0e258897084f74024004403d807a017a118ce991391023e047831519cd08160278c910e1208b20f8c2e91a49074e02784c0802f005c2208d650bd215f40dd8f4300820b0202dc519026a))) (q (q (ReplayFast.packedGroup 6 0x1ec38e88950112047c06f82b51f8e01ec38e80a901be074c0088049056a3a0c78581c7006202241068895000600141ce83a3038616446d382bd07020904246401180f61c7406f81d3056a00c4044811f00060f4400881a10009011601e803f078200c406b804d0496011408e806d143901361be803c808b00fc01e8037008a0f7c2c2803f007a056475689fe808b00fc4f187c1156100fe08f803101ae00fc57c803d076628ec08e8a0702762daa01fc03d023e00fc1198b6a807f00f401880d7023e000c503837d023a28ec1a683e11a02092c09487ff071e104403e882b07d900f60548a970062035c01e811f136e00fc08e8b3714460f2c6c587fd11820544594403f93e2047c0528b36807b00dc55d40318e2a076400081270e2a000401881b701e100c638a803703b2046c000402d83b234c2010c1d9002d00363c88468800b01ec10686a8800300140468000800b00340e3811f00b1000601e80a901be0764391800106a240940dd4001807a1c8c38e871503b20014001822701be00c421e8001009a33846758077008a078c1058cb680031c740ec803d001a071c00080df005a407404e822f065a2b9a002c00d038e00045188037004200f4054800301be035c0ec81551a021ffc3918efd05d211c40c09025049e3cb4002812905de08bc576403d80f600dc0068ee701be123c38a871d1969008651883e107cd003603d88950152037c08e803f001a013c2478021087610f409982450e2a1542010c00d023a02a4027871d04d9003608f811d01520004006803d06fa0fec41b87f1118202ec0cd400d823a02a4070800d006e0004010808d008b076464e400d823a00fc2188335001900fe0ec80df007e1c8c092403f823a02a400180df04ba044401f82050059003605480df03b21c7439181f1097e0872000c723000201540068045039e03343638110808b076402a8001065e003406f81f100aa00ae054821c801b01ec06f802d066a011c221400180aa037c00081b300ee07640e3802b001a0ba2015c0550366071c0ec808900ee0004001802b182e0114262855700a2090c0bc404580f601dc02a80a90e2a1c740228421048a185a022c07b01be000c03b853b0e3a013438a80a904c201540e3802b182e22540ec80010bd602bc02281bd1e1609ec7d884cb010d011606f8d0307f2160a015c07b00aa06cc0e3889503b2022403b853b0002000c11386f70a9206dc0b38571054a05140b984d10846108430883511f860e14026802b0c0e0b24175804503ca200441f806300c233dc6948d17193a117469640638006089c06f8e591aaa383c0318e5a810f01dc29d8003044e32dc64e81e319d501de06f82fa80ab047c050809100ee016408e818d00e2037c0438055011e3ea445f8e77103e340408a82f709d62aec36d824c811f028459b4055810e028406f8055152d021e050805916462cdc061808f06f60f540438a96820f12fc083416386fa067a031c61300c50586170817e82bb075c132415383a20c120a5c003058105161728002827f000c0fa413d809e097a09cc0030691049e0e88228822705241e3410183a20bca07fc065044500fe240803e813f052404f40fb80063f6a07ac0031dd103c60e88e7481d7052420240e982920c8a071c1d101c5037608c82368193026476940c780060b5205cc071017102d600182d2814f000c7d240a180ee016404680a70142417c54785b507ee20dc4608cf115f1028602c8091014203ac053808d00ee16d401b8ab08143016403b80b506f6028205ac08d06fa391a053c0a700ee000c1648585155d029e02c83d1011e01dc7e6883b0fbe028434880c7051902862c28b5e812301dc02c808d023a28c404885b5016a0f4404780a7014102d62c28a1a814f016408e8a310152029c7e6883b0fbe136404680b5018f01ec04680b7021e039c38a8616816b085c094837d03fd02a61648002814f161450840a18b0a28aa047c0df09320dec13c808e81230474511408f83b20cfa03bc11d00ee28c4511811d000608942098a3b06fa031c302875d05f2287203bc00307c20f945818527041e2ca459b8395071a0f6c3a18151118a3bf44118077029a0afc10f8ade80ef01640468003030a06041b1837702522b7c1e8854280b3047402c8073930a0f844db4059936e274c02c807319e22722039c8cb0f96099a02cc11d130601644bf406d8c0a0ecc51840598b0a28c2025c23113a500f61158283138900de1638002805f35ec12a402986ee197c0aa838d0271008e33980028037050472a401783a23e0200ac89504b203a2009c265091e0264027807b07e610f4046837900260d4c5c98b950ac215c406885490bfa04847d8401383de0994327848f0132013c260878f0026165444a851b09bd0046038818d20da12bc784400383b21c8c38e80030dde037c00b810309c239a4162801501c2305c00887e7206a153c0508389005e3b6c0dd82570035004600186ef0e3a005c7348c17058a0054070801105321bdc06b802308ce1f6c10e8d291a5a34ac6988d170c1218c4341875f03aa0c3a011c017002a000c73482c50046038410e8d1c80470dfc1be8a5e8037370468e80611c55005e00182c5002201ec00180df0e46005c01181bb00363f8c24780fb0202071c44a82f70882107c20e8029015200f200dc0df0e46) (ReplayFast.packedGroup 6 0x14bc0e881ad000a00647ac843700ea0aba00cc1ad1eee04a40aa806103b206c46cb8cff0ffe00fc7604005800e0cac002822f005100160138dbd091e00cc003832b02aa14bc0e8818d00e2076403d800500e601dc0358d971b3a1bfc37d8d9b1b3e297c01686f109e10016003818d004e01ec1528517028e07640d38dbd091e0cac0aa852f035a01bc051841d000a03dc6d0812301e600b2002c1a700e2001400c40a3806614bc06680a90816048c6d080d506ce03dc1388afe80df36f40128b03095600a2013c007035a074403780a30656009c014cb2915be04dc3a48028804f14bc1da816f07a208bc013807d1b1203241a080b90e9e076409f40b99b1202e2064c2dd05160c8205cd061068203d417d40a386560554051406183b23ddc6cb806119fd028e0ec8b2300ba365a037c129000e055429781d1035a07640378f77086e3d64051406f8252055429781d1035a3ddc03780a399fe365c01f806103023f5c0d8406f876a34f40f04007835a035c0038051805603c403781cb01720144109406f805601ec0a4843303a211fc0f0809f0bf2097400a80d8800f01c406b807b091e12d400380dd0056101c194802c80ab3e1c00d40378046030c046801b01da02c4116800f08f201ba007c141001d006e061831103b2006a018c0ef1fd5008e2e9802f00461e5c01540238ba60154064810901ae01ec0a4843303a201640d6805700463ddc0188083002e0c5430f8051085204f40e284b480630df4085402380b20f8408480d70046043c2da810d006d008e02c810901ae36f401180a30061032608480d700b204a40648dbd004600c405180568193042406b80c9021f052421981d101060c5423f8022819304a402c810901ae0324086c37d045e02dc1fd883b10721f7c77e8053030a039c0a680e280ab023402c837d00aa042e264818680ab04a402a80c9806e04dc02b4055845e02dc046805906fa0fec41d87df00aa032404c802282130cac02c410783b205046924105835a071a001c0ed0005040603382b28133076404c8403039e0cf418980ed037503ce24780dd031a057421b82da81b33bbc09c407b8f2200aa027c0e3024e0ae4027401987a201c47bb80d9095e095c0458320802b02d400c80c6802701ec0e6400180020052003c013000d03c6000812a8017002c00340ef80020a8a076c0010261037e207800681a701ec0c940d1800205da064c00102f5031626b800681870de4003408d811a001a060c00102f902fe0008152817701ec81c40af825e001a054c0010a0502967f48006814301ec2aa409d8002352a049c0011dfd02467c68006811f0bc4003408b80f60832044cc8f000d021e00082aa80ef01ec4664073800233e2036c07b0ea901ae03d8f0880cf02fc00340638182001a030c109000d017627a800680b3000459a405780022da202ac117000d014e0878006809f000437a404d80f639c2025c08b000d01160858006807f0434003403d800228e201bc00115ed00c60008aac805f0004502402d80020b42015c0010f59008e0008b768033063400c4007936e000401189c513a200ac3cb8007139100667478018805700bc4e3800780562614015807300460df44e2859d0062001c4e58105049639ec02e8991077a1ff40a7899910d20a02003c031005a065400389d3014626441618998800f000401b8023005a274c4d6803d00ae1ce40738347000e05240a9403d80020df401189c50b3a274446b89a1135a015c03583fb116a03b40778573106a20dc3b0876504d221a42948525025a05d201bc001004600b41be89d1006e1ce44e9847f07f620e43e287890cb6027c18840378002050c018802d004626444e98347006e04ac003403788fe0d1c18181410226001a018c001005a0df44e882271ac2198c034883510721ce473b87c50f0e1d7401880b500020fa40c680c704d6006416e833a806339ec06b802313a626b41a380f303b2001c0738100805b071c015c11d005626640c7837d006225e44e983070f220e5426a8703005900c64bc84fb135900ae08e800113a2008c4e280d312f1008e0158023139100b674789a8805727240158073005a26640e3800113a226dc0ca83590146274a016c9c9038e0ca44e989b700e6167c14f8697019100ae4db89cb139214640118985005600b44bc83290192274c34b82cf117e12ca016c9c9004612a2015c9cb0b7626dc0498998804726dc08e823312f1004603d8149009e123c1f984b508660074068816b00cd000e058822c8003011401e81d90002008c00180a90062004401580e100961ce41be8d2f070200b2008c48f002100c601b803d007e00c406b811d0826058a025c037015200fc01e82951b020e5c1b482cd07be0314545402d806e080c0188775015200fc01e829500560384754856f005900460228011006e02a401e803f078200c406b811f0006013402a88b700a60d8c1c0824b07f6080c41b804b1182133c16c8585023a27fc7468b5280a701ec0188089041a225400181eb00a5015603d80310112083444a81d90002008c00180df0376067404b824f00a70c7c18d83a307a20bb2026c07b008a004438e8715006e02a401f803d006222540ec8089023e0004011800301be1ce41c990611e12408c836805309c606ec0ce833311620b7c1ae8203020e360445d84728023)) (q (ReplayFast.packedGroup 6 0x2c4fd805d0022000400783810ade1dd40ec80bc801f0174008818f07120fac16e80a680030df400887910006000400780130096276a009c14904b6005a008c14100bd003600189fe801300240e3800500122874002800d06fa001c23f8009146200441ca8506802300141dd837d0b6a0fd4041808d106e084c43480d700861674516400d800a288c004c11d000e000c0178009000606ac4fd805d03b200d2003c00d000627c40a081d9001a000c008808d005e030c003401186fa225400681c70f220194001801102520a942478033003a06ac4ed83d30116004c3ba8733057a00a2009c0130ade006c45a401385f201f40164011912a00343c8809b06fa00440a6821a8023004406b81d902820df46b68895001a071c03280031aba055c4f48fbb07f620e477e809113b6123c2cd802d00fa067400981a2802300dc006c005001a004408e8a31000a047401e800b02320df41fd883710d206343c881d9003e0ca41528033004a284c5078021143a00b407981230a6900861be83fb10721f1477e88371042206c09b84170392061c1cc86ff007e3fba00fc00500be00540138381081a0ffc50e4011800a003408e8a31003e1e440088098803f001408e822506fa0f6406b803307f620d441c8a1f141e209c77e87c5052602cc0d481a5143a0b5c094801b8e721aa2006c11d000a288a001c005003608cc015802106fa000c06b800d01060fec41c8efd1462063c1088157029a20ec3ef8195161a3eec0738053016e019c05080ce8037000c06b801f003604ec594401f8042003400180d700561e44032819507a612a40c780230062007c594808100b500c6015800301ae008401181a316521ce42308198803f01042a6804901b6007c24980d30156022c29f840b076e01ac0b082531971008e03380b7152e00e4010401b8042006c05b806700722a3200dc005001a006c0208a190042020c00180d70056065456c818b03321fcc77e886b030e06042ac80fd029a1ce47dd81a31ec5006e0028a19031e0084006801b00561e440ca82a5039e048423b818b19f500860068083004600ec11980df16a50036010803106fa08cc1fd88370fe202245a9802300620df41fd883710361fc441a88710466000c06b8021095200ac0ca8045019e019c080808f018a2bb42b5856d02520f4c25b8b0d05ba00341318fef04fa1a5c0ef82bb06321ce41c0806914fd01161be83fb10721f1441b87f10466068c39c81a500d22c3453f8045016e0acc0cb848515d901160c780a08063008400180d7005600c401d81a30e7201fc594403b832a0dcc0118b2300ba041c0ec8195165200ec09a8035828235ba018c0210952063c00180d700562ca409a813b047a01fc3fa87f30e72207477e809103522a5c56f8a5f16060f4c15d838107d60b7434b827e80430efc010801b0062046401a8039016e0bec00180d7081a016c5944039805612a40c78003014100d61e483bf152d00c61df801b0006008c0ca81d1006a018c02e80310072038408340398006008c01a805d001e012c1df83c50952063c010802b0f222b7c52f8e8f07020b740f482210072098201ac3bf164500c63ba857b03b23972010c65b003600ac0ca8021077e0df411983fb106e20e43f887c501121e2439c80310c92021c01a8b52806307440e38b5300da08b40d1810308320912010c01b0006008c0ca8021001e017401881d903a2035c18a8cdd038e011427b81b704ca2c8a022c61f0eea03ec1928227209a3fb465f403180460084007805d0c92021c01a8b228043006c0e8802b00460654010846b0c9210dc04381c7006a01140db803100ba2c8a018c98d033a00c2022c02b112a06540e3801b00061e44018819d0946091c02383d7058601147e5809300760a1413a81791e6e06e40b88ff501c901160528045007e33da023c19501c2016467b80451a4900d600d81d1005622543c882a5019a1b3c35b82fd0f4a1cd401a871b01820ab444183b6806b06540e38103005900860258a5f003619ac0e8800301ae00ac594813b15be008415d81890e721254139804d0ab201fc1578abb0db6219c1c8838d01ce0e1a010c00301ae2ca409d8adf0056006c25181d10f4202ec27882e1063a0014015800301ae2ca409d8adf07a6288c0c7840d02b6021402d80a100ce2a5a00dc0230186023400780550045000e01180030036000c25480ed0162032a001c149000600ac0ca8035004203ac018825d04b609440bc803b038e011c60b802c808f0524137804e8043008401a8195038e03a460b80e301f2147404a80b4806b0524001819500ae00d400b81c7036e06e40af8047012a025c15383090059011e6c48047013d00d6015819503a2071c0a481b70372059c0b28057000601841eb82491fda01bc103825d013a00d4068406f805605240e8800300ae06540e38167036e01841248fed037201bc0a580d080df000c0a4805703a206540e38167036e018416180be80c3008c063805904ba096c057837d06de2bf402e8d2480b3018c0338aa080af05040158003032a0384148828f04ea1e4403281c7031e03fc10981491ea62a0c056825d03e615241c94003832a000c01bc01d038d00a61c08078804f067471140038046000c00d402380b208cc02b401983b205046cb400780aa3382002c023020a00dc013848f000e) (ReplayFast.packedGroup 2 0x158001023a0014511800506fa28c4003800108fe1e4400181d902820024005800d00ba28b2006c02700290026002803c8007001451880070002000c01e8005145a017400480d702de055c00c400980a2002a001c005143d000600189f1000600bc0068009038e0df400387910006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28890 : (runProg 6 (evenMask 217) (s28890,get4 s28890 0) p28890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h63 h64 h72 h76 h80 h88 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,Z5179,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6350,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z7578,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R Z1119 u24 24),(R (R Z5407 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1865,Z6656,Z1865,Z1865⟩,Z2681⟩,⟨⟨(R u103 Z345 103),Z4308,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1341,(R Z5658 u96 96),Z1341,Z1341⟩,⟨(R Z2053 u39 39),Z6946,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4774 u72 72),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1441,Z5964,Z1441,Z1441⟩,⟨(R u109 Z2318 109),Z7312,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,(R (R Z5261 u96 96) u106 106),Z985,Z985⟩,⟨(R Z1759 u106 106),Z6412,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2552 113),(R Z7698 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3820,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1166,(R (R Z5480 u63 63) u127 127),Z1166,Z1166⟩,⟨Z1940,(R Z6741 u44 44),Z1940,Z1940⟩,Z2746⟩,⟨⟨(R u65 Z441 65),Z4496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R Z5723 u96 96),Z1358,Z1358⟩,⟨(R Z2133 u106 106),(R Z6994 u44 44),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1486 93),Z6016,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),(R Z7380 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1016 88),Z5328,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1815,Z6520,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R Z7748 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨Z1200,(R (R Z5550 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1974,Z6812,Z1974,Z1974⟩,Z2773⟩,⟨⟨Z502,(R (R Z4587 u63 63) u127 127),Z502,Z502⟩,⟨Z1391,(R (R Z5760 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2223,(R Z7088 u44 44),Z2223,Z2223⟩,Z2952⟩,⟨⟨Z767,(R Z4866 u72 72),Z767,Z767⟩,⟨(R u29 Z1504 29),Z6092,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),(R Z7515 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3677,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1039,Z5373,Z1039,Z1039⟩,⟨Z1847,Z6592,Z1847,Z1847⟩,⟨(R u60 Z2645 60),(R Z7818 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z297 u72 72),Z4138,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),Z5608,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2026 103),(R Z6856 u44 44),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2809 u63 63)⟩,⟨⟨Z554,(R (R Z4708 u63 63) u127 127),Z554,Z554⟩,⟨Z1412,(R Z5838 u106 106),Z1412,Z1412⟩,⟨(R (R Z2290 u76 76) u106 106),Z7204,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u60 Z3003 60)⟩,⟨⟨Z904,Z5109,Z904,Z904⟩,⟨(R u29 Z1556 29),Z6212,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z7537,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z959,Z5194,Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6368,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z7583,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u12 Z152 12),Z3767,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u88 Z1132 88),Z5425,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1869,Z6676,Z1869,Z1869⟩,(R u113 Z2708 113)⟩,⟨⟨Z357,Z4350,Z357,Z357⟩,⟨Z1345,(R (R Z5671 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u103 Z2061 103),Z6951,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4788 u72 72) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z5978,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),Z7317,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,Z5279,Z991,Z991⟩,⟨(R Z1763 u106 106),Z6426,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2556 113),(R Z7712 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1175 88),(R (R Z5498 u63 63) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1950,Z6768,Z1950,Z1950⟩,Z2753⟩,⟨⟨Z459,(R (R Z4527 u96 96) u106 106),Z459,Z459⟩,⟨Z1368,(R (R (R (R Z5737 u63 63) u96 96) u106 106) u127 127),Z1368,Z1368⟩,⟨(R Z2159 u44 44),(R Z7016 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2893⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1492 93),Z6048,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z7490,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5342,Z1023,Z1023⟩,⟨Z1822,Z6540,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z7769 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z269,Z3878,Z269,Z269⟩,⟨(R u88 Z1240 88),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u103 Z2009 103),(R Z6832 u44 44),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2777⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4618 u63 63) u127 127),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1395,(R (R Z5782 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2230,Z7092,Z2230,Z2230⟩,(R u60 Z2962 60)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),Z6140,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z7522,Z2435,Z2435⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z5380,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,(R Z6604 u44 44),Z1851,Z1851⟩,⟨Z2660,(R Z7830 u44 44),Z2660,Z2660⟩⟩,⟨⟨Z303,Z4174,Z303,Z303⟩,⟨Z1304,Z5619,Z1304,Z1304⟩,⟨Z2030,(R Z6864 u44 44),Z2030,Z2030⟩,Z2817⟩,⟨⟨Z558,(R (R Z4731 u63 63) u127 127),Z558,Z558⟩,⟨(R u60 Z1417 60),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7209,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3015⟩,⟨⟨Z920,(R (R Z5137 u63 63) u127 127),Z920,Z920⟩,⟨(R u93 Z1590 93),Z6244,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z7542,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5220,Z970,Z970⟩,⟨Z1729,Z6378,Z1729,Z1729⟩,⟨(R u49 Z2528 49),(R Z7612 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3793,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 Z1137 88),(R (R Z5442 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1905 109),Z6683,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z375 u16 16),Z4402,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1349,Z5700,Z1349,Z1349⟩,⟨Z2068,Z6955,Z2068,Z2068⟩,(R u88 Z2873 88)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4798 u63 63) u72 72) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),Z5996,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R Z7346 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,(R (R (R Z5297 u63 63) u106 106) u127 127),Z998,Z998⟩,⟨Z1789,Z6440,Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R Z7716 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),(R (R Z5520 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1961,Z6793,Z1961,Z1961⟩,Z2757⟩,⟨⟨Z469,(R Z4547 u96 96),Z469,Z469⟩,⟨Z1375,(R Z5745 u96 96),Z1375,Z1375⟩,⟨Z2209,(R Z7020 u44 44),Z2209,Z2209⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4852 u72 72) u96 96) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1496 93),Z6060,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),(R Z7494 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1028 88),Z5353,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1830,Z6556,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z7777 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,(R (R Z4006 u72 72) u96 96),Z283,Z283⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R Z5586 u63 63) u127 127),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u103 Z2015 103),Z6839,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2781⟩,⟨⟨(R u12 Z516 12),(R (R (R Z4670 u63 63) u106 106) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1403,(R Z5800 u106 106),Z1403,Z1403⟩,⟨Z2236,(R Z7121 u44 44),Z2236,Z2236⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R (R Z4900 u63 63) u72 72) u127 127),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1532 93),Z6164,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7527,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z5385,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1855,Z6620,Z1855,Z1855⟩,Z2670⟩,⟨⟨(R Z322 u39 39),(R Z4211 u96 96),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1322,(R (R Z5642 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2044,Z6876,Z2044,Z2044⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z562 u76 76),(R (R Z4757 u72 72) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1425 12),(R (R Z5859 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2301 45),Z7267,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z927,(R (R (R Z5147 u63 63) u96 96) u127 127),Z927,Z927⟩,⟨(R (R Z1627 u16 16) u24 24),Z6256,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),(R Z7547 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z5236 u96 96),Z980,Z980⟩,⟨Z1736,Z6388,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z7690 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3801,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1148,Z5464,Z1148,Z1148⟩,⟨Z1924,Z6704,Z1924,Z1924⟩,Z2737⟩,⟨⟨Z406,(R Z4442 u106 106),Z406,Z406⟩,⟨Z1354,(R Z5708 u96 96),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6982,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 Z2877 128)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1477 29),(R Z6004 u44 44),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z7372,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R (R Z5309 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1799,Z6504,Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z7735,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z250,Z3864,Z250,Z250⟩,⟨(R u88 Z1184 88),(R Z5537 u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1969,Z6800,Z1969,Z1969⟩,Z2769⟩,⟨⟨Z476,(R (R (R Z4552 u63 63) u96 96) u127 127),Z476,Z476⟩,⟨Z1383,(R Z5754 u106 106),Z1383,Z1383⟩,⟨Z2219,Z7084,Z2219,Z2219⟩,Z2946⟩,⟨⟨(R u80 Z756 80),(R Z4859 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1500,(R Z6074 u44 44),Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z7499,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1032 88),(R (R Z5366 u96 96) u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1839 u44 44),(R Z6576 u44 44),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2626,(R Z7799 u44 44),Z2626,Z2626⟩⟩,⟨⟨Z293,(R (R (R Z4046 u63 63) u72 72) u127 127),Z293,Z293⟩,⟨(R u29 Z1255 29),(R (R Z5601 u96 96) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),Z6843,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2786⟩,⟨⟨Z531,(R (R Z4691 u63 63) u127 127),Z531,Z531⟩,⟨Z1408,Z5809,Z1408,Z1408⟩,⟨Z2240,Z7165,Z2240,Z2240⟩,(R Z2997 u106 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5082,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),Z6196,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u128 Z2478 128),Z7533,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,(R Z5398 u106 106),Z1112,Z1112⟩,⟨Z1860,(R Z6636 u44 44),Z1860,Z1860⟩,Z2677⟩,⟨⟨(R u103 Z341 103),Z4280,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1333,(R (R Z5652 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2049,Z6907,Z2049,Z2049⟩,Z2841⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1430 12),Z5874,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2313 109),Z7307,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z932,Z5159,Z932,Z932⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6276,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z7552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z953,(R (R Z5182 u63 63) u127 127),Z953,Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6352,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z7580,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u88 Z1122 88),(R (R Z5411 u63 63) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1866,Z6660,Z1866,Z1866⟩,(R u49 Z2682 49)⟩,⟨⟨(R u103 Z346 103),Z4322,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1342,(R (R (R Z5662 u63 63) u96 96) u127 127),Z1342,Z1342⟩,⟨(R u103 Z2057 103),Z6948,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4782 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5968,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2319 109),(R Z7313 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R (R (R Z5267 u63 63) u96 96) u127 127),Z986,Z986⟩,⟨(R Z1760 u106 106),Z6416,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2553 113),(R Z7705 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3821,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1167,(R Z5488 u106 106),Z1167,Z1167⟩,⟨Z1943,Z6756,Z1943,Z1943⟩,Z2748⟩,⟨⟨(R u65 Z447 65),(R (R Z4510 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,(R (R (R Z5724 u63 63) u96 96) u127 127),Z1359,Z1359⟩,⟨Z2156,(R Z7002 u44 44),Z2156,Z2156⟩,(R u128 (R u88 Z2884 88) 128)⟩,⟨⟨(R u80 Z709 80),(R Z4828 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1488 93),Z6020,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R Z7381 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1020 88),Z5330,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1818,Z6524,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z7749 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨(R u88 Z1228 88),Z5553,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1975,Z6829,Z1975,Z1975⟩,Z2774⟩,⟨⟨(R Z506 u76 76),(R (R Z4588 u63 63) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1392,(R Z5769 u106 106),Z1392,Z1392⟩,⟨Z2224,Z7089,Z2224,Z2224⟩,(R u60 Z2958 60)⟩,⟨⟨Z776,(R (R (R Z4867 u63 63) u72 72) u127 127),Z776,Z776⟩,⟨(R u29 Z1505 29),Z6120,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7516,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R Z5375 u106 106),Z1042,Z1042⟩,⟨Z1848,Z6596,Z1848,Z1848⟩,⟨(R u60 Z2646 60),(R Z7820 u44 44),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z298,(R Z4146 u96 96),Z298,Z298⟩,⟨(R u93 Z1292 93),Z5612,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),Z6857,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z555,(R (R Z4719 u63 63) u127 127),Z555,Z555⟩,⟨Z1413,(R Z5839 u106 106),Z1413,Z1413⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7206,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R u60 Z3007 60)⟩,⟨⟨Z906,(R (R Z5114 u63 63) u127 127),Z906,Z906⟩,⟨(R u29 Z1564 29),Z6216,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),(R Z7539 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z5197 u96 96),Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6370,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z7586,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3769,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u88 Z1133 88),(R (R Z5430 u63 63) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1870,Z6680,Z1870,Z1870⟩,(R u113 Z2713 113)⟩,⟨⟨Z360,(R (R Z4366 u63 63) u127 127),Z360,Z360⟩,⟨Z1346,Z5675,Z1346,Z1346⟩,⟨(R u103 Z2062 103),(R Z6952 u44 44),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u88 Z2870 88)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4789 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z5980,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2323 109),Z7318,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨Z992,Z5283,Z992,Z992⟩,⟨Z1765,Z6428,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z7713 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1177 88),(R (R Z5502 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,Z6770,Z1951,Z1951⟩,Z2754⟩,⟨⟨(R u12 Z460 12),(R Z4534 u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1369,(R Z5738 u96 96),Z1369,Z1369⟩,⟨(R Z2160 u44 44),(R Z7017 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u49 Z2895 49)⟩,⟨⟨Z722,(R Z4839 u72 72),Z722,Z722⟩,⟨(R u93 Z1493 93),Z6052,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z7491,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,Z5343,Z1024,Z1024⟩,⟨Z1824,(R Z6544 u44 44),Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z7770,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z272,Z3879,Z272,Z272⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),Z5573,(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R u103 Z2010 103),Z6833,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2778⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4619 u63 63) u127 127),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1396,(R (R Z5785 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2231,Z7093,Z2231,Z2231⟩,Z2965⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R (R Z4893 u63 63) u72 72) u127 127),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1509 29),Z6148,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7523,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R (R Z5381 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z6608,Z1852,Z1852⟩,⟨Z2664,Z7835,Z2664,Z2664⟩⟩,⟨⟨Z308,(R (R Z4186 u63 63) u127 127),Z308,Z308⟩,⟨Z1307,(R (R Z5624 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2041,(R Z6865 u44 44),Z2041,Z2041⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z559 u76 76),(R (R Z4732 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1419 12),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2297 45),Z7240,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3025 u63 63)⟩,⟨⟨Z923,(R Z5139 u96 96),Z923,Z923⟩,⟨(R u93 Z1591 93),Z6249,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z7543,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R Z5221 u63 63) u127 127),Z971,Z971⟩,⟨Z1730,Z6380,Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z7625,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z164,Z3794,Z164,Z164⟩,⟨Z1138,(R Z5443 u96 96),Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z6684,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4414,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1350,(R (R Z5701 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2070,Z6957,Z2070,Z2070⟩,(R u128 Z2874 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4799 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1471 29),Z5998,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z7351,Z2329,Z2329⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z5299,Z999,Z999⟩,⟨(R u103 Z1796 103),Z6444,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),Z7725,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3855,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1181 88),Z5527,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1962,Z6795,Z1962,Z1962⟩,Z2763⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4549 u63 63) u96 96) u127 127),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1378,(R (R (R Z5746 u63 63) u96 96) u127 127),Z1378,Z1378⟩,⟨(R Z2211 u44 44),Z7029,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z747 u16 16),(R (R Z4854 u72 72) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1497 93),Z6064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z7495,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,Z5354,Z1029,Z1029⟩,⟨Z1831,Z6560,Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z7789,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,(R (R Z4007 u72 72) u96 96),Z290,Z290⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),(R Z5587 u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨(R u103 Z2016 103),Z6840,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2782⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4671 u63 63) u106 106) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1404,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1404,Z1404⟩,⟨Z2237,(R Z7138 u44 44),Z2237,Z2237⟩,(R Z2994 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z6180,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7529,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z5386,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z6624,Z1856,Z1856⟩,Z2673⟩,⟨⟨(R Z323 u39 39),(R (R Z4250 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1323,Z5645,Z1323,Z1323⟩,⟨Z2045,Z6887,Z2045,Z2045⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z563 u76 76),(R Z4758 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 Z1426 60),(R (R Z5862 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2302 45),(R Z7272 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z929,Z5148,Z929,Z929⟩,⟨(R (R Z1628 u24 24) u64 64),Z6260,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7548 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z5245,Z982,Z982⟩,⟨Z1737,Z6392,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z7691,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3811,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1160,(R (R Z5472 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1930,Z6720,Z1930,Z1930⟩,Z2742⟩,⟨⟨(R u1 Z408 1),Z4450,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5712 u96 96),Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z6984,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u88 Z2879 88)⟩,⟨⟨(R Z694 u16 16),(R Z4817 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1483 29),Z6006,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),(R Z7377 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,(R (R Z5312 u63 63) u127 127),Z1009,Z1009⟩,⟨(R u103 Z1808 103),(R Z6508 u44 44),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2587 49),(R Z7741 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z251,Z3866,Z251,Z251⟩,⟨Z1186,(R (R (R Z5541 u63 63) u96 96) u127 127),Z1186,Z1186⟩,⟨Z1971,Z6807,Z1971,Z1971⟩,Z2770⟩,⟨⟨Z478,Z4553,Z478,Z478⟩,⟨Z1388,Z5756,Z1388,Z1388⟩,⟨Z2220,Z7085,Z2220,Z2220⟩,(R u60 Z2947 60)⟩,⟨⟨(R u80 Z757 80),(R (R Z4861 u72 72) u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1501 29),(R Z6076 u44 44),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z7512,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1033 88),(R Z5368 u96 96),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1844 u44 44),Z6580,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2628,(R Z7800 u44 44),Z2628,Z2628⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4047 u63 63) u72 72) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1261 29),(R Z5603 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2022 103),Z6848,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2787⟩,⟨⟨Z538,Z4702,Z538,Z538⟩,⟨Z1409,(R (R Z5810 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2241,Z7180,Z2241,Z2241⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5087 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z6200,Z1553,Z1553⟩,⟨(R u80 Z2479 80),Z7534,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R Z5399 u106 106),Z1114,Z1114⟩,⟨Z1861,(R Z6640 u44 44),Z1861,Z1861⟩,(R Z2678 u124 124)⟩,⟨⟨(R u103 Z342 103),(R Z4288 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1335,(R Z5653 u96 96),Z1335,Z1335⟩,⟨Z2050,(R Z6910 u44 44),Z2050,Z2050⟩,Z2843⟩,⟨⟨(R u12 Z573 12),(R Z4768 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 Z1431 60),Z5938,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),Z7309,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3051 u127 127)⟩,⟨⟨Z933,(R (R Z5164 u63 63) u127 127),Z933,Z933⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6280,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z7553,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z957,(R (R Z5189 u63 63) u127 127),Z957,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6360,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7581 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3764,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u88 Z1124 88),Z5413,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1867,Z6664,Z1867,Z1867⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z347 u72 72),(R Z4326 u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1343,Z5663,Z1343,Z1343⟩,⟨(R u103 Z2058 103),Z6949,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z4783 u63 63) u72 72) u127 127),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5974,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2320 109),Z7314,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z5271,Z988,Z988⟩,⟨Z1761,Z6420,Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z7706,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R Z1169 u24 24),(R (R (R Z5493 u63 63) u106 106) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1947,(R Z6757 u44 44),Z1947,Z1947⟩,Z2749⟩,⟨⟨(R u65 Z452 65),(R Z4518 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1360,(R (R Z5733 u96 96) u106 106),Z1360,Z1360⟩,⟨(R Z2157 u44 44),(R Z7009 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u88 Z2885 88)⟩,⟨⟨(R u80 Z710 80),(R (R Z4831 u72 72) u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1489 93),Z6024,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z7383,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1021 88),Z5340,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1819,Z6528,Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z7751 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨(R u88 Z1231 88),(R (R Z5558 u63 63) u127 127),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1976,Z6830,Z1976,Z1976⟩,Z2775⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4593 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1393,Z1393⟩,⟨Z2225,Z7090,Z2225,Z2225⟩,(R u60 Z2959 60)⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1506 29),Z6128,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z7517,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z5377,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1849,(R Z6602 u44 44),Z1849,Z1849⟩,⟨(R u60 Z2648 60),(R Z7821 u44 44),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4147 u96 96),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2028 103),Z6858,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z556,(R (R Z4720 u63 63) u127 127),Z556,Z556⟩,⟨Z1414,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1414,Z1414⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7207,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R u60 Z3008 60)⟩,⟨⟨Z907,(R Z5116 u96 96),Z907,Z907⟩,⟨(R u29 Z1565 29),Z6220,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),Z7540,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z5206,Z962,Z962⟩,⟨Z1712,Z6372,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z7597,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3773,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u88 Z1134 88),(R Z5432 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z1879 45),Z6681,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2714 113)⟩,⟨⟨Z366,(R Z4378 u96 96),Z366,Z366⟩,⟨Z1347,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1347,Z1347⟩,⟨(R u103 Z2064 103),Z6953,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4790 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z5988,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z7323,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R (R Z5284 u63 63) u127 127),Z993,Z993⟩,⟨(R Z1786 u39 39),Z6432,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2558 113),(R Z7714 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1178 88),(R (R Z5505 u63 63) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1956,Z6771,Z1956,Z1956⟩,Z2755⟩,⟨⟨(R u12 Z463 12),(R Z4538 u96 96),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1370,(R (R (R Z5742 u63 63) u96 96) u127 127),Z1370,Z1370⟩,⟨(R Z2162 u44 44),(R Z7018 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u113 Z2921 113)⟩,⟨⟨Z724,(R (R (R Z4848 u63 63) u72 72) u127 127),Z724,Z724⟩,⟨(R u93 Z1494 93),Z6057,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z7492,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1026 88),Z5347,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1825,Z6548,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z7771,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨(R (R u88 Z1249 88) u96 96),(R (R Z5576 u63 63) u127 127),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u103 Z2011 103),Z6834,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2779⟩,⟨⟨Z512,(R (R Z4620 u63 63) u127 127),Z512,Z512⟩,⟨Z1400,(R (R Z5788 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2233,(R Z7100 u44 44),Z2233,Z2233⟩,Z2979⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4896 u72 72),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1510 29),Z6152,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7524 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R Z5383 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z6612,Z1853,Z1853⟩,⟨Z2666,Z7844,Z2666,Z2666⟩⟩,⟨⟨Z314,(R (R Z4187 u63 63) u127 127),Z314,Z314⟩,⟨Z1315,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1315,Z1315⟩,⟨Z2042,(R Z6867 u44 44),Z2042,Z2042⟩,Z2820⟩,⟨⟨(R Z560 u76 76),(R Z4752 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1421 12),Z5855,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2298 45),(R Z7241 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3041⟩,⟨⟨Z924,(R (R Z5141 u96 96) u106 106),Z924,Z924⟩,⟨(R u93 Z1593 93),Z6251,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z7544,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z5229,Z972,Z972⟩,⟨Z1734,Z6384,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z7688,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z177,Z3799,Z177,Z177⟩,⟨Z1140,(R Z5455 u96 96),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6692,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2731⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4418 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1351,(R (R Z5704 u63 63) u127 127),Z1351,Z1351⟩,⟨(R Z2082 u72 72),Z6960,(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u128 (R u88 Z2875 88) 128)⟩,⟨⟨Z671,(R (R Z4802 u72 72) u96 96),Z671,Z671⟩,⟨(R u29 Z1473 29),Z6000,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R Z7355 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R (R Z5302 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u103 Z1797 103),Z6496,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),Z7733,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨(R u88 Z1182 88),(R (R Z5531 u63 63) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1963,Z6798,Z1963,Z1963⟩,Z2764⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4550 u63 63) u96 96) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1380,(R (R (R Z5749 u63 63) u96 96) u127 127),Z1380,Z1380⟩,⟨(R Z2212 u44 44),Z7054,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z748 u16 16),(R (R Z4857 u72 72) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1498 93),Z6068,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z7497,Z2382,Z2382⟩,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨Z87,Z3647,Z87,Z87⟩,⟨Z1030,Z5358,Z1030,Z1030⟩,⟨Z1834,Z6564,Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z7797 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,(R Z4030 u72 72),Z291,Z291⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),Z5593,(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R u103 Z2019 103),(R Z6841 u44 44),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2784⟩,⟨⟨(R u12 Z519 12),(R (R Z4689 u63 63) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1406,Z5803,Z1406,Z1406⟩,⟨Z2238,(R Z7145 u44 44),Z2238,Z2238⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5067,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z6184,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7531,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,Z5388,Z1091,Z1091⟩,⟨Z1858,(R Z6630 u44 44),Z1858,Z1858⟩,(R Z2675 u124 124)⟩,⟨⟨(R Z325 u39 39),(R (R Z4251 u63 63) u127 127),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1327,(R (R Z5646 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2046,Z6890,Z2046,Z2046⟩,(R Z2835 u127 127)⟩,⟨⟨Z564,(R (R Z4761 u72 72) u106 106),Z564,Z564⟩,⟨(R u12 Z1427 12),(R (R Z5865 u63 63) u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2303 45),Z7278,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z930,(R (R Z5156 u63 63) u127 127),Z930,Z930⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6268 u44 44),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7549 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,(R (R Z5246 u63 63) u127 127),Z983,Z983⟩,⟨Z1750,Z6396,Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z7692,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3813,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1161,(R Z5474 u106 106),Z1161,Z1161⟩,⟨Z1936,(R Z6724 u44 44),Z1936,Z1936⟩,Z2743⟩,⟨⟨(R u65 Z434 65),(R (R Z4466 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z5716 u63 63) u96 96) u127 127),Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R Z6985 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u128 (R u88 Z2881 88) 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z4819 u72 72) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1484 93),Z6008,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),(R Z7378 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1010 u24 24),Z5314,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1809 103),Z6512,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2588 49),Z7742,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z256,Z3868,Z256,Z256⟩,⟨Z1193,Z5542,Z1193,Z1193⟩,⟨Z1972,Z6809,Z1972,Z1972⟩,Z2771⟩,⟨⟨Z484,(R (R Z4585 u63 63) u127 127),Z484,Z484⟩,⟨Z1389,Z5757,Z1389,Z1389⟩,⟨Z2221,Z7086,Z2221,Z2221⟩,(R u60 Z2949 60)⟩,⟨⟨(R u80 Z758 80),(R Z4862 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1502 29),Z6080,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z7513,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3660,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1034 88),(R Z5371 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1845,Z6584,Z1845,Z1845⟩,⟨(R u60 Z2633 60),(R Z7801 u44 44),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5606 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2024 103),(R Z6849 u44 44),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2791⟩,⟨⟨Z550,(R (R Z4706 u63 63) u127 127),Z550,Z550⟩,⟨Z1410,(R (R Z5813 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2273,(R Z7181 u44 44),Z2273,Z2273⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5091 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z6204,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7535,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1116 u24 24),(R Z5401 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1862,(R Z6644 u44 44),Z1862,Z1862⟩,(R Z2679 u124 124)⟩,⟨⟨Z343,Z4297,Z343,Z343⟩,⟨Z1336,(R Z5654 u96 96),Z1336,Z1336⟩,⟨(R Z2051 u39 39),Z6921,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2846⟩,⟨⟨(R u12 Z579 12),(R Z4772 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5956,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2315 109),Z7310,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z934,(R Z5172 u106 106),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6284,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z7555,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z958,(R (R Z5192 u63 63) u127 127),Z958,Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6366,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z7582,Z2522,Z2522⟩⟩,⟨⟨(R u12 Z149 12),Z3765,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u88 Z1125 88),(R (R Z5417 u63 63) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1868,Z6668,Z1868,Z1868⟩,Z2705⟩,⟨⟨Z354,(R Z4327 u96 96),Z354,Z354⟩,⟨Z1344,Z5667,Z1344,Z1344⟩,⟨(R u103 Z2059 103),Z6950,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2867⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4786 u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5976,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z7316,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R (R Z5276 u63 63) u127 127),Z989,Z989⟩,⟨(R Z1762 u106 106),(R Z6424 u44 44),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2555 113),Z7707,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3824,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),Z5495,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,Z6766,Z1948,Z1948⟩,Z2750⟩,⟨⟨Z455,(R Z4519 u96 96),Z455,Z455⟩,⟨Z1362,(R (R Z5736 u96 96) u106 106),Z1362,Z1362⟩,⟨(R Z2158 u44 44),Z7011,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u128 (R u88 Z2886 88) 128)⟩,⟨⟨(R u80 Z711 80),(R Z4836 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1490 93),Z6036,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z7390,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1022 88),(R Z5341 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1821,Z6536,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z7761,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z268,Z3877,Z268,Z268⟩,⟨(R u88 Z1234 88),(R Z5566 u106 106),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u103 Z2007 103),Z6831,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2776⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4608,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1394,(R (R Z5778 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2229,Z7091,Z2229,Z2229⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z4887 u72 72) u106 106),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1507 29),Z6132,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7520,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),Z5378,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,(R Z6603 u44 44),Z1850,Z1850⟩,⟨Z2651,(R Z7825 u44 44),Z2651,Z2651⟩⟩,⟨⟨Z300,(R Z4162 u106 106),Z300,Z300⟩,⟨(R u93 Z1299 93),(R Z5618 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2029 103),(R Z6863 u44 44),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2816 103)⟩,⟨⟨Z557,(R (R Z4730 u63 63) u127 127),Z557,Z557⟩,⟨(R u12 Z1416 12),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7208 u44 44),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u60 Z3009 60)⟩,⟨⟨Z908,(R (R Z5126 u63 63) u127 127),Z908,Z908⟩,⟨(R u29 Z1567 29),Z6224,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z7541,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R (R Z5207 u63 63) u127 127),Z967,Z967⟩,⟨Z1723,(R Z6376 u44 44),Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z7605 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z160,Z3774,Z160,Z160⟩,⟨(R u88 Z1135 88),Z5441,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6682,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4386,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1348,(R (R Z5697 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2067,Z6954,Z2067,Z2067⟩,Z2872⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4792 u72 72) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),Z5992,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z7345,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R Z5292 u106 106),Z997,Z997⟩,⟨(R Z1788 u39 39),Z6436,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R Z7715 u44 44),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1179 88),(R (R Z5508 u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1957,(R Z6772 u44 44),Z1957,Z1957⟩,Z2756⟩,⟨⟨Z465,(R Z4546 u96 96),Z465,Z465⟩,⟨Z1374,(R Z5743 u96 96),Z1374,Z1374⟩,⟨Z2189,(R Z7019 u44 44),Z2189,Z2189⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z745 u16 16),(R (R Z4849 u72 72) u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1495 93),Z6059,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z7493,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1027 88),(R Z5352 u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1828,Z6552,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z7776 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z3910,Z282,Z282⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5580 u63 63) u127 127),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u103 Z2013 103),Z6837,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2780⟩,⟨⟨(R u12 Z513 12),(R Z4654 u106 106),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1401,(R Z5796 u106 106),Z1401,Z1401⟩,⟨Z2235,Z7120,Z2235,Z2235⟩,Z2990⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R (R Z4897 u63 63) u72 72) u127 127),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1531 93),Z6160,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7525,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z5384,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6616,Z1854,Z1854⟩,⟨Z2667,Z7846,Z2667,Z2667⟩⟩,⟨⟨Z317,(R (R Z4188 u63 63) u127 127),Z317,Z317⟩,⟨Z1321,Z5638,Z1321,Z1321⟩,⟨Z2043,Z6869,Z2043,Z2043⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z561 u76 76),(R Z4754 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5856 u63 63) u127 127),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2299 45),(R Z7265 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3045⟩,⟨⟨Z926,(R Z5146 u96 96),Z926,Z926⟩,⟨(R (R Z1604 u96 96) u127 127),Z6252,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2509 113),(R Z7546 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R (R Z5234 u63 63) u127 127),Z979,Z979⟩,⟨Z1735,Z6386,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z7689,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z183,Z3800,Z183,Z183⟩,⟨Z1146,(R (R (R Z5463 u63 63) u96 96) u127 127),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6696,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2734⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4426 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1353,(R (R Z5707 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2083,(R Z6964 u44 44),Z2083,Z2083⟩,(R u88 Z2876 88)⟩,⟨⟨(R Z692 u16 16),(R Z4803 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1474 29),(R Z6002 u44 44),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R Z7370 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,Z5305,Z1004,Z1004⟩,⟨(R u103 Z1798 103),Z6500,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),(R Z7734 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u88 Z1183 88),(R (R Z5535 u96 96) u106 106),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1968,(R Z6799 u44 44),Z1968,Z1968⟩,Z2768⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4551 u63 63) u96 96) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1381,(R (R (R Z5752 u63 63) u96 96) u127 127),Z1381,Z1381⟩,⟨Z2217,Z7082,Z2217,Z2217⟩,Z2942⟩,⟨⟨(R u80 Z755 80),(R (R (R (R Z4858 u63 63) u72 72) u96 96) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1499 93),Z6072,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z7498,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨Z1031,(R (R Z5362 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1837,Z6572,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z7798 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,(R (R (R Z4045 u63 63) u72 72) u127 127),Z292,Z292⟩,⟨Z1254,(R (R Z5597 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u103 Z2020 103),Z6842,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2785⟩,⟨⟨(R u12 Z522 12),(R (R Z4690 u63 63) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1407,(R (R Z5806 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2239,(R Z7152 u44 44),Z2239,Z2239⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5079,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z6192,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7532 u44 44),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z5389 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1859,(R Z6632 u44 44),Z1859,Z1859⟩,(R Z2676 u124 124)⟩,⟨⟨Z340,Z4278,Z340,Z340⟩,⟨Z1330,(R (R Z5649 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2048,(R Z6894 u44 44),Z2048,Z2048⟩,Z2840⟩,⟨⟨(R u12 Z567 12),(R Z4766 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5871 u63 63) u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2312 45),Z7285,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3049 u124 124)⟩,⟨⟨Z931,(R Z5158 u106 106),Z931,Z931⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6272,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7550 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,(R (R Z5257 u63 63) u127 127),Z984,Z984⟩,⟨Z1751,Z6408,Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z7697,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3818,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1165,Z5475,Z1165,Z1165⟩,⟨Z1937,Z6737,Z1937,Z1937⟩,Z2744⟩,⟨⟨(R u65 Z440 65),Z4494,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R Z5720 u96 96),Z1357,Z1357⟩,⟨(R u109 Z2128 109),Z6987,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u88 Z2882 88)⟩,⟨⟨Z696,(R Z4824 u72 72),Z696,Z696⟩,⟨(R u93 Z1485 93),Z6012,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),(R Z7379 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1015 u24 24),Z5317,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z1810 103),Z6516,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2589 49),Z7743,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨Z1194,Z5545,Z1194,Z1194⟩,⟨Z1973,(R Z6811 u44 44),Z1973,Z1973⟩,Z2772⟩,⟨⟨Z491,(R (R Z4586 u63 63) u127 127),Z491,Z491⟩,⟨Z1390,Z5759,Z1390,Z1390⟩,⟨Z2222,Z7087,Z2222,Z2222⟩,(R u60 Z2950 60)⟩,⟨⟨(R u80 Z760 80),(R Z4863 u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1503 29),Z6084,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7514,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1035,(R (R (R Z5372 u63 63) u96 96) u127 127),Z1035,Z1035⟩,⟨Z1846,Z6588,Z1846,Z1846⟩,⟨(R u60 Z2639 60),Z7810,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z296 u72 72),Z4130,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2025 103),Z6850,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2794⟩,⟨⟨Z551,(R (R Z4707 u63 63) u127 127),Z551,Z551⟩,⟨Z1411,(R (R Z5816 u63 63) u127 127),Z1411,Z1411⟩,⟨(R (R Z2289 u106 106) u124 124),Z7202,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u60 Z3002 60)⟩,⟨⟨Z883,(R (R Z5101 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1555 29),(R Z6208 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7536,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z5402 u63 63) u106 106) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1864,(R Z6648 u44 44),Z1864,Z1864⟩,(R Z2680 u124 124)⟩,⟨⟨(R u103 Z344 103),Z4299,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1337,(R (R Z5656 u96 96) u106 106),Z1337,Z1337⟩,⟨(R Z2052 u39 39),(R Z6925 u44 44),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2852⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4773 u72 72) u96 96),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5960,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2316 109),Z7311,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z936,(R (R (R Z5177 u63 63) u106 106) u127 127),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6288,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z7559,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28890 ok28890)
