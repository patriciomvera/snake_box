import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s16177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138000521805862) (lf 57349) (lf 57349)) (lf 1548443) (lf 128108474212521) (lf 3391869)) (node (node (lf 25840603750407) (lf 1108015261108060268) (lf 25840603750407) (lf 25840603750407)) (lf 112713432342661) (lf 68727329169461) (lf 15034024131)) (node (node (lf 88858040197222780681601030) (lf 792724804888477732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1098999269653364932) (lf 2056427) (lf 14362001472)) (node (node (lf 105015240155303) (lf 9076861061328427384936) (lf 105015240155303) (lf 105015240155303)) (lf 140752589668572) (lf 3440927) (lf 138004547862536))) (node (node (node (lf 2483101701) (lf 138001998282822) (lf 2483101701) (lf 2483101701)) (lf 8389140541) (lf 1941613) (lf 11544059948)) (node (node (lf 3556941829) (lf 1098969576328445960) (lf 3556941829) (lf 3556941829)) (lf 127556839325892) (lf 9150688575524852891828) (lf 116558836432926)) (node (node (lf 128104447402149) (lf 1044925280483475492) (lf 128104447402149) (lf 128104447402149)) (lf 135254830145746) (lf 14093884496544902398014) (lf 138552693194836)) (node (lf 97318457409704) (lf 8929278100447367282850) (lf 3359031) (lf 738675560569667598))) (node (node (node (lf 1543626759) (lf 1044942876092203076) (lf 1543626759) (lf 1543626759)) (lf 4228309039) (lf 1957999) (lf 14227767363)) (node (node (lf 1288081174635470870) (lf 1108015258624950280) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 130305886822541) (lf 135805995245751) (lf 13423181868)) (node (node (lf 15772016811) (lf 1044926379995103270) (lf 15772016811) (lf 15772016811)) (lf 2056415) (lf 141304157634784) (lf 783718698434543656)) (node (lf 11363716799950764785700) (lf 15906676901) (lf 3162439) (lf 16845766676))) (node (node (node (lf 13624254603) (lf 129752774836312) (lf 13624254603) (lf 13624254603)) (lf 21475369022) (lf 202317522370664) (lf 963857187447529502)) (node (node (lf 29140078370853) (lf 891802890870751254) (lf 29140078370853) (lf 29140078370853)) (lf 16309199059) (lf 1693419988130267224) (lf 12080119860)) (node (node (lf 130303739076749) (lf 1071984266475061352) (lf 130303739076749) (lf 130303739076749)) (lf 16980353229) (lf 3326217) (lf 85221546491912)) (node (lf 16711606453) (lf 16577798375) (lf 3514795) (lf 129752774836246)))) (node (node (node (node (lf 1335429) (lf 1130512369261789222) (lf 1335429) (lf 1335429)) (lf 2056383) (lf 1049465172316979368) (lf 3539325)) (node (node (lf 96217938911371) (lf 1108016360619688046) (lf 96217938911371) (lf 96217938911371)) (lf 8412634141899923931268) (lf 139104664576213) (lf 963886874261880867)) (node (node (lf 96218610196615) (lf 1153012775078117412) (lf 96218610196615) (lf 96218610196615)) (lf 134155184283844) (lf 14020088513050138345532) (lf 17046683712)) (node (lf 131403519221903) (lf 1925349) (lf 3195173) (lf 17181138952))) (node (node (node (lf 4630618117) (lf 138004279984232) (lf 4630618117) (lf 4630618117)) (lf 499757) (lf 139104127639725) (lf 12215148598)) (node (node (lf 30238650327059) (lf 127555160834056) (lf 30238650327059) (lf 30238650327059)) (lf 15570903238) (lf 69827109511255) (lf 139648580960286)) (node (node (lf 11879653541) (lf 9003056033251550101540) (lf 11879653541) (lf 11879653541)) (lf 189121973370964) (lf 141304358953151) (lf 139652339056726)) (node (lf 1466419) (lf 7047258149) (lf 3350935) (lf 85221681332238))) (node (node (node (lf 11208351879) (lf 1071964473856475204) (lf 11208351879) (lf 11208351879)) (lf 8523341855) (lf 140203773485231) (lf 1835075)) (node (node (lf 1843359) (lf 78071231332366) (lf 1843359) (lf 1843359)) (lf 1062970472097464460) (lf 9372063017957968363734) (lf 15033794604)) (node (node (lf 11068532865973856059404) (lf 9003056034351061729318) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1728667) (lf 3219847) (lf 810742495222071340)) (node (lf 16443154597) (lf 1892455) (lf 3424597) (lf 129752774836244))) (node (node (node (lf 3020005387) (lf 138005084799064) (lf 3020005387) (lf 3020005387)) (lf 614467) (lf 16443662547) (lf 112161730093100)) (node (node (lf 99517413531813) (lf 1044926379994693654) (lf 99517413531813) (lf 99517413531813)) (lf 16309182611) (lf 141303956300009) (lf 136351522422836)) (node (node (lf 8707709976289488486540) (lf 1108015262517346412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6376054815) (lf 3178773) (lf 90170355646472)) (node (lf 1482921) (lf 16040911047) (lf 3309929) (lf 747687708499165220)))) (node (node (node (node (lf 1597575) (lf 1062940781927301158) (lf 1597575) (lf 1597575)) (lf 1400987) (lf 1925227) (lf 3441023)) (node (node (lf 95667109314694) (lf 96768029392904) (lf 95667109314694) (lf 95667109314694)) (lf 12027736550504384708614) (lf 139104933028021) (lf 1135043456478969976)) (node (node (lf 8486322021408760414342) (lf 1044931881579905060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 65426915254295) (lf 141304224653533) (lf 17047289982)) (node (lf 7010555477762724118670) (lf 1990887) (lf 3162411) (lf 138000521592844))) (node (node (node (lf 13221601413) (lf 138004682637422) (lf 13221601413) (lf 13221601413)) (lf 16980091061) (lf 130307497500845) (lf 1638435)) (node (node (lf 10256777044238822162438) (lf 140750776483848) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 13758980235) (lf 113038991888536552793096246) (lf 116559507521576)) (node (node (lf 1044931881915957412) (lf 882802295128490022) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12765696389844770111562) (lf 9445881521099733975230) (lf 138555109113976)) (node (lf 16308936883) (lf 7852564517) (lf 3473729) (lf 1071941932995690510))) (node (node (node (lf 1188972292462395396) (lf 1044943975603830854) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 12819226783) (lf 131407344877742) (lf 16912449603)) (node (node (lf 319523) (lf 1044931880103510030) (lf 319523) (lf 319523)) (lf 909383) (lf 2039929) (lf 11677466670)) (node (node (lf 130303739125925) (lf 1153056755678101542) (lf 130303739125925) (lf 130303739125925)) (lf 8389369941) (lf 3449251) (lf 1144009971319963694)) (node (lf 11437512784544503578662) (lf 7047274535) (lf 3211609) (lf 135250333057044))) (node (node (node (lf 112711552835717) (lf 1130534363923857512) (lf 112711552835717) (lf 112711552835717)) (lf 1663171) (lf 16309182643) (lf 1116987276527599660)) (node (node (lf 125906229502117) (lf 11811880982) (lf 125906229502117) (lf 125906229502117)) (lf 64327403610181) (lf 16712114409) (lf 13691699254)) (node (node (lf 25841409253391) (lf 1098987168514900038) (lf 25841409253391) (lf 25841409253391)) (lf 15101321431) (lf 3277079) (lf 107762541953032)) (node (lf 516157) (lf 15503777959) (lf 3309941) (lf 1130512369127571492)))) (node (node (node (node (lf 7158066364012550996100) (lf 140748629696550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1548349) (lf 15906726059) (lf 10940039198)) (node (node (lf 1543675923) (lf 140748494503944) (lf 1543675923) (lf 1543675923)) (lf 1035937878814244998) (lf 139104664330421) (lf 100066161770526)) (node (node (lf 57727112241161) (lf 1107982276363206692) (lf 57727112241161) (lf 57727112241161)) (lf 135804116164807) (lf 9445872513899808129212) (lf 16913105020)) (node (lf 8781505959783715618958) (lf 1925315) (lf 3457327) (lf 1130534357749841932))) (node (node (node (lf 1006706695) (lf 138005219508342) (lf 1006706695) (lf 1006706695)) (lf 4362592311) (lf 1067481769849749676) (lf 1671331)) (node (node (lf 156136825651220) (lf 1062977062656868360) (lf 156136825651220) (lf 156136825651220)) (lf 112713566560397) (lf 140204444672215) (lf 139649252048936)) (node (node (lf 11745468587) (lf 140749300875302) (lf 11745468587) (lf 11745468587)) (lf 2056413) (lf 141304359002337) (lf 9150341752166807830558)) (node (lf 8929043885775664726162) (lf 15638241477) (lf 3195205) (lf 10402054164))) (node (node (node (lf 1006739467) (lf 1071965573368102982) (lf 1006739467) (lf 1006739467)) (lf 175926223028284) (lf 7449976937) (lf 17046683715)) (node (node (lf 1368227) (lf 9076861011850404134926) (lf 1368227) (lf 1368227)) (lf 5033746447) (lf 66528306077785) (lf 15033810990)) (node (node (lf 130304007577765) (lf 140750777352262) (lf 130304007577765) (lf 130304007577765)) (lf 15101305037) (lf 3178761) (lf 9372062982216054931510)) (node (lf 16577388711) (lf 7986798663) (lf 3391835) (lf 107762541953046))) (node (node (node (lf 918828891447050372) (lf 1130538761970434152) (lf 918828891447050372) (lf 918828891447050372)) (lf 1459221259480481796) (lf 68727597867093) (lf 1116991674574110772)) (node (node (lf 1368103) (lf 140750776483862) (lf 1368103) (lf 1368103)) (lf 102762974726248130400632900) (lf 1040507) (lf 139650191573046)) (node (node (lf 11142328842320922066958) (lf 1153056757825585222) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 14967038111) (lf 3490077) (lf 10402594824)) (node (lf 11585104751533025017898) (lf 13282196222757368004648) (lf 3539321) (lf 1071946881670430756))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 882796796832153638) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564851) (lf 136904835670185) (lf 3416479)) (node (node (lf 2080497671) (lf 1130538762238869612) (lf 2080497671) (lf 2080497671)) (lf 125908377215173) (lf 112434676557187077582389332) (lf 136352864952440)) (node (node (lf 88859811084653856798556166) (lf 747687704002871332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 120960574963908) (lf 2072701) (lf 1835072)) (node (node (lf 97318524477583) (lf 9076870070726705397868) (lf 97318524477583) (lf 97318524477583)) (lf 843843) (lf 3473695) (lf 130852286480392))) (node (node (node (lf 4630585349) (lf 11812429912) (lf 4630585349) (lf 4630585349)) (lf 4094074925) (lf 8389501035) (lf 11678277678)) (node (node (lf 5704425477) (lf 140748628738056) (lf 5704425477) (lf 5704425477)) (lf 13490503876) (lf 9298262528114529304756) (lf 117658348077086)) (node (node (lf 11879653543) (lf 1107975676206186532) (lf 11879653543) (lf 11879653543)) (lf 135254360342726) (lf 14093884496544365527102) (lf 139652204838996)) (node (lf 11879694508) (lf 1876069) (lf 3424567) (lf 96767426281486))) (node (node (node (lf 2617434119) (lf 1130531062973005892) (lf 2617434119) (lf 2617434119)) (lf 4228309023) (lf 7449927727) (lf 14362001443)) (node (node (lf 1288081174635470862) (lf 140753998102536) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1062970472097464516) (lf 140204310323415) (lf 13691617324)) (node (node (lf 1417261) (lf 1107976775717814310) (lf 1417261) (lf 1417261)) (lf 1826971) (lf 3162371) (lf 9150404808059149271080)) (node (lf 11363716799950764785684) (lf 16443547845) (lf 3211591) (lf 107762541953044))) (node (node (node (lf 13624270987) (lf 138004547862616) (lf 13624270987) (lf 13624270987)) (lf 21475369020) (lf 1990771) (lf 1116982328389730334)) (node (node (lf 88253503491431971867082756) (lf 90165859352598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14295916691) (lf 141303956300021) (lf 13691682868)) (node (node (lf 6936768500368374268044) (lf 1099005864239333480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1826911) (lf 3178765) (lf 85221680726024)) (node (lf 1499305) (lf 15638257863) (lf 3162467) (lf 138004547862550)))) (node (node (node (node (lf 1597573) (lf 91269867700262) (lf 1597573) (lf 1597573)) (lf 1466539) (lf 9150634525732254580904) (lf 3359103)) (node (node (lf 96217938911367) (lf 96766552817672) (lf 96217938911367) (lf 96217938911367)) (lf 8412670170696942895236) (lf 139104664576181) (lf 1117009266760155220)) (node (node (lf 6715398561535624495238) (lf 882802294994272292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1761367) (lf 114852565098911132447113276) (lf 1671368)) (node (lf 131403384971407) (lf 1990885) (lf 3309861) (lf 85221546557452))) (node (node (node (lf 4630683653) (lf 129754184507500) (lf 4630683653) (lf 4630683653)) (lf 8389107757) (lf 130307900154029) (lf 524323)) (node (node (lf 30238650327047) (lf 134152230699016) (lf 30238650327047) (lf 30238650327047)) (lf 15570903236) (lf 69827109511223) (lf 98967321215016)) (node (node (lf 128104984289445) (lf 9076843009546522525732) (lf 128104984289445) (lf 128104984289445)) (lf 1549304248486510676) (lf 141304358887615) (lf 16644833400)) (node (lf 3691421747) (lf 7315693637) (lf 3375425) (lf 1044920335231418382))) (node (node (node (lf 13355835527) (lf 1130534361507938372) (lf 13355835527) (lf 13355835527)) (lf 12819292335) (lf 140203773452463) (lf 1835203)) (node (node (lf 1835166) (lf 1107963581577740302) (lf 1835166) (lf 1835166)) (lf 8707854107422429315212) (lf 9372063017957968363702) (lf 136350985551916)) (node (node (lf 97318390292645) (lf 9076843010646034153510) (lf 97318390292645) (lf 97318390292645)) (lf 2056395) (lf 3260675) (lf 7896017206044386557996)) (node (lf 1098981675319574692) (lf 7449944167) (lf 3539285) (lf 138004547862548))) (node (node (node (lf 3020005381) (lf 1062977065811017832) (lf 3020005381) (lf 3020005381)) (lf 680003) (lf 16443662515) (lf 112163273670700)) (node (node (lf 95119098552453) (lf 1107976775717404694) (lf 95119098552453) (lf 95119098552453)) (lf 8929188018558074372242) (lf 16712130793) (lf 138550545711156)) (node (node (lf 8707709974640019669132) (lf 1108016362028974190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1040479) (lf 3195157) (lf 91269867290632)) (node (lf 2039989) (lf 16040911015) (lf 3285391) (lf 96768030367780)))) (node (node (node (node (lf 1204363) (lf 1130533259983028262) (lf 1204363) (lf 1204363)) (lf 2056363) (lf 7449976939) (lf 3506559)) (node (node (lf 95668115988618) (lf 90165859352584) (lf 95668115988618) (lf 95668115988618)) (lf 127008023060679) (lf 136905641074869) (lf 92369580261406)) (node (node (lf 1384489) (lf 1062946280089419812) (lf 1384489) (lf 1384489)) (lf 65426780905495) (lf 9445872513900345131228) (lf 14228750420)) (node (lf 8781505959783715651750) (lf 1892547) (lf 3375405) (lf 882790748511567884))) (node (node (node (lf 13221798021) (lf 134152231018612) (lf 13221798021) (lf 13221798021)) (lf 16980091053) (lf 139104127393965) (lf 1638563)) (node (node (lf 1302683) (lf 127550328864776) (lf 1302683) (lf 1302683)) (lf 15772246155) (lf 140204444672243) (lf 15033761832)) (node (node (lf 1400875) (lf 96768164036646) (lf 1400875) (lf 1400875)) (lf 1827037) (lf 9445881521099197104318) (lf 139654620758136)) (node (lf 12282388627) (lf 6778560549) (lf 3522881) (lf 1130534357884059662))) (node (node (node (lf 1188972292462395396) (lf 1130531063107223622) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 17114325167) (lf 139654017663150) (lf 16913031292)) (node (node (lf 352291) (lf 891790797451083790) (lf 352291) (lf 352291)) (lf 581647) (lf 66528440393833) (lf 13423198254)) (node (node (lf 130303739125901) (lf 1098986073030033476) (lf 130303739125901) (lf 130303739125901)) (lf 761941) (lf 3482023) (lf 1135006070465888308)) (node (lf 11437512784544503578646) (lf 7986864231) (lf 3277145) (lf 90170355646486))) (node (node (node (lf 94567463469188) (lf 1099005862830047336) (lf 94567463469188) (lf 94567463469188)) (lf 1728707) (lf 9224480056519836713138) (lf 109963243708468)) (node (node (lf 8412526040113757855906) (lf 135251742343190) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 48933972254741) (lf 17249018089) (lf 15033876534)) (node (node (lf 34637770711055) (lf 140750776631366) (lf 34637770711055) (lf 34637770711055)) (lf 17114603743) (lf 3293463) (lf 138001863180296)) (node (lf 499755) (lf 9076870068535266164902) (lf 3277175) (lf 90170356072484)))) (node (node (node (node (lf 1089541) (lf 107763951951940) (lf 1089541) (lf 1089541)) (lf 4362575925) (lf 16040943819) (lf 10603749406)) (node (node (lf 14161436819) (lf 96768163627016) (lf 14161436819) (lf 14161436819)) (lf 8486466154191170060422) (lf 9298276040563618513108) (lf 10603724830)) (node (node (lf 57727112224777) (lf 140749300858916) (lf 57727112224777) (lf 57727112224777)) (lf 135804653068487) (lf 9335178535360133824700) (lf 17047322750)) (node (lf 8781505959233624260750) (lf 1925283) (lf 3506479) (lf 1098963530625744908))) (node (node (node (lf 1543577607) (lf 17181311131) (lf 1543577607) (lf 1543577607)) (lf 4362592303) (lf 1135037413930401964) (lf 1671235)) (node (node (lf 156136825651212) (lf 1099005860212703240) (lf 156136825651212) (lf 156136825651212)) (lf 130305886871693) (lf 140204444672183) (lf 98967589650476)) (node (node (lf 11611234443) (lf 891803991590617126) (lf 11611234443) (lf 11611234443)) (lf 1810587) (lf 141304358969569) (lf 9371765731446508404766)) (node (lf 1482805) (lf 15638241445) (lf 3260741) (lf 90170355646484))) (node (node (node (lf 2885787659) (lf 1130534361642156102) (lf 2885787659) (lf 2885787659)) (lf 175926223028284) (lf 909421) (lf 774708756708950046)) (node (node (lf 1400995) (lf 96768029392916) (lf 1400995) (lf 1400995)) (lf 7449665551) (lf 1693419988264583272) (lf 136351119769646)) (node (node (lf 103915728511117) (lf 135251742343256) (lf 103915728511117) (lf 103915728511117)) (lf 16980386013) (lf 3211529) (lf 1117010363385823296)) (node (lf 1107989974220161190) (lf 7986798631) (lf 3490139) (lf 108862053597206))) (node (node (node (lf 112161729912964) (lf 1071986464089030764) (lf 112161729912964) (lf 112161729912964)) (lf 11953940565910645915652) (lf 68727597867061) (lf 1135006073083625524)) (node (node (lf 30239724216359) (lf 134148203937814) (lf 30239724216359) (lf 30239724216359)) (lf 102762974726248130400632852) (lf 2072827) (lf 1638464)) (node (node (lf 11142328850567594852366) (lf 1099005860212703320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 17114587295) (lf 3522845) (lf 127553751547912)) (node (lf 1564861) (lf 136904835915977) (lf 3187075) (lf 1107975678689460260))))) (node (node (node (node (node (lf 1106053) (lf 1130511269750145062) (lf 1106053) (lf 1106053)) (lf 1564843) (lf 1117020816129425608) (lf 3441021)) (node (node (lf 3154370575) (lf 140753327317100) (lf 3154370575) (lf 3154370575)) (lf 117111478853765) (lf 112434528969722038816768052) (lf 116561923440675)) (node (node (lf 88859811120682653817520134) (lf 8707610890496253411364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 134155184283858) (lf 14020088513050675347516) (lf 16643981376)) (node (node (lf 131403519221927) (lf 9076897092324469669996) (lf 131403519221927) (lf 131403519221927)) (lf 106994141370981130044981282) (lf 3490079) (lf 138004682096648))) (node (node (node (lf 1409392645) (lf 16845766744) (lf 1409392645) (lf 1409392645)) (lf 499765) (lf 8389500973) (lf 12080930868)) (node (node (lf 5704687637) (lf 107763951239176) (lf 5704687637) (lf 5704687637)) (lf 127556839325892) (lf 9298276040562678857908) (lf 136350046027806)) (node (node (lf 128104984289447) (lf 140748494929956) (lf 128104984289447) (lf 128104984289447)) (lf 135254830145734) (lf 115457101795695841518534718) (lf 15034138710)) (node (lf 11879694504) (lf 7852597349) (lf 3359035) (lf 882790748645785614))) (node (node (node (lf 4764917767) (lf 1062957274601717828) (lf 4764917767) (lf 4764917767)) (lf 8523341879) (lf 1040495) (lf 14362632278)) (node (node (lf 12819095695) (lf 9076861010750892507148) (lf 12819095695) (lf 12819095695)) (lf 990904631520952460) (lf 140204310323383) (lf 116559775957036)) (node (node (lf 59926403915789) (lf 140748629147686) (lf 59926403915789) (lf 59926403915789)) (lf 1728715) (lf 3187075) (lf 112163609182248)) (node (lf 12148170917) (lf 16443547813) (lf 3260743) (lf 10402594836))) (node (node (node (lf 7453250302387237781643) (lf 130852286480472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 565315) (lf 7986913395) (lf 774711505823563816)) (node (node (lf 88255274378863047984037892) (lf 1044925280483049494) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16309215443) (lf 136905775554793) (lf 116560312827956)) (node (node (lf 8707709976289488486564) (lf 140753059053672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 778327) (lf 3195149) (lf 10402037768)) (node (lf 16711606441) (lf 15638257831) (lf 3178857) (lf 134150821412886)))) (node (node (node (node (lf 1138823) (lf 1044926383417786406) (lf 1138823) (lf 1138823)) (lf 1466523) (lf 1117020816129196200) (lf 3383707)) (node (node (lf 783713206178758790) (lf 127550328324104) (lf 783713206178758790) (lf 783713206178758790)) (lf 8412670172895966150788) (lf 139104933028069) (lf 1135023665269669972)) (node (node (lf 8486322024707362447522) (lf 891809494249029668) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 65426915254343) (lf 141304224719085) (lf 1835208)) (node (lf 131403384938639) (lf 1876131) (lf 3162407) (lf 738675560435449868))) (node (node (node (lf 4630814725) (lf 138004548419692) (lf 4630814725) (lf 4630814725)) (lf 1024061) (lf 139104127590605) (lf 1335360)) (node (node (lf 47830836371463) (lf 17181310984) (lf 47830836371463) (lf 47830836371463)) (lf 1663051) (lf 66528440148023) (lf 11274813480)) (node (node (lf 15637749925) (lf 1153049058962374692) (lf 15637749925) (lf 15637749925)) (lf 189124053770326) (lf 9445881521099734106334) (lf 16913268860)) (node (lf 12282405043) (lf 7315693605) (lf 3408193) (lf 1130531059349127182))) (node (node (node (lf 13356032135) (lf 1098986071620747332) (lf 13356032135) (lf 13356032135)) (lf 12819292319) (lf 139654017663206) (lf 16644333688)) (node (node (lf 1335331) (lf 792723703900438542) (lf 1335331) (lf 1335331)) (lf 1062970472097415308) (lf 9150697582724241866934) (lf 138550008840236)) (node (node (lf 97318390292621) (lf 1153049059096592422) (lf 97318390292621) (lf 97318390292621)) (lf 1663131) (lf 3318163) (lf 9297969755648862617644)) (node (lf 1499191) (lf 7986815079) (lf 3424599) (lf 130852286480404))) (node (node (node (lf 1206988890263601156) (lf 1130533264412213352) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1614019) (lf 16577880275) (lf 954857689941966892)) (node (node (lf 125905692598437) (lf 140748628738070) (lf 125905692598437) (lf 125905692598437)) (lf 1744981) (lf 141303956283625) (lf 139650057355316)) (node (node (lf 8707709976289488437388) (lf 140753998577782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 778271) (lf 3277077) (lf 11812429832)) (node (lf 2039977) (lf 16577781959) (lf 3457393) (lf 882795697320525860)))) (node (node (node (node (lf 1335435) (lf 1071947981182058534) (lf 1335435) (lf 1335435)) (lf 2056347) (lf 16040960235) (lf 3539327)) (node (node (lf 95668115988614) (lf 1062939679260966920) (lf 95668115988614) (lf 95668115988614)) (lf 118210990497927) (lf 139104664461525) (lf 94568603549726)) (node (node (lf 22542605918217) (lf 1071953479344177188) (lf 22542605918217) (lf 22542605918217)) (lf 103367511432038939215151174) (lf 9445872513900345131196) (lf 1835212)) (node (lf 8781442908838841073806) (lf 1892515) (lf 3359023) (lf 1044920335097200652))) (node (node (node (lf 107763146522757) (lf 138005085290612) (lf 107763146522757) (lf 107763146522757)) (lf 138551150149804) (lf 1135037413930598604) (lf 1638467)) (node (node (lf 1269907) (lf 135247849783304) (lf 1269907) (lf 1269907)) (lf 1053954476615417994) (lf 136905775538391) (lf 136350717116456)) (node (node (lf 3154485291) (lf 1044931881714122790) (lf 3154485291) (lf 3154485291)) (lf 1810643) (lf 9408965512754617893054) (lf 139654889193596)) (node (lf 16308953267) (lf 15906709733) (lf 3547567) (lf 1098963530759962638))) (node (node (node (lf 145138219294726) (lf 1062958374113345606) (lf 145138219294726) (lf 145138219294726)) (lf 17114325151) (lf 139654017630382) (lf 17046683683)) (node (node (lf 417827) (lf 9076689875064563744782) (lf 417827) (lf 417827)) (lf 909327) (lf 66528440393817) (lf 13691633710)) (node (node (lf 103915728511141) (lf 108863463030854) (lf 103915728511141) (lf 103915728511141)) (lf 1024093) (lf 3514795) (lf 1116992771199598646)) (node (lf 12282388647) (lf 7449927751) (lf 3342681) (lf 91269867290646))) (node (node (node (lf 112159649513604) (lf 1130537662458789992) (lf 112159649513604) (lf 112159649513604)) (lf 1613893) (lf 2007157) (lf 112162266964020)) (node (node (lf 8412490009117514285188) (lf 1098987168514752534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 64327403610133) (lf 1153058410315284712) (lf 136351656640566)) (node (node (lf 61026049777679) (lf 9076861042636729712710) (lf 61026049777679) (lf 61026049777679)) (lf 15101321375) (lf 3391773) (lf 108862053597192)) (node (lf 516139) (lf 1908841) (lf 3424633) (lf 1044925283906158628)))) (node (node (node (node (lf 872488965) (lf 138001864065092) (lf 872488965) (lf 872488965)) (lf 4362575917) (lf 16040943787) (lf 11274616867)) (node (node (lf 115460667555987) (lf 91265370996744) (lf 115460667555987) (lf 115460667555987)) (lf 1035945575395639430) (lf 9298276040563618513076) (lf 13423067166)) (node (node (lf 97318121824421) (lf 891802892078989348) (lf 97318121824421) (lf 97318121824421)) (lf 1108007568553951430) (lf 2089087) (lf 15034122324)) (node (lf 97318524526761) (lf 1990851) (lf 3391797) (lf 1107970729880502284))) (node (node (node (lf 2617319431) (lf 17181925552) (lf 2617319431) (lf 2617319431)) (lf 4362592287) (lf 9298226494919463764140) (lf 1671363)) (node (node (lf 1302559) (lf 1108013059601661960) (lf 1302559) (lf 1302559)) (lf 130306960629957) (lf 140204310421719) (lf 100067101294636)) (node (node (lf 15772000427) (lf 9076689888258703278118) (lf 15772000427) (lf 15772000427)) (lf 1827027) (lf 141304224751841) (lf 7896161313535881281566)) (node (lf 64324987412501) (lf 16443613413) (lf 3293509) (lf 91269867290644))) (node (node (node (lf 5033287691) (lf 140750777180230) (lf 5033287691) (lf 5033287691)) (lf 175926223028284) (lf 909417) (lf 810737553727979550)) (node (node (lf 1466531) (lf 1108015258624950292) (lf 1466531) (lf 1466531)) (lf 5839167571) (lf 1693419988264583256) (lf 138550143057966)) (node (node (lf 130304812916909) (lf 17181311064) (lf 130304812916909) (lf 130304812916909)) (lf 14832804045) (lf 3260681) (lf 1144050653250650176)) (node (lf 12282405033) (lf 6912794663) (lf 3539291) (lf 10402594838))) (node (node (node (lf 1171471) (lf 1130534364192292972) (lf 1171471) (lf 1171471)) (lf 117111747322053) (lf 66528305913909) (lf 13691846851)) (node (node (lf 56628540203047) (lf 1108015258624950294) (lf 56628540203047) (lf 56628540203047)) (lf 134704470319301) (lf 2089211) (lf 1671232)) (node (node (lf 11142328850567594819598) (lf 1108015258624950360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 17248821471) (lf 3359007) (lf 138004279394312)) (node (lf 1548467) (lf 128108608430249) (lf 3219847) (lf 140748495478820))))) (node (node (node (node (node (lf 1138821) (lf 891803996086911014) (lf 1138821) (lf 1138821)) (lf 1564827) (lf 1117020816129425576) (lf 3506557)) (node (node (lf 9961448981879698046982) (lf 1099009161364930670) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 117111747289221) (lf 139104933028083) (lf 136353133387896)) (node (node (lf 88859811120685952352403462) (lf 9002758795676143108132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 134154714497220) (lf 14020088513050675216444) (lf 16912449600)) (node (node (lf 105015240155279) (lf 1153056760375722092) (lf 105015240155279) (lf 105015240155279)) (lf 1892581) (lf 3178789) (lf 135250333057032))) (node (node (node (lf 2483134469) (lf 127555161251944) (lf 2483134469) (lf 2483134469)) (lf 8389107765) (lf 139104127639757) (lf 12080144436)) (node (node (lf 10182981059645083369476) (lf 11811880968) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 127556839325892) (lf 2023543) (lf 138549069316126)) (node (node (lf 15637749927) (lf 8707908128071660404772) (lf 15637749927) (lf 15637749927)) (lf 66526426882133) (lf 141304358953199) (lf 138552827412566)) (node (lf 11879678120) (lf 7047258181) (lf 3391803) (lf 1130511268139532302))) (node (node (node (lf 4765048839) (lf 1130533261996294212) (lf 4765048839) (lf 4765048839)) (lf 4228243487) (lf 909359) (lf 1835171)) (node (node (lf 999903581552459918) (lf 891790796242731022) (lf 999903581552459918) (lf 999903581552459918)) (lf 1062962225558880396) (lf 140204310192311) (lf 117659287601196)) (node (node (lf 11068532865973856059428) (lf 8707908129171172032550) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 2056403) (lf 3195139) (lf 1117015864165466152)) (node (lf 12685058213) (lf 15369543845) (lf 3375445) (lf 127553751547924))) (node (node (node (lf 1155085) (lf 134150821412952) (lf 1155085) (lf 1155085)) (lf 581699) (lf 16577896691) (lf 109962706837548)) (node (node (lf 88255274414891845003001860) (lf 1107975676205760534) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14430134419) (lf 16712130805) (lf 15033860148)) (node (node (lf 8707655931444491223180) (lf 1071986465498316908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8523604055) (lf 3162383) (lf 10402054152)) (node (lf 2039991) (lf 16577847527) (lf 3211625) (lf 135250333057046)))) (node (node (node (node (lf 1204359) (lf 1130531060959739942) (lf 1204359) (lf 1204359)) (lf 2056371) (lf 1117020815994978472) (lf 3408255)) (node (node (lf 86871016292486) (lf 135247849242632) (lf 86871016292486) (lf 86871016292486)) (lf 1630279) (lf 139104933028053) (lf 1144031961552699427)) (node (node (lf 8486285992611741450374) (lf 96768029818916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 48934106488855) (lf 141304224719037) (lf 16913072252)) (node (lf 131404458745999) (lf 1925351) (lf 3309863) (lf 96767426265100))) (node (node (node (lf 11074117765) (lf 130853696135278) (lf 11074117765) (lf 11074117765)) (lf 12685058221) (lf 139104127590573) (lf 548928)) (node (node (lf 47832447049751) (lf 1107994367903711240) (lf 47832447049751) (lf 47832447049751)) (lf 15772262603) (lf 69826975031351) (lf 13691584552)) (node (node (lf 15637815465) (lf 9076861023945032040484) (lf 15637815465) (lf 15637815465)) (lf 189124053770324) (lf 9445881521099734106302) (lf 17047486590)) (node (lf 12148170899) (lf 7852564549) (lf 3440961) (lf 1062934733740933134))) (node (node (node (lf 145136138895364) (lf 1107993270875504708) (lf 145136138895364) (lf 145136138895364)) (lf 17114325175) (lf 1144045712696983726) (lf 16912769148)) (node (node (lf 303139) (lf 792724803412082702) (lf 303139) (lf 303139)) (lf 614471) (lf 9372058511608756486326) (lf 139649520484396)) (node (node (lf 95119232770189) (lf 9076861025044543668262) (lf 95119232770189) (lf 95119232770189)) (lf 9224371956932425629850) (lf 3326211) (lf 7896161321232462676012)) (node (lf 65424633159703) (lf 7047274567) (lf 3178841) (lf 134150821412884))) (node (node (node (lf 112711552835723) (lf 1071984265065775208) (lf 112711552835723) (lf 112711552835723)) (lf 1630403) (lf 16577880243) (lf 963864884028997667)) (node (node (lf 99517413499013) (lf 108863462883350) (lf 99517413499013) (lf 99517413499013)) (lf 48933972369429) (lf 17249018101) (lf 12214337590)) (node (node (lf 1433647) (lf 9076861041537218084932) (lf 1433647) (lf 1433647)) (lf 8523603999) (lf 3162391) (lf 16845766664)) (node (lf 136351657132200) (lf 16577781927) (lf 3482023) (lf 891802896575283236)))) (node (node (node (node (lf 1597579) (lf 1098969578946330662) (lf 1597579) (lf 1597579)) (lf 9224227824150015983770) (lf 15906726091) (lf 92369916026920)) (node (node (lf 783713206178758790) (lf 1098968476816801800) (lf 783713206178758790) (lf 783713206178758790)) (lf 127007083520135) (lf 139104664461493) (lf 98966650126366)) (node (node (lf 57727112241189) (lf 1098975077108449316) (lf 57727112241189) (lf 57727112241189)) (lf 103367511432038939215151126) (lf 9445872513900345000124) (lf 16644669560)) (node (lf 8781505959783715651726) (lf 1990891) (lf 3408175) (lf 1062934733606715404))) (node (node (node (lf 1105927) (lf 135251742646390) (lf 1105927) (lf 1105927)) (lf 1564735) (lf 1135037413930598572) (lf 1671203)) (node (node (lf 1269899) (lf 17180590088) (lf 1269899) (lf 1269899)) (lf 130305886871749) (lf 140204444672231) (lf 138549740404776)) (node (node (lf 90068884478223274941366282) (lf 1098975077242667046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1810635) (lf 141304359002361) (lf 918826693563842590)) (node (lf 16308920467) (lf 16443580645) (lf 3178821) (lf 140747891392526))) (node (node (node (lf 145138219294724) (lf 1130533262130511942) (lf 145138219294724) (lf 145138219294724)) (lf 1144019320927797406) (lf 1144045712696983726) (lf 17046986878)) (node (node (lf 1351843) (lf 1107963581578280974) (lf 1351843) (lf 1351843)) (lf 7449698375) (lf 66528440295513) (lf 117659421818926)) (node (node (lf 97318390243469) (lf 1107994371796418630) (lf 97318390243469) (lf 97318390243469)) (lf 15101305045) (lf 3547567) (lf 1144014369366474806)) (node (lf 12819292327) (lf 7449927719) (lf 3359067) (lf 11812429846))) (node (node (node (lf 112161729912970) (lf 1108013062084804712) (lf 112161729912970) (lf 112161729912970)) (lf 1459212463387459588) (lf 68727329415221) (lf 954862087988478004)) (node (node (lf 8412526037914533249156) (lf 1107994367903711254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 64327135043605) (lf 1024123) (lf 138550679928886)) (node (node (lf 11142112669538808283150) (lf 9076897071433748742214) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 17114587351) (lf 3440925) (lf 138001997414408)) (node (lf 417835) (lf 8121032745) (lf 3449251) (lf 1062939682415673380)))) (node (node (node (node (lf 1409359877) (lf 108863463579718) (lf 1409359877) (lf 1409359877)) (lf 532541) (lf 9224444023324234301610) (lf 11275624488)) (node (node (lf 3556941843) (lf 1062940778772611080) (lf 3556941843) (lf 3556941843)) (lf 128106595147973) (lf 9298276040563618382004) (lf 13691502622)) (node (node (lf 11342766245) (lf 9076689887159191650340) (lf 11342766245) (lf 11342766245)) (lf 122060220809414) (lf 14093884496544902529118) (lf 136353669906516)) (node (lf 97318457409704) (lf 1990819) (lf 3424565) (lf 85221680775182))) (node (node (node (lf 4764803079) (lf 107762542116932) (lf 4764803079) (lf 4764803079)) (lf 8523358271) (lf 1135037413527748780) (lf 14228414548)) (node (node (lf 34636696838159) (lf 140753058463752) (lf 34636696838159) (lf 34636696838159)) (lf 121509793800333) (lf 140204310421687) (lf 11543248940)) (node (node (lf 11745452171) (lf 1153030367398641702) (lf 11745452171) (lf 11745452171)) (lf 1827019) (lf 141304291885304) (lf 900814494748737576)) (node (lf 64324987297813) (lf 15906676933) (lf 3342661) (lf 11812429844))) (node (node (node (lf 9597722763) (lf 127553751547992) (lf 9597722763) (lf 9597722763)) (lf 175926223028284) (lf 893033) (lf 819744752982736926)) (node (node (lf 1351717) (lf 96768029392918) (lf 1351717) (lf 1351717)) (lf 14430150867) (lf 1693419988264484952) (lf 139649654702126)) (node (node (lf 130304007577741) (lf 1062977067220303976) (lf 130304007577741) (lf 130304007577741)) (lf 16980353237) (lf 3293449) (lf 129752774959212)) (node (lf 1499317) (lf 16040927463) (lf 3318163) (lf 127553751547926))) (node (node (node (lf 2080497675) (lf 1130537662727225452) (lf 2080497675) (lf 2080497675)) (lf 125907840344261) (lf 68727329300533) (lf 117661167542358)) (node (node (lf 56628003266567) (lf 1108019656671526934) (lf 56628003266567) (lf 56628003266567)) (lf 134705007206597) (lf 2056435) (lf 14227767360)) (node (node (lf 97318524510375) (lf 1108019656671527000) (lf 97318524510375) (lf 97318524510375)) (lf 17248821469) (lf 3408159) (lf 129752774836232)) (node (lf 1548459) (lf 136904835899593) (lf 3375485) (lf 96768164585510))))))
set_option maxRecDepth 524288 in
private def p16177 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3961d680e493df02cc4f7451989f614624f4c36d13d1027605a809c88e713fc239452d89fa14b2298c4fd0a6114ce27e8532821f0364087410d81b2043215ac271056903de06b80f681e7035c07940f581ae03d2085c0d902150a36136828c883f140420f451789f6145a28ac4fb0a29144e27d8512853709bc14d41b981ba06e2175c27305d5031e05980c68a3713ec28d45e3845a178a4efc04913bd27ae12789ea80f713f403d49d584da27524d4c36113510c760c6809482db0b7c18e416782ce07fc0b64a7b8056289a503c3cd140e28924cec24b133929e615882c894ef075410b44c987ce132253ac02b13e226dc5134a07940e0fe22e1c5470b85274615589d082ff03640ec83ef0219044606c8111021e07540bf4a4181b2290251cc3c3147214341768a1d0376029a513c265074e289a539c02300a502f605e80ca94e3164412c4a6784ce299a537c3ef03b21d4a536c2f704f7099413d410581a20412264c527099129ae1de8a3894430e9426c8a2094d3007c0294a67861e0a423a4c0d903b21d22532c04b053929061f78a4094c71054293844c949f01344e2431b8636293a530c35d060912161d782f70909159e2fd85668b4b18342d281f894870f8c5214a5f81320bcc01580a694bb0bd41954a5b88ce132252cc39708a10c2606c8748860f0c1c19a8308851709b41454a57871211422b7c5fb0add29561f284068b7316e417985fd0ba20cba529c0990161277e0c189de87270e4c1ca801894a316e42fe855b00a50a2613783b500620a7c1608288857f0afc15c834e94870ee45214a4f86320d3a526c4b307410f6601f83d89497143429f4a49853e1022523c16f034929161f084068b7b0364088448380460bc451684830a9b15342de40579412013a02ac4150871000602a800100ad290e14f8404948307640884a3f84ca008c13d4a3d882a114251dc3df08a128e6233850d0935282650485b8946f008c5164a3581a20f740824a3384ce03441ee81050522073418584cc87b3099c1ec830d052128c62ac8052829b056c0a68216945f0cfc1614a1787ce149c50b839708ad28b613283af05e209ea192c1bb09410c8e191833d0649273602689cc94570b7c1904a2988ce0f0c1d04a2785e609ea512c1cf131526ee1ec83130521157e2ef855e88170edc278840a931703441e8804302091d4e23384e7099915c62f585708533012c14c474d931603023a4c04d137512961bc8320893f127c3a9822b0e91127e110821b043a1d3221fc4a50716127a21dc43f071210ea511c359059928861e783f8943f119c24e4a1d88ce0f0c24e4a1b873e0062072c0cf004e05140724a1988ce12822fbc26d06ae0d6414645a38bee168a50bc3e70a4e132a03ac0b700e9285602f808e9427036c09d8018942306240d241ad835a085a507c0d907d60e82506c4530ab1282e50586eb08f21b92505c47b08fa1c822c4c0510b1228262fe855a940f114c2f24a0580a217062e085fb0ab1276e00789da9407265c09c819094030be42e4c6050bee17224ffc3a109fe11b41a749fd87be101a2fac23b04b5137630284dd0aa315442fa427984ca09e24fdc5fb0b8127e619d834d058927de06780e48a0b13dc282446989fe11a24fac265074e09e24f9c4510272085a234c469069d27c61d383f893df0de4063407b86f60954299407780ee001c03d49ed86ba09f416249eb89fa0ddc263853093d3091c04280c293cf125424483a0862f0c5c2e685808a330d8428c454989f6145c28c8467077a0e822a3c0030a92151a4f2c4fd096614c419e847293c7094c29a49e18ba6157217fc3a901c90bf617e82ff069d277e06c83e5024a043a4eec3b7080d276e009808e93b30d7416449d7843a15e229ac4fd0a691ece13680d7006600622f8c2df069d15ae2fe856a8a9b15342f847b18f661ec41a749d5878e00cc14441818bfa1622032c0b700c905fe0c0817f042d174e2f585d293a7018c04749d184de0a624e7c3e907e2064a4e6c26f139903ae0758018939b0fc414c49cb827206740cb49c986ba0c0a4e3c3ed053b09bc14e49c584de0fc414e49c38b7615b62f5856c93830d6416249bf89f614624dec5fd0b7126ee1f881108b9b15442e649b98b7a177c2c5459f8b7217f42e845778b3e17dc2bb452f89fa14ba4dbc5b90bfa179a4dac0b3016e023a4d9c59f0bee1812207c139032510362068387081d26c61c38389089917b613086068aa7154c2f6499f8452267a4d3c225134d26be0ed820b033526b606d80dd042d15e627c84450af116362c685fb0b6d26ae158834e935313ec11984330a35178e27b85e2934f13dc1aa847b0a0d16462d685758c0615d22a2c5ef04b504de2a28591026d26962d6859d8c0616724d1c27104e60d3a077c07101de05aa4d0c4750609267e1aa84250a1126760d6899b827208bc10b499986aa02e22f7c6010b59178e1aa85068b0f04bc0d244558b0e114e2fd858c812b114c1c784548127024c00680948b6716ac12d45578aae16ca1c2c5450bc60e122ccc5ef0b31265e129853e8b2b18342ca499585be0c12300c6030c01264e11e825f1323030c4c7c5ab0afb18342be498d8186262e30985858bc21612305c60d0c1515e611f836b0a46155612f82638c1618342d542618aaa15e20f8c26303e209824c4c2af0585) (ReplayFast.packedGroup 6 0x289e12d8a118bde1422504c345059126ce119853d06b6145a4bac22712ea141a2c0c5a30b01261e171809c926b045449a45cb8af6172a2fcc5570bf126162228522930712a4290498181f607424bec3f709b525d64d981c292df0d4423c850692d311e42f1494f848a12ac290492f856a0d3a460c3bb01e517061258a770335165e01e83dd00a61704148417187722922003c007025e05c220fc3dd0205088e003841f02e1001e4b48007125e04a40b8417380a60ea4010855b0ab2060422982ff01ce29fc11181350b2d001e4608173000e162e2c581258abe0002003c981118200840b982ff0286001c092896911bb06240d1459787a200f453f8105035609040fc859702f523661b98530918b008c5288a2c9107007c5348a09144d17ae26c8a5c85ef0bdc5144587809217aa0b9c11302e30494508800682930ea401083d10072156c2ac818108a60bfc0738a7f020a06ac111817102e616942c9814888d70e4452c4409803e2a4a092c8c111ba007c087894f11b200e40928981023225a4166855b0ab206042298a7f02de06940d1812902860bfc4974111878e0442092c10f129e2304092892f022a007c46c803900a6102420fc12f12d110262ad89bd11b210241698974881325f4460801f08120e8c1dc841e8813001c1ef89fd081213c414f8985145a25ba092c007077604b4092441f952625ba20ec46b037106b61e380331521043e0878968833f0f1c019828c823b16b412e410f823a001c0c283eb14ae001c0c283eb0226043c002810d1182220c440819f1302046c49781d703aa2a820cfc113000e049655489fc823b001c0c283eb023a2604092810d033e079c4fe419f94ae001a08ec8d9033e230401c83c9118a0474497802100a50476460811d02ae00bc07a83c714e625ba0cfc007030a0fac4418881033e24bc08e810f021a001404a8451049e0e2420e80f501ee05540d6419f8ab60604460802105fe050c00381850246067a1e4c01d00720142145c129039203da088c0330515001e003898108ba260a003c969025e001a071c3d7003a161a003c00701c604441e483b913060b4455143c9858e1d12088c3c9125e230407188c5003a0444003898300a2156c4de88fd083e25ba47ec3b304f10f2646080e3118a0074003898707920f8c4ba8111118225f447e8a30930f2a2c4b783bb1182038c462801d0222001c028855b137a101c13c83af130e13b44c24a8b8776260c5458409083f0a7c20f4a8b93060f8c20fc2d112e90ec6157841e8223230401e8039129e277c46c40e3825e260c4418881034e056c071894f07ca277c0888a8b11b1038e46081a702ae24bc0108143000e260c01e83d700a6230401e80210ab615640c0845313ee038c08283b1037607344c284f103dd0446026811094db0f5c01e858782ea01445068102800f260c2c38969000e260400d88c114da253c08a892f006625bc46e8a6d154e253a47ec9fb008a23f2553c8c1007a013c2ad89bd11ce25f2536c9df1555001e00d8005000e230408c811b129e25a4497803312de2374536897505b623640c1809094db0e9c460811b125e25a408c894f0226220c4408aa707e22364088803902aa071c02780f30ab60f144de8a6d1309161e2c38982954725d41f184088b0f2a8c4ba858715570b5446c4587954e161c4c04aa989e6261a553c04b0226230408c894f12d2060c552c3f1021d2a8e08988c11106220416d88d90b0e260408c811b129e25a449780490306042c08781d503ae0e1c550c0f701ea071c0a582168b0f044c4608883110225a44ef894f022a24bc1dd80f701ea05540a581c5042e061c2c34a9f8b82013a54ec5431537158c0364a99878a03da54bc33306412a561dd80f495270bcc13d4a918b7a043c07b899d01e92a3e1e380f6951b0f1c07a45c382ae03d2133c09900b2009413385c3008900ae01582650132000c52f4a8b85b625d2508ca1112d129fe1e8811902050b3601e811914d10b1e16383370599239e0158a7e8bd706342f548e391c60c3c4734045808a299a2ecc487074112c62328a2d096217642dd4a8988ba245248fc1410741238648f88e0950f26c44fe4a8587be2a0e1da840695030bcc1954a7f85e609da53ec3b707c213942034a6b87d20a722dcc5b914f528e61ab83028993119c27184c8946b0d641614a33805227d2514c3af04f5248e48783111231239e189892291c7238c18688e6937706cc04e49af86060d14162491f861e0c4448f499f87be10223f8c37b018d183615880648c071fbc3f8834e8bfb092c4d745fb876a10222f9c1850bd70fac08740038ada000a14dc3e3053517862718a388bbf011c5194111824604422eec26d1451176e13389ba85ff033c17f450b89ee142a071c0cf01c5039e06780e684ef099413b410781a2041a080c0d102010a46133829082070344081452589f21492290c4f90a41147e27c851e8b6b13dc4cf450789ee141a284c4f70a11148e27c85228b53138c535457b8b6a15ea2d3c5e10b4d153e2d4854e8ac316a42b045738bbe15ca2a5c6030a9507e630181f88baf18342eb45a18c1a16822ecc5eb0be515962fe85648a8717ec2a143318bba0cc22ebc5d70661169e2ed83308a97176419841f98b4e07e2001c54b0005150e2a180028a9f153c00143ad808e28d214cc26f0531)) (q (ReplayFast.packedGroup 6 0x1dfc0338007010e000402682d310a903f61f28343069201342b84087800e048c00e83430692021c43d858b05b62152043c123007201f40c285c502fe1f8442a83d3021d001e00e803900b20d3419d80670592204406887e1000e045441587f70f92026404385470ab6013a043c2650ace2112003c3c9141a016401c881105aa21ec3f0801d0792156c2ac855f137a021c2f482d310aa20ac07e810513160f6c4358101000d03f60b7801d069a0cec03382c9039a03f40e78007020221ac51988450ace1fdc1d483f9110a134450b456786760d2401983c7033e0e0e145830482030fa409784eb02e2101c42283a304f1021e068856708a6040c0808087070602a42a1466586de030a31ec811023221aa30bc1191315025e05b80b30092025a2f0c355045a14222efc2d1103d17160268aa48b670d5428445a986aa289a2cbc3430692162e02683f10ae30a74520832089e31fe408d886e89cb02cc06544838ffe04644134463843e08f422ac9e9087715f42d940a794c61522001c003014d09ce1f5827288730c3c2cb4411882a28ea0f0c211040e078217bc8490f9a0bdc5618886873b121c239427381b2049c1da820d0692105454283a109e213ac23941e1832618f20dfc2f7146e1f12090c3e50242101c46081e10b79060622a810282c7008400e878c81cf002c1d040cd807e28141ec405587be1132013c5310899000600080551046039c3eb80b5016e1db43df803b0132009c00c826d04de207c153830f0cfd009e3c7876d003a209c108820101ae033406c81630fd61ffc0988117059a199430b818080031e3c02a882701ce1f5c10880b504020d0c05b82730032035c06680d902c61fac3ff8027022e010c3b681310f7e00043328617013206062ad80690a8d039e4118055104e03940c087ff01ce20dc3eb831109ae06fc3b6839d016a02dc08d87eb0f66206c3df84090b3e2a020dfc39d0872102a073c39d00360fbc3b680e7103606fc3eb41818fae06041e8839d0422080419d8349082220dc21c83f909a21364419883b077a119c28685a9093a07241818163050e10ea21cc5e90abe00043b6441189ae281a0c0c1190ed9039e5208113023e00043f5855b137a0604516827b01ce20cc17681bb077a139c50c41bf80760e7400d80090686081c01987eb0f7e046c04c8a690ab6157c2b581810bd2039c0df8833081620dc273846703b217842ee84cb082a14ca205c3cd09ae0fe21e9ca9f0bb50e761d383a9103600cc3f542cb816a02dc1ce8a1a80ab1e3c05b80b500aa0f4c00c826d103600a4137881f073a0e4c07283b510460b2c3f583b304f216dc22989fb0eda0f6441b84eb080e044c09385df0ffd0b2e165812d080d0b2e137881f0eda00fc136881b104600a4165804e87a7208c3c780d70fd6009c100821102c60e6c06c8055072603941da83d30226104421c89f9158a207c3b6803f081628c2208c0d7040208440b1839b076a0cec21b840509e613c428b43d387a61db2205c0d90ffe0f744fd80450fad0f4e06b87eb01b21ffc08a861e872702d405b8392875f2a7c1ec42cb8ab615644de89fb146e0f6441984e5106d015602a881b0eda208c16581130036002400580e5076a27e420583d3082a2a141d0843509a2118c281848710660ebc24143d39046206c13283b5067608341a4882f080e20ec27684e910660c042398837075e0bc4516846507420f4c34285b708220e12205c3e308160a6e14d881e8817084410380b701660f7c1f28193012d0b2e02a881b10461db43df80010ab626f4473414585b61e8a02ac0e50422080401981630fd61db43df814500a90a6e16987a280ab1db400d882300aa0a6c1f283e307c21ffc40f8837061a165a02ac3b505020a7c40f82d100aa20ba14dc3b5107613cc202414586860d2408981150ffe29041f285bd106e1f5c0e6803b10460c841888a530ae217141ec881f053e0a6a072c211040205a4165882b0f1e2b2c40d876d0f7e208c01987eb028a0d0c1a480e50226046c08a840b104e1ffc52083e5106e0c843eb85bd06221d3c05281df0e9503962c580e488171db401987eb06760d2414283050e7e046c08a88270ffe0f942054acb90560b2c00d83ab0eda1efc41184090b7e1584027803b0fad2b2601f804e94a3294413c47718ee200cc3b4466b8076294a31ec0b70166025a165c201042205a41a6833b10561e3c16582c90fd6051433542cb869a02d419d80b701ae1ecc00c82cb0c792b1e11e825c8cd702d405b86690cd60062562c29f026106b61f8804d03592b0e0e480f284e709cc137831e95830efc1de83008b47168c2d74abf8a022af620d834e95770b7c1814ab984da09c41614ab78916125c1d04ab587220e1c2504ab385560a8c1f1829c867f0d1419f8320924f182c524490587ea04c244ac895124e04644824ab184a6066625c83770a6106560cc820503292abe16e85d6955b0dcc29d8aab84a614ca12dc25b04c61482554c2e70139042e024810a954f09241b7852295470f0407a459388da0baa26ec4dd0bc5051e2d28593028d166e2cd817a9543111c0bd459b8b0a166a548c60b130925d62408974951714f4248851694ef0dcc29a498386ce260a4c2c36b13092976304896894b3089c240850694930db4124898494530cfc16445a78b4e181a4a7c36f129d) (ReplayFast.packedGroup 6 0x1ffc01380a90022207c3eb843910450336013829a817f0d0c103820d069211cc2868530815300743c74037906e0334411402d87ae040c0ba87a2804f081c000804b042201340c88011000e1ffc3d188270f1e1f5c00e8a6d079220bc2ac841507d2114c5128837089e149c41d4011800e0044013876d0906044c0168043000201241e0800501ea050c01b87a30f7e1e3c02c801f009e156c2b2806c805b209c08d87ea804f02fc016820706860f7c29a80a9004e044c1da80430002001407b81c906920f8c54a833b060a20ec206853f1352067c15140a989e620ea04bc0971075010e0178170804f010c0134097876a00aa021c3e5005b0ed4089883b005713cc20340278ffe1fac08a876c8023001c01580bf012e0f8c0218011005a009c054811505a2201a054c34d06860cec1a482d10c05025e0218011005a0ed4089840709e60682016c0bf004e1104008811302b202340028211040e26d4016402782260d0c1038097082a0f7c54284f3004d025e0088043076a044c1d68865111202340ac80450f9a006c0798849158606ec44382f708ca13541d44011822602fc07e80a90226004442c8181019e21941a6809706760d0c1a487b1008604040b18106802317cc0088272820f00e41d7888882030234002812081530ed4089814906860f941a480a9009a0c8414e40a982260ed41f2840709e621741da811307ca101c04b80a8819f05cc01882a2817f0ed4089814881530b6c27987b680870ed4089804307ca02a42034043876a1d9c3b280990ef21dac021811302921e1c1ed81cf062202c42b9858f148e041a054c4f30f110116019808c8057001c089804501be0f0404681591586006c01980f3037600ac05487710ef61de43b283a7152616ec2b68a5f0ecd02a605f80a90fbe04643ea40bf90be046440540a9817e1f1c43980a9108102fe08c87bd102e02a4401402b800e01141e0811302b203cc0dd8ac3011a00cc183801b000a00bc06f8343040e0d2404b8a410be614d419080cf017e00ac3d4879f0f6a1e94054c0a9146d02fe3ef87d90f721f743f381010fc900ae01c802b107e219c02b81be805700ac1888877109e1f441d384090153270c52f402b816600ac06980d50cde19843478229017e13e40a3402b81521f44015879c815300e418380b302fe1f1c3e787c30f160f3426b8a3705e212c413280590b7e1cf4054854e82ff00ac3ca879b0f26040626b8a3708ca0ea2015c03900b200ac420884d0bd6278402740cf86860d24190801b0ee21de43b287610ece1d8c3c3826514be0bcc04c805900820c442b486890a8501160c180450ed21dec0678767012e1d8c02087790202044c2f9845d0f050406002804d02e61dd43b083cf04ce1d92022c18305160114080804d10a201241cd82db073213c2080c11303060a2c02287f50042217c01d83430692290443b832102021564027410193f60f644e28850808b046c0c18113008a00142f984f10202165c3f7410185b604043d040458076046c3f9818302fe1eec00f826d069a0d0c19d83490246180c1e78a9f008905fe08d87f303061fb43dd811b02260d341a1833b069229ec17985bb0ba60cac3fd8a4102fe013402481850c060e6c16d84f08657135c19583110fa504860ac83c1024105ce05b8172875b205408a87f883431ff408a8818830706840c1877a87531534242439b8f56046c3d0439987d6061451e428b8fbe046c3e941a18342203408a87f48343046408d87e883071dac08b876883030f942fd4101816e02cc080417382be01ca0b8c3c102c203d20a4c4eb1489041605a80b707320e6c00c40e587ce1142046c1591545021e1e2828a805b066c0d04007805a09b400387970062041409188110efe0394415808d0f5e00e404387f700421d7c0288a6d029221ec43583e9025e05c2091c0b5016e03640268018805b00b4082c855011a0b4c3d740e58226021c07287f6805b211404687af010e1fdc003879700ee050c3bf8039005a044c072c1150236204407e886a805b0ecc016858913ed023604387f7000e1e5c05b80b3105601dc0a1810500960394046884502de06240c1802d076621ec40883d70efe045401e818113ed041641580b3020a043e0c48092820b2154168887a81cb001c3cb8031105601dc05b80b3009602341c98189033a21ec0b8845d10d501de1a6833b016e01dc03980310585021e0038797005e02dc415815700e5001e03380070f5e021c0828810810f1dfc01e80f9010e007400387af01ca044c31e83bb021e012c42a87e1009e0b442ac887b13f60f7c2ed840709d62202087c007136a1eba072c0870efe001c3d7834d0676019c164810f10d6048c072812b0d5d048e00e803d00a215644fd8453069a0cec03382c90166012c42a87e107ba0eb4148812d015e1cda087c77f003a00f4028855b137a021c00387af069a0cec03382c9016a02dc1fa8a33108a1ecc4ea804b0551021e3bf801d000e1d7c3fb808710d6046c0878811007a11740b9410f800e1ebc0338105816e02cc02480e50203060c04640978306025a043c0070f5e019c043881113be012400040878fee021c422877f022a1dfc01e801d069a0cec03382c900a215644fd870b053e215443083dd14ce1f82043c77f003a001c3d788fd105616fc4ef8561102200f408a8050800f))) (q (q (ReplayFast.packedGroup 6 0x22cc08a894081e308bc07883b702ca082c0e5409d835e02723d5c1750ddd1ea62f781f08a8b03341108544843b087411086cc8aab08fc2aa89828eeb0d7c3ba457786be279c28b449d88fa15da237c3c50939039e009846e810f021c1e280e68a2b10bc246851488df11bc0dc41d38486074a3d2c1191271168e0d5857681bf086c2d180de8387086c0e147a3844214223d0c2e7013a083c1a7479f87da27fa285c2270a1502a611980a88b4703e40e8c1ab04720e942d181d08f3b08cc24385168f37263c1d247978466085a0e0ca61068a276206fc25f0b5e15440e080df09b51e561e084348aef08942bb876a8acb04cc550406380c60ad2048c25509fa02cc4d68565137d004e009800f01211e4e25c8a2a8acb10a42b2478f943a0c123c6c4c714551e2e125840e8e6f08fc39b478985d211ca3c3c4ef13511e0e10d86608ee3087c3b841c1835607023bfc76b0bda0512010c35f004115de05285768d1f08942bc45d986c217620ffc1ff0d1d1dee23384ca8bb310b424685128a330d8428c8517084e10b42ec477987c60e823bac48f0a25162629b858883eb0de4515417d8366261a0bcc17d03ea05e22d9c5b30bfd1dc612c85ef134d1dae1128353014a02e23b4c355014a25d2083c2df020d05d612181748b0300cc54741d3815e0da40e985810181070612c89a503811d9e1db849c8ecb088431ec63d04b115de2bb81c28793004c00783c88cdf19bc2d54763847e2612139c44904e51d86118849906be146a332c2490cc91d7e305894e8e9f0e44203474d85260aa23a5c44100fa065239fc2df0e7b09f44e447378aaa148a385caa704920dbc4c6468f832e064c0248a148d130f0421b4525848a0dac25785248d0b0b7c1ae827d06010af627f82bc8be30d742f840df81be2412195c2e7069d04d609a832a8cff184c292466f8c16040a330c23f04bd18f62f785e28657111c1954603868e0ce4181459b87be166a2fdc4ad05ba03de1b480f68be704e40ce81648a8f087c2a3444f889e244449a88a8889f113c08c811b1201137e26d82f509bd159627d80f300f60dec1f385648bd70fdc45441c5915a24e408a891a82a308bc0e28150889f224408b889a87d70fac22745df845a26622edc189012d170e124836f0e9a2a9a2d9c245152116460338590890b08b41aa848482a3054410b45a193fa101c2cdc3e10a6915ce2b988a28af708b44cc857b14b9165e175834e8b230984062458b85d62afa1cdc2530735162625d80f28ae7226408b88be8ad308fc2b44571843e15e22b6c44b13c50e6e2258449073515a653880b88acf0da44c94565934615222adc3ef0511153e24c81628a9b08140b5454786a602ea278c441094e0a22262c2950645124e0d78986890b14242f680c488db0ccc514413d8a0204f410b441f844210ea204c0af06d20f6e12c83d3931e03020bbc5a10b2a03ec0bb43cf80ce27621d6c0b5035e266a0fbc08b075905de4c081f702ed0f3613e8aba8793024404b429b86ba0a6a1d7c38714ad0c5e10581ff04220c5a1d6c08900310ea60d88472874b08e412f439b845e266c4d681b107410e661ae827d02e20c02195c9e9048e166a133c4c504cd0c6627e89e3069e0fb4236831909990c5e4d6891f042d00be0178a9485ff012452042f7809216f216dc59103e10af60d88216851b0e2c1c384cc806300c4146429b84fa0b0a072c0f301ca01ea145c1c5042d0a261bd82550a6909ce22583a084cf12fc1d041e185c20c020dfc13d07610586110816103e1068611e80c2830311241d8417f805e170a0bac0af02e70da40604171868a0b0a0b1c27d060d05862d686010b65051e0b3816b02720692013c3a5004d04de069813682070dbc08140cf8462033a062c22d0189011e023841e828b0d4452c412384de048a090c0331519041e253832082070924290410186e6093c29840fd843a096207bc3170181000e02c8025000503ce1bd82550a61038e199833d09260c12067c4910a290336110896e818b0d5405d40bf861a2322054c4330a31029e25b8a4c812f09543f84079856e0af41a74075818a094c0494039807a29fa01bc88b11a20464467402d87d21132013c3cd09a60fe2010c48f0a2d0006000876c800f04240c84001804e00440038001103e008401c882f005a00da01cc0010bbd008600e80210f1d00b61ef8a6310750006000804b0f46081c1378039024608440c887ff007a009c1f18011000e00b43c780e300e900b6000820704de00e40918211009606443ff803d004e0f8c00380110042014c2ac8453005a01d651e882e800309bc01c81230ffe00f40138011000e02d405b80010032008414480d710361fac1d98a508073009c003809700ea207c00280010036009c00880070ffe00e44178a6d00f21e8a01cc3e3000a0004004800b076a105401c4075800a0004004800b000e009c1da809700ea20bc0f08144812f0f94093809680eb10541ef8039874200e420a80090016080419d844d014e02fa01cc43500e210da013c827004e01d400280310022206c3df80790f4600e4441882280f302cc50a4075804e033403a8007016e01cc03c89b9015101d603a8026819b009c010800681530b044fa881a80f30044003814302c20bfc3f54021816e006c011802110361fac160816100f1009e00080cd0092) (ReplayFast.packedGroup 6 0x2c3d84383801615da1a3c00b0a3109ce005827283ef002c0fb433980160e6a18bc00b062d099e0058266814f002c05342cd8016284a162c00b13cd0b0e0058548854b002c1d040198016006213dc377097214b2138c4ed0ecd09be1da843681d7002c0b4816500be03aa136c3730a59099610f8660844715cc08a811b1299002e005864a842b086c3cd817483a709540cc41898ed6172c17d40d18bf2138204ac1ab095a074a00bc31311f5002e138809506b609b406882c5002e002c0c4843300e50346068867c84130d6c0fcc3730a720e0204ac0950ca5015602a8954835b0dc418f419f86e20e020c4c359157105be06980d503f1025604a80d184da09bc15140958d0219f41ac827104da2ae41628421010f019c242405592b60c4c478405189c60ef42868a1e808f0fb42ee40298066007409181ac804f08b42d4401d81a200a4013801d008e088c1e883f3008a21b2023c02700520074068804710ae011441040478052021c01487e507d21fa200ec0d100521f94013828f003a11bc022804705a221f2023c3df0551007601487e5078e09b428084ff003a0f9450787e905a221c200ec76f007e034401487e5004e160427e882d1002010c3c8801d02de20a43f4805500a215642298047012905be1ef82d11061034601487e508be034422d882907be20c2068c029010f0f640cf8029078e00cc19c834707050156109821504121ed2014c02900aa0f4415589cc80ab05bc01483d100aa117c414405582de00a41e8805501ae021c421880f00460eac06882790b6e10d443a827b10e209941eb818884f709bc28084ff09fa0fa44d883a084cb1eb416a88708313210c1d58265009606244388413070a119443c83ed13a106260c48456810f117c0b74029858600a4043827b10ad021e014808710a6015415282c3004e140427e87450232208440483eb08b2216a043c0290586140427f80d70776021c42b845b10b60f7c1d082a30cf9021e161860280ab00a404383d11042021c01483d10586140427e843d10ae116c02a40878052021c3bb427b887a2082043c27b010e09ec161886d087a20a213dc45f0ef905be014816f0447215c344882080ab015442d416f87a21794043c50109fa00b413d8689108e21f41e587810046021c423886302de21fc1e287cb09a229d20b7ca2d136e05ba043c689004e1e04011850109fe035c08c881307e20c2404381cd03b21f8c43f822310c60c44258427b81ae09ec1d382cd02510e9e400811909dd09ee40e84d3074e09bc280834b042a0d0419c80d7106220b41e583c107f21e7c41c840b04f5134e01385e7137a20b40218a330f2110d627f84fb09a500a628084fd005201540148435105213f42af81890129157e16987ac886b00a421a85e90586180c2af845f102604643c044358586180c22f882c80530b4421a82c30ee621c441883bb0c0621f41d5802702fe1e6401487790b7e158456487848ee70b44161860308be21f221ac2c30a0213ec3b98843077610d43b988430a0213f422d8055109510f628084fb0782056421e47738abe009c16882d310961e9c2c3880502321dca21ac435108d1de601482788c07140427d87948abf0b0c147802705461d121e2c3c50abd134e1e281c90c06128a13dc4d109a609ea2f4c50109fa0fae0c283ea89df13bc3c045e590da1a24414455f89fe13ec301849a89df1a243b742c3804e0d2c19c82c500860b0a237c3d913a90fce1e8882887b3009c1a58339008a1f64164427b84f621a21e8c0d707761de2166c3c1105904a628084ff04de1eea013c11f0252200401381290edd09ee27f84fb0fdd05be26c89f0804f009c2c7855f0fda04a41664039874e28fa013c11302521fb401383d1007a207401183a7007220d42f483f909b2209201cc3a709fe13ec0e483c5094611bc17684d104f626dc3f040278fda04b409481130a020d2c27f821506820ce427d80d704da0f1c1ec80390f3e20e40138835039211bc277883c80730f643f2803902de13fc27d88210bca20d40e4846f09ce1fc41f945e594422092166c2cd0f810f663f285e513f6117441883e907ce208441c83d910491fc627e80948fdf072423747ed825a04a441447798a0213fc13787788bd317a42af8a728d13140427d81590d11115e28084fd07d2115a3f4c45d10611f9628084ff01ae09b41e383a08fc30f441fc467f8b0a19fa0f9c23b04be07cc0bd4135810a04d21cdc4fd07351f7e118835b151504ae15782c8805f04ac01747d982ae0482017c157005d011e0b780468faf0d1419b83008fab0cf41c047d386ba0c023e8c359145e0e023e7c35713291f361fb84e08f9308842128a1101f91f1e129852e84b708fc12d4555843615521d8c42707611f1612489828f87086c12e47bf89de292a28ac2330a2906060a081808f1306dc3c444b189aa12c2249c285092600623dec21f0f7908a611480ba8f7b29c405d400d801a001403947bb87e20e82018c2c100611ee611480b88f6f08c428d47b5889e071c414876f02322002173c2e701391d6e25584af0eb51ece4c780fc8f6308c455b851a841f243c4998115114d06be0d7820f0362165a3d7c21f158d1d06123874085170b9425e832080630efc018420b847a26420e3c1c70515072e0e5820b022e046c44e420b9126046448141cb9242)) (q (ReplayFast.packedGroup 6 0xd44240850a818f0d641d84013827a031c00981b8823b16d42f780fc817b08cc13940838e4a1394380821f047a146404182330a2602f41d384550dad020e1b687270e0208f420f8519047a08b40a186430186030403f8083023a00962ba80248a33146428982090e49146636387270e02139e1aa84e6804b09a411683550bbe02ec04c80251539144e39485710e01139606486a289770a0455944b187da12c2004c37703f608042998abf001112561bb82df06be13ec28989bf092a07ec1008009157a14ca258c29d0943012c04b41b5836a08da24cc21f0749102610f84088927093c25f8534890b08f43de43a985ca0ea20d5c1ab093909a6134864888cb0d9c39b422b884a08aa134c2690c69114e30084530bc5115e24c89a885330fb414c4207840e080413943a784a609ca1cfc7a9134d062623e8188810f09f41cf847507321f5c210808713d909a613480c90c3509a613482090cb218bc52486150aae0dbc27c860f074e09a41a9863b0c821e0c2a78626801b003455942698ca209a4317433186b20e02135c57d0b561eba134c35504d609a427b836d0662155c1d043d788f20d4450080cc87630dcc29d838081ef12b412180af01ed0eae0fb80c6874f09a4135854a873f0d742f186070b2226ba1cdc42701ad0e561ad851a839f073c189893a871b04e40cd43838a7609b2004c0090a310d1e004851e85a300241d342c580120b42161c00907ad0a9600483aa84e7002416140eb801203aa023c009008d002e004800a84cf00241cd425980120e0a125c009068d08de004827283ef00240fb42278012099a053c009014d041e00485dc81b3002416240d780120a9200cc009003100ae01983168013089c083811301ae0364004802b089d089e083800908ad088e186895882c30dc414e41078012124c30f40db912a036c4a381151171036e08d8117113d02564a28925022a22da00ac2230ae6242408c892c8013191c00481610c59002625d80db022612c4004862d002a087c30c864d046e09642d5860b012a253c32b40958012186411b862d043e09642d5857d04a627a4311401583da036a004c0db03da191c326862d03e216b42ba80db022613ec1ca838d073e00244d680b3068618640f181e9096212143128095094219142328a2a8013002400a8233046201cc312876b0c7218fc1d8863281bb0dc408340db81b61934316861f09f60e541c680d901ae069c0d284070466060c4d681f104a2092c12985ab0c3218a43af865681b7036c06e8227034e069427280cb0a93094427640ed81da17ca296c3610a35142604c80410a8506ce0d98aa887a30cf439e431783922a62115c22b0f521422120c3770f19074610d81d082ef09040bb42bb84860f42109c2050425040629d810080c30aec030412981b204a20dfc42b037d06be10681ae81e30ed40784151803a05420e3c01d038d024611980908427084c18b451f86ee278c0a082d08a330ddc16885308a0f06d423940218a6e0082277c23d0e810b0e29c82c289db13ec3cb44d384a6085a258c61f03c618a21d9c4b1158d00f61d9803c80570e541c6802a88df06ac0e1445781b2035c0e243cb86a602941e542278fbe089a229c4750f9d10d61a983ca82d70dc4515416189a6193c0b58435047a058421280c90cb510d61aa821f0c7a1f2423a86710cd2151433681630ccd05ae21a8355043e036c06b84570a8a18f43de802708ea11ec033842102d608bc33b845302c619ca22bc355043e08f4064846f03e216b430084570a0d10d621a823d0192198a21ac355043e036c06b863d0f7a009c033842102d61a1c117843507621a0a274c23b0f91139e11e87c889c7176c14444e18f5216d2269c1eb044d098e11f826288af03240ef8456896316ac2be860b096113362d683a487a302bc1e844b18cca1d2c553449383d21894316849308ea0e541c680d9073e035c0f181ed0c52128432681310472101431c80df0e7a12b42584493892612ee064864689630b7c322449383da078c0f4864d0196121631286290c3206ac04a849d0c8a1f3c31f446f847a08e432f44658412132a132c66f04c9115e331847b0cb9114e33a847b0d0d10d621a86910cf611f43464435886a19dc23c8678887b245c49b8115115510d623d84810d15089e21a86250c9e10f40f3862d0c5206ac3b4863f044e16ac2be81750c8a0dc42294227844e2b1a229c35705be26542738320887b032430c443783561da221ac0c90c321894316821b0a7a10dc31089b3086a18a42bc81010cad10de1b6823d0a7a04d412c85790c4616ac32b857d0202094c0608629033202bc322443588ea123c2d1863e8827238c470891c88170ddc3c943f989d2101a105c20b03e10fce24c899487d70f8c53243d98e561cbc25586f287af0a941d383df05410f4619385fa87630d5c13e89c1068a0c0a0a0c14107610b4626184bd0549098e4c1826304c90b3e27c82cf05a2152c307851e8797087c2b443c5891e1f3a1e0c6011342141a1dec5390462145a161c37306b614c4161853283130d4c05281888677145c199833b0a6226b4053403d804600f452843ab84661e7428a89bf08520a92161c3e7137e10541614101897604021d3c41507d20a921d0c221158d000e2ef800301890ad623384e30999018620b80610569002e00584928737) (ReplayFast.packedGroup 6 0x100e1ed871d08f6269c30285510e1a12bc26d437983ce15da075c2330272107407281ef13520de40ce80ea87b711e419384dc877b2a2448843a78cfe19921cdc95f08b625820fac083094e07d21c2c7030e3a0e1405286e6870b1cbc21a871c82ef07a436c86f30d66087c0bb426d885a0e6a12cc40709221032113c43104fe288a108c24f044d07ee0fd854c840f0d6c21742018902045a0dec4ef0a8906e61ad83bc82db0da40dc41658b6616d209bc0c90d29043649f88ed0626254203bc21104020004210816500ed040e241876c80130b7c1ad84fb06e2081c24a8515069e105c00482c504b209b41f4816c81bb114c30780dd0205000e1b6800281ff131c19040a1898615b204fc35b0a7a0e02042c4ff0a02035a036c0c902020fec20183ff00da0434063806d0202021403686d4810b024c35786f10d3e03ec04281a5119d01b629d806d0103094c46c406d883e2ab202dc355044213dc3d787bd0eca009c2d585ad08ee11fc211859501a615d42ef809f014206f42d2805b00da158c1d38137070a020422180fe846b08d40604003847a0d5410f87af00060f6a14dc27d0536143418041458dce051439643c986a21f221b2c36909ee0d4425542fb864e172417d4145828a1c721b0c07b06c10a963d5869a81e70ab41b2401384aa14dc2c48233054a03cc2598012873b0abc16241b58bfa06d4143401386f6004a1b0c3610e65074e04286dc8043074c1e48020826b04d436e427b885a109c16241998332080c1ce81fb097209ec2378519091a145a0c6c18d0eba12b43ab44af87ea0a9a17dc35105f50636185861882170634085418987160622123c23d048d125e0598548873b12d41ce40e58136039209dc06f02750f361af83cc86f313ec28840498092125a182c309089d07fe0fd81fe848f09241238750850f093c0ed425186ba0c1418382e3050e094214cc1e30d59036616f8379063e28ac1f680b309f617c415780d90d0a1f4c14c807913de07ec29642db85b61daa001c5ab0b5a15d42be84f70186034c00144a38842000403c449f893e097a24bc3090b7a0f9415444938a8203ca08cc937115604644b14461847e1f221c4c3870712118201cc58d0071123e19a8a0887fb22b43d2896487df06540c883df0425066e1f7819a84472574111896c85ef0ff420080d6831b06342ad82f683e7132c18f41b9800603020bcc5830afa16642d581f2808316d401240038082000c05c402186f602cc01040ff81fe05e2072c4710371004e059801301c90f3e2588a6b05110d8625686f8814f16fc267407b895212bc37a40218a6e0d8401085d900f603cc053846b0b1504ee09d860c819f0954067421b88420f3a0b7c21b09ee097c2d6816f0b5615f4270836d0182030c11ac07f0082009208bc117112e24a408c8906823708d410b4117891e045c08d88a0891f252408a88ba890f11ac1d784a286071e3c18140d181a207c2225c2dd064e0c521d4c49101b107f62358492804314dc2ec8021091e1dd40fe81fb13ca109c05380d70a5e0f7c27a4347868e109c2168591058a122c1d4434786c21edc0c085a9092e112c1a3424b8f6603020a0c2530a6e176425b824b03fa121c11b814101ad121e29b848713c912de1c7844b096d118621685a885ab0fdc16a846089cb17bc20642a58a6e0a92237c3230a320b444df4333814a11f423742a584a60a941998aab0a621124272451585be180a0c4c2c50751035616e83270311034e06980d50b490bee16e82fa89570b742d3896e86cb0d945574273846209ca19dc33b02e905de0bb85ab0be90f0611683c0844f089c29a426589560992217c233085e0edc28d40ed846610bc07640d187ee0342248c2ab07c60a8a001c099000510a629d8ab0870712e41c1433b8b0a184c29240cf845e13f429b8491019e1454214833a8c331d6c25487548c2b11142e1460386be2b0424a439d85ca0e722fdc32b003116de05a87a08813090c20441cf8622073a01ec1150079139629b84e4893f08f42db40df8472037a167c36b059d0cee29b833a8587105416143db847a0f6a13dc53704f50896112849e8bf31b7c04286a88be7021436d44cb89960c8a2f7c5e7080d14462888429125d17a655a84068bcf0a4c1f083228bcb0ccc51745e385520a8c1dc89fc8bbb0b9403c44cb85ca132a283c2e50982141a2edc7050dde1bfc0d586e08b97024c16643f386be0fca077c22f01dd05c619a81708b7f0fb41f082a8888f111c36f45a38a4e168a2dbc23f04721cea278c4f102f107260e4814681d303a42f945a986c2099a2d1c1bf0589164611b83468aef15044f544a58f0e02a214cc379094a0a6418f454982721522289ca0b0a2515ce37086ff0efe1c1a2afc55f0e450a9e14282a68a27144c38f45698dca150c350455f8dda1dfc39a432b816a0caa166c2cd00de00622a7c9e90da1134e27e813909a5150e11e87c28a670e1c1c58389037227ca28fc1b71551018e20d80628a330cd454b45138e62120437440cd8d421a6c35280cd0d4d142e218842b01ad0b36166801885f711e417d43ab87f60ffc06b425184a20eaa166c2cd0c19142613e82a289cb145405344b7814e1f1a22ac19d081d0a9629b8515054a1e7411b84b70f8d107e259823684d309a4284400384d2000a1d3c2690a850e161348384827b)))) (q (q (q (ReplayFast.packedGroup 6 0xca40e682ed0ef6126c08fc2090025041e01f889080a3024446d8891003e01f4486890f020e0a7c48582f300a1041e44888db003e01f448688df0076243c48885b91216047c49180d300a615742e9832f05ea117c1de8917020e244a08fc89111b6007c03e890d11be00ec487832d0b9e17542b785610cd6047c02940d38226034a08fc1cd02260c1201fc03f121901f601f889080af0bcc1944051865e167c13b403989a200e449188de8073024401c88910616015a01cc90f1222135c48c80510616243c4488911007e237c48683ed00fa136448d8327122e296c15a8a6f0a7207340ef8901143a185c01c890a80fb224401f890d061601f4527813080fb224401f890d122201f4069c749089d01f646f80d303b201f448040d38e8602bc064873880fb073430b81250b1d014648788df061e24341f68911061601f426c891b122e132415a891503be014422c891280fb243c46f830f121a0c2c5278131089e1d1a02bc8df007600fc486829f1216008c1f1890f00fa034c48b8057146d034e27589dc80fb243c08981e3118a1d4c48b403f921e047c14780bd01a6044c0d0803f14fa245a01fc013034200fc147890f11b60bd40418329035a173c03e89fb0345034e46d801f03420a3c48788df0872240416980d305fe23320d1c29107aa0f74169891512022334293831c83432464487830d051e0c8c041411f861e237a083c415020d00d601a8018802f005c08f40d3824e02f2051c539015101761b4823d044213dc4b481a106ca17fc30380a30afa034c13081730186031402e82691535068617d896e833317dc1d8418b84fa0a6c18082af075105f60be801306e2020c1b987090e0a12a41ba869b04920d8c4c186110b9a062c37f82dd064e0c541a982ce83171bf40c4c33d0e7a02420bec01306ea1a6c1b9870906e2020c222833b03ce1bba0bdc24905b20b5c18983a6820f0f9c083416388ea11f423c86e102c61c1a00bc17b002e25fa0b4c22f02d1027604e89bb03dd05ee187830d11fd032e4e780ca82ef0ddc07f40098a720022072c35f01c905b61cb8188819f033c13341638372004a050c3770141058613980128293033c3db41458fbe004a002c005097505060e986a680db004c2148383028201b41d781ed133d0506009853b097213d42058429070607ac0cc84868267079c0f685bc80ab0154187830d11e5047e4bb897111ea0c8c188808282370f841fc410b91de0154188895681f7141c260833f08d103e607c839a8053047c01440f988ba117c4b340ed87e201340b040eb888a111a073c5f30d49039624481e081bf096406cc2ab0121033e1ad8012812f025c1d040cb949e29940c840c186c2020a05ec2a9012102ee1ae8355045a15d430083c1017617841a2821a8123024437d4097847a04742d585ad0afa025a048c70d0192024411d821f04be16ac2be89e90d39024604886d28173097c2d584f701a60d541cf85ad0aea15f40b68566812302f405c84e7012102f605e870d04121c3a05ec5710e210246048869c817315c438882530e1a02e405e86c08173087c04880b90b5a2b1c34e40b98e1e024410f86310d3a08f421d809786da08f411a81a081230324386408b86de092430585210f8a129c044c16b010501f619a87d480c7039408d405986d208f411084f70ace097c2d585ad0afa034c2ba80c1018a02b402c8024804f1bbc37f8707086e1b82010c25314ed004e0658703043e004c01083d90026008401381ef0d661bcc38180630b5616b42d785950aea154404b807d0216022436c817701f613c2044c6b30e061cac1fb8239043e02243b284db0e5a12b404183470e29022604b872b0d660fdc12a837b016611d4044871d06a602e417a84df094e0a24271818b038e083a044c2510e29018e38184990de5009e0108703043e004c1ec81e90e060084379823900261cac37381ab0ee21c74396802701b21c52013c7030e561bcc11c86e70ee21cb40d5871d06be0dec0598083095a1c3404b80270e2a1cf40b1834505c611d406f81a311ba04bc18c82a703ed009e37386f30e061cac11c877103e216ac0418097095a074407c870d0b2a1cb40d5871d04aa009c144845500fa0954379823901661b64073856509d9009e1af8091046601f412a837b09fa1c0c37982390166110401386d902f604cc10b80e5069e1cf4031402786f602cc044808b092e03b407581b7046d00860f181df00421cbc1b586e70e06087c009872b070a15540fa825a8043077c37386b300261c0c39580970042129c0ec84c70106035438e817d03e216bc2a8897d08ea1c341838581050a0a0c0fb8149034a113a010c24d0e560a242c381db0352127438e824107b6178c386401383ce00840658703043e004c2bc872e80271bcc3818239043e004c39683550e2a1d94013825d0f7a11d421085ad00ce18040e081eb0289004e06780128043008406581410e5a1b24381858913ae1cba0a0c6c902821b641aa84e90e050506364842506aa140c01080cb0e061e8c2ff860b02820de43b1872e82831c0c1aa809708c21cba010c6f30d92032c3818239023a1cb420185370e2a050401044038e5e275c381413d8ed617b409e43db809629aa1ecc7030e5e0f641b5825a86f3022c1bc83cf01061cb40f384930e56129c1ed871d02fa07dc20181df0dcd) (ReplayFast.packedGroup 6 0x3c157859680fb072c03e8311117a252c08a892a828f14fc525850f028d01a6034897282d70c3c447416187161d3a0afc5130879054e10385e9135104fe1298449076a09bc168815302be085406540b9847a151405c412f824a1a6a096c1a10591049e37f87070d5a080437040038d421bfc001872080c31a84353869b00c21a92082c32705ba0f5a064c1d1035502ee0d3838d034902de02a8082811723ac187893c804707441a28337067e106c18f8023035501ae023838707720a8c0b04047808e0c8a009c6a50e62004c382404787c207a4203400b85be082c048828503c20f0c0e681d1035a0a4c14a808502d6011c08282fd0566002c00c83030366047c3bd406586da1854035870880c7068405b89aa80c304fc34c403d8d4a1a9c09e813f0d2e077c34c40358e6a15c438340278dd21b9434b86eb0dc208f42a240018122074403681a10356049439f80c90002036405e821b056e0efc1608281052a16dc0428019016e01e418d82e501ae0b44285841900ca024c4f1853f011607ac0f68133004e08942af81a707661a8435380bb0d29000606481d100da06840d5842109e60ed42728127025e04b404281e303d2000401a81ad064607cc13d85290b460b1420c8062806b108400083b5010a1cfc5218295006a09b4138851312a622ac49b803d122d00d60d081d105ca147c1a782b100c200d210dc0bd01b213ec0e880c905020a5413682cb0bb908560e8828a80b7016c34940c98bce1d32009c0c9002504de09b801281a7034c0094207840e004a040c0810025026604c80128333066400941ad835a004a105ca390025028e051801281db03b40094209946a004a0fcc2270025027e04f8012818f031c00941f5872a004a0f3c3b1002505ae0b580128203040400941e18f9e004a0edc7d1002507664e0801283a30dc400941cd86ae004a0e4c3730025070629c801283730dd400941b78a7a004a0d5c3810025068e1be801283430d6400940218042004a0cfc01306b20f7c208898908a1052611781c9029106460c983db0321058620680bf0809045e27981c4821724c408a88a4820f012c4e940dd93c60e7418d40c98a7608f408e80088117079c29f40898a26045a02dc23d0d6e016c355406d8dfa01b4092869f01121b8c0458719028a1c5c13281df0de1022e092869f0c6e025a036c0130e3601b4080871701121b8c12781610e32049434f84e701160164041406d8e36022437181250d3e1bc403687170812020c045871902c2094c23186d48117087c092869f158e16b411e8107002501b6092869f00da10240414089824a1a7c37e823d0192004c3b8871901161c4c1e580d503561c6c04180890de1022e00980c9024a1a7c37e823d0ee21c641ad85430b56022c0fc871a81931bf438b81250d3e004c064871b020201b437882150105032609280c90e321bf438b80130d3e0f2c38983c5010608540f386f081931c5c064871b0dfa049434f80dd09ce1b0a06ec6fd024a1a7c124814300b50326092869f0026040403686f10106085437e406b847a092a034c8f9062225e202bc1df0dd9013e00980c90012004c06e810b03e216b42ba85390b3a08e438d819f0dda0fcc39183530f721ef4035806907121aa432a836d00ae082c05582690ab2013c0f481a70d7213942f5419f86661c8c39f8090826f0b2424782c7067e0abc02381ac8217002400980dd06e2042c1ad83808217004c1b8810b02630cc4009410b83e216b411c80130e32041e2a284530e25037637c801301ba082437b40dd8026139c06486988013004c36586bf0216087c00486c501ba1b3c29c86cd0f5225ba06ec1250d2a09941e586bd03be1aea004c10701061afc10f80090d9e03741f9868f0d75037608380830d7e004c10f80090d9e1b3406e81368013004c00482410d9a1af422984cc8217004c083808302621b1435f810b0d9a0874064869501ba114c36785ad13d60e9435e41318d961afc08586cd020e020c09886cf13d61af409fc2390a8904c611f85448217041c041801306b6067a083c6bf0d96041c366821d024a1a5411e805d0171041e08386bb0216077c35e41258192004a085c6cb020e1aec20486950216098c367410b84aa0582083c6cb0026032434a823d0ee2155436682090d9d00c601880f881c313f41bd834e80ab015408540d386b229e205fc401012102ee1a8822a8133036416389c1082e09ba044c53913d5020629c808080af087c02b407d91ca223408a88e880af0f4c24f405389420f3a028c0e1003d00fe05d857e807700ec01f83110626234a01fc0bf118d00ee46a88d7061e232a01cc13f027201ca016c53f1162230c18688b68047149c016401f8122007c448803b11bd007e0098051004600e4044801f1222243c02880231232135448b83b700fa243414f890b11be243c028891909aa245c48d803909a21fac46d805706fe0df42e880830ad60cfc52f84690649008e448803f0132007c488805100722244487829f1216008c029855d0ba60ca417988da8133044c448803f003e244402880391122243c14f890b0132245c51b82f1016316ec2e983288133007c53e8910803f014448783f509ae246408380d3121e014426c891709ae246408388df07da119c1fa803909a2224406c83c311b6007c04c80530ab215742b785d30162)) (q (ReplayFast.packedGroup 6 0x2bc2d6806d0df215d404883d10e461dac02b4027924e16ac3d7817c803f1a4c35a86b70d5a06f4358401d8302028410a80d680370744098401580060e2c0898161017a037c140801b002a113c0d080ed149e0c2409180fa802b000c1c5811301be0a040b080bd09fe0e5c1c881a1034a069c09c8015023e08cc4d480a9089a122c0a382b900de00ac5278a65030617040f7401580060e2c08980df04fa0a040b080bd034200740648a4f002900760d08113034e06940018161017a13fc1c5853f132e068c00e801f149e048c0c280dc803f10fc044401d89fe044c0d881df13360c240c1401b80060e2c08980df05020e5c1c881210b0200740d2808d02fe052c067846d0036265c098401d80060e2c08980df0b0204840b080bd005209f41408391062e26a40a081c902da04c45328a030226000c0b080bd0716037c01483910b0204844d4814102da299401b81bb0231006e1c581a102ae05fc02281550b020b241a682bc8007000c0d98003017a006c089858103be000c00d83c70226048400e801f004e023c2c083fb00d600bc1f283e107be00b405d83ef01d603044b5402d800600740d0812500360f1c0898121003e009c047858107f601ac0178257005a011423681ab0292265a017c08307ca0f841ef8113010a0152013c01b022616041e381a1024a000c0bf802f017a009c0ef82570392031c02381ab0106046c02a40278006044c00d83c7017a160401981df004d00ce0e480c70b41009e089801d0006006c1e3817f017a0684013402f8036044c090814f078e05fc00f85810342007400181df005e065c05e8237004d00be00d8113078e05fc00180bd005b094c00d81130b02077c1e381a1003a000c013c0270106029c02a40278192046c191401f803a006c08981210b0200cc1e381250006024c0ef8139017a012400f8027005e00b40c780f50b7e00d2016c113032607ac2f14027827206841648169069a061c0e3401f803a0494049801b022604842c081df0092000c05e80450a16000421983df0b7e0fec041840f132e088a00ec0030366006c0018113078e00cc2c081110242115c00f802703320072013c1130b0207ac29f401f8222044c2c081a10356038c00ec40d0179006e00d8003004e00b4275801b0122000c013802d0756068406480830226007400f8222803b000c01381a10192020c04a8413021a01a400e811502d500b60d080c9010604c40e481b30772044c2038a5507c200e40d380a9005a104c08a810c8073044c0d983b914aa0712013c0030122142400d81b30772044c08d80270bc600e40d983b90226295408d81a1034a069c010853f1352054c23a814700d6077c15c80830826068c0d7803b0106010c028808b061e04544574051916a04544a140438106063418881cf00f603443ac403b8106044c0d280210a7e069c09c80430076061c27687dd0fce0c343ed404381820b4c47b403983660ee40898407006b179c05b402789e6006a00fc1a5034e06140df401d812a0c34034401b817a000e0d0811301220074001801b024a007c1f483f1004e00d4164816703f6041c05d4035803e0fb400e83f1022600e404882930106000c00d827d004e10cc03e83e9089e11740d2801500421efc29f81eb024e157c01a822108c9007e048803904fe044c001801b003a068406b808f055e009c00f82c880730244001811301b2006e1f1829f03b20b1c15783ab1505000e048801b003a000c06c82c104fe044c0d38077004e01341f883090b8a075c09481d501ae084c0c082170432077c099800900a21bb42bc86e0804f044c0d3844e8037024414f83e3000600740d081130036035c4c48407034e045c00fc001149d006e14f800d07fe0edc1da829f0bca08240b881db004e0ac41d180730616044c00d81a7003e083c21e810b05e202c413c40278226293c18485c5034e009c07f853e804f07042968a87024a07fa001c01d01220684089804300ea0f8c28581711312076c1d580d7040e000c527830902ee14fa001c1db02e201bc0388003052a006410381130a7e05dc17381ee80070edc1cc820703b608241a5834d00e2050c0338ab30106003c29f809d00a614ac0cf80390322056c0a681a90006077c2b98513004e07c42d6859d0c02070c0668059014a1c82001c5330376018400182dd06a6121438286ef064e03da04ec3eb040e0edc089853f010a03c40af4085834a094c05d407581b2010e00e8091053e0684038806f04fe0ae40158a4f030609f40218297035a293c0d1801480870684048807100de09fc14f82b90056271c00e82c1149e036c041845f00f900ae0e8874d052a02142fd401d81220684089801d02b20a040908075057201bc01581d1052a17ea015c11302b2048403a87d905820244021802b1352160413e8029003a027414e800f05d607ac0a081c902060afa04ec3e901f101d608981590242024413f808f05260a5c03a408f8342035c285812a80eb044c0ac81210122010c01589a90b020a0413e8029053a29ac1c981eb024a02740228151011e04ec03a81418a7e0ff2047c1bb011e065401b811981ce050408c8479000502760d0848f14f2027400c41598226024406c804383420f8c14f83bb01ae0abc4c4804303b1055e0ac8157058d03d606b81bf01e906ce1518090835b0684042829d01ae) (ReplayFast.packedGroup 6 0x441c882e9053a0afc0d94011804e0094002800f016a13f400882bf156500460138083000e06fc0028025018e028c04d8017070e0844008825304aa00d40304011804e001c00280b5004a13f40a6859b0021005e06b850b04fe05c2008c0310555001e0138005001e02d4098802509fa0684293852b002200640418a6b000e026c0a68054800f009c002800f0342009427e81310a4e004400c8a6b0146031c2958007016a2afc15f80330b36067c17b83ad13ba144c00b4019804e008c1954017804e00940988527001e020c53580168023009c01284fd0146031c00281310a4e14ac00381f9011e166c1f480bc800f11ac3c483ad087d001600d80250146031c0038005024a004416381f913f21084161846b0672000401480828023009c0928025026200142958527000e006c05180c700e201bc10f8019098a005406c81b3010600e45278139027e0644104819d055a1a4c35a86b106ca1ada002c125004e009427e801100c6001c09880c70146005406c81b3005614a40028019006e0a54025804d017e0a3400f80bb0f150016002807100020b1a015c027000e009427e801100c603640638015037e028c4f185350072007c10182051566006417b8473000203bc21f4011804e001c0988025068a05c40ec843100e201bc01e8019051200da003c0270262009413f8281000e004401e89e3051200dc2e54011804e001c01582b7050209fc01284fd034200bc03180370031001e013801b004a028c10f802b056e108406384fd034200ec003802f00f2128c008819d00021a4c35b86b50172020a003c02704fe009401d8237027204c4295802b08561084140801b0146031c1a4847105ca0ce4269808302ba032c00381f7005100ee01380250262149c01582b708560684228846b07d2001c01d8092807b168c2c9402b850209fc0158125006e0064166805f01a500de01280c7002a00dc0108038806f009c00d8025018e0054051821f037e084403081310a52168c0418035006e1adc05c86b4806f04e4084819d032500d601280a3006d00ae013828104fe04c401281a10a4e00d41cb838f08360604001808f00de00640158039007700bc19182ea8073009406380a3003e131404181e300c200de00d821f004a031c01b402b804e006c01280a304fe087c047806f0502031c0d08a43005601340418053035a08341438061006f159c0e980b901cd00d60138025026214ac140803507d2114401b8039020e012c50a812c8073009c01a801b004a031c14081310a560fa42288037002a04e4293827f01460b3414a804d019606d40ce80610c3a025c35b403780a607dc4f74035800e049401a4007804e0094098852b0502031c1668027017a178c2cd8451027206740034035821e00d450a89d3025900d601380250262149c26280b6805300a4390873101aa1baa014c513043e141430485570ad2050c01e813d00ba1ba2012c1250072006c01a86ed0d5200a401b803f004a00ec04881a104fa05c40c5403b804a10b4213809104fa124407280d6806f05bc39a40358d52006c01d801b0d5200941b68029028a115c3b087330d9e108407e85ab0b6215f42a980c305aa1ae40ee86f908120fcc0414025807204943918035003600a401b86cf07921cd4020873301fa013c2d680910aea00543b580250d71010600d814505b61bb201bc6a900361c8c01a8353008226a4219803700ce1212020c6a9003600ee39a8655012d00d601a80398ae2006a01ac0270036049404186a90e4609ac0ba86f903be1bb42af80d5013e1cca012c1dd0dd9006e092803b0e12006c04180390e0a12a41b384f90d3600a43e2860f0c22184c2e6858502e6009437f82dd06a6112c01a854a804b00942848090804b009400d808300761c2404880390e0a1a6c3e286110b9a00fc29f84a906ce0a3c22586ff04fa03940018298807f009c0984039804e04c409281b70e0e00ec384869b088a006c041803b0e1218ac2e1870b154e02b4307860100fe010200dc0250072000c35681e50076006c29f8025024a1a6c01d8709012200e400186ad03ba1b84524860f0aea1dac1e686fe80770244012803b13d60704383808703be15ca01dc02503c6009c01286ad000607f425f80810e0e13dc08081610e0a0fdc04181a101220aac13a827d0dfe0c9c16e816306a2217c4bd82f908d203cc2e34039804e0b942608320804b04bc3778243004a1c240d0811f03ce1c1c382803901060aec0578173007e1bfa01cc0250e12047c383835509ee06840f387050002002c37f85db02c625a42bd85ff0c0a181c2a88261018a019c09682ad06da175c17781e90f9a1ab2012c0270dde0914315836b088a00e404f81250e0e1a6c29186150e16183c055807f02ca009201cc12506d61bbc12284450a3a148c30985850c1e15d434d82a50a9e020c00d853f00161bfc2ed8353046200040fa80370916019c00182290d5a03a435f4037834204da01ac36b02f500ce1508090805f02cc070402d839a0c02014c029049208f438440298d3608fc3544027804e06e40e486a90ae205f2013c02703720724014824706c617e4061817d01d605e436f4029805208f40be402982fa01b4014818903a20724013808306860d04016899d08121be2016c7230dda157c06a84a50e6500a601381c903a2020c367806501fa))) (q (q (ReplayFast.packedGroup 3 0xcfa002c003004a024408f800d0131000e048800304fa00141cc802d085610c4170849101ad001600781bf000609f40028491000e035a007c00304fa001401280d9033e08dc003c2e10e7900161db82aa8007009c098802509fa0684002800f06560cfc2d1827f004e003c012801b000a001c27e81a106560cfc25e8003037e028c0a1812505ce036417b805a801f009c00881f9001e023c0038025037e08440418005018e028c09289db00c200d4129813903360082007c005001e0e4414e80bd004e00140038025037e00440fc82110106031c0518161024a276c030803504a6272a008c027000a003c05a802509fa) (ReplayFast.packedGroup 2 0x4c408f81250026001413e82750d4e04143504001812200940638125002a001413e811f000201840f1869280030244000801b004a047c00180c70012001413f823d023a007409a40058036000c01280c70012047c10e80050132019c092800b000208240038061047a2b1c2d6811d0aea151c3904007898e)) (q (ReplayFast.packedGroup 1 0x40418005047a047400384090ded001e0128091023e000c00d80c70012049400a8005047a04740f186b6800b009c0008083004a0244063801b0006) (ReplayFast.packedGroup 0 0x36801b000600940638009023e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16177 : (runProg 6 (evenMask 217) (s16177,get4 s16177 0) p16177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h64 h72 h76 h80 h92 h96 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s16177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6404 u24 24),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u93 Z1487 93),Z2670,Z3874⟩,⟨⟨Z317,Z6682,Z317,Z317⟩,Z1751,Z2965,(R (R Z4572 u36 36) u48 48)⟩,⟨⟨Z957,(R Z7489 u24 24),Z957,Z957⟩,(R Z2183 u108 108),(R u109 (R u93 Z3151 93) 109),(R (R (R Z4853 u8 8) u72 72) u96 96)⟩,⟨⟨Z1179,Z7835,Z1179,Z1179⟩,(R (R Z2482 u104 104) u108 108),Z3463,(R Z6012 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6460 u24 24),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1504 29),Z2734,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u14 Z476 14),(R Z6815 u68 68),(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R Z1865 u104 104) u108 108),Z2996,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z1019,(R Z7546 u108 108),Z1019,Z1019⟩,(R (R Z2238 u75 75) u108 108),(R Z3234 u64 64),(R (R Z4887 u8 8) u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(R u113 Z2521 113),Z3572,Z6114⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6546,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1564 29),Z2787,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z6876 u68 68),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1969,Z3041,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R u93 Z1083 93),(R Z7612 u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2320 109),(R (R Z3316 u96 96) u120 120),(R Z5329 u96 96)⟩,⟨(R Z1329 u28 28),(R u113 Z2555 113),Z3642,(R (R Z6188 u24 24) u74 74)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6634 u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4229⟩,⟨⟨Z894,(R Z7311 u75 75),Z894,Z894⟩,(R u109 Z2115 109),(R (R Z3078 u28 28) u64 64),(R (R (R Z4827 u8 8) u72 72) u96 96)⟩,⟨⟨Z1140,(R Z7674 u24 24),Z1140,Z1140⟩,(R u109 Z2363 109),Z3359,(R Z5954 u68 68)⟩,⟨(R u92 Z1443 92),(R u113 Z2603 113),Z3763,(R Z6274 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6416,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1492 93),(R Z2677 u120 120),Z3879⟩,⟨⟨Z340,Z6694,Z340,Z340⟩,Z1761,Z2978,Z4649⟩,⟨⟨Z968,(R Z7500 u64 64),Z968,Z968⟩,(R (R Z2188 u74 74) u108 108),(R Z3182 u64 64),(R (R (R Z4858 u8 8) u72 72) u96 96)⟩,⟨Z1184,(R u113 Z2507 113),Z3489,(R (R Z6026 u64 64) u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6472 u24 24),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u29 (R u14 Z1508 14) 29),Z2769,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z524,(R (R Z6823 u24 24) u68 68),Z524,Z524⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),Z3005,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u92 Z1026 92),Z7554,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R (R (R Z2264 u12 12) u36 36) u48 48),Z3244,(R (R Z4893 u8 8) u72 72)⟩,⟨Z1254,(R u49 Z2526 49),Z3613,(R Z6142 u108 108)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6554,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1569 29),Z2828,(R (R (R Z4031 u8 8) u48 48) u72 72)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z7061 u75 75) u108 108),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,(R Z1974 u104 104),Z3046,(R (R (R Z4808 u8 8) u48 48) u72 72)⟩,⟨⟨(R Z1119 u24 24),Z7620,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2324 109),Z3320,(R Z5432 u96 96)⟩,⟨(R u92 Z1348 92),Z2575,Z3710,(R Z6214 u74 74)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z6644 u108 108),(R u14 Z255 14),(R u14 Z255 14)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2927 113),(R Z4334 u38 38)⟩,⟨⟨Z920,(R Z7326 u75 75),Z920,Z920⟩,(R u109 Z2128 109),Z3083,(R (R Z4835 u8 8) u72 72)⟩,⟨⟨Z1145,(R Z7680 u24 24),Z1145,Z1145⟩,(R u45 Z2395 45),Z3412,(R Z5974 u68 68)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R u113 Z2613 113),Z3799,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6430,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1496 93),Z2681,Z3883⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z6794 u24 24) u68 68),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R Z1789 u36 36),Z2985,Z4722⟩,⟨⟨Z986,(R Z7506 u24 24),Z986,Z986⟩,Z2199,Z3198,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨Z1195,(R u113 Z2512 113),Z3517,(R Z6056 u24 24)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6480 u24 24),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1533 93),Z2779,(R (R (R Z4009 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z536 u12 12),(R (R Z6855 u64 64) u68 68),(R Z536 u12 12),(R Z536 u12 12)⟩,(R u109 Z1906 109),Z3023,(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R Z1038 u68 68),(R Z7568 u24 24),(R Z1038 u68 68),(R Z1038 u68 68)⟩,(R u45 (R Z2312 u13 13) 45),Z3260,(R (R Z4901 u8 8) u72 72)⟩,⟨(R u93 Z1287 93),(R u49 Z2531 49),Z3617,Z6154⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6578,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u93 Z1593 93),(R (R Z2836 u103 103) u120 120),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7112 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u40 (R u39 Z1983 39) 40),Z3052,(R (R (R Z4815 u8 8) u72 72) u96 96)⟩,⟨⟨Z1128,(R Z7632 u64 64),Z1128,Z1128⟩,(R u45 Z2335 45),Z3333,(R Z5541 u96 96)⟩,⟨(R Z1382 u28 28),(R u49 Z2579 49),Z3726,(R Z6226 u74 74)⟩⟩,⟨⟨⟨Z292,Z6660,Z292,Z292⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2939 113),Z4358⟩,⟨⟨Z927,(R (R (R Z7336 u24 24) u75 75) u108 108),Z927,Z927⟩,Z2150,(R u92 Z3093 92),(R (R (R Z4840 u8 8) u38 38) u72 72)⟩,⟨⟨Z1160,(R Z7779 u108 108),Z1160,Z1160⟩,(R u109 Z2409 109),Z3427,(R Z5990 u68 68)⟩,⟨(R u29 Z1468 29),(R u113 Z2617 113),Z3848,Z6368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6446 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1500,(R u113 Z2714 113),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u1 Z408 1),(R (R Z6805 u64 64) u68 68),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1814 u103 103),Z2991,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z999,(R Z7510 u24 24),Z999,Z999⟩,Z2229,Z3208,(R (R (R Z4874 u8 8) u38 38) u72 72)⟩,⟨Z1199,(R u113 Z2516 113),Z3540,Z6088⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6488 u24 24),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u29 Z1554 29),(R Z2783 u120 120),(R (R (R Z4014 u8 8) u38 38) u72 72)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z6869 u68 68),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,Z1957,Z3031,(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7577 u24 24) u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2316 109),Z3293,Z5205⟩,⟨Z1304,(R u113 Z2551 113),Z3633,(R (R Z6170 u74 74) u75 75)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6586,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z1627 u16 16) u24 24) u28 28),(R u56 Z2841 56),(R (R Z4047 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7165,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u39 Z1990 39),Z3066,(R (R (R Z4821 u8 8) u48 48) u72 72)⟩,⟨⟨Z1134,(R (R Z7659 u24 24) u64 64),Z1134,Z1134⟩,(R u109 Z2357 109),Z3351,Z5706⟩,⟨(R u92 Z1395 92),(R u49 Z2589 49),Z3735,(R Z6254 u75 75)⟩⟩,⟨⟨⟨(R Z298 u78 78),Z6668,(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R Z1735 u36 36) u38 38),Z2958,Z4458⟩,⟨⟨Z936,(R (R Z7369 u64 64) u75 75),Z936,Z936⟩,Z2157,(R u45 (R u29 Z3121 29) 45),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨(R Z1171 u24 24),(R Z7796 u64 64),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u109 Z2421 109),Z3456,(R (R Z6002 u68 68) u108 108)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z2652 u36 36),Z3864,Z6386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6410,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1489 93),Z2674,Z3875⟩,⟨⟨(R u39 Z318 39),Z6684,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1752,Z2967,(R Z4578 u36 36)⟩,⟨⟨Z959,(R Z7494 u108 108),Z959,Z959⟩,(R (R Z2184 u74 74) u108 108),Z3158,(R (R (R (R Z4854 u8 8) u48 48) u72 72) u96 96)⟩,⟨⟨Z1180,Z7844,Z1180,Z1180⟩,(R u49 Z2497 49),Z3464,(R Z6014 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6466 u24 24) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1505 29),(R u56 Z2736 56),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u14 Z477 14),(R (R Z6817 u64 64) u68 68),(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),Z2997,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u92 Z1020 92),(R Z7550 u108 108),(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R (R Z2239 u75 75) u108 108),(R Z3235 u64 64),(R (R Z4888 u8 8) u72 72)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z2522,Z3575,(R Z6122 u24 24)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6548,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1565 29),(R u56 Z2794 56),(R (R Z4025 u8 8) u72 72)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z6883 u64 64) u68 68),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R Z1971 u104 104),Z3042,(R (R (R Z4804 u8 8) u38 38) u72 72)⟩,⟨⟨Z1095,(R Z7616 u108 108),Z1095,Z1095⟩,(R u109 Z2321 109),Z3317,Z5360⟩,⟨(R Z1330 u28 28),(R u113 Z2556 113),Z3644,(R Z6194 u74 74)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6636 u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z2893,Z4242⟩,⟨⟨Z904,(R (R Z7313 u75 75) u108 108),Z904,Z904⟩,(R u109 Z2116 109),Z3079,(R (R (R Z4829 u8 8) u38 38) u72 72)⟩,⟨⟨Z1142,(R Z7675 u24 24),Z1142,Z1142⟩,Z2382,Z3372,(R Z5958 u68 68)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R u113 Z2604 113),Z3765,(R Z6276 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6422 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1493 93),Z2678,Z3880⟩,⟨⟨Z343,(R (R Z6736 u24 24) u68 68),Z343,Z343⟩,Z1762,Z2979,Z4662⟩,⟨⟨Z983,(R Z7502 u24 24),Z983,Z983⟩,Z2189,Z3183,(R (R (R (R Z4859 u8 8) u36 36) u38 38) u72 72)⟩,⟨Z1190,(R u113 Z2508 113),Z3495,(R Z6034 u74 74)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6474 u24 24),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u29 Z1509 29),Z2770,(R (R (R Z4005 u8 8) u72 72) u96 96)⟩,⟨⟨Z529,(R (R Z6826 u24 24) u68 68),Z529,Z529⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),Z3006,(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z1028,Z7555,Z1028,Z1028⟩,(R (R Z2266 u12 12) u36 36),Z3246,(R (R (R Z4895 u8 8) u48 48) u72 72)⟩,⟨(R u29 Z1255 29),(R u49 Z2528 49),Z3614,Z6146⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6556,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1590 93),Z2831,(R (R (R Z4032 u8 8) u48 48) u72 72)⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z7066 u75 75),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,Z1975,Z3047,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z1122,Z7621,Z1122,Z1122⟩,(R u109 Z2325 109),Z3323,Z5437⟩,⟨(R Z1358 u74 74),(R u49 Z2576 49),Z3715,(R Z6216 u74 74)⟩⟩,⟨⟨⟨(R u14 Z264 14),Z6654,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2928 113),(R Z4336 u38 38)⟩,⟨⟨Z921,(R Z7330 u75 75),Z921,Z921⟩,Z2133,(R u92 Z3087 92),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z1146,(R Z7683 u24 24),Z1146,Z1146⟩,(R u45 (R u39 Z2396 39) 45),Z3413,(R Z5978 u68 68)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R u113 Z2614 113),Z3823,(R Z6354 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6432,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1497 93),(R u49 Z2682 49),Z3885⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z6799 u68 68) u108 108),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1799,Z2988,(R (R Z4768 u8 8) u72 72)⟩,⟨⟨Z989,(R Z7507 u24 24),Z989,Z989⟩,Z2209,Z3205,(R (R (R Z4869 u8 8) u38 38) u72 72)⟩,⟨Z1196,(R u113 Z2513 113),Z3527,Z6062⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6482 u24 24),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1535 93),Z2780,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6863 u68 68) u108 108),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u109 Z1917 109),Z3026,(R (R (R Z4794 u8 8) u48 48) u72 72)⟩,⟨⟨Z1042,(R (R Z7571 u24 24) u108 108),Z1042,Z1042⟩,(R u109 Z2313 109),Z3261,(R (R Z4902 u8 8) u72 72)⟩,⟨(R u93 Z1292 93),(R u49 Z2532 49),Z3619,Z6156⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z6580,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u93 Z1594 93),(R (R Z2837 u103 103) u120 120),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7138 u108 108),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u40 (R u39 Z1984 39) 40),Z3054,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨Z1131,(R Z7649 u24 24),Z1131,Z1131⟩,(R u45 (R u14 Z2336 14) 45),Z3335,(R Z5606 u96 96)⟩,⟨(R Z1383 u28 28),(R u49 Z2586 49),Z3729,(R Z6238 u75 75)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z6662,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u113 (R u65 Z1705 65) 113),Z2942,(R Z4430 u36 36)⟩,⟨⟨Z931,(R (R Z7341 u24 24) u75 75),Z931,Z931⟩,Z2151,(R u92 Z3096 92),(R (R (R Z4844 u8 8) u48 48) u72 72)⟩,⟨⟨Z1165,(R (R Z7781 u64 64) u108 108),Z1165,Z1165⟩,(R u109 Z2411 109),Z3428,(R Z5992 u68 68)⟩,⟨(R u29 Z1470 29),Z2626,Z3855,(R Z6374 u108 108)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6454 u24 24),Z35,Z35⟩,(R u29 Z1501 29),(R u113 Z2719 113),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R u65 Z452 65),(R (R Z6806 u24 24) u68 68),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1815,Z2993,(R (R (R Z4773 u8 8) u72 72) u96 96)⟩,⟨⟨Z1005,(R (R Z7511 u24 24) u64 64),Z1005,Z1005⟩,Z2232,Z3209,(R (R (R Z4875 u8 8) u38 38) u72 72)⟩,⟨Z1200,(R u113 Z2517 113),Z3542,Z6090⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6490 u24 24) u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u29 Z1555 29),(R Z2784 u120 120),(R (R (R Z4015 u8 8) u38 38) u72 72)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z6871 u68 68),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,Z1960,Z3032,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),(R Z7598 u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2317 109),Z3296,Z5257⟩,⟨Z1307,(R u113 Z2552 113),Z3637,(R Z6178 u74 74)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6588,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),(R u56 (R u40 Z2843 40) 56),Z4194⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7203 u24 24) u74 74),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u39 Z1996 39),(R (R Z3074 u28 28) u64 64),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z1135,(R (R Z7671 u24 24) u108 108),Z1135,Z1135⟩,(R u109 Z2358 109),Z3352,(R Z5740 u96 96)⟩,⟨(R Z1412 u75 75),(R u49 Z2590 49),Z3739,(R Z6258 u75 75)⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u78 78),Z6674,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,(R Z1736 u36 36),Z2959,Z4462⟩,⟨⟨Z941,(R (R Z7380 u75 75) u108 108),Z941,Z941⟩,Z2159,(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z4849 u8 8) u36 36) u72 72) u96 96)⟩,⟨⟨(R Z1172 u24 24),(R Z7820 u108 108),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2424 109),Z3458,(R Z6006 u68 68)⟩,⟨(R u93 Z1484 93),Z2662,Z3866,Z6394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6412,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1490 93),(R Z2675 u120 120),Z3876⟩,⟨⟨(R u39 Z320 39),(R Z6686 u64 64),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1753,Z2970,(R Z4593 u38 38)⟩,⟨⟨Z960,Z7496,Z960,Z960⟩,(R (R Z2185 u74 74) u108 108),(R Z3180 u64 64),(R (R (R Z4856 u8 8) u72 72) u96 96)⟩,⟨⟨Z1181,Z7846,Z1181,Z1181⟩,(R u49 Z2505 49),Z3465,(R Z6016 u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6468 u24 24) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u29 (R u14 Z1506 14) 29),(R u56 Z2749 56),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u14 Z478 14),(R (R Z6819 u24 24) u68 68),(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z1867 u68 68) u104 104),Z2998,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z1022,(R (R Z7551 u64 64) u108 108),Z1022,Z1022⟩,(R (R Z2240 u75 75) u108 108),Z3237,(R (R (R Z4889 u8 8) u48 48) u72 72)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R u49 Z2524 49),Z3589,Z6130⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6550,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1566 29),(R u56 (R u39 Z2795 39) 56),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u80 Z758 80),Z7029,(R u80 Z758 80),(R u80 Z758 80)⟩,(R Z1972 u104 104),Z3043,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z1114,(R (R Z7617 u64 64) u108 108),Z1114,Z1114⟩,(R u109 Z2322 109),Z3318,(R (R Z5373 u36 36) u38 38)⟩,⟨(R u92 Z1335 92),(R u113 Z2557 113),Z3647,(R (R Z6206 u74 74) u108 108)⟩⟩,⟨⟨⟨Z244,(R Z6638 u108 108),Z244,Z244⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2895 49),Z4254⟩,⟨⟨Z906,(R Z7314 u75 75),Z906,Z906⟩,(R u109 Z2121 109),Z3080,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z1143,(R (R Z7677 u24 24) u64 64),Z1143,Z1143⟩,(R u45 (R u39 Z2393 39) 45),Z3373,(R (R Z5962 u68 68) u74 74)⟩,⟨(R u92 Z1448 92),(R u113 Z2605 113),Z3793,(R Z6282 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6426,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1494 93),(R Z2679 u120 120),Z3881⟩,⟨⟨(R Z347 u72 72),(R (R Z6773 u68 68) u75 75),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1763,Z2983,Z4666⟩,⟨⟨Z984,(R Z7503 u24 24),Z984,Z984⟩,Z2197,Z3195,(R (R (R (R Z4863 u8 8) u36 36) u48 48) u72 72)⟩,⟨Z1193,(R u113 Z2510 113),Z3498,Z6046⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6476 u24 24),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 (R u14 Z1510 14) 29),Z2777,(R (R (R Z4006 u8 8) u72 72) u96 96)⟩,⟨⟨Z530,(R (R (R Z6828 u24 24) u64 64) u68 68),Z530,Z530⟩,Z1871,Z3009,(R (R (R Z4788 u8 8) u72 72) u96 96)⟩,⟨⟨(R u92 Z1030 92),(R Z7556 u64 64),(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R (R (R Z2267 u12 12) u36 36) u48 48),Z3258,(R (R (R Z4896 u8 8) u48 48) u72 72)⟩,⟨(R u93 Z1281 93),(R u49 Z2529 49),Z3615,Z6148⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6558,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1591 93),(R (R Z2834 u103 103) u120 120),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z830,(R Z7083 u24 24),Z830,Z830⟩,(R Z1976 u104 104),Z3049,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z1124,(R Z7622 u64 64),Z1124,Z1124⟩,(R u109 Z2326 109),Z3326,Z5441⟩,⟨Z1360,(R u49 Z2577 49),Z3719,(R Z6218 u74 74)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6656,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2933 113),Z4342⟩,⟨⟨Z922,(R (R Z7331 u64 64) u75 75),Z922,Z922⟩,Z2136,Z3089,(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z1147,(R (R Z7687 u24 24) u64 64),Z1147,Z1147⟩,(R u45 (R u39 Z2397 39) 45),Z3417,(R (R Z5982 u24 24) u68 68)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R u113 Z2615 113),Z3829,Z6362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6434,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1498 93),(R u113 Z2708 113),Z3886⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z6801 u68 68),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,Z1800,Z2989,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z992,(R Z7508 u24 24),Z992,Z992⟩,Z2210,Z3206,(R (R (R (R Z4871 u8 8) u38 38) u48 48) u72 72)⟩,⟨Z1197,(R u113 Z2514 113),Z3536,Z6078⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z6484 u24 24),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,(R (R Z1552 u78 78) u96 96),(R Z2781 u120 120),(R (R (R Z4011 u8 8) u36 36) u72 72)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6867 u68 68) u108 108),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1920 u103 103),Z3028,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),(R Z7572 u24 24),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2314 109),Z3263,(R (R Z4903 u8 8) u72 72)⟩,⟨(R u93 Z1293 93),(R u113 Z2549 113),Z3620,Z6158⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z6582,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,(R u93 Z1595 93),(R (R Z2838 u103 103) u120 120),(R (R Z4045 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7143,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u40 (R u39 Z1987 39) 40),Z3055,(R (R (R Z4817 u8 8) u38 38) u72 72)⟩,⟨⟨Z1132,(R (R Z7653 u24 24) u108 108),Z1132,Z1132⟩,(R u45 (R u14 Z2339 14) 45),Z3337,(R Z5660 u96 96)⟩,⟨(R u92 Z1388 92),(R u49 Z2587 49),Z3732,(R Z6242 u75 75)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z6664,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1712,Z2946,(R Z4434 u38 38)⟩,⟨⟨Z932,(R Z7367 u75 75),Z932,Z932⟩,Z2152,(R Z3099 u108 108),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z1167,Z7789,Z1167,Z1167⟩,(R u109 Z2412 109),Z3452,(R Z5994 u68 68)⟩,⟨(R u29 Z1474 29),Z2628,Z3860,Z6378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6456 u24 24),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1502 29),(R u113 Z2720 113),(R (R Z3985 u8 8) u72 72)⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z6811 u68 68) u108 108),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R Z1817 u103 103),Z2994,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨Z1016,(R Z7532 u108 108),Z1016,Z1016⟩,(R Z2236 u108 108),Z3211,(R (R (R Z4884 u8 8) u48 48) u72 72)⟩,⟨Z1228,(R u113 Z2518 113),Z3564,Z6094⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6492 u24 24) u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1556 29),Z2785,(R (R (R Z4016 u8 8) u38 38) u72 72)⟩,⟨⟨Z724,(R Z6872 u68 68),Z724,Z724⟩,Z1967,Z3037,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),Z7603,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2318 109),Z3302,Z5292⟩,⟨Z1317,(R u113 Z2553 113),Z3639,(R Z6182 u74 74)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6598 u64 64),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u56 (R u40 Z2846 40) 56),Z4202⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7285 u74 74),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2084 45),(R (R Z3075 u28 28) u64 64),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z1136,(R (R (R Z7672 u24 24) u64 64) u108 108),Z1136,Z1136⟩,(R u109 Z2360 109),Z3355,(R Z5751 u96 96)⟩,⟨(R u92 Z1441 92),(R u49 Z2591 49),Z3741,(R (R Z6266 u75 75) u108 108)⟩⟩,⟨⟨⟨Z300,Z6676,Z300,Z300⟩,Z1749,Z2962,(R (R Z4556 u36 36) u38 38)⟩,⟨⟨Z954,(R Z7390 u75 75),Z954,Z954⟩,Z2170,(R u109 (R u93 Z3147 93) 109),(R (R (R (R Z4850 u8 8) u38 38) u72 72) u96 96)⟩,⟨⟨(R Z1173 u24 24),(R Z7825 u108 108),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u80 Z2471 80),Z3460,(R Z6008 u68 68)⟩,⟨(R u93 Z1485 93),Z2664,Z3868,(R Z6398 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6414,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1491 93),(R Z2676 u120 120),Z3878⟩,⟨⟨(R Z321 u8 8),Z6690,(R Z321 u8 8),(R Z321 u8 8)⟩,Z1756,Z2973,(R Z4610 u38 38)⟩,⟨⟨Z962,Z7498,Z962,Z962⟩,(R (R Z2186 u74 74) u108 108),(R Z3181 u64 64),(R (R (R Z4857 u8 8) u72 72) u96 96)⟩,⟨⟨Z1182,(R Z7848 u64 64),Z1182,Z1182⟩,(R u113 Z2506 113),Z3488,(R Z6022 u68 68)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6470 u24 24),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1507 29),Z2768,(R (R Z3999 u8 8) u72 72)⟩,⟨⟨(R Z483 u12 12),(R (R (R Z6822 u24 24) u68 68) u108 108),(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R Z1868 u68 68) u108 108),Z2999,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u92 Z1024 92),Z7552,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z2245,Z3242,(R (R Z4892 u8 8) u72 72)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R u49 Z2525 49),Z3591,Z6132⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6552,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1567 29),(R u56 (R u39 Z2797 39) 56),(R (R (R Z4030 u8 8) u48 48) u72 72)⟩,⟨⟨(R Z776 u75 75),(R Z7059 u75 75),(R Z776 u75 75),(R Z776 u75 75)⟩,(R Z1973 u104 104),Z3044,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R Z1117 u24 24),Z7618,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2323 109),Z3319,(R Z5409 u48 48)⟩,⟨(R u92 Z1344 92),(R u113 Z2558 113),Z3707,(R Z6210 u74 74)⟩⟩,⟨⟨⟨Z247,(R Z6642 u108 108),Z247,Z247⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2921 113),(R Z4330 u36 36)⟩,⟨⟨Z907,(R Z7318 u75 75),Z907,Z907⟩,(R u109 Z2122 109),(R u92 Z3082 92),(R (R (R Z4833 u8 8) u48 48) u72 72)⟩,⟨⟨Z1144,(R Z7678 u24 24),Z1144,Z1144⟩,(R u45 Z2394 45),Z3382,(R (R Z5966 u68 68) u75 75)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R u113 Z2612 113),Z3794,(R Z6286 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6428,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1495 93),(R Z2680 u120 120),Z3882⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z6777 u68 68) u75 75),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1765,Z2984,Z4689⟩,⟨⟨Z985,(R (R Z7505 u24 24) u108 108),Z985,Z985⟩,Z2198,Z3197,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨Z1194,(R u113 Z2511 113),Z3505,(R Z6054 u24 24)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6478 u24 24),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1531 93),Z2778,(R (R (R Z4007 u8 8) u72 72) u96 96)⟩,⟨⟨Z531,(R Z6854 u68 68),Z531,Z531⟩,(R u109 Z1905 109),Z3018,(R (R (R Z4790 u8 8) u38 38) u72 72)⟩,⟨⟨(R u92 Z1033 92),Z7559,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R (R (R Z2268 u12 12) u36 36) u48 48),Z3259,(R (R (R Z4897 u8 8) u48 48) u72 72)⟩,⟨(R u93 Z1286 93),(R u49 Z2530 49),Z3616,Z6150⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z6562,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,(R u93 Z1592 93),(R Z2835 u120 120),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7095 u24 24),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u40 (R u39 Z1978 39) 40),Z3051,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z1127,Z7625,Z1127,Z1127⟩,(R u109 Z2328 109),Z3327,Z5488⟩,⟨Z1380,(R u49 Z2578 49),Z3725,(R Z6222 u74 74)⟩⟩,⟨⟨⟨Z283,Z6658,Z283,Z283⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2934 113),Z4345⟩,⟨⟨Z926,(R (R Z7334 u24 24) u75 75),Z926,Z926⟩,Z2140,(R u92 Z3091 92),(R (R (R Z4838 u8 8) u72 72) u96 96)⟩,⟨⟨Z1148,Z7761,Z1148,Z1148⟩,(R u45 Z2398 45),Z3422,(R (R Z5984 u24 24) u68 68)⟩,⟨(R (R u92 Z1461 92) u96 96),(R u113 Z2616 113),Z3830,Z6366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6438,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1499 93),(R u113 Z2713 113),Z3911⟩,⟨⟨(R Z352 u103 103),(R Z6803 u68 68),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1801,Z2990,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z993,(R Z7509 u24 24),Z993,Z993⟩,Z2212,Z3207,(R (R (R Z4873 u8 8) u38 38) u72 72)⟩,⟨Z1198,(R u113 Z2515 113),Z3538,Z6082⟩⟩,⟨⟨⟨Z88,(R Z6486 u24 24),Z88,Z88⟩,Z1553,(R Z2782 u120 120),(R (R (R Z4013 u8 8) u38 38) u72 72)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1956,Z3030,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z1065,(R Z7575 u24 24),Z1065,Z1065⟩,(R u109 Z2315 109),Z3291,(R Z5199 u38 38)⟩,⟨(R u93 Z1299 93),(R u113 Z2550 113),Z3632,(R Z6166 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z6584,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,(R Z1604 u96 96),(R Z2839 u103 103),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7156 u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u39 Z1989 39),Z3060,(R (R Z4820 u8 8) u72 72)⟩,⟨⟨Z1133,(R Z7658 u24 24),Z1133,Z1133⟩,(R u109 Z2356 109),Z3339,(R Z5662 u96 96)⟩,⟨(R u92 Z1391 92),(R u49 Z2588 49),Z3733,(R (R Z6246 u24 24) u75 75)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z6666,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R (R Z1734 u36 36) u38 38),Z2953,Z4442⟩,⟨⟨Z933,(R Z7368 u75 75),Z933,Z933⟩,Z2156,(R u45 (R u29 Z3115 29) 45),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R Z1169 u24 24),Z7794,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 Z2420 109),Z3454,(R Z5996 u68 68)⟩,⟨(R u29 Z1477 29),(R u56 Z2646 56),Z3861,Z6382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6458 u24 24),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 (R u14 Z1503 14) 29),Z2731,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u14 Z465 14),(R Z6813 u68 68),(R u14 Z465 14),(R u14 Z465 14)⟩,Z1847,Z2995,(R (R (R Z4775 u8 8) u38 38) u72 72)⟩,⟨⟨(R u92 Z1017 92),Z7537,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R (R Z2237 u75 75) u108 108),(R Z3232 u64 64),(R (R Z4886 u8 8) u72 72)⟩,⟨(R (R Z1249 u96 96) u120 120),(R u113 Z2519 113),Z3566,(R Z6102 u74 74)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6542 u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1557 29),(R Z2786 u120 120),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z741,(R (R Z6873 u64 64) u68 68),Z741,Z741⟩,Z1968,Z3038,(R (R (R Z4802 u8 8) u72 72) u96 96)⟩,⟨⟨(R u93 Z1082 93),(R Z7604 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2319 109),(R (R Z3312 u96 96) u120 120),(R Z5317 u36 36)⟩,⟨Z1327,(R u113 Z2554 113),Z3641,(R (R Z6186 u24 24) u74 74)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6630 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u56 (R u40 Z2852 40) 56),Z4206⟩,⟨⟨Z883,(R (R Z7308 u24 24) u75 75),Z883,Z883⟩,(R u109 Z2110 109),(R (R Z3077 u28 28) u64 64),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z1137,(R Z7673 u24 24),Z1137,Z1137⟩,(R u109 Z2361 109),Z3357,Z5935⟩,⟨(R u92 (R u76 Z1442 76) 92),(R u113 Z2602 113),Z3756,(R Z6270 u75 75)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z6680,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1750,Z2964,(R Z4568 u36 36)⟩,⟨⟨Z955,(R Z7395 u75 75),Z955,Z955⟩,Z2179,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4852 u8 8) u72 72) u96 96)⟩,⟨⟨Z1175,(R Z7830 u108 108),Z1175,Z1175⟩,(R u80 Z2477 80),Z3462,(R Z6010 u68 68)⟩,⟨(R u93 Z1486 93),Z2668,Z3873,(R Z6402 u24 24)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16177 ok16177)
